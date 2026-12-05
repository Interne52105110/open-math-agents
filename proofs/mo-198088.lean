import OMAStatements.S_mo_198088
import Mathlib

/-!
Part 1: unfolding `invert g i` once, the term j = i of the filtered sum is (i+1) * invert g i =
g i - (sum of the terms j < i), so the whole sum is g i.
Part 2: any ℚ-algebra map ψ commutes with `invert`: ψ (invert g i) = invert (ψ ∘ g) i (strong
induction). Hence evaluating `image m n` at the w's gives the same as evaluating `w m n` at the
w k ^ (k+1) (using pow_mul), and an induction on r with `comp_aeval` finishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  have inv_sum : ∀ (m : ℕ) (g : ℕ → OMA.S_mo_198088.Poly m) (i : ℕ),
      (∑ j ∈ (Finset.range (i+1)).filter (fun j => (j+1) ∣ (i+1)),
        ((j+1 : ℕ) : OMA.S_mo_198088.Poly m) * OMA.S_mo_198088.invert g j ^ ((i+1)/(j+1))) = g i := by
    intro m g i
    rw [Finset.sum_filter, Finset.sum_range_succ, if_pos (dvd_refl (i+1)),
      Nat.div_self (Nat.succ_pos i), pow_one, OMA.S_mo_198088.invert.eq_1 g i]
    have hS : (∑ j ∈ (Finset.range i).attach,
        if (j.val+1) ∣ (i+1) then
          ((j.val+1 : ℕ) : OMA.S_mo_198088.Poly m) * OMA.S_mo_198088.invert g j.val ^ ((i+1)/(j.val+1))
        else 0) = ∑ j ∈ Finset.range i,
        if (j+1) ∣ (i+1) then
          ((j+1 : ℕ) : OMA.S_mo_198088.Poly m) * OMA.S_mo_198088.invert g j ^ ((i+1)/(j+1))
        else 0 :=
      Finset.sum_attach (Finset.range i) (fun j => if (j+1) ∣ (i+1) then
          ((j+1 : ℕ) : OMA.S_mo_198088.Poly m) * OMA.S_mo_198088.invert g j ^ ((i+1)/(j+1))
        else 0)
    rw [hS]
    have hu : ((i+1 : ℕ) : OMA.S_mo_198088.Poly m) *
        algebraMap ℚ (OMA.S_mo_198088.Poly m) ((((i+1 : ℕ)) : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap ℚ (OMA.S_mo_198088.Poly m)), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), map_one]
    linear_combination (g i - ∑ j ∈ Finset.range i,
        if (j+1) ∣ (i+1) then
          ((j+1 : ℕ) : OMA.S_mo_198088.Poly m) * OMA.S_mo_198088.invert g j ^ ((i+1)/(j+1))
        else 0) * hu
  refine ⟨fun m i => inv_sum m _ i, ?_⟩
  intro m n r
  have hom : ∀ (ψ : OMA.S_mo_198088.Poly m →ₐ[ℚ] OMA.S_mo_198088.Poly m)
      (g : ℕ → OMA.S_mo_198088.Poly m) (i : ℕ),
      ψ (OMA.S_mo_198088.invert g i) = OMA.S_mo_198088.invert (fun k => ψ (g k)) i := by
    intro ψ g i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [OMA.S_mo_198088.invert.eq_1 g i, OMA.S_mo_198088.invert.eq_1 (fun k => ψ (g k)) i,
        map_mul, AlgHom.commutes, map_sub, map_sum]
      congr 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · rw [map_mul, map_natCast, map_pow, ih _ (Finset.mem_range.mp j.property)]
      · exact map_zero ψ
  have hc : ∀ (φ : OMA.S_mo_198088.Poly m →ₐ[ℚ] OMA.S_mo_198088.Poly m)
      (f : Fin m → OMA.S_mo_198088.Poly m) (F : OMA.S_mo_198088.Poly m),
      φ (MvPolynomial.aeval f F) = MvPolynomial.aeval (fun i => φ (f i)) F := by
    intro φ f F
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hφ : ∀ j, MvPolynomial.aeval (fun k : Fin m => OMA.S_mo_198088.w m k.val)
      (OMA.S_mo_198088.image m j) =
      MvPolynomial.aeval (fun k : Fin m => OMA.S_mo_198088.w m k.val ^ (k.val+1))
        (OMA.S_mo_198088.w m j) := by
    intro j
    rw [show OMA.S_mo_198088.image m j = OMA.S_mo_198088.invert
        (fun i => ∑ k : Fin m, MvPolynomial.X k ^ ((k.val+1)*(i+1))) j from rfl,
      show OMA.S_mo_198088.w m j = OMA.S_mo_198088.invert
        (fun i => ∑ k : Fin m, MvPolynomial.X k ^ (i+1)) j from rfl, hom, hom]
    congr 1
    funext i
    simp only [map_sum, map_pow, MvPolynomial.aeval_X, pow_mul]
  induction r with
  | zero =>
    rw [OMA.S_mo_198088.formula, map_pow, hφ, ← map_pow, Function.iterate_one]
  | succ r ih =>
    rw [OMA.S_mo_198088.formula, hc (MvPolynomial.aeval fun k : Fin m => OMA.S_mo_198088.w m k.val),
      Function.iterate_succ_apply', ← ih,
      hc (MvPolynomial.aeval fun k : Fin m => OMA.S_mo_198088.w m k.val ^ (k.val+1))]
    simp only [hφ]
