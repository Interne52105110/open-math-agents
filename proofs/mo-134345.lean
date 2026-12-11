import OMAStatements.S_mo_134345
import Mathlib

/-!
The symmetric product is contractible, hence simply connected.  The quotient map
from `(C^n)^m` is an open quotient map (the saturation of an open set is the union of
its images under the permutations of the factors), so its product with the identity
of the unit interval is again a quotient map, and the scaling homotopy
`(x, t) ↦ (1 - t) x`, which is compatible with permutations, descends to a
contraction of the quotient onto the class of `0`.
-/

open OMA.S_mo_134345 in
theorem OMA.solution : type_of% @OMA.S_mo_134345.main := by
  intro m n
  have hπc : Continuous (Quotient.mk (symSetoid m n)) := continuous_quotient_mk'
  have hopen : IsOpenMap (Quotient.mk (symSetoid m n)) := by
    intro U hU
    have hset : (Quotient.mk (symSetoid m n)) ⁻¹' ((Quotient.mk (symSetoid m n)) '' U) =
        ⋃ τ : Equiv.Perm (Fin m), (fun (y : Fin m → Fin n → ℂ) (i : Fin m) => y (τ i)) ⁻¹' U := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hxU, hxy⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact hxy
        refine ⟨σ⁻¹, ?_⟩
        have hx : (fun i => y (σ⁻¹ i)) = x := by
          funext i
          rw [hσ (σ⁻¹ i)]
          simp
        rw [hx]
        exact hxU
      · rintro ⟨τ, hτ⟩
        exact ⟨fun i => y (τ i), hτ, Quotient.sound
          (show ∃ σ : Equiv.Perm (Fin m), ∀ i, y i = (fun i => y (τ i)) (σ i) from
            ⟨τ⁻¹, fun i => by simp⟩)⟩
    have h2 : IsOpen ((Quotient.mk (symSetoid m n)) ⁻¹' ((Quotient.mk (symSetoid m n)) '' U)) := by
      rw [hset]
      exact isOpen_iUnion fun τ => hU.preimage (continuous_pi fun i => continuous_apply (τ i))
    exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h2
  have hπ : IsOpenQuotientMap (Quotient.mk (symSetoid m n)) :=
    ⟨Quotient.mk_surjective, hπc, hopen⟩
  have hH0 : Continuous (fun p : (Fin m → Fin n → ℂ) × unitInterval =>
      (fun i k => (((1 - (p.2 : ℝ) : ℝ)) : ℂ) * p.1 i k : Fin m → Fin n → ℂ)) := by
    fun_prop
  have hwd : ∀ (t : unitInterval) (x y : Fin m → Fin n → ℂ), (symSetoid m n).r x y →
      (symSetoid m n).r (fun i k => (((1 - (t : ℝ) : ℝ)) : ℂ) * x i k)
        (fun i k => (((1 - (t : ℝ) : ℝ)) : ℂ) * y i k) := by
    rintro t x y ⟨σ, hσ⟩
    refine ⟨σ, fun i => ?_⟩
    show (fun k => (((1 - (t : ℝ) : ℝ)) : ℂ) * y i k) =
      (fun k => (((1 - (t : ℝ) : ℝ)) : ℂ) * x (σ i) k)
    rw [hσ i]
  have hcont : Continuous (fun p : SymProd m n × unitInterval =>
      (Quotient.map (fun (x : Fin m → Fin n → ℂ) (i : Fin m) (k : Fin n) =>
        (((1 - (p.2 : ℝ) : ℝ)) : ℂ) * x i k) (hwd p.2) p.1 : SymProd m n)) :=
    (hπ.prodMap (IsOpenQuotientMap.id (X := unitInterval))).continuous_comp_iff.1
      (hπc.comp hH0)
  have hc : ContractibleSpace (SymProd m n) := by
    refine (contractible_iff_id_nullhomotopic _).2
      ⟨Quotient.mk (symSetoid m n) 0, ⟨{
        toFun := fun p => Quotient.map (fun (x : Fin m → Fin n → ℂ) (i : Fin m) (k : Fin n) =>
          (((1 - (p.1 : ℝ) : ℝ)) : ℂ) * x i k) (hwd p.1) p.2
        continuous_toFun := hcont.comp continuous_swap
        map_zero_left := ?_
        map_one_left := ?_ }⟩⟩
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        refine congrArg (Quotient.mk (symSetoid m n)) ?_
        funext i k
        simp
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        refine congrArg (Quotient.mk (symSetoid m n)) ?_
        funext i k
        simp
  exact SimplyConnectedSpace.ofContractible _
