import OMAStatements.S_mo_291910
import Mathlib

/-!
Evaluating the test polynomial at a point gives A(z + h)·h with z = x + i y, b = x - i y and
h = (b·z) w - (b·w) z, w = A(z) × u. If the test vanishes, every admissible direction v at a
regular point is h for b = conj z and a suitable u (u = -(A·conj A)⁻¹ conj A × v / |z|²), and
scaling u by t gives t A(z + t v)·v = 0 for all real t. Conversely, FS makes the polynomial
t ↦ A(z + t h)·h vanish near 0, hence at t = 1; non-regular points give h = 0. So the test
vanishes at all points with real x, y, hence is zero.
-/

open OMA.S_mo_291910 Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_291910.main := by
  let zf : (Var → ℂ) → V := fun p i => p (Sum.inl i) + Complex.I * p (Sum.inr (Sum.inl i))
  let bf : (Var → ℂ) → V := fun p i => p (Sum.inl i) - Complex.I * p (Sum.inr (Sum.inl i))
  let uf : (Var → ℂ) → V := fun p i => p (Sum.inr (Sum.inr i))
  have hZ : ∀ p : Var → ℂ, ⇑(MvPolynomial.eval p) ∘ Z = zf p := fun p => by
    funext i
    simp [Z, zf]
  have hB : ∀ p : Var → ℂ, ⇑(MvPolynomial.eval p) ∘ B = bf p := fun p => by
    funext i
    simp [B, bf]
  have hU : ∀ p : Var → ℂ, ⇑(MvPolynomial.eval p) ∘ U = uf p := fun p => by
    funext i
    simp [U, uf]
  have hsub : ∀ (A : Form) (p : Var → ℂ) (q : N → R),
      ⇑(MvPolynomial.eval p) ∘ substitute A q = coeffs A (⇑(MvPolynomial.eval p) ∘ q) := by
    intro A p q
    funext i
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) p q (A i)
  have hadd : ∀ (p : Var → ℂ) (a b : N → R),
      ⇑(MvPolynomial.eval p) ∘ (a + b) =
        ⇑(MvPolynomial.eval p) ∘ a + ⇑(MvPolynomial.eval p) ∘ b :=
    fun p a b => funext fun i => map_add (MvPolynomial.eval p) (a i) (b i)
  have hcross : ∀ (p : Var → ℂ) (a b : N → R),
      ⇑(MvPolynomial.eval p) ∘ (a ⨯₃ b) =
        (⇑(MvPolynomial.eval p) ∘ a) ⨯₃ (⇑(MvPolynomial.eval p) ∘ b) := by
    intro p a b
    rw [cross_apply, cross_apply]
    funext i
    fin_cases i <;> simp
  have hhor : ∀ (p : Var → ℂ) (z b w : N → R),
      ⇑(MvPolynomial.eval p) ∘ horizontal z b w =
        horizontal (⇑(MvPolynomial.eval p) ∘ z) (⇑(MvPolynomial.eval p) ∘ b)
          (⇑(MvPolynomial.eval p) ∘ w) := by
    intro p z b w
    funext i
    simp only [horizontal, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_mul, RingHom.map_dotProduct]
  have hEval : ∀ (A : Form) (p : Var → ℂ), MvPolynomial.eval p (test A) =
      coeffs A (zf p + horizontal (zf p) (bf p) (coeffs A (zf p) ⨯₃ uf p)) ⬝ᵥ
        horizontal (zf p) (bf p) (coeffs A (zf p) ⨯₃ uf p) := by
    intro A p
    simp only [test]
    rw [RingHom.map_dotProduct, hsub, hadd, hhor, hcross, hsub, hZ, hB, hU]
  have hlin : ∀ (z b w : V) (c : ℂ), horizontal z b (c • w) = c • horizontal z b w := by
    intro z b w c
    funext i
    simp only [horizontal, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hH0 : ∀ (z b w : V), (z = 0 ∨ w = 0) → horizontal z b w = 0 := by
    rintro z b w (rfl | rfl) <;> simp [horizontal]
  have hcz : ∀ u : V, (0 : V) ⨯₃ u = 0 := fun u => by
    rw [map_zero, LinearMap.zero_apply]
  intro A _ _ hE
  constructor
  · intro hFS
    refine MvPolynomial.funext_set (fun x : Var => Sum.elim (fun _ => Set.range ((↑) : ℝ → ℂ))
      (Sum.elim (fun _ => Set.range ((↑) : ℝ → ℂ)) (fun _ => (Set.univ : Set ℂ))) x) ?_ ?_
    · rintro (i | i | i)
      · exact Set.infinite_range_of_injective Complex.ofReal_injective
      · exact Set.infinite_range_of_injective Complex.ofReal_injective
      · exact Set.infinite_univ
    · intro p hp
      rw [map_zero, hEval]
      have hbz : bf p = star (zf p) := by
        funext i
        obtain ⟨x, hx⟩ := Set.mem_univ_pi.1 hp (Sum.inl i)
        obtain ⟨y, hy⟩ := Set.mem_univ_pi.1 hp (Sum.inr (Sum.inl i))
        show p (Sum.inl i) - Complex.I * p (Sum.inr (Sum.inl i)) =
          star (p (Sum.inl i) + Complex.I * p (Sum.inr (Sum.inl i)))
        rw [← hx, ← hy]
        apply Complex.ext <;> simp
      rw [hbz]
      generalize zf p = z
      generalize uf p = u
      by_cases hz : z = 0
      · rw [hH0 z _ _ (Or.inl hz), dotProduct_zero]
      by_cases hA : coeffs A z = 0
      · rw [hA, hcz, hH0 z _ _ (Or.inr rfl), dotProduct_zero]
      obtain ⟨v, hv⟩ : ∃ v : V, v = horizontal z (star z) (coeffs A z ⨯₃ u) := ⟨_, rfl⟩
      rw [← hv]
      have hzv : star z ⬝ᵥ v = 0 := by
        rw [hv]
        simp only [horizontal, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      have hAv : coeffs A z ⬝ᵥ v = 0 := by
        rw [hv]
        simp only [horizontal, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self_cross, hE z,
          mul_zero, sub_self]
      have hev := hFS z v hz hA hzv hAv
      let Pp : Polynomial ℂ := ∑ i, Polynomial.C (v i) * MvPolynomial.aeval
        (fun j => Polynomial.C (z j) + Polynomial.C (v j) * Polynomial.X) (A i)
      have hpoly : ∀ (q : MvPolynomial N ℂ) (t : ℂ), Polynomial.eval t (MvPolynomial.aeval
          (fun j => Polynomial.C (z j) + Polynomial.C (v j) * Polynomial.X) q) =
          MvPolynomial.eval (z + t • v) q := by
        intro q t
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add q1 q2 h1 h2 => simp only [map_add, Polynomial.eval_add, h1, h2]
        | mul_X q j h =>
          simp only [map_mul, Polynomial.eval_mul, h, MvPolynomial.aeval_X, MvPolynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
      have heval : ∀ t : ℂ, Pp.eval t = coeffs A (z + t • v) ⬝ᵥ v := by
        intro t
        rw [show coeffs A (z + t • v) ⬝ᵥ v = ∑ i, v i * MvPolynomial.eval (z + t • v) (A i) from
          dotProduct_comm _ _]
        simp only [Pp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hpoly]
      obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
      have hroot : Set.Infinite {x : ℂ | Pp.IsRoot x} := by
        refine Set.Infinite.mono ?_ ((Set.infinite_image_iff Complex.ofReal_injective.injOn).2
          (Set.Ioo_infinite (show -ε < ε by linarith)))
        rintro _ ⟨t, ht, rfl⟩
        show Pp.IsRoot (t : ℂ)
        rw [Polynomial.IsRoot.def, heval]
        apply hεt
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ht
      have h1 := heval 1
      rw [Polynomial.eq_zero_of_infinite_isRoot Pp hroot, Polynomial.eval_zero, one_smul] at h1
      exact h1.symm
  · intro ht z v hz hA hzv hAv
    have hs : star z ⬝ᵥ z ≠ 0 := fun h => hz (dotProduct_star_self_eq_zero.1 h)
    have haa : coeffs A z ⬝ᵥ star (coeffs A z) ≠ 0 := fun h =>
      hA (dotProduct_self_star_eq_zero.1 h)
    obtain ⟨w, hw⟩ : ∃ w : V, w = (star z ⬝ᵥ z)⁻¹ • v := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : V,
        u = (-(coeffs A z ⬝ᵥ star (coeffs A z))⁻¹) • (star (coeffs A z) ⨯₃ w) := ⟨_, rfl⟩
    have haw : coeffs A z ⬝ᵥ w = 0 := by rw [hw, dotProduct_smul, hAv, smul_zero]
    have hzw : star z ⬝ᵥ w = 0 := by rw [hw, dotProduct_smul, hzv, smul_zero]
    have hcu : coeffs A z ⨯₃ u = w := by
      rw [hu, map_smul, cross_cross_eq_smul_sub_smul', haw, zero_smul, zero_sub,
        dotProduct_comm (star (coeffs A z)) (coeffs A z), smul_neg, smul_smul, neg_mul,
        inv_mul_cancel₀ haa, neg_smul, neg_neg, one_smul]
    have hhv : horizontal z (star z) w = v := by
      rw [horizontal, hzw, zero_smul, sub_zero, hw, smul_smul, mul_inv_cancel₀ hs, one_smul]
    refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht0 : t = 0
    · rw [ht0, Complex.ofReal_zero, zero_smul, add_zero]
      exact hAv
    · let p : Var → ℂ := Sum.elim (fun i => ((z i).re : ℂ))
        (Sum.elim (fun i => ((z i).im : ℂ)) (fun i => (t : ℂ) * u i))
      have hzf : zf p = z := by
        funext i
        show ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i
        rw [mul_comm]
        exact Complex.re_add_im (z i)
      have hbf : bf p = star z := by
        funext i
        show ((z i).re : ℂ) - Complex.I * ((z i).im : ℂ) = star (z i)
        apply Complex.ext <;> simp
      have huf : uf p = (t : ℂ) • u := rfl
      have h0 := congrArg (MvPolynomial.eval p) ht
      rw [map_zero, hEval, hzf, hbf, huf, map_smul, hcu, hlin, hhv, dotProduct_smul,
        smul_eq_zero] at h0
      exact h0.resolve_left (Complex.ofReal_ne_zero.2 ht0)
