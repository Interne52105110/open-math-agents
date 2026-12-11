import OMAStatements.S_mo_307106
import Mathlib

/-!
The two antisymmetries are purely algebraic (the swapped product is the complex conjugate).
Orthogonality of two distinct rows, multiplied by `u_jl * conj u_il`, shows that for fixed `l`
the sum over `k` of `J_{ij,kl}` vanishes (the term `k = l` is real); the same holds for columns.
Together with the antisymmetries this gives `J_{ab,cd} = s(a,b) s(c,d) J_{01,01}` where `s` is
the cyclic sign on `Fin 3`, and `s` is translation invariant. The remaining three properties
follow from this formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l _ _
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have fin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ a, P a := by
    intro P h0 h1 h2 a
    fin_cases a
    exacts [h0, h1, h2]
  obtain ⟨sg, hsg, hs⟩ : ∃ sg : Fin 3 → Fin 3 → ℤ,
      (∀ a b, sg a b = if a = b then 0 else if b = a + 1 then 1 else -1) ∧
      (∀ a b t, sg (a + t) (b + t) = sg a b) :=
    ⟨fun a b => if a = b then 0 else if b = a + 1 then 1 else -1, fun _ _ => rfl, by decide⟩
  have hJ : ∀ a b c d, OMA.S_mo_307106.J U a b c d
      = (U a c * U b d * star (U a d) * star (U b c)).im := fun _ _ _ _ => rfl
  have hA : ∀ a b c d, OMA.S_mo_307106.J U b a c d = -OMA.S_mo_307106.J U a b c d := by
    intro a b c d
    rw [hJ, hJ, ← Complex.conj_im]
    congr 1
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  have hB : ∀ a b c d, OMA.S_mo_307106.J U a b d c = -OMA.S_mo_307106.J U a b c d := by
    intro a b c d
    rw [hJ, hJ, ← Complex.conj_im]
    congr 1
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  have hZ1 : ∀ a c d, OMA.S_mo_307106.J U a a c d = 0 := by
    intro a c d
    linarith [hA a a c d]
  have hZ2 : ∀ a b c, OMA.S_mo_307106.J U a b c c = 0 := by
    intro a b c
    linarith [hB a b c c]
  have hrow : ∀ a b, a ≠ b →
      U a 0 * star (U b 0) + U a 1 * star (U b 1) + U a 2 * star (U b 2) = 0 := by
    intro a b hab
    have h := congrFun (congrFun hUU a) b
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hab] at h
    simp only [Matrix.star_apply] at h
    exact h
  have hcolm : ∀ c d, c ≠ d →
      star (U 0 c) * U 0 d + star (U 1 c) * U 1 d + star (U 2 c) * U 2 d = 0 := by
    intro c d hcd
    have h := congrFun (congrFun hUU' c) d
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hcd] at h
    simp only [Matrix.star_apply] at h
    exact h
  have hR : ∀ a b d, OMA.S_mo_307106.J U a b 0 d + OMA.S_mo_307106.J U a b 1 d
      + OMA.S_mo_307106.J U a b 2 d = 0 := by
    intro a b d
    by_cases hab : a = b
    · subst hab
      linarith [hZ1 a 0 d, hZ1 a 1 d, hZ1 a 2 d]
    · have h := hrow a b hab
      have h' : U a 0 * U b d * star (U a d) * star (U b 0)
          + U a 1 * U b d * star (U a d) * star (U b 1)
          + U a 2 * U b d * star (U a d) * star (U b 2) = 0 := by
        linear_combination (U b d * star (U a d)) * h
      have h'' := congrArg Complex.im h'
      rw [Complex.add_im, Complex.add_im, Complex.zero_im] at h''
      simp only [hJ]
      exact h''
  have hC : ∀ b, OMA.S_mo_307106.J U 0 b 0 1 + OMA.S_mo_307106.J U 1 b 0 1
      + OMA.S_mo_307106.J U 2 b 0 1 = 0 := by
    intro b
    have h := hcolm 1 0 (by decide)
    have h' : U 0 0 * U b 1 * star (U 0 1) * star (U b 0)
        + U 1 0 * U b 1 * star (U 1 1) * star (U b 0)
        + U 2 0 * U b 1 * star (U 2 1) * star (U b 0) = 0 := by
      linear_combination (U b 1 * star (U b 0)) * h
    have h'' := congrArg Complex.im h'
    rw [Complex.add_im, Complex.add_im, Complex.zero_im] at h''
    simp only [hJ]
    exact h''
  have hcols : ∀ a b c d, OMA.S_mo_307106.J U a b c d
      = (sg c d : ℝ) * OMA.S_mo_307106.J U a b 0 1 := by
    intro a b
    refine fin3 (fun c => _) ?_ ?_ ?_ <;> refine fin3 (fun d => _) ?_ ?_ ?_ <;> simp [hsg] <;>
      linarith [hR a b 0, hR a b 1, hR a b 2, hB a b 0 1, hB a b 0 2, hB a b 1 2,
        hZ2 a b 0, hZ2 a b 1, hZ2 a b 2]
  have hrows : ∀ a b, OMA.S_mo_307106.J U a b 0 1
      = (sg a b : ℝ) * OMA.S_mo_307106.J U 0 1 0 1 := by
    refine fin3 (fun a => _) ?_ ?_ ?_ <;> refine fin3 (fun b => _) ?_ ?_ ?_ <;> simp [hsg] <;>
      linarith [hC 0, hC 1, hC 2, hA 0 1 0 1, hA 0 2 0 1, hA 1 2 0 1,
        hZ1 0 0 1, hZ1 1 0 1, hZ1 2 0 1]
  have key : ∀ a b c d, OMA.S_mo_307106.J U a b c d
      = (sg a b : ℝ) * (sg c d : ℝ) * OMA.S_mo_307106.J U 0 1 0 1 := by
    intro a b c d
    rw [hcols a b c d, hrows a b]
    ring
  refine ⟨hA i j k l, hB i j k l, ?_, ?_, ?_⟩
  · rw [key k l i j, key i j k l]
    ring
  · intro t
    rw [key (i + t) (j + t) k l, key i j k l, hs i j t]
  · intro t
    rw [key i j (k + t) (l + t), key i j k l, hs k l t]
