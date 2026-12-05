import OMAStatements.S_mo_155867
import Mathlib

/-!
`peak l y ≤ s` holds iff `0 ≤ s` and every `|⟪u, y⟫| ≤ s`. The backward direction then follows directly.
For the forward direction, by homogeneity of `p` and of the inner product, `p x ≤ t` and
`peak l (Q x) / r ≤ t` are equivalent for every `t > 0`; two nonnegative reals with this property are equal.
-/

open OMA.S_mo_155867 in
theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  generalize normals k = l
  have C : ∀ (l : List E) (y : E) (s : ℝ),
      peak l y ≤ s ↔ 0 ≤ s ∧ ∀ u ∈ l, |inner ℝ u y| ≤ s := by
    intro l y s
    induction l with
    | nil => simp [peak]
    | cons a t ih =>
      simp only [peak, List.map_cons, List.foldr_cons, max_le_iff, List.forall_mem_cons] at ih ⊢
      rw [ih]
      tauto
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (∀ t, 0 < t → (a ≤ t ↔ b ≤ t)) → a = b := by
    intro a b ha hb h
    rcases lt_trichotomy a b with hab | hab | hab
    · have := (h ((a + b) / 2) (by linarith)).1 (by linarith)
      linarith
    · exact hab
    · have := (h ((a + b) / 2) (by linarith)).2 (by linarith)
      linarith
  constructor
  · intro H x
    apply key _ _ (apply_nonneg p x) (div_nonneg ((C l (Q x) _).1 le_rfl).1 hr.le)
    intro t ht
    have e : p (t⁻¹ • x) = t⁻¹ * p x := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have h2 : p x ≤ t ↔ p (t⁻¹ • x) ≤ 1 := by
      rw [e, inv_mul_le_iff₀ ht, mul_one]
    have h1 : p x ≤ t ↔ ∀ u ∈ l, |inner ℝ u (Q x)| ≤ t * r := by
      rw [h2, H]
      refine forall₂_congr fun u _ => ?_
      rw [map_smul, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht]
    have h3 : peak l (Q x) / r ≤ t ↔ ∀ u ∈ l, |inner ℝ u (Q x)| ≤ t * r := by
      rw [div_le_iff₀ hr, C]
      exact ⟨fun h => h.2, fun h => ⟨(mul_pos ht hr).le, h⟩⟩
    exact h1.trans h3.symm
  · intro hp x
    rw [hp, div_le_one hr, C]
    exact ⟨fun h => h.2, fun h => ⟨hr.le, h⟩⟩
