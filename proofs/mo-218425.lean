import OMAStatements.S_mo_218425
import Mathlib

/-!
Write `(T x) i = S x i` with `S x a = ∑_{j ≥ a} x j` (indices compared as naturals).
Then `S x i = x i + S x (i + 1)` and `S x a = 0` for `a ≥ m`. This gives the inverse
formula (difference of consecutive partial sums), `T (inv σ) = σ` by downward induction
(telescoping), the `Ico` difference formula by comparing terms, and the positivity
equivalence from the last two. The determinant is the product of the unit diagonal of an
upper triangular matrix.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218425.main := by
  intro m T inv
  obtain ⟨S, hS⟩ : ∃ S : (Fin m → ℝ) → ℕ → ℝ,
      ∀ x a, S x a = ∑ j : Fin m, if a ≤ j.val then x j else 0 := ⟨_, fun _ _ => rfl⟩
  have hT : ∀ x (i : Fin m), T.mulVec x i = S x i.val := by
    intro x i
    rw [hS]
    change ∑ j, (if i ≤ j then (1 : ℝ) else 0) * x j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ≤ j
    · rw [if_pos h, if_pos (show i.val ≤ j.val from h), one_mul]
    · rw [if_neg h, if_neg (show ¬ i.val ≤ j.val from h), zero_mul]
  have hstep : ∀ x (i : Fin m), S x i.val = x i + S x (i.val + 1) := by
    intro x i
    have hterm : ∀ j : Fin m, (if i.val ≤ j.val then x j else 0) =
        (if j = i then x j else 0) + (if i.val + 1 ≤ j.val then x j else 0) := by
      intro j
      by_cases hji : j = i
      · rw [hji, if_pos le_rfl, if_pos rfl, if_neg (show ¬ (i.val + 1 ≤ i.val) by omega),
          add_zero]
      · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        by_cases hle : i.val ≤ j.val
        · rw [if_pos hle, if_neg hji, if_pos (show i.val + 1 ≤ j.val by omega), zero_add]
        · rw [if_neg hle, if_neg hji, if_neg (show ¬ (i.val + 1 ≤ j.val) by omega), add_zero]
    rw [hS, hS, Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i x, if_pos (Finset.mem_univ i)]
  have hstep' : ∀ x (i : Fin m) (h : i.val + 1 < m),
      S x i.val = x i + S x (⟨i.val + 1, h⟩ : Fin m).val := fun x i _ => hstep x i
  have hzero : ∀ x a, m ≤ a → S x a = 0 := by
    intro x a ha
    rw [hS]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := j.isLt
    rw [if_neg (show ¬ a ≤ j.val by omega)]
  have hinv1 : ∀ σ (i : Fin m) (h : i.val + 1 < m), inv σ i = σ i - σ ⟨i.val + 1, h⟩ :=
    fun _ _ h => dif_pos h
  have hinv2 : ∀ σ (i : Fin m), ¬ (i.val + 1 < m) → inv σ i = σ i := fun _ _ h => dif_neg h
  have hdet : T.det = 1 := by
    have hup : T.IsUpperTriangular := fun i j hji => if_neg (not_le.2 hji)
    rw [Matrix.det_of_isUpperTriangular hup,
      Finset.prod_eq_one (fun i _ => if_pos le_rfl)]
  have hP2 : ∀ x, inv (T.mulVec x) = x := by
    intro x
    funext i
    by_cases h : i.val + 1 < m
    · rw [hinv1 _ i h, hT, hT, hstep' x i h, add_sub_cancel_right]
    · rw [hinv2 _ i h, hT, hstep x i, hzero x (i.val + 1) (by omega), add_zero]
  have hP3 : ∀ σ, T.mulVec (inv σ) = σ := by
    intro σ
    have key : ∀ k, ∀ i : Fin m, m - i.val = k → S (inv σ) i.val = σ i := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have := i.isLt
        omega
      | succ k ih =>
        intro i hi
        by_cases h : i.val + 1 < m
        · rw [hstep' _ i h, ih ⟨i.val + 1, h⟩ (show m - (i.val + 1) = k by omega),
            hinv1 σ i h, sub_add_cancel]
        · rw [hstep, hzero _ (i.val + 1) (by omega), add_zero, hinv2 σ i h]
    funext i
    rw [hT]
    exact key _ i rfl
  have hP5 : ∀ (x : Fin m → ℝ) (i j : Fin m), i ≤ j →
      T.mulVec x i - T.mulVec x j = ∑ k ∈ Finset.Ico i j, x k := by
    intro x i j hij
    have hij' : i.val ≤ j.val := hij
    have hIco : Finset.Ico i j =
        Finset.univ.filter (fun k : Fin m => i.val ≤ k.val ∧ k.val < j.val) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hT, hT, hIco, Finset.sum_filter, hS, hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : j.val ≤ k.val
    · rw [if_pos h1, if_pos h2, if_neg (show ¬ (i.val ≤ k.val ∧ k.val < j.val) by omega),
        sub_self]
    · rw [if_pos h1, if_neg h2, if_pos (show i.val ≤ k.val ∧ k.val < j.val by omega), sub_zero]
    · exfalso
      omega
    · rw [if_neg h1, if_neg h2, if_neg (show ¬ (i.val ≤ k.val ∧ k.val < j.val) by omega),
        sub_zero]
  have hP4 : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) ↔
      ((∀ i, 0 ≤ T.mulVec x i) ∧ Antitone (T.mulVec x)) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [hT, hS]
        refine Finset.sum_nonneg fun j _ => ?_
        split
        · exact hx j
        · exact le_rfl
      · have h1 := hP5 x i j hij
        have h0 : 0 ≤ ∑ k ∈ Finset.Ico i j, x k := Finset.sum_nonneg fun k _ => hx k
        linarith
    · rintro ⟨hpos, hanti⟩ i
      rw [← hP2 x]
      by_cases h : i.val + 1 < m
      · rw [hinv1 _ i h]
        have h1 := hanti (show i ≤ (⟨i.val + 1, h⟩ : Fin m) from
          (show i.val ≤ i.val + 1 by omega))
        linarith
      · rw [hinv2 _ i h]
        exact hpos i
  exact ⟨hdet, hP2, hP3, hP4, hP5⟩
