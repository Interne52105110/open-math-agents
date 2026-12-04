import OMAStatements.S_mo_426953
import Mathlib

/-!
Write A i j = f i j * (c i j - lam i j - p i + p j) and B i j = (-lam i j) * (q i j - f i j).
Both are nonnegative, and P - D is the double sum of A i j + B i j (expand d with the flow
balance and swap the order of summation). Weak duality and complementary slackness follow,
and the reduced-cost conditions are read off from A = B = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426953.main := by
  intro V _ f q c lam p d hf hd hl
  dsimp only
  have hA : ∀ i j, 0 ≤ f i j * (c i j - lam i j - p i + p j) := fun i j =>
    mul_nonneg (hf i j).1 (by linarith [(hl i j).2])
  have hB : ∀ i j, 0 ≤ (-lam i j) * (q i j - f i j) := fun i j =>
    mul_nonneg (by linarith [(hl i j).1]) (by linarith [(hf i j).2])
  have hcomm : ∑ i, ∑ j, p i * f j i = ∑ i, ∑ j, p j * f i j := Finset.sum_comm
  have hpd : ∑ i, p i * d i = ∑ i, ∑ j, p i * f i j - ∑ i, ∑ j, p i * f j i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hd i, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have e : ∀ i j, f i j * (c i j - lam i j - p i + p j) + (-lam i j) * (q i j - f i j)
      = f i j * c i j - lam i j * q i j - p i * f i j + p j * f i j := fun i j => by ring
  have key : (∑ i, ∑ j, f i j * c i j)
      - ((∑ i, ∑ j, lam i j * q i j) + ∑ i, p i * d i)
      = ∑ i, ∑ j, (f i j * (c i j - lam i j - p i + p j) + (-lam i j) * (q i j - f i j)) := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hpd]
    linarith [hcomm]
  have hT : 0 ≤ ∑ i, ∑ j, (f i j * (c i j - lam i j - p i + p j) + (-lam i j) * (q i j - f i j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (hA i j) (hB i j)
  have hAB : (∑ i, ∑ j, f i j * c i j) = (∑ i, ∑ j, lam i j * q i j) + ∑ i, p i * d i →
      ∀ i j, f i j * (c i j - lam i j - p i + p j) = 0 ∧ (-lam i j) * (q i j - f i j) = 0 := by
    intro h i j
    have h0 : ∑ i, ∑ j, (f i j * (c i j - lam i j - p i + p j) + (-lam i j) * (q i j - f i j))
        = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (hA i j) (hB i j))] at h0
    have h1 := h0 i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => add_nonneg (hA i j) (hB i j))] at h1
    have h2 := h1 j (Finset.mem_univ _)
    exact ⟨le_antisymm (by linarith [hA i j, hB i j]) (hA i j),
      le_antisymm (by linarith [hA i j, hB i j]) (hB i j)⟩
  refine ⟨by linarith, ⟨hAB, fun h => ?_⟩, fun h i j => ?_⟩
  · have h0 : ∑ i, ∑ j, (f i j * (c i j - lam i j - p i + p j) + (-lam i j) * (q i j - f i j))
        = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [(h i j).1, (h i j).2, add_zero]
    linarith
  · obtain ⟨h1, h2⟩ := hAB h i j
    constructor
    · intro hlt
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith [(hl i j).2]
      · linarith
    · intro hpos
      rcases mul_eq_zero.mp h1 with h3 | h3
      · linarith
      · linarith [(hl i j).1]
