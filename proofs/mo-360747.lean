import OMAStatements.S_mo_360747
import Mathlib

/-!
The bits take the values 0 and 1, the matching conditions are contrapositives of each other, and the
four linear constraints force y e f to be the product of the two bits. With that product the objective
over E equals the objective over the selected edges, by rewriting filtered sums as sums of ite terms.
-/

open OMA.S_mo_360747 in
theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v
  dsimp only
  have hbt : ∀ x : Bool, bit x = if x = true then 1 else 0 := fun _ => rfl
  have hb : ∀ x : Bool, bit x = 0 ∨ bit x = 1 := by
    intro x
    cases x <;> simp [bit]
  have hle : ∀ x z : Bool, bit x + bit z ≤ 1 ↔ ¬ (x = true ∧ z = true) := by
    intro x z
    cases x <;> cases z <;> norm_num [bit]
  have hcons : ∀ x z : Bool, 0 ≤ bit x * bit z ∧ bit x * bit z ≤ bit x ∧
      bit x * bit z ≤ bit z ∧ bit x + bit z - 1 ≤ bit x * bit z := by
    intro x z
    cases x <;> cases z <;> norm_num [bit]
  have hforce : ∀ x z : Bool, ∀ y : ℝ,
      (0 ≤ y ∧ y ≤ bit x ∧ y ≤ bit z ∧ bit x + bit z - 1 ≤ y) → y = bit x * bit z := by
    intro x z y h
    obtain ⟨a1, a2, a3, a4⟩ := h
    rcases hb x with h1 | h1 <;> rcases hb z with h2 | h2 <;> rw [h1, h2] <;> linarith
  have hS1 : ∑ e ∈ E, w e * bit (b e) = ∑ e ∈ E.filter (fun e => b e = true), w e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hbt, mul_ite, mul_one, mul_zero]
  have hS2 : ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * (bit (b e) * bit (b f)) =
      ∑ e ∈ E.filter (fun e => b e = true),
        ∑ f ∈ (E.filter (fun e => b e = true)).erase e, p e f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : b e = true
    · have hbe : bit (b e) = 1 := by rw [hbt, if_pos h]
      rw [if_pos h, ← Finset.filter_erase, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [hbe, one_mul, hbt (b f), mul_ite, mul_one, mul_zero]
    · have hbe : bit (b e) = 0 := by rw [hbt, if_neg h]
      rw [if_neg h]
      simp [hbe]
  constructor
  · rintro ⟨H, hv⟩
    refine ⟨?_, fun e f => bit (b e) * bit (b f), fun e _ f _ => hcons (b e) (b f), ?_⟩
    · intro e he f hf hne hor
      rw [hle]
      rintro ⟨h1, h2⟩
      have := H e (Finset.mem_filter.2 ⟨he, h1⟩) f (Finset.mem_filter.2 ⟨hf, h2⟩) hne
      rcases hor with h | h
      · exact this.1 h
      · exact this.2 h
    · show v = (∑ e ∈ E, w e * bit (b e)) +
        ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * (bit (b e) * bit (b f))
      rw [hS1, hS2]
      exact hv
  · rintro ⟨H, y, hy, hv⟩
    refine ⟨?_, ?_⟩
    · intro e he f hf hne
      have he' := Finset.mem_filter.1 he
      have hf' := Finset.mem_filter.1 hf
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · have := H e he'.1 f hf'.1 hne (Or.inl h1)
        rw [hle] at this
        exact this ⟨he'.2, hf'.2⟩
      · have := H e he'.1 f hf'.1 hne (Or.inr h2)
        rw [hle] at this
        exact this ⟨he'.2, hf'.2⟩
    · rw [hv, ← hS1, ← hS2]
      congr 1
      refine Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun f hf => ?_))
      rw [hforce (b e) (b f) (y e f) (hy e he f hf)]
