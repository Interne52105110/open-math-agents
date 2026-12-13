import OMAStatements.S_mo_127232
import Mathlib

/-!
Move the inverses to the opposite side to compute the commutator.
Testing commutativity against single coordinate vectors detects the center.
-/

open OMA.S_mo_127232 in
theorem OMA.solution : type_of% @OMA.S_mo_127232.main := by
  intro n
  have comm (a b : Heis n) : a * b * a⁻¹ * b⁻¹ =
      ⟨0, 0, ∑ i, (a.x i * b.y i - a.y i * b.x i)⟩ := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + ∑ i, a.x i * b.y i) =
      Heis.mk (0 + b.x + a.x) (0 + b.y + a.y)
        (((∑ i, (a.x i * b.y i - a.y i * b.x i)) + b.z +
          ∑ i, (0 : ℝ) * b.y i) + a.z + ∑ i, (0 + b.x) i * a.y i)
    simp only [zero_add, zero_mul, Finset.sum_const_zero, Finset.sum_sub_distrib]
    rw [show (∑ i, b.x i * a.y i) = ∑ i, a.y i * b.x i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    congr 1 <;> abel
  have center (a : Heis n) : (∀ b, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0 := by
    constructor
    · intro h
      have hz (b : Heis n) := congrArg Heis.z (h b)
      change ∀ b : Heis n, a.z + b.z + (∑ i, a.x i * b.y i) =
        b.z + a.z + ∑ i, b.x i * a.y i at hz
      constructor
      · funext j
        simpa [mul_ite] using hz ⟨0, fun i => if i = j then 1 else 0, 0⟩
      · funext j
        simpa [ite_mul] using (hz ⟨fun i => if i = j then 1 else 0, 0, 0⟩).symm
    · rintro ⟨hx, hy⟩ b
      change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + ∑ i, a.x i * b.y i) =
        Heis.mk (b.x + a.x) (b.y + a.y) (b.z + a.z + ∑ i, b.x i * a.y i)
      simp [hx, hy, add_comm]
  refine ⟨comm, center, fun a b => ?_⟩
  rw [comm]
  exact (center _).2 ⟨rfl, rfl⟩
