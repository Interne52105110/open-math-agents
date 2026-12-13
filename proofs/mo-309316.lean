import OMAStatements.S_mo_309316
import Mathlib

/-!
Factor each double sum using the first two moments of Z.
Expand the variance, then test each nonnegative term for equality.
-/

open OMA.S_mo_309316 in
theorem OMA.solution : type_of% @OMA.S_mo_309316.main := by
  intro k m p s q Z hp hp1 hq hz hz2
  let v := ∑ i, p i * (s i) ^ 2
  have sep (F G : Fin k → Fin m → ℝ) :
      E p q (fun i a b => F i a * G i b) =
        ∑ i, p i * (∑ a, q a * F i a) * (∑ b, q b * G i b) := by
    unfold E
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum _ _ (p i), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  let F := fun (i : Fin k) (a : Fin m) => s i * Z a
  let G := fun i a => (F i a) ^ 2
  let U := fun (_ : Fin k) (_ : Fin m) => (1 : ℝ)
  have f (i) : ∑ a, q a * F i a = 0 := by
    calc
      _ = s i * ∑ a, q a * Z a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by unfold F; ring
      _ = 0 := by rw [hz, mul_zero]
  have g (i) : ∑ a, q a * G i a = s i ^ 2 := by
    calc
      _ = s i ^ 2 * ∑ a, q a * Z a ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by unfold G F; ring
      _ = _ := by rw [hz2, mul_one]
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ p i * (s i ^ 2 - v) ^ 2 :=
    mul_nonneg (hp i) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, Finset.sum_nonneg nn, ?_⟩
  · simpa [U, f] using sep F U
  · simpa [f] using sep F F
  · simpa [U, g, hq] using sep G U
  · simpa [U, g, hq] using sep U G
  · change E p q (fun i a b => G i a * G i b) - v * v =
      ∑ i, p i * (s i ^ 2 - v) ^ 2
    rw [sep]
    simp only [g]
    symm
    calc
      _ = ∑ i, (p i * s i ^ 2 * s i ^ 2 - p i * s i ^ 2 * (2 * v) + p i * v ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hp1]
        unfold v
        ring
  · rw [Finset.sum_eq_zero_iff_of_nonneg nn]
    constructor
    · intro h i hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left hi.ne'))
    · intro h i _
      rcases (hp i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul]
      · change p i * (s i ^ 2 - v) ^ 2 = 0
        rw [show s i ^ 2 = v from h i hi]
        simp
