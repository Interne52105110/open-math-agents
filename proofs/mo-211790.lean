import OMAStatements.S_mo_211790
import Mathlib

/-!
Each nonnegative coordinate of a unit vector is at most 1, so x i ^ 2 ≤ x i, and
m = ∑ m x i ^ 2 ≤ ∑ m x i ≤ ∑ w i x i. The coordinate vector at i₀ attains m.
-/

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw hle
  refine ⟨fun x hx hs => ?_, ⟨Pi.single i₀ 1, ?_, ?_, ?_⟩⟩
  · have h1 : ∀ i, x i ≤ 1 := by
      intro i
      have : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i)
      nlinarith [hx i]
    calc m = ∑ i, m * x i ^ 2 := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ ∑ i, w i * x i := Finset.sum_le_sum (fun i _ => by
          nlinarith [mul_nonneg (sub_nonneg.2 (hle i)) (hx i),
            mul_nonneg (mul_nonneg hm (hx i)) (sub_nonneg.2 (h1 i))])
  · intro i
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, hw]
