import OMAStatements.S_mo_275273
import Mathlib

/-!
Isolate the updated coordinate before differentiating twice.
Complete the square for the velocity bound and take the larger quadratic root for equality.
-/

open OMA.S_mo_275273 in
theorem OMA.solution : type_of% @OMA.S_mo_275273.main := by
  intro n R g hn hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd (x : Fin n → ℝ) (i : Fin n) :
      deriv (fun s => radialSol n R g (Function.update x i s)) = fun s : ℝ => s / (n : ℝ) := by
    have he : (fun s => radialSol n R g (Function.update x i s)) =
        fun s => (s ^ 2 + (∑ j ∈ Finset.univ.erase i, x j ^ 2) - R ^ 2) /
          (2 * (n : ℝ)) + g - R / n := by
      funext s
      unfold radialSol
      have hs : (∑ j : Fin n, Function.update x i s j ^ 2) =
          s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg (s ^ 2 + ·) (Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
      rw [hs]
    rw [he]
    funext s
    have h := ((((((hasDerivAt_id' s).pow 2).add_const
      (∑ j ∈ Finset.univ.erase i, x j ^ 2)).sub_const (R ^ 2)).div_const
      (2 * (n : ℝ))).add_const g).sub_const (R / n)
    refine h.deriv.trans ?_
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp_rw [hd]
    have h2 (t : ℝ) : deriv (fun s : ℝ => s / n) t = 1 / n :=
      ((hasDerivAt_id' t).div_const (n : ℝ)).deriv
    simp [h2, hn0.ne']
  · intro x hx
    simp_rw [hd]
    have he (i : Fin n) : x i / n * (x i / R) = x i ^ 2 / (n * R) := by ring
    simp_rw [he]
    rw [← Finset.sum_div, hx]
    simp only [radialSol, hx, sub_self, zero_div, zero_add]
    field_simp
    ring
  · intro x hx
    simp only [radialSol, radialVel, hx, sub_self, zero_div, zero_add]
    ring
  · intro _ hg r h
    have hs := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hn') hn0.le)
    have hh := sq_nonneg (r / n - Real.sqrt (((n : ℝ) - 1) / n))
    unfold radialVel
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ r / n by positivity)
    have he : -((n : ℝ) - 1) / r * (r / n) = -(((n : ℝ) - 1) / n) := by
      field_simp
    linarith only [hs, hh, he, mul_lt_mul_of_pos_right hg (show 0 < r / n by positivity)]
  · intro hn2 hg
    let b := ((n : ℝ) - 1) / n
    have hn'2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hb : 0 < b := div_pos (by linarith) hn0
    have hp : 0 < g := lt_of_lt_of_le (by positivity : 0 < 2 * Real.sqrt b) hg
    have hd' : 0 ≤ g ^ 2 - 4 * b := by
      nlinarith [Real.sq_sqrt hb.le, Real.sqrt_nonneg b, show 2 * Real.sqrt b ≤ g from hg]
    let y := (g + Real.sqrt (g ^ 2 - 4 * b)) / 2
    have hy : 0 < y := by unfold y; positivity
    have he : y ^ 2 - g * y + b = 0 := by
      unfold y
      linear_combination Real.sq_sqrt hd' / 4
    refine ⟨n * y, by positivity, ?_⟩
    unfold radialVel
    unfold b at he
    field_simp at he ⊢
    linarith
