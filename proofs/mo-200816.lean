import OMAStatements.S_mo_200816
import Mathlib

/-!
On the two-dimensional 2-adic unit ball take the geometric series
in the first coordinate. Its denominator vanishes at every point
with first coordinate one and second coordinate of norm less than one.
-/

open OMA.S_mo_200816 Metric in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := by
  intro h
  let K := ℚ_[2]
  let E := Fin 2 → K
  let u : E →L[K] K := ContinuousLinearMap.proj 0
  let f : E → K := fun x => (1 - u x)⁻¹
  have hn : ‖u‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    apply u.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x 0
  have hf : ∃ p : FormalMultilinearSeries K E K, HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal 1) := by
    have e := hasFPowerSeriesOnBall_inv_one_sub K K
    rw [← u.map_zero] at e
    rw [ENNReal.ofReal_one]
    exact ⟨_, (e.compContinuousLinearMap (u := u) (x := 0)).mono zero_lt_one
      (by rw [one_div]; exact ENNReal.one_le_inv.mpr hn)⟩
  have nz (x : E) (hx : x ∈ ball 0 1) : 1 - u x ≠ 0 := by
    have l : ‖u x‖ < 1 := (norm_le_pi_norm x 0).trans_lt (by simpa [mem_ball] using hx)
    intro e
    rw [← sub_eq_zero.mp e, norm_one] at l
    exact lt_irrefl _ l
  obtain ⟨p,hp⟩ := hf
  have fin := h K 2 0 1 zero_lt_one f p hp
  let P : MvPolynomial (Option (Fin 2)) K :=
    (1 - MvPolynomial.X (some 0)) * MvPolynomial.X none - 1
  have ne : P ≠ 0 := by
    intro e
    have he := congrArg (MvPolynomial.eval (fun _ => (0 : K))) e
    simp [P] at he
  specialize fin ⟨P, ne, fun x hx => by
    simp [P]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (nz x hx))⟩
  apply infinite_of_mem_nhds (0 : K) (ball_mem_nhds _ zero_lt_one)
  apply (fin.image (fun z => z 1)).subset
  intro t ht
  let z : E := ![1, t]
  have z0 : u z = 1 := rfl
  have z1 : z 1 = t := rfl
  refine ⟨z, ?_, z1⟩
  have hz : dist z 0 = 1 := by
    rw [dist_zero_right]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · exact le_of_eq (norm_one (α := K))
      · change ‖t‖ ≤ 1
        exact le_of_lt (by simpa [mem_ball] using ht)
    · simpa only [show z 0 = 1 from z0, norm_one] using norm_le_pi_norm z 0
  have hc : HasFPowerSeriesOnBall (fun _ : E => (1 : K))
      (constFormalMultilinearSeries K E 1) 0 ⊤ := hasFPowerSeriesOnBall_const
  refine ⟨hz, ⊤, (fun _ => 1), (fun x => 1 - u x), ENNReal.ofReal_lt_top,
    ⟨_,hc⟩, ⟨_,hc.sub (u.hasFPowerSeriesOnBall 0)⟩, ⟨0, mem_ball_self zero_lt_one, by simp⟩,
    fun x hx => mul_inv_cancel₀ (nz x hx), sub_eq_zero.mpr z0.symm, one_ne_zero⟩
