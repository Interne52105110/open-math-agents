import OMAStatements.S_mo_104924
import Mathlib

/-!
If H z (v z) = E z • v z with v z ≠ 0, the two component equations give E z ^ 2 = z ^ 2 + 1.
Since v is continuous and v I ≠ 0, this holds on a neighbourhood of I. At I it gives E I = 0,
and differentiating at I gives 2 E I E'(I) = 2 I, that is 0 = 2 I, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hI, heq⟩
  have key : ∀ z, v z ≠ 0 → E z * E z = z * z + 1 := by
    intro z hz
    have h0 := congrFun (heq z) 0
    have h1 := congrFun (heq z) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_104924.H] at h0 h1
    by_cases ha : v z 0 = 0
    · have hb : v z 1 ≠ 0 := by
        intro hb
        apply hz
        funext i
        fin_cases i <;> simp [ha, hb]
      have hm : (E z * E z - z * z - 1) * v z 1 = 0 := by
        linear_combination (-(E z - z)) * h1 - h0
      rcases mul_eq_zero.mp hm with h | h
      · linear_combination h
      · exact absurd h hb
    · have hm : (E z * E z - z * z - 1) * v z 0 = 0 := by
        linear_combination (-(E z + z)) * h0 - h1
      rcases mul_eq_zero.mp hm with h | h
      · linear_combination h
      · exact absurd h ha
  have hev : (fun z => E z * E z) =ᶠ[nhds Complex.I] (fun z => z * z + 1) :=
    (hv.continuous.continuousAt.eventually_ne hI).mono fun z hz => key z hz
  have hE0 : E Complex.I = 0 := by
    have k := key Complex.I hI
    rw [Complex.I_mul_I] at k
    exact mul_self_eq_zero.mp (by linear_combination k)
  have hf := (hE Complex.I).hasDerivAt.mul (hE Complex.I).hasDerivAt
  have hg := ((hasDerivAt_id' (x := Complex.I)).mul (hasDerivAt_id' (x := Complex.I))).add_const 1
  have hu := (hf.congr_of_eventuallyEq hev.symm).unique hg
  rw [hE0] at hu
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hu
  simp at h2
