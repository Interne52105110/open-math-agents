import OMAStatements.S_mo_241707
import Mathlib

/-!
The contraction bound controls all iterates by the initial norm.
Shifting the convergent series gives the initial vector plus the scaled
right inverse of its sum. This proves nonvanishing and the eigenvector
identity. A finite set of nonzero eigenvalues would have a least norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_241707.main := by
  intro K _ M _ _ _ U V hUV hV
  have bound (x : M) : ‖V x‖ ≤ ‖x‖ :=
    (V.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hV)
  constructor
  · intro g μ hg hu hμ
    refine ⟨?_, by rw [map_sub, map_smul, hUV, hu, sub_self]⟩
    intro he
    have lt : ‖μ • V g‖ < ‖g‖ := by
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound g) (norm_nonneg μ))
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr hg) hμ)
    exact lt.ne (congrArg norm (sub_eq_zero.mp he).symm)
  intro x hx hu
  let a := fun (c : K) (n : ℕ) => c ^ n • (V^[n] x)
  have build (c : K) (hc : ‖c‖ < 1) :
      Summable (a c) ∧ (∑' n, a c n) ≠ 0 ∧ U (∑' n, a c n) = c • ∑' n, a c n := by
    have hb (n : ℕ) : ‖V^[n] x‖ ≤ ‖x‖ := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (bound _).trans ih
    have hs : Summable (a c) := by
      apply ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_right ‖x‖).of_norm_bounded
      intro n
      dsimp only [a]
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
    have shift : (∑' n, a c n) = x + c • V (∑' n, a c n) := by
      calc
        _ = a c 0 + ∑' n, a c (n + 1) := hs.tsum_eq_zero_add
        _ = _ := by
          rw [V.map_tsum hs, ← (hs.hasSum.mapL V).summable.tsum_const_smul c]
          congr 1
          · simp [a]
          · apply tsum_congr
            intro n
            dsimp only [a]
            rw [Function.iterate_succ_apply', pow_succ', mul_smul, map_smul]
    refine ⟨hs, ?_, ?_⟩
    · intro he
      rw [he, map_zero, smul_zero, add_zero] at shift
      exact hx shift.symm
    · exact (congrArg U shift).trans (by rw [map_add, hu, zero_add, map_smul, hUV])
  refine ⟨build, ?_⟩
  let S := {c : K | c ≠ 0 ∧ ∃ f : M, f ≠ 0 ∧ U f = c • f}
  have mem (c : K) (hp : 0 < ‖c‖) (hc : ‖c‖ < 1) : c ∈ S :=
    ⟨norm_pos_iff.mp hp, _, (build c hc).2⟩
  intro hfin
  obtain ⟨c, hp, hc⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image S norm hfin ⟨c, mem c hp hc⟩
  obtain ⟨d, hd, hdb⟩ := NormedField.exists_norm_lt K
    (lt_min (norm_pos_iff.mpr hb.1) zero_lt_one)
  exact (lt_min_iff.mp hdb).1.not_ge (hmin d (mem d hd (lt_min_iff.mp hdb).2))
