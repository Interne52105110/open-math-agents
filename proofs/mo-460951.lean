import OMAStatements.S_mo_460951
import Mathlib

/-!
Multiplication by powers of p shrinks the norm to zero, so every class
is killed eventually. Division by p supplies a preimage of any class.
-/

open OMA.S_mo_460951 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p hp
  have hn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const ‖a‖
    rw [zero_mul] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    refine ⟨k, ?_⟩
    change (p ^ k) • (QuotientAddGroup.mk' (padicIntSubgroup p)) a = 0
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff (N := padicIntSubgroup p) ((p ^ k) • a)).mpr
    change ‖(p ^ k) • a‖ ≤ 1
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact le_of_lt hk
  · intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨QuotientAddGroup.mk (a / p), ?_⟩
    have he : p • (a / p) = a := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn]
    exact (map_nsmul (QuotientAddGroup.mk' (padicIntSubgroup p)) p (a / p)).symm.trans
      (congrArg QuotientAddGroup.mk he)
