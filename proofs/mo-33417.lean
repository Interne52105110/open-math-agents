import OMAStatements.S_mo_33417
import Mathlib

/-!
Take x = (X,0), y = (0,X), a = (X,X) in the node ring and ω the class of (0,x).
a is a nonzerodivisor since PowerSeries ℂ is a domain; a • (0,x) = x • (y,x);
and (0,x) is not a multiple c • (y,x), since that would force c = (1,0), which
violates the equal-constant-coefficient condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_33417.main := by
  have hX : (PowerSeries.X : PowerSeries ℂ) ∈ OMA.S_mo_33417.conv := by
    apply Subring.subset_closure
    refine ⟨1, one_pos, ?_⟩
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    rw [Finset.mem_singleton] at hn
    simp [PowerSeries.coeff_X, hn]
  have hx : ((PowerSeries.X, 0) : PowerSeries ℂ × PowerSeries ℂ) ∈ OMA.S_mo_33417.node := by
    show _ ∧ _ ∧ _
    exact ⟨hX, OMA.S_mo_33417.conv.zero_mem, by simp⟩
  have hy : ((0, PowerSeries.X) : PowerSeries ℂ × PowerSeries ℂ) ∈ OMA.S_mo_33417.node := by
    show _ ∧ _ ∧ _
    exact ⟨OMA.S_mo_33417.conv.zero_mem, hX, by simp⟩
  have ha : ((PowerSeries.X, PowerSeries.X) : PowerSeries ℂ × PowerSeries ℂ) ∈
      OMA.S_mo_33417.node := by
    show _ ∧ _ ∧ _
    exact ⟨hX, hX, rfl⟩
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, rfl, rfl, ⟨_, ha⟩, ?_, ?_⟩
  · intro b hb
    have h1 : (PowerSeries.X : PowerSeries ℂ) * b.val.1 = 0 := congrArg (fun t => t.val.1) hb
    have h2 : (PowerSeries.X : PowerSeries ℂ) * b.val.2 = 0 := congrArg (fun t => t.val.2) hb
    rw [mul_eq_zero] at h1 h2
    exact Subtype.ext (Prod.ext (h1.resolve_left PowerSeries.X_ne_zero)
      (h2.resolve_left PowerSeries.X_ne_zero))
  · refine ⟨Submodule.Quotient.mk (0, ⟨_, hx⟩), ?_, ?_⟩
    · intro h
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      have h1 : c.val.2 * (PowerSeries.X : PowerSeries ℂ) = 0 :=
        congrArg (fun t => t.1.val.2) hc
      have h2 : c.val.1 * (PowerSeries.X : PowerSeries ℂ) = PowerSeries.X :=
        congrArg (fun t => t.2.val.1) hc
      have e2 : c.val.2 = 0 := (mul_eq_zero.mp h1).resolve_right PowerSeries.X_ne_zero
      have e1 : c.val.1 = 1 := mul_right_cancel₀ PowerSeries.X_ne_zero
        (h2.trans (one_mul _).symm)
      have hcc := c.property.2.2
      rw [e1, e2] at hcc
      simp at hcc
    · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton]
      refine ⟨⟨_, hx⟩, Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_))⟩
      · rfl
      · change (0 : PowerSeries ℂ) * PowerSeries.X = PowerSeries.X * 0
        simp
      · rfl
      · change (0 : PowerSeries ℂ) * 0 = PowerSeries.X * 0
        simp
