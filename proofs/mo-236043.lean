import OMAStatements.S_mo_236043
import Mathlib

/-!
Intersect the closed half spaces and check addition and scaling by
linearity. Pull the additive structure back along the integer cast.
-/

open OMA.S_mo_236043 in
theorem OMA.solution : type_of% @OMA.S_mo_236043.main := by
  intro m C
  have hz : 0 ∈ dualCone C := by
    intro x _
    rw [inner_zero_right]
  have hs (y) (hy : y ∈ dualCone C) (r : ℝ) (hr : 0 ≤ r) : r • y ∈ dualCone C := by
    intro x hx
    rw [real_inner_smul_right]
    exact mul_nonneg hr (hy x hx)
  have ha (y) (hy : y ∈ dualCone C) (z) (hz' : z ∈ dualCone C) : y + z ∈ dualCone C := by
    intro x hx
    rw [inner_add_right]
    exact add_nonneg (hy x hx) (hz' x hx)
  refine ⟨?_, ?_, hz, hs, ha, ?_⟩
  · unfold dualCone
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.inner continuous_id)
  · intro y hy z hzz a b h₁ h₂ _
    exact ha _ (hs y hy a h₁) _ (hs z hzz b h₂)
  · let f : (Fin m → ℤ) → EuclideanSpace ℝ (Fin m) :=
      fun a => WithLp.toLp 2 (fun i => (a i : ℝ))
    have fz : f 0 = 0 := by ext i; simp [f]
    have fa (a b) : f (a + b) = f a + f b := by ext i; simp [f]
    refine ⟨{ carrier := {a | f a ∈ dualCone C}
              zero_mem' := show f 0 ∈ dualCone C from fz.symm ▸ hz
              add_mem' := ?_ }, fun _ => Iff.rfl⟩
    intro a b h₁ h₂
    change f (a + b) ∈ dualCone C
    rw [fa]
    exact ha _ h₁ _ h₂
