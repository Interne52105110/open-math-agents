import OMAStatements.S_mo_336047
import Mathlib

/-!
Apply the product bound to the two extensions. For the restriction
estimate pass to each infimum separately, dividing by the fixed
nonnegative factor when it is positive.
-/

open OMA.S_mo_336047 in
theorem OMA.solution : type_of% @OMA.S_mo_336047.main := by
  constructor
  · intro A B _ _ N L K M P Q R E D C T U V hC hT hU hV hL hK hP hQ
      hmul hE hD hR h₁ h₂ h f g
    have hr := hR (E f * D g)
    rw [hmul, hE, hD] at hr
    refine hr.trans ((mul_le_mul_of_nonneg_left (h _ _) hT).trans ?_)
    calc
      _ ≤ T * (C * (U * P f) * (V * Q g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ f) hC)
          (h₂ g) (hK _) (mul_nonneg hC (mul_nonneg hU (hP _)))) hT
      _ = _ := by ring
  · intro X Ω A B D N L K C hC hN hL hK hmem h f g hf hg
    have pass (S : Set (X → ℝ)) (J : (X → ℝ) → ℝ) (u : Ω → ℝ)
        (hu : ∃ F ∈ S, ∀ x : Ω, F x.1 = u x) (a b : ℝ) (hb : 0 ≤ b)
        (hh : ∀ F ∈ S, (∀ x : Ω, F x.1 = u x) → a ≤ J F * b) :
        a ≤ restrictionNorm Ω S J u * b := by
      obtain ⟨F, hF, he⟩ := hu
      rcases hb.eq_or_lt with rfl | hp
      · simpa using hh F hF he
      apply (div_le_iff₀ hp).mp
      unfold restrictionNorm
      refine le_csInf ?_ ?_
      · exact ⟨J F, F, hF, he, rfl⟩
      rintro _ ⟨G, hG, heG, rfl⟩
      exact (div_le_iff₀ hp).mpr (hh G hG heG)
    have hg0 : 0 ≤ restrictionNorm Ω D K g := by
      obtain ⟨G, hG, he⟩ := hg
      unfold restrictionNorm
      refine le_csInf ?_ ?_
      · exact ⟨K G, G, hG, he, rfl⟩
      rintro _ ⟨H, _, _, rfl⟩
      exact hK H
    rw [mul_comm C, mul_assoc]
    apply pass B L f hf _ _ (mul_nonneg hC hg0)
    intro F hF he
    rw [← mul_assoc, mul_comm _ (restrictionNorm Ω D K g)]
    apply pass D K g hg _ _ (mul_nonneg (hL F) hC)
    intro G hG heG
    rw [mul_comm (L F) C, mul_comm (K G)]
    refine le_trans ?_ (h F hF G hG)
    unfold restrictionNorm
    refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨H, _, _, rfl⟩
      exact hN H
    · refine ⟨F * G, hmem F hF G hG, ?_, rfl⟩
      intro x
      change F x.1 * G x.1 = f x * g x
      rw [he x, heG x]
