import OMAStatements.S_mo_275349
import Mathlib

/-!
All five parts are direct algebraic verifications with the explicit formulas for the
mapping-cone differential, product and homotopy maps. Index shifts such as
`q - 1 + 1 = q` are handled by instantiating the hypotheses at `q - 1`. The sign identity
`signAction (p - 1) a = - signAction p a` is checked by a parity case split.
-/

open OMA.S_mo_275349 in
theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A_M A_S _ _ dM dS fStar hdMadd hdSsub hfadd hdd hss hchain
    have hdM0 : ∀ q, dM q 0 = 0 := fun q => by
      have h := hdMadd q 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hf0 : ∀ q, fStar q 0 = 0 := fun q => by
      have h := hfadd q 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hss' : ∀ q θ, dS q (dS (q - 1) θ) = 0 := fun q θ => by
      have h := hss (q - 1) θ
      rwa [sub_add_cancel] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q x
      refine Prod.ext ?_ ?_
      · exact hdd q x.1
      · show fStar (q + 1) (dM q x.1) - dS (q + 1 - 1) (fStar q x.1 - dS (q - 1) x.2) = 0
        rw [add_sub_cancel_right, hdSsub, hchain, hss', sub_zero, sub_self]
    · intro θ
      rfl
    · intro a b h
      exact congrArg Prod.snd h
    · intro ω
      exact ⟨(ω, 0), rfl⟩
    · intro x
      constructor
      · intro h
        exact ⟨x.2, Prod.ext h.symm rfl⟩
      · rintro ⟨θ, rfl⟩
        rfl
    · intro q θ
      refine Prod.ext ?_ ?_
      · exact hdM0 (q + 1)
      · show fStar (q + 1) 0 - dS (q + 1 - 1) θ = -dS q θ
        rw [hf0, add_sub_cancel_right, zero_sub]
    · intro q x
      rfl
  · intro A_M A_S _ _ dM dS fStar hdM0 hdSsub hdS0 _ hfsub _ _ hchain
    have hchain' : ∀ q ω, dS (q - 1) (fStar (q - 1) ω) = fStar q (dM (q - 1) ω) :=
      fun q ω => by
        have h := hchain (q - 1) ω
        rwa [sub_add_cancel] at h
    refine ⟨?_, ?_, ?_⟩
    · intro q ω hω
      constructor
      · rintro ⟨x, hx, η, hη⟩
        have h2 : fStar q x.1 - dS (q - 1) x.2 = 0 := congrArg Prod.snd hx
        have hη' : x.1 - ω = dM (q - 1) η := hη
        have hω' : ω = x.1 - dM (q - 1) η := by rw [← hη', sub_sub_cancel]
        refine ⟨x.2 - fStar (q - 1) η, ?_⟩
        rw [hω', hfsub, hdSsub, hchain', sub_eq_zero.mp h2]
      · rintro ⟨θ, hθ⟩
        refine ⟨(ω, θ), Prod.ext hω (sub_eq_zero.mpr hθ), 0, ?_⟩
        show ω - ω = dM (q - 1) 0
        rw [sub_self, hdM0]
    · intro q θ _
      constructor
      · rintro ⟨x, hx⟩
        have h1 : dM q x.1 = 0 := congrArg Prod.fst hx
        have h2 : fStar q x.1 - dS (q - 1) x.2 = θ := congrArg Prod.snd hx
        refine ⟨x.1, 0 - x.2, h1, ?_⟩
        rw [hdSsub, hdS0, ← h2]
        abel
      · rintro ⟨ω, η, hω, h⟩
        refine ⟨(ω, 0 - η), Prod.ext hω ?_⟩
        show fStar q ω - dS (q - 1) (0 - η) = θ
        rw [hdSsub, hdS0, ← h]
        abel
    · intro q x hx
      have h2 : fStar (q + 1) x.1 - dS (q + 1 - 1) x.2 = 0 := congrArg Prod.snd hx
      rw [add_sub_cancel_right] at h2
      constructor
      · rintro ⟨θ, -, y, hy⟩
        have h : x.1 - 0 = dM q y.1 := congrArg Prod.fst hy
        rw [sub_zero] at h
        exact ⟨y.1, h⟩
      · rintro ⟨η, hη⟩
        have hx1 : x.1 = dM q η := hη
        refine ⟨x.2 - fStar q η, ?_, (η, 0), ?_⟩
        · rw [hdSsub, hchain, ← hx1, sub_eq_zero.mp h2, sub_self]
        · refine Prod.ext ?_ ?_
          · show x.1 - 0 = dM q η
            rw [sub_zero, hx1]
          · show x.2 - (x.2 - fStar q η) = fStar q η - dS (q - 1) 0
            rw [hdS0, sub_zero, sub_sub_cancel]
  · intro A_M A_S _ _ dM dS fStar mulM mulS hassM hassS hsubS _ hmulf hchain hLM hLS
    refine ⟨?_, ?_, ?_⟩
    · intro p q x₁ x₂
      refine Prod.ext ?_ ?_
      · exact hLM p q x₁.1 x₂.1
      · show fStar (p + q) (mulM x₁.1 x₂.1) - dS (p + q - 1) (mulS x₁.2 (fStar q x₂.1)) =
          mulS (fStar p x₁.1 - dS (p - 1) x₁.2) (fStar q x₂.1) +
            signAction p (mulS x₁.2 (fStar (q + 1) (dM q x₂.1)))
        have e : p + q - 1 = (p - 1) + q := by ring
        have hs : signAction (p - 1) (mulS x₁.2 (fStar (q + 1) (dM q x₂.1))) =
            -signAction p (mulS x₁.2 (fStar (q + 1) (dM q x₂.1))) := by
          unfold signAction
          rcases Int.emod_two_eq_zero_or_one p with h | h
          · have h' : (p - 1) % 2 ≠ 0 := by omega
            rw [if_pos h, if_neg h']
          · have h' : (p - 1) % 2 = 0 := by omega
            have h'' : ¬ (p % 2 = 0) := by omega
            rw [if_pos h', if_neg h'', neg_neg]
        rw [e, hLS, hmulf, hsubS, hchain, hs]
        abel
    · intro q r x₁ x₂ x₃
      refine Prod.ext ?_ ?_
      · exact hassM x₁.1 x₂.1 x₃.1
      · show mulS (mulS x₁.2 (fStar q x₂.1)) (fStar r x₃.1) =
          mulS x₁.2 (fStar (q + r) (mulM x₂.1 x₃.1))
        rw [hmulf, hassS]
    · intro q x₁ x₂
      rfl
  · intro A_M A_S _ _ dM dS fStar gStar K hdSsub hK
    refine ⟨?_, ?_, ?_⟩
    · intro q x
      refine Prod.ext rfl ?_
      show (fStar q x.1 - dS (q - 1) x.2) - K (q + 1) (dM q x.1) =
        gStar q x.1 - dS (q - 1) (x.2 - K q x.1)
      have h := hK q x.1
      rw [sub_eq_iff_eq_add] at h
      rw [hdSsub, h]
      abel
    · intro q x
      refine Prod.ext rfl ?_
      show x.2 - K q x.1 - -K q x.1 = x.2
      rw [sub_neg_eq_add, sub_add_cancel]
    · intro q x
      refine Prod.ext rfl ?_
      show x.2 - -K q x.1 - K q x.1 = x.2
      rw [sub_neg_eq_add, add_sub_cancel_right]
  · intro A_M A_S _ _ dM dS fStar hdMsub hdd hdS0 hfsub hchain hsurj
    have hdd' : ∀ q ω, dM q (dM (q - 1) ω) = 0 := fun q ω => by
      have h := hdd (q - 1) ω
      rwa [sub_add_cancel] at h
    have hchain' : ∀ q ω, dS (q - 1) (fStar (q - 1) ω) = fStar q (dM (q - 1) ω) :=
      fun q ω => by
        have h := hchain (q - 1) ω
        rwa [sub_add_cancel] at h
    refine ⟨?_, ?_⟩
    · intro q x hx
      have h1 : dM q x.1 = 0 := congrArg Prod.fst hx
      have h2 : fStar q x.1 - dS (q - 1) x.2 = 0 := congrArg Prod.snd hx
      obtain ⟨η, hη⟩ := hsurj (q - 1) x.2
      refine ⟨x.1 - dM (q - 1) η, η, ?_, ?_, ?_⟩
      · rw [hdMsub, h1, hdd', sub_zero]
      · rw [hfsub, ← hchain', hη, sub_eq_zero.mp h2, sub_self]
      · refine Prod.ext ?_ ?_
        · show x.1 - (x.1 - dM (q - 1) η) = dM (q - 1) η
          rw [sub_sub_cancel]
        · show x.2 - 0 = fStar (q - 1) η - dS (q - 1 - 1) 0
          rw [hdS0, sub_zero, sub_zero, hη]
    · intro q ω y _ hy
      have h1 : ω = dM (q - 1) y.1 := congrArg Prod.fst hy
      have h2 : (0 : A_S) = fStar (q - 1) y.1 - dS (q - 1 - 1) y.2 := congrArg Prod.snd hy
      obtain ⟨ζ, hζ⟩ := hsurj (q - 1 - 1) y.2
      refine ⟨y.1 - dM (q - 1 - 1) ζ, ?_, ?_⟩
      · rw [hfsub, ← hchain' (q - 1), hζ, sub_eq_zero.mp h2.symm, sub_self]
      · rw [hdMsub, hdd' (q - 1), sub_zero]
        exact h1
