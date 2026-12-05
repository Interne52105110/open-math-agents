import OMAStatements.S_mo_172624
import Mathlib

/-!
Direct computation. The commutation of the lifted actions reduces, after using
`(x - e) f = f (x - e)`, to `B f = f B` (test on pairs `(v, 0)`). The lifting condition
reduces to the flag condition on `B - [A, x]` via the identity
`x p.2 + B p.1 - A (x p.1) = x (p.2 - A p.1) + (B - (A x - x A)) p.1` (test on pairs `(v, A v)`).
For the second claim, `p.2 - C p.1` and `p.2 - A p.1` differ by `(A - C) p.1`.
-/

open OMA.S_mo_172624 in
theorem OMA.solution : type_of% @OMA.S_mo_172624.main := by
  intro n V _ _ e f x _ hcomm hx A B C
  have hc : ∀ v, (x - e) (f v) = f ((x - e) v) := fun v => LinearMap.congr_fun hcomm v
  have hmem : ∀ (U : Submodule ℂ (W n)) (D : E n) (p : W n × W n),
      p ∈ liftLevel U D ↔ p.1 ∈ U ∧ p.2 - D p.1 ∈ U := fun _ _ _ => Iff.rfl
  have hmid : (∀ p, act (x - e) B (act f 0 p) = act f 0 (act (x - e) B p)) ↔ B * f = f * B := by
    constructor
    · intro h
      apply LinearMap.ext
      intro v
      have h2 := congrArg Prod.snd (h (v, 0))
      simp only [act, map_zero, LinearMap.zero_apply, add_zero, zero_add] at h2
      exact h2
    · intro h p
      have hb : B (f p.1) = f (B p.1) := LinearMap.congr_fun h p.1
      simp only [act, LinearMap.zero_apply, add_zero, map_add, hc, hb]
  have hlast : (∀ (i : Fin n) p, p ∈ liftLevel (V i.succ) A → act x B p ∈ liftLevel (V i.castSucc) A)
      ↔ ∀ (i : Fin n) v, v ∈ V i.succ → (B - (A * x - x * A)) v ∈ V i.castSucc := by
    have key : ∀ p : W n × W n,
        x p.2 + B p.1 - A (x p.1) = x (p.2 - A p.1) + (B - (A * x - x * A)) p.1 := by
      intro p
      simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply]
      abel
    constructor
    · intro h i v hv
      have h1 := ((hmem _ _ _).1 (h i (v, A v) ((hmem _ _ _).2 ⟨hv, by simp⟩))).2
      have e2 : (B - (A * x - x * A)) v = (act x B (v, A v)).2 - A (act x B (v, A v)).1 := by
        simp only [act, LinearMap.sub_apply, Module.End.mul_apply]
        abel
      rw [e2]
      exact h1
    · intro h i p hp
      rw [hmem] at hp ⊢
      refine ⟨hx i _ hp.1, ?_⟩
      show x p.2 + B p.1 - A (x p.1) ∈ _
      rw [key p]
      exact Submodule.add_mem _ (hx i _ hp.2) (h i _ hp.1)
  have hII : (∀ i, liftLevel (V i) A = liftLevel (V i) C) ↔ ∀ i v, v ∈ V i → (A - C) v ∈ V i := by
    constructor
    · intro h i v hv
      have h1 : (v, A v) ∈ liftLevel (V i) A := (hmem _ _ _).2 ⟨hv, by simp⟩
      rw [h i, hmem] at h1
      rw [LinearMap.sub_apply]
      exact h1.2
    · intro h i
      ext p
      rw [hmem, hmem]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h3 := Submodule.add_mem _ h2 (h i _ h1)
        rwa [LinearMap.sub_apply, sub_add_sub_cancel] at h3
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h3 := Submodule.sub_mem _ h2 (h i _ h1)
        rwa [LinearMap.sub_apply, sub_sub_sub_cancel_right] at h3
  exact ⟨and_congr Iff.rfl (and_congr hmid hlast), hII⟩
