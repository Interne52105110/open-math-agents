import OMAStatements.S_mo_161940
import Mathlib

/-!
Walks in the induced Cayley graph and admissible words correspond to each other, letter by letter:
a step from `a` to `b` is the letter `a⁻¹ * b`, and a letter `s` at `a` is the step from `a` to `a * s`.
Both directions preserve the length, which gives the two inequalities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  have mem : ∀ (w : List G) (x : G), OMA.S_mo_161940.stays S A x w → x ∈ A := by
    intro w x h
    cases w with
    | nil => exact h
    | cons s w => exact h.1
  have key : ∀ (w : List G) (a : A), OMA.S_mo_161940.stays S A (a : G) w →
      ∃ b : A, (b : G) = (a : G) * w.prod ∧
        ∃ p : ((OMA.S_mo_161940.cayley S).induce A).Walk a b, p.length = w.length := by
    intro w
    induction w with
    | nil => intro a _; exact ⟨a, by simp, SimpleGraph.Walk.nil, rfl⟩
    | cons s w ih =>
      intro a h
      obtain ⟨_, hl, hr⟩ := h
      obtain ⟨b, hb, p, hp⟩ := ih ⟨(a : G) * s, mem w _ hr⟩ hr
      have hadj : ((OMA.S_mo_161940.cayley S).induce A).Adj a ⟨(a : G) * s, mem w _ hr⟩ := by
        show OMA.S_mo_161940.Letter S ((a : G)⁻¹ * ((a : G) * s))
        rw [inv_mul_cancel_left]
        exact hl
      refine ⟨b, ?_, SimpleGraph.Walk.cons hadj p, by simp [hp]⟩
      rw [hb, List.prod_cons, ← mul_assoc]
  have key2 : ∀ (a b : A) (p : ((OMA.S_mo_161940.cayley S).induce A).Walk a b),
      ∃ w : List G, OMA.S_mo_161940.stays S A (a : G) w ∧ (a : G) * w.prod = b ∧
        w.length = p.length := by
    intro a b p
    induction p with
    | @nil a => exact ⟨[], a.2, by simp, rfl⟩
    | @cons a b c h q ih =>
      obtain ⟨w, hs, hp, hl⟩ := ih
      refine ⟨((a : G)⁻¹ * b) :: w, ⟨a.2, h, ?_⟩, ?_, by simp [hl]⟩
      · rw [mul_inv_cancel_left]
        exact hs
      · simp [mul_assoc, hp]
  apply le_antisymm
  · apply le_sInf
    rintro n ⟨w, hs, hprod, rfl⟩
    obtain ⟨b, hb, p, hp⟩ := key w u hs
    have hbv : b = v := Subtype.ext (hb.trans hprod)
    subst hbv
    calc ((OMA.S_mo_161940.cayley S).induce A).edist u b ≤ p.length := SimpleGraph.edist_le p
      _ = w.length := by rw [hp]
  · apply le_iInf
    intro p
    obtain ⟨w, hs, hprod, hl⟩ := key2 u v p
    exact sInf_le ⟨w, hs, hprod, by rw [hl]⟩
