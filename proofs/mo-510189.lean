import OMAStatements.S_mo_510189
import Mathlib

/-!
Agreement of two colorings propagates along walks. Each fiber consists of a coloring and its distinct complement.
-/

open OMA.S_mo_510189 in
theorem OMA.solution : type_of% @OMA.S_mo_510189.main := by
  have pair (V : Type) (G : SimpleGraph V) (hne : Nonempty V) (hg : G.Connected)
      (c : V → Bool) (hc : IsProper2Coloring G c) :
      c ≠ (fun v => !(c v)) ∧ IsProper2Coloring G (fun v => !(c v)) ∧
      ∀ d : V → Bool, IsProper2Coloring G d → d = c ∨ d = (fun v => !(c v)) := by
    obtain ⟨x⟩ := hne
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have h := congrFun he x
      exact (show ∀ p : Bool, p ≠ !p by decide) _ h
    · intro u v huv
      simpa using hc u v huv
    · intro d hd
      have step (a b e f : Bool) (h : a ≠ b) (k : e ≠ f) : (a = e ↔ b = f) := by
        exact (show ∀ w x y z : Bool, w ≠ x → y ≠ z → (w = y ↔ x = z) by decide) a b e f h k
      have along (u v : V) (p : G.Walk u v) : d u = c u ↔ d v = c v := by
        induction p with
        | nil => exact Iff.rfl
        | cons h _ ih => exact (step _ _ _ _ (hd _ _ h) (hc _ _ h)).trans ih
      have he (v : V) := along x v (hg.preconnected x v).some
      by_cases h : d x = c x
      · exact Or.inl (funext fun v => (he v).mp h)
      · right
        funext v
        have hn := mt (he v).mpr h
        exact (show ∀ p q : Bool, p ≠ q → p = !q by decide) _ _ hn
  refine ⟨pair, ?_⟩
  intro Ω V G hΩ h Ω' π
  have fibers (T : Ω) : ∃ a b : Ω', a ≠ b ∧ π a = T ∧ π b = T ∧
      ∀ x : Ω', π x = T → x = a ∨ x = b := by
    obtain ⟨hn, hg, c, hc⟩ := h T
    obtain ⟨hne, hf, hall⟩ := pair _ _ hn hg c hc
    refine ⟨⟨⟨T, c⟩, hc⟩, ⟨⟨T, fun v => !(c v)⟩, hf⟩, ?_, rfl, rfl, ?_⟩
    · intro he
      exact hne (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2)
    · rintro ⟨⟨S, d⟩, hd⟩ hs
      change S = T at hs
      subst S
      rcases hall d hd with he | he <;> subst d
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine ⟨fibers, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨T⟩ := hΩ
  obtain ⟨a, b, hn, ha, hb, _⟩ := fibers T
  exact hn ((hF a).symm.trans ((congrArg F (ha.trans hb.symm)).trans (hF b)))
