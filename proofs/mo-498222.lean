import OMAStatements.S_mo_498222
import Mathlib

/-!
Genericity gives a cone contained in the filter. Recursively refine below
its apex using closure at each initial segment, then restrict the lifted chain.
-/

open OMA.S_mo_498222 in
theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro I D G W dense gen
  obtain ⟨p, gp, cone⟩ : ∃ p, G p ∧ ∀ q, I.P.le q p → G q := by
    have d : IsDense I.P (fun x => ¬ G x ∨ ∀ q, I.P.le q x → G q) := by
      intro x
      by_cases h : ∀ q, I.P.le q x → G q
      · exact ⟨x, Or.inr h, I.P.le_refl x⟩
      push Not at h
      obtain ⟨q, hq, hn⟩ := h
      exact ⟨q, Or.inl hn, hq⟩
    obtain ⟨x, gx, hx⟩ := gen.2 _ d
    exact ⟨x, gx, hx.resolve_left (not_not.mpr gx)⟩
  have meet (r : I.R.Carrier) (gr : G (I.π r)) :
      ∃ s, D s ∧ G (I.π s) ∧ I.R.le s r := by
    obtain ⟨q, _, qp, qr⟩ := gen.1.2.2 p _ gp gr
    obtain ⟨s, ds, hs⟩ := dense (I.restrict q r qr)
    have h := I.π_mono hs
    rw [I.π_restrict] at h
    exact ⟨s, ds, cone _ (I.P.le_trans h qp), I.R.le_trans hs (I.restrict_le ..)⟩
  have closed (hc : IsHereditarilyClosed I.P W) (f : W.Idx → I.P.Carrier)
      (gf : ∀ i, G (f i)) : ∃ b, G b ∧ I.P.le b p ∧ ∀ i, I.P.le b (f i) := by
    let H (i : W.Idx) (u : ∀ j, W.lt j i → I.P.Carrier) (x : I.P.Carrier) :=
      I.P.le x p ∧ I.P.le x (f i) ∧ ∀ j h, I.P.le x (u j h)
    classical
    let step (i : W.Idx) (u : ∀ j, W.lt j i → I.P.Carrier) :=
      if h : ∃ x, H i u x then h.choose else p
    let a := W.wf.fix (C := fun _ => I.P.Carrier) step
    have good (i : W.Idx) : H i (fun j _ => a j) (a i) := by
      induction i using W.wf.induction with
      | h i ih =>
        have ex : ∃ x, H i (fun j _ => a j) x := by
          by_cases e : ∃ j, W.lt j i
          · obtain ⟨j, hj⟩ := e
            obtain ⟨b, _, hb⟩ := hc.2 i (fun k => a k.val)
              ⟨fun _ => trivial, fun k l h => (ih l.val l.property).2.2 k.val h⟩
            have bp := I.P.le_trans (hb ⟨j, hj⟩) (ih j hj).1
            obtain ⟨x, _, xb, xf⟩ := gen.1.2.2 b _ (cone b bp) (gf i)
            exact ⟨x, I.P.le_trans xb bp, xf, fun k hk => I.P.le_trans xb (hb ⟨k, hk⟩)⟩
          · obtain ⟨x, _, xp, xf⟩ := gen.1.2.2 p _ gp (gf i)
            exact ⟨x, xp, xf, fun j h => (e ⟨j, h⟩).elim⟩
        have eq : a i = step i (fun j _ => a j) := WellFounded.fix_eq _ _ _
        rw [eq]
        unfold step
        rw [dif_pos ex]
        exact ex.choose_spec
    by_cases e : Nonempty W.Idx
    · obtain ⟨i⟩ := e
      obtain ⟨b, _, hb⟩ := hc.1 a ⟨fun _ => trivial, fun j k h => (good k).2.2 j h⟩
      have bp := I.P.le_trans (hb i) (good i).1
      exact ⟨b, cone b bp, bp, fun j => I.P.le_trans (hb j) (good j).2.1⟩
    exact ⟨p, gp, I.P.le_refl p, fun i => (e ⟨i⟩).elim⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r
    obtain ⟨s, ds, gs, hs⟩ := meet r.val r.property
    exact ⟨⟨s, gs⟩, ds, hs⟩
  · intro hc f hf
    obtain ⟨b, gb, _, hb⟩ := closed hc f hf.1
    exact ⟨b, gb, hb⟩
  · intro hc hd ho f hf
    by_cases e : Nonempty W.Idx
    · obtain ⟨i⟩ := e
      obtain ⟨b, _, bp, hb⟩ := closed hc (fun j => I.π (f j).val) (fun j => (f j).property)
      obtain ⟨r, dr, hr⟩ := hd (fun j => I.restrict b (f j).val (hb j))
        ⟨fun j => ho _ _ _ (hf.1 j), fun j k h =>
          I.restrict_mono _ _ (I.P.le_refl b) (hf.2 j k h)⟩
      have h := I.π_mono (hr i)
      rw [I.π_restrict] at h
      exact ⟨⟨r, cone _ (I.P.le_trans h bp)⟩, dr, fun j =>
        I.R.le_trans (hr j) (I.restrict_le ..)⟩
    · obtain ⟨r, hr⟩ := I.π_surj_below p
      obtain ⟨s, ds, gs, _⟩ := meet r (cone _ hr)
      exact ⟨⟨s, gs⟩, ds, fun i => (e ⟨i⟩).elim⟩
