import OMAStatements.S_mo_361180
import Mathlib

/-!
Elementary unfolding. A projection on `Fin m → Bool` is never constant and two projections agree
only when their indices agree; with these facts every ordinary cube morphism has exactly one
ordered pointer map (constant coordinates go to `.inl b`, projections to `.inr i`), and the
composition and identity statements follow by case analysis on `Sum`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  have F2 : ∀ (m : ℕ) (i : Fin m) (b : Bool), (∀ x : Fin m → Bool, x i = b) → False := by
    intro m i b h
    exact absurd (h (fun _ => !b)) (by cases b <;> decide)
  have F3 : ∀ (m : ℕ) (i l : Fin m), (∀ x : Fin m → Bool, x i = x l) → i = l := by
    intro m i l h
    have h1 : decide (l = i) = true := (h (fun t => decide (t = i))).symm.trans (decide_eq_true rfl)
    exact (of_decide_eq_true h1).symm
  refine ⟨?_, ?_, ?_⟩
  · intro m n f
    constructor
    · rintro ⟨h1, h2⟩
      classical
      have hex : ∃ p : Bool ⊕ Fin n → Bool ⊕ Fin m, (∀ b, p (.inl b) = .inl b) ∧
          ∀ j, (∃ b, p (.inr j) = .inl b ∧ ∀ x, f x j = b) ∨
            (∃ i, p (.inr j) = .inr i ∧ ∀ x, f x j = x i) := by
        refine ⟨Sum.elim Sum.inl (fun j => if hc : ∃ b, ∀ x, f x j = b then Sum.inl hc.choose
          else Sum.inr ((h1 j).resolve_left hc).choose), fun b => rfl, fun j => ?_⟩
        by_cases hc : ∃ b, ∀ x, f x j = b
        · left
          exact ⟨hc.choose, by rw [Sum.elim_inr, dif_pos hc], hc.choose_spec⟩
        · right
          exact ⟨((h1 j).resolve_left hc).choose, by rw [Sum.elim_inr, dif_neg hc],
            ((h1 j).resolve_left hc).choose_spec⟩
      obtain ⟨p, hpl, hp⟩ := hex
      have hev : OMA.S_mo_361180.evaluate p = f := by
        funext x j
        rcases hp j with ⟨b, hb, hf⟩ | ⟨i, hi, hf⟩
        · exact (congrArg (OMA.S_mo_361180.readPointer x) hb).trans (hf x).symm
        · exact (congrArg (OMA.S_mo_361180.readPointer x) hi).trans (hf x).symm
      refine ⟨p, ⟨⟨hpl, ?_⟩, hev⟩, ?_⟩
      · intro j k x y hjk hx hy
        rcases hp j with ⟨b, hb, _⟩ | ⟨i, hi, hfi⟩
        · exact absurd (hb.symm.trans hx) Sum.inl_ne_inr
        rcases hp k with ⟨b, hb, _⟩ | ⟨l, hl, hfl⟩
        · exact absurd (hb.symm.trans hy) Sum.inl_ne_inr
        obtain rfl := Sum.inr.inj (hi.symm.trans hx)
        obtain rfl := Sum.inr.inj (hl.symm.trans hy)
        exact h2 j k _ _ hjk hfi hfl
      · rintro p' ⟨⟨hp'1, -⟩, hev'⟩
        funext s
        rcases s with b | j
        · rw [hp'1, hpl]
        · have he : ∀ x, f x j = OMA.S_mo_361180.readPointer x (p' (.inr j)) :=
            fun x => (congrFun (congrFun hev' x) j).symm
          rcases h' : p' (.inr j) with b' | i'
          · rw [h'] at he
            rcases hp j with ⟨b, hb, hf⟩ | ⟨i, hi, hf⟩
            · rw [hb]
              exact congrArg Sum.inl ((he (fun _ => false)).symm.trans (hf (fun _ => false)))
            · exact (F2 m i b' fun x => (hf x).symm.trans (he x)).elim
          · rw [h'] at he
            rcases hp j with ⟨b, hb, hf⟩ | ⟨i, hi, hf⟩
            · exact (F2 m i' b fun x => (he x).symm.trans (hf x)).elim
            · rw [hi]
              exact congrArg Sum.inr (F3 m i' i fun x => (he x).symm.trans (hf x))
    · rintro ⟨p, ⟨⟨_, hp2⟩, hev⟩, -⟩
      have he : ∀ x j, f x j = OMA.S_mo_361180.readPointer x (p (.inr j)) :=
        fun x j => (congrFun (congrFun hev x) j).symm
      refine ⟨fun j => ?_, fun j k i l hjk hi hl => ?_⟩
      · rcases h : p (.inr j) with b | i
        · exact Or.inl ⟨b, fun x => (he x j).trans (congrArg (OMA.S_mo_361180.readPointer x) h)⟩
        · exact Or.inr ⟨i, fun x => (he x j).trans (congrArg (OMA.S_mo_361180.readPointer x) h)⟩
      · have gi : p (.inr j) = .inr i := by
          rcases h : p (.inr j) with b | i'
          · exact (F2 m i b fun x => (hi x).symm.trans ((he x j).trans
              (congrArg (OMA.S_mo_361180.readPointer x) h))).elim
          · exact congrArg Sum.inr (F3 m i' i fun x =>
              ((congrArg (OMA.S_mo_361180.readPointer x) h).symm.trans (he x j).symm).trans (hi x))
        have gl : p (.inr k) = .inr l := by
          rcases h : p (.inr k) with b | l'
          · exact (F2 m l b fun x => (hl x).symm.trans ((he x k).trans
              (congrArg (OMA.S_mo_361180.readPointer x) h))).elim
          · exact congrArg Sum.inr (F3 m l' l fun x =>
              ((congrArg (OMA.S_mo_361180.readPointer x) h).symm.trans (he x k).symm).trans (hl x))
        exact hp2 j k i l hjk gi gl
  · rintro m n k p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨⟨fun b => ?_, fun j k' x y hjk hx hy => ?_⟩, ?_⟩
    · show p (q (.inl b)) = .inl b
      rw [hq1, hp1]
    · rcases h1 : q (.inr j) with b | j'
      · exact absurd ((hp1 b).symm.trans ((congrArg p h1).symm.trans hx)) Sum.inl_ne_inr
      rcases h2 : q (.inr k') with b | k''
      · exact absurd ((hp1 b).symm.trans ((congrArg p h2).symm.trans hy)) Sum.inl_ne_inr
      exact hp2 j' k'' x y (hq2 j k' j' k'' hjk h1 h2) ((congrArg p h1).symm.trans hx)
        ((congrArg p h2).symm.trans hy)
    · funext x j
      show OMA.S_mo_361180.readPointer x (p (q (.inr j))) =
        OMA.S_mo_361180.readPointer (fun i => OMA.S_mo_361180.readPointer x (p (.inr i))) (q (.inr j))
      rcases q (.inr j) with b | i
      · exact congrArg (OMA.S_mo_361180.readPointer x) (hp1 b)
      · rfl
  · intro n
    refine ⟨⟨fun _ => rfl, fun j k x y hjk hx hy => ?_⟩, ?_⟩
    · obtain rfl := Sum.inr.inj hx
      obtain rfl := Sum.inr.inj hy
      exact hjk
    · funext x j
      rfl
