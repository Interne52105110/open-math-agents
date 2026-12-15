import OMAStatements.S_mo_442311
import Mathlib

/-!
Use classical well ordering and totality of cardinal comparison.
An embedding has a surjective left inverse when its domain is inhabited.
-/

open OMA.S_mo_442311 in
theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  classical
  intro _
  have wo : WOP := by
    intro α
    obtain ⟨ord,wf⟩ := exists_wellFoundedLT α
    exact ⟨(· < ·), fun a => lt_irrefl a, fun _ _ _ => lt_trans,
      lt_trichotomy, wellFounded_lt⟩
  have cmp (A B : Type _) : CardComp A B ∧ DualCardComp A B := by
    have aux {X Y : Type _} (f : X ↪ Y) : CardLe X Y ∧ DualCardLe X Y := by
      refine ⟨⟨fun x y => y = f x, fun x => ⟨f x,rfl,fun _ h => h⟩,
        fun _ _ _ h g => f.injective (h.symm.trans g)⟩, ?_⟩
      by_cases h : Nonempty X
      · right
        exact ⟨fun y x => x = Function.invFun f y, fun y => ⟨_,rfl,fun _ e => e⟩,
          fun x => ⟨f x,(Function.leftInverse_invFun f.injective x).symm⟩⟩
      · exact Or.inl fun x => h ⟨x⟩
    rcases le_total (Cardinal.mk A) (Cardinal.mk B) with h | h
    · obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h
      exact ⟨Or.inl (aux f).1, Or.inl (aux f).2⟩
    · obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h
      exact ⟨Or.inr (aux f).1, Or.inr (aux f).2⟩
  have pair {κ : Type _} (i j : κ) (h : i ≠ j) : GenTrichotomy κ ∧ DualGenTrichotomy κ :=
    ⟨fun F => ⟨i,j,h,(cmp (F i) (F j)).1⟩, fun F => ⟨i,j,h,(cmp (F i) (F j)).2⟩⟩
  refine ⟨⟨fun _ A B => (cmp A B).1,fun _ => wo⟩,
    ⟨fun _ A B => (cmp A B).2,fun _ => wo⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨fun _ => wo,fun _ F => ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,(cmp _ _).1⟩⟩
  · intro n hn
    exact ⟨fun _ => wo,fun _ F => ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,(cmp _ _).2⟩⟩
  · rintro X Y ⟨R,hr,hi⟩
    choose f hf _ using hr
    constructor
    · intro h F
      obtain ⟨i,j,ne,c⟩ := h (F ∘ f)
      exact ⟨f i,f j,fun e => ne (hi i j _ (hf i) (e.symm ▸ hf j)),c⟩
    · intro h F
      obtain ⟨i,j,ne,c⟩ := h (F ∘ f)
      exact ⟨f i,f j,fun e => ne (hi i j _ (hf i) (e.symm ▸ hf j)),c⟩
  · intro ι B hb
    obtain ⟨c,_⟩ := hb.2 ι
    constructor
    · intro κ h
      by_cases hs : ∃ i j : κ, i ≠ j
      · obtain ⟨i,j,hij⟩ := hs
        exact pair i j hij
      · push Not at hs
        exact (h ⟨fun _ y => y = c,fun _ => ⟨c,rfl,fun _ e => e⟩,
          fun i j _ _ _ => hs i j⟩).elim
    · apply pair (fun _ => True) (fun _ => False)
      intro h
      exact (congrFun h c).mp trivial
