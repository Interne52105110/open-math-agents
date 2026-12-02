import OMAStatements.S_arxiv_2302_00352
import Mathlib

/-!
A flip of a graph is also a flip of its complement: keep the parts and negate the toggle relation.
So both games have the same legal announcements. The first announcement may be the starting graph
of the other game (it is a flip, with the parts of any legal announcement), after which the runner
stands on a vertex from which the cops already win. Hence the two sets of winning widths agree.
-/

open OMA.S_arxiv_2302_00352 in
private lemma isFlip_compl {V : Type} (G H : SimpleGraph V) (k : ℕ) (h : IsFlip G H k) :
    IsFlip Gᶜ H k := by
  obtain ⟨part, toggle, hs, ht⟩ := h
  refine ⟨part, fun a b => ¬ toggle a b, ⟨fun a b hab hba => hab (hs.symm b a hba)⟩, ?_⟩
  intro v w hvw
  rw [ht v w hvw, SimpleGraph.compl_adj]
  tauto

open OMA.S_arxiv_2302_00352 in
private lemma exists_legal {V : Type} {L : SimpleGraph V → Prop} {r : ℕ∞} {G : SimpleGraph V}
    {v : V} : Wins L r G v → ∃ H, L H
  | .move _ _ H hH _ => ⟨H, hH⟩

open OMA.S_arxiv_2302_00352 in
private lemma wins_compl {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ)
    (h : ∀ v, Wins (fun H => IsFlip G H k) r G v) (v : V) :
    Wins (fun H => IsFlip Gᶜ H k) r Gᶜ v := by
  have hfun : (fun H => IsFlip Gᶜ H k) = (fun H => IsFlip G H k) := by
    funext H
    refine propext ⟨fun h' => ?_, isFlip_compl G H k⟩
    have h'' := isFlip_compl Gᶜ H k h'
    rwa [compl_compl] at h''
  rw [hfun]
  obtain ⟨_, part, _, _, _⟩ := exists_legal (h v)
  have hGG : IsFlip G G k := ⟨part, fun _ _ => False, ⟨fun _ _ hf => hf⟩, fun a b _ => by simp⟩
  exact Wins.move Gᶜ v G hGG (fun w _ _ => h w)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold OMA.S_arxiv_2302_00352.flipWidth
  congr 1
  ext k
  change (∀ v, OMA.S_arxiv_2302_00352.Wins
      (fun H => OMA.S_arxiv_2302_00352.IsFlip Gᶜ H k) r Gᶜ v) ↔
    (∀ v, OMA.S_arxiv_2302_00352.Wins (fun H => OMA.S_arxiv_2302_00352.IsFlip G H k) r G v)
  constructor
  · intro h
    have h' := wins_compl Gᶜ r k h
    rwa [compl_compl] at h'
  · exact wins_compl G r k
