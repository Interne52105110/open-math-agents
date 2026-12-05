import OMAStatements.S_mo_361562
import Mathlib

/-!
The Kalmar-elementary functions are closed under the listed operations (each operation is one
constructor of `E`, bounded sums and products going through `subst` into the extended context).
Conversely, by induction on derivations over an arbitrary carrier `X`, every derivable `g` gives
`g ∘ c ∈ C` for every `c : ℕ → X` whose variables composed with `c` lie in `C`.
-/

open OMA.S_mo_361562 in
theorem OMA.solution : type_of% @OMA.S_mo_361562.main := by
  constructor
  · show KalmarClosure {f : ℕ → ℕ | KalmarElementary f}
    unfold KalmarClosure
    have hid : E ({id} : Set (ℕ → ℕ)) id := E.var (Set.mem_singleton id)
    have hb : E ({id} : Set (ℕ → ℕ)) (fun x => (id x).unpair.2) := E.snd hid
    have h1 : E (ext ({id} : Set (ℕ → ℕ))) (fun p : ℕ × ℕ => id p.1) :=
      E.var (Set.mem_insert_of_mem _ ⟨id, Set.mem_singleton id, rfl⟩)
    have h2 : E (ext ({id} : Set (ℕ → ℕ))) (Prod.snd : ℕ × ℕ → ℕ) := E.var (Set.mem_insert _ _)
    have h3 : E (ext ({id} : Set (ℕ → ℕ))) (fun p : ℕ × ℕ => Nat.pair (id p.1).unpair.1 p.2) :=
      E.pair (E.fst h1) h2
    have hF : ∀ f : ℕ → ℕ, E ({id} : Set (ℕ → ℕ)) f →
        E (ext ({id} : Set (ℕ → ℕ))) (f ∘ (fun p : ℕ × ℕ => Nat.pair p.1.unpair.1 p.2)) := by
      intro f hf
      exact E.subst _ hf (fun v hv => by
        rw [Set.mem_singleton_iff] at hv
        subst hv
        exact h3)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show E ({id} : Set (ℕ → ℕ)) (fun _ => 0)
      exact E.zero
    · exact hid
    · show E ({id} : Set (ℕ → ℕ)) (fun x => id x + 1)
      exact E.succ hid
    · show E ({id} : Set (ℕ → ℕ)) (fun x => (id x).unpair.1)
      exact E.fst hid
    · exact hb
    · intro f hf g hg
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      have hg' : E ({id} : Set (ℕ → ℕ)) g := hg
      exact E.subst g hf' (fun v hv => by
        rw [Set.mem_singleton_iff] at hv
        subst hv
        exact hg')
    · intro f hf g hg
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      have hg' : E ({id} : Set (ℕ → ℕ)) g := hg
      exact E.add hf' hg'
    · intro f hf g hg
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      have hg' : E ({id} : Set (ℕ → ℕ)) g := hg
      exact E.sub hf' hg'
    · intro f hf g hg
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      have hg' : E ({id} : Set (ℕ → ℕ)) g := hg
      exact E.pair hf' hg'
    · intro f hf
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      exact E.sum hb (hF f hf')
    · intro f hf
      have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
      exact E.prod hb (hF f hf')
  · intro C hC f hf
    have hC' : KalmarClosure C := hC
    unfold KalmarClosure at hC'
    obtain ⟨h0, hid, hsucc, hfst, hsnd, hcomp, hadd, hsub, hpair, hsum, hprod⟩ := hC'
    have key : ∀ {X : Type} {V : Set (X → ℕ)} {g : X → ℕ}, E V g →
        ∀ c : ℕ → X, (∀ v ∈ V, v ∘ c ∈ C) → g ∘ c ∈ C := by
      intro X V g h
      induction h with
      | var hv => exact fun _ hc => hc _ hv
      | zero => exact fun _ _ => h0
      | succ _ ih => exact fun c hc => hcomp _ hsucc _ (ih c hc)
      | add _ _ ih1 ih2 => exact fun c hc => hadd _ (ih1 c hc) _ (ih2 c hc)
      | sub _ _ ih1 ih2 => exact fun c hc => hsub _ (ih1 c hc) _ (ih2 c hc)
      | pair _ _ ih1 ih2 => exact fun c hc => hpair _ (ih1 c hc) _ (ih2 c hc)
      | fst _ ih => exact fun c hc => hcomp _ hfst _ (ih c hc)
      | snd _ ih => exact fun c hc => hcomp _ hsnd _ (ih c hc)
      | subst k _ _ ih1 ih2 => exact fun c hc => ih1 (k ∘ c) (fun v hv => ih2 v hv c hc)
      | @sum _ V _ _ _ _ ihb ihf =>
        intro c hc
        have hc' : ∀ w ∈ ext V, w ∘ (fun m : ℕ => (c m.unpair.1, m.unpair.2)) ∈ C := by
          intro w hw
          unfold ext at hw
          rcases Set.mem_insert_iff.mp hw with rfl | ⟨v, hv, rfl⟩
          · exact hsnd
          · exact hcomp _ (hc v hv) _ hfst
        have h2 := hcomp _ (hsum _ (ihf _ hc')) _ (hpair _ hid _ (ihb c hc))
        convert h2 using 1
        funext n
        simp
      | @prod _ V _ _ _ _ ihb ihf =>
        intro c hc
        have hc' : ∀ w ∈ ext V, w ∘ (fun m : ℕ => (c m.unpair.1, m.unpair.2)) ∈ C := by
          intro w hw
          unfold ext at hw
          rcases Set.mem_insert_iff.mp hw with rfl | ⟨v, hv, rfl⟩
          · exact hsnd
          · exact hcomp _ (hc v hv) _ hfst
        have h2 := hcomp _ (hprod _ (ihf _ hc')) _ (hpair _ hid _ (ihb c hc))
        convert h2 using 1
        funext n
        simp
    have hf' : E ({id} : Set (ℕ → ℕ)) f := hf
    exact key hf' id (fun v hv => by
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact hid)
