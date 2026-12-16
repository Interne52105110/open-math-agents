import OMAStatements.S_mo_234144
import Mathlib

/-!
Take compatible sequences degree by degree. Project a horn to each stage,
then recursively choose compatible fillers starting at stage zero.
The cone realizes that sequence and detects equality of faces.
-/

open OMA.S_mo_234144 in
theorem OMA.solution : type_of% @OMA.S_mo_234144.main := by
  intro T
  constructor
  · let L : OMA.S_mo_234144.SSet := {
      obj := fun n => {x : ∀ r, (T.stage r).obj n //
        ∀ r, (T.down r).fn n (x (r+1)) = x r}
      res := fun f x => ⟨fun r => (T.stage r).res f (x.val r), by
        intro r
        rw [(T.down r).nat, x.property r]⟩
      rid := fun n x => Subtype.ext (funext fun r => (T.stage r).rid n (x.val r))
      comp := fun g f x => Subtype.ext (funext fun r => (T.stage r).comp g f (x.val r)) }
    let π : ∀ r, SMap L (T.stage r) := fun r =>
      ⟨fun _ x => x.val r, fun _ _ => rfl⟩
    exact ⟨L, π, fun _ x => x.property, fun _ x h => ⟨⟨x,h⟩, fun _ => rfl⟩,
      fun _ _ _ h => Subtype.ext (funext h)⟩
  · intro h0 hf L π hc n hn k a
    let b : ∀ r, Horn (T.stage r) n k := fun r => {
      face := fun {m} f h => (π r).fn m (a.face f h)
      nat := fun f g h hg => by rw [a.nat f g h hg, (π r).nat] }
    let P := fun r => {x : (T.stage r).obj n // Fills (b r) x}
    obtain ⟨x,hx⟩ := h0 n hn k (b 0)
    have step (r : Nat) (y : P r) :
        ∃ z : P (r+1), (T.down r).fn n z.val = y.val := by
      obtain ⟨z,hz,he⟩ := hf r n hn k (b (r+1)) y.val (by
        intro m f h
        rw [y.property m f h]
        exact (hc.1 m (a.face f h) r).symm)
      exact ⟨⟨z,hz⟩,he⟩
    let seq : ∀ r, P r := Nat.rec (motive := P) ⟨x,hx⟩
      (fun r y => Classical.choose (step r y))
    obtain ⟨z,hz⟩ := hc.2.1 n (fun r => (seq r).val)
      (fun r => Classical.choose_spec (step r (seq r)))
    refine ⟨z, fun m f h => hc.2.2 m _ _ ?_⟩
    intro r
    rw [(π r).nat, hz]
    exact (seq r).property m f h
