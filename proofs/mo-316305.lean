import OMAStatements.S_mo_316305
import Mathlib

/-!
Pairings detect injectivity, so the rank equality gives a preimage of H.
A curve in an infinite fiber would have both zero and positive degree.
-/

open OMA.S_mo_316305 in
theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H finish hc extract sep pair vanish pos rank
  have inj : Function.Injective pull := by
    intro a b h
    apply sep
    intro t
    rw [← pair, ← pair b, h]
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj H
  apply finish
  intro y
  by_contra h
  obtain ⟨D, hd, sub⟩ := extract _ (hc y) h
  have e := vanish a D hd y (fun x hx => sub hx)
  rw [ha] at e
  exact (pos D hd).ne' e
