import OMAStatements.S_mo_337320
import Mathlib

/-!
The alternating sum of cell counts is the alternating Betti sum plus the outgoing rank.
-/

open OMA.S_mo_337320 in
theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  have aux (c b r : Nat → Nat) (h : cellular c b r) (i : Nat) :
      alt c i = alt b i + r (i+1) := by
    induction i with
    | zero => simp [alt, h.2 0, h.1]
    | succ i ih =>
      simp only [alt, ih, h.2 (i+1)]
      omega
  have bound (c b b' r r' : Nat → Nat) (h : cellular c b r) (h' : cellular c b' r') (i : Nat) :
      alt b (i+1) + alt b' i ≤ (c (i+1) : Int) := by
    have h1 := aux c b r h (i+1)
    have h2 := aux c b' r' h' i
    rw [alt] at h1
    omega
  refine ⟨bound, ?_⟩
  intro c b d r s h h' hb0 hb1 hb2 hb3 hd0 hd1 hd2 hd3
  have H := bound c d b s r h' h 2
  norm_num [alt, hb0, hb1, hb2, hd0, hd1, hd2, hd3] at H
  omega
