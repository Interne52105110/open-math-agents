import OMAStatements.S_mo_389731
import Mathlib

/-!
Use the three associativity laws for the actions. Expanding the coboundary
then cancels the middle terms, leaving the operad associativity law.
-/

open OMA.S_mo_389731 in
theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M _ _ H e c K l r ho hm
  obtain ⟨_, he, _, _, hc, ca, ce, ec⟩ := ho
  obtain ⟨hk, _, la, ra, _, hl, hr, ll, rl, rr, le, er⟩ := hm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k m i j f g hf hg hi hj
    exact ⟨hc k m i f g hf hg hi, Nat.add_le_add hi hj⟩
  · intro k m i j s f g h hf hg hi hj
    rw [ca k m i j f g h hf hg hi hj, Nat.add_assoc]
  · intro i f
    rw [ce, Nat.zero_add]
  · intro k i f hf hi
    rw [ec k i f hf hi, Nat.add_zero]
  · intro k m i j s f g x hf hg hi hj
    rw [ll k m i j f g x hf hg hi hj, Nat.add_assoc]
  · intro k m i j s f x g hf hx hi hj
    rw [rl k m i j f x g hf hx hi hj, Nat.add_assoc]
  · intro k m i j s x g h hx hg hi hj
    rw [rr k m i j x g h hx hg hi hj, Nat.add_assoc]
  · intro i x
    rw [le, Nat.zero_add]
  · intro k i x hx hi
    rw [er k i x hx hi, Nat.add_zero]
  · intro D hd
    have h := hd.2 0 0 0 e e he he le_rfl
    rw [ce, le, er 0 0 _ (hd.1 0 e he) le_rfl] at h
    exact add_left_cancel (h.symm.trans (add_zero (D e)).symm)
  · intro μ h k m n i j f g x hf hg hx hi hj
    have eq := h.2 k m n i j f g x hf hg hx hi hj
    rw [show ∀ a b c d : M, a + -b + c + -d = c + a - (b + d) by
      intros; abel, eq, sub_self]
  · intro η hη
    constructor
    · intro k m i f g hf hg hi
      obtain ⟨_, ha, hn⟩ := hk (k + m)
      exact ha _ _ (ha _ _ (hl k m i f _ hf (hη m g hg) hi)
        (hn _ (hη _ _ (hc k m i f g hf hg hi)))) (hr k m i _ g (hη k f hf) hg hi)
    · intro k m n i j f g x hf hg hx hi hj
      have ln (a : Nat) (b : O) (v : M) : l a b (-v) = -l a b v := by
        exact (AddMonoidHom.mk' (l a b) (la a b)).map_neg v
      have rn (a : Nat) (v : M) (b : O) : r a (-v) b = -r a v b := by
        exact (AddMonoidHom.mk' (fun y => r a y b) (fun y z => ra a y z b)).map_neg v
      unfold operadCoboundary
      rw [ra, ra, rn, la, la, ln, ca k m i j f g x hf hg hi hj,
        ll k m i j f g _ hf hg hi hj, rl k m i j f _ x hf (hη m g hg) hi hj,
        rr k m i j _ g x (hη k f hf) hg hi hj]
      abel
  · intro η hη
    have eq (a b d : M) : a + -b + d = 0 ↔ b = d + a := by
      rw [show a + -b + d = d + a - b by abel, sub_eq_zero, eq_comm]
    exact ⟨fun h => ⟨hη, fun k m i f g hf hg hi =>
      (eq _ _ _).mp (h k m i f g hf hg hi)⟩, fun h k m i f g hf hg hi =>
      (eq _ _ _).mpr (h.2 k m i f g hf hg hi)⟩
