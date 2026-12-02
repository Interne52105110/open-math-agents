import OMAStatements.S_arxiv_2409_04735
import Mathlib

/-!
Orbit-stabilizer for G at s + n and for K = stabilizer G s at n. The hypothesis says that
the stabilizer of s + n is K ⊓ stabilizer G n, which is in bijection with stabilizer K n.
With a the order of that stabilizer, |G| = |orbit (s+n)| * a and |K| = |orbit_K n| * a,
and the claimed quotient simplifies.
-/

open MulAction in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735.main := by
  intro G X _ _ _ _ s n hyp
  have hG : Nat.card G = Nat.card (orbit G (s + n)) * Nat.card (stabilizer G (s + n)) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer G (s + n)),
      ← Nat.card_congr (orbitEquivQuotientStabilizer G (s + n))]
  have hK : Nat.card (stabilizer G s) =
      Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer (stabilizer G s) n) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer (stabilizer G s) n),
      ← Nat.card_congr (orbitEquivQuotientStabilizer (stabilizer G s) n)]
  have hcard : Nat.card (stabilizer (stabilizer G s) n) = Nat.card (stabilizer G (s + n)) := by
    refine Nat.card_congr
      { toFun := fun k => ⟨k.1.1, by
          have h1 : k.1.1 • s = s := mem_stabilizer_iff.mp k.1.2
          have h2 : k.1.1 • n = n := mem_stabilizer_iff.mp k.2
          exact mem_stabilizer_iff.mpr (by rw [smul_add, h1, h2])⟩
        invFun := fun g => ⟨⟨g.1, mem_stabilizer_iff.mpr (hyp g.1 (mem_stabilizer_iff.mp g.2)).1⟩,
          mem_stabilizer_iff.mpr (hyp g.1 (mem_stabilizer_iff.mp g.2)).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer G (s + n)) := by
    rw [← hcard, ← hK]
    exact Nat.card_pos
  rw [hK, hcard, hG]
  refine (Nat.div_eq_of_eq_mul_left hpos ?_).symm
  ring
