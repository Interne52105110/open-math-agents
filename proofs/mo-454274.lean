import OMAStatements.S_mo_454274
import Mathlib

/-!
Divide a nonzero subgroup element by the subgroup order. A retraction
would kill it, and a complement would force it into the intersection.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D _ _ hSD hd
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨y, _, hy⟩ := hd s.val (hSD s.property) (Nat.card S) Nat.card_pos.ne'
  constructor
  · rintro ⟨r, hr⟩
    apply hs
    rw [← hr s, ← hy, map_nsmul]
    exact card_nsmul_eq_zero'
  · rintro ⟨K, hK, ht⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp
      (show y ∈ S ⊔ K by rw [ht]; trivial)
    have hz : Nat.card S • a = 0 :=
      congrArg Subtype.val (show Nat.card S • (⟨a, ha⟩ : S) = 0 from card_nsmul_eq_zero')
    rw [smul_add, hz, zero_add] at hy
    have hmem : s.val ∈ S ⊓ K := ⟨s.property, hy ▸ K.nsmul_mem hb _⟩
    rw [hK] at hmem
    exact hs (Subtype.ext (AddSubgroup.mem_bot.mp hmem))
