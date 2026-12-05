import OMAStatements.S_mo_407135
import Mathlib

/-!
Reduction mod `m` is surjective and commutes with the matrices.  For any subgroup `T'` of
`(ZMod m)^n` with `S = red⁻¹ T'`, the map `ℤ^n → (ZMod m)^n ⧸ T'` is onto with kernel `S`,
so `[ℤ^n : S] * |T'| = m ^ n`.  If `S` has index `m` then `m • ℤ^n ⊆ S`, so `S` is the
preimage of its image, which gives the (unique, by surjectivity) candidate `T`.  Conversely a
candidate is a subgroup and the counting identity gives the index.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407135.main := by
  classical
  intro n k m _ A S
  have hsurj : Function.Surjective (OMA.S_mo_407135.red n m) := by
    intro q
    exact ⟨fun i => (ZMod.intCast_surjective (q i)).choose,
      funext fun i => (ZMod.intCast_surjective (q i)).choose_spec⟩
  have hcomp : ∀ j x, OMA.S_mo_407135.red n m ((A j).mulVec x) =
      ((A j).map (Int.castRingHom (ZMod m))).mulVec (OMA.S_mo_407135.red n m x) := by
    intro j x
    funext i
    exact RingHom.map_mulVec (Int.castRingHom (ZMod m)) (A j) x i
  have hiso : ∀ T' : AddSubgroup (Fin n → ZMod m),
      (∀ x, x ∈ S ↔ OMA.S_mo_407135.red n m x ∈ T') →
      Nat.card ((Fin n → ℤ) ⧸ S) * Nat.card T' = m ^ n := by
    intro T' hT'
    let φ := (QuotientAddGroup.mk' T').comp (OMA.S_mo_407135.red n m)
    have hφ : Function.Surjective φ := (QuotientAddGroup.mk'_surjective T').comp hsurj
    have hker : φ.ker = S := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, hT']
    rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  have hunique : ∀ T1 T2 : Finset (Fin n → ZMod m),
      (∀ x, x ∈ S ↔ OMA.S_mo_407135.red n m x ∈ T1) →
      (∀ x, x ∈ S ↔ OMA.S_mo_407135.red n m x ∈ T2) → T1 = T2 := by
    intro T1 T2 h1 h2
    ext q
    obtain ⟨x, rfl⟩ := hsurj q
    rw [← h1, ← h2]
  constructor
  · rintro ⟨hcard, hstab⟩
    have hidx : S.index = m := hcard
    have hker : ∀ x, OMA.S_mo_407135.red n m x = 0 → x ∈ S := by
      intro x hx
      have hdvd : ∀ i, (m : ℤ) ∣ x i :=
        fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) m).1 (congrFun hx i)
      have hx' : x = S.index • (fun i => x i / (m : ℤ)) := by
        rw [hidx]
        funext i
        rw [Pi.smul_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (hdvd i)]
      rw [hx']
      exact AddSubgroup.nsmul_index_mem S _
    let T' := AddSubgroup.map (OMA.S_mo_407135.red n m) S
    have hT' : ∀ x, x ∈ S ↔ OMA.S_mo_407135.red n m x ∈ T' := by
      intro x
      constructor
      · intro hx
        exact AddSubgroup.mem_map_of_mem _ hx
      · intro hx
        obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.1 hx
        have h1 : x - y ∈ S := hker _ (by rw [map_sub, hyx, sub_self])
        have h2 := S.add_mem h1 hy
        rwa [sub_add_cancel] at h2
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n → ZMod m), ∀ q, q ∈ T ↔ q ∈ T' :=
      ⟨Finset.univ.filter (· ∈ T'), fun q => by simp⟩
    have hTcard : T.card = Nat.card T' := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight hT)
    have hS : ∀ x, x ∈ S ↔ OMA.S_mo_407135.red n m x ∈ T := fun x => (hT' x).trans (hT _).symm
    refine ⟨T, ⟨?_, hS⟩, fun T2 hT2 => hunique T2 T hT2.2 hS⟩
    rw [OMA.S_mo_407135.candidates, Finset.mem_filter]
    refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
    · rw [hT]
      exact T'.zero_mem
    · intro x hx y hy
      rw [hT] at hx hy ⊢
      exact T'.sub_mem hx hy
    · intro j x hx
      obtain ⟨y, rfl⟩ := hsurj x
      rw [← hcomp, ← hS]
      exact hstab j y ((hS y).2 hx)
    · have h := hiso T' hT'
      rw [hcard] at h
      rw [hTcard]
      exact h
  · rintro ⟨T, ⟨hTc, hS⟩, _⟩
    rw [OMA.S_mo_407135.candidates, Finset.mem_filter] at hTc
    obtain ⟨_, h0, hsub, hmul, hcardT⟩ := hTc
    let T' : AddSubgroup (Fin n → ZMod m) :=
      { carrier := ↑T
        zero_mem' := h0
        add_mem' := fun {a b} ha hb => by
          have h := hsub a ha (0 - b) (hsub 0 h0 b hb)
          rwa [zero_sub, sub_neg_eq_add] at h
        neg_mem' := fun {a} ha => by
          have h := hsub 0 h0 a ha
          rwa [zero_sub] at h }
    have hTcard : T.card = Nat.card T' := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
    have h := hiso T' hS
    refine ⟨?_, ?_⟩
    · rw [← hTcard, ← hcardT] at h
      exact Nat.eq_of_mul_eq_mul_right (Finset.card_pos.2 ⟨0, h0⟩) h
    · intro j x hx
      rw [hS, hcomp]
      exact hmul j _ ((hS x).1 hx)
