import OMAStatements.S_mo_294657
import Mathlib

/-!
Part 1 and 4: lift the map to the quotient by its kernel; a complex vector space has no
torsion. Part 2: a torsion class outside the image gives a nonzero torsion class of the
quotient. Part 3: for r = 1 conjugate symmetry kills the (2,0) part once the (0,2) part
vanishes; for r at least 2 take Hodge numbers 1 in degrees p = 1 and p = 2r - 1 and the
class with all coordinates 1.
-/

open OMA.S_mo_294657 in
theorem OMA.solution : type_of% @OMA.S_mo_294657.main := by
  have hrz : ∀ (r : ℕ) (dim : Fin (2 * r + 1) → ℕ)
      (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p) (v : HodgeSpace r dim),
      IsRealHodgeClass hsym v → ∀ p, v p = 0 → v (oppIndex p) = 0 := by
    intro r dim hsym v hv p hp
    funext j'
    have h := hv p (Fin.cast (hsym p) j')
    have e : Fin.cast (hsym p).symm (Fin.cast (hsym p) j') = j' := Fin.ext rfl
    rw [e] at h
    rw [h, hp]
    simp
  have h2a : ∀ (A H : Type) [AddCommGroup A] [AddCommGroup H] (c : A →+ H),
      (∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range) →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V),
        ¬ Function.Injective φ := by
    intro A H _ _ c hex V _ _ φ hinj
    obtain ⟨h, n, hn, hnh, hh⟩ := hex
    have e : n • (QuotientAddGroup.mk h : H ⧸ c.range) = QuotientAddGroup.mk (n • h) :=
      (map_nsmul (QuotientAddGroup.mk' c.range) n h).symm
    have e0 : n • (QuotientAddGroup.mk h : H ⧸ c.range) = 0 := by
      rw [e, hnh]
      rfl
    have e1 : n • φ (QuotientAddGroup.mk h) = 0 := by
      rw [← map_nsmul, e0, map_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ n] at e1
    rcases smul_eq_zero.mp e1 with h' | h'
    · exact absurd h' (Nat.cast_ne_zero.mpr hn.ne')
    · have h0 : (QuotientAddGroup.mk h : H ⧸ c.range) = 0 := hinj (h'.trans (map_zero φ).symm)
      exact hh ((QuotientAddGroup.eq_zero_iff h).mp h0)
  have hone : (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ mulTwoHom.range) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hk' : 2 * k = 1 := hk
    omega
  have htwo : (2 : ℕ) • (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ mulTwoHom.range) = 0 := by
    have e : (2 : ℕ) • (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ mulTwoHom.range) =
        QuotientAddGroup.mk ((2 : ℕ) • (1 : ℤ)) :=
      (map_nsmul (QuotientAddGroup.mk' mulTwoHom.range) 2 1).symm
    rw [e, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by decide⟩
  have hwit : ∃ h : ℤ × (ℤ ⧸ mulTwoHom.range),
      (2 : ℕ) • h = 0 ∧ h ∉ torsionWitnessMap.range := by
    refine ⟨((0 : ℤ), QuotientAddGroup.mk 1), Prod.ext (by simp) htwo, ?_⟩
    rintro ⟨k, hk⟩
    have h2 : (0 : ℤ ⧸ mulTwoHom.range) = QuotientAddGroup.mk 1 := congrArg Prod.snd hk
    exact hone h2.symm
  refine ⟨?_, ⟨h2a, hwit, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro A H V _ _ _ _ c α hex
    have hV : ∀ (n : ℕ), 0 < n → ∀ v : V, n • v = 0 → v = 0 := by
      intro n hn v hv
      rw [← Nat.cast_smul_eq_nsmul ℂ n v] at hv
      rcases smul_eq_zero.mp hv with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr hn.ne')
      · exact h
    have hker : c.range ≤ α.ker := fun h hh => AddMonoidHom.mem_ker.mpr ((hex h).mp hh)
    have hinj : Function.Injective (QuotientAddGroup.lift c.range α hker) := by
      refine (injective_iff_map_eq_zero _).mpr ?_
      intro x
      refine QuotientAddGroup.induction_on x ?_
      intro h hx
      have hx' : α h = 0 := hx
      exact (QuotientAddGroup.eq_zero_iff h).mpr ((hex h).mpr hx')
    refine ⟨⟨QuotientAddGroup.lift c.range α hker, hinj⟩, ?_, ?_⟩
    · intro n hn x hx
      apply hinj
      rw [map_zero]
      apply hV n hn
      rw [← map_nsmul, hx, map_zero]
    · intro n hn h hh
      apply (hex h).mpr
      apply hV n hn
      rw [← map_nsmul, hh, map_zero]
  · intro V _ _ φ
    obtain ⟨h, h2, hh⟩ := hwit
    exact h2a ℤ (ℤ × (ℤ ⧸ mulTwoHom.range)) torsionWitnessMap
      ⟨h, 2, Nat.succ_pos 1, h2, hh⟩ V φ
  · intro dim hsym v hv
    constructor
    · intro h
      exact h ⟨0, Nat.zero_lt_succ (2 * 1)⟩ Nat.zero_ne_one
    · intro h0 p hp
      have h0' : v ⟨0, Nat.zero_lt_succ (2 * 1)⟩ = 0 := h0
      by_cases hz : p.val = 0
      · have e : p = ⟨0, Nat.zero_lt_succ (2 * 1)⟩ := Fin.ext hz
        rw [e]
        exact h0'
      · have e : p = oppIndex ⟨0, Nat.zero_lt_succ (2 * 1)⟩ := by
          apply Fin.ext
          show p.val = 2 * 1 - 0
          have := p.isLt
          omega
        rw [e]
        exact hrz 1 dim hsym v hv _ h0'
  · intro r hr
    have hd : (if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 * r - 1 then 1 else 0) = 1 := if_pos (Or.inl rfl)
    have h0 : (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 * r - 1 then 1 else 0) = 0 := if_neg (by omega)
    refine ⟨fun p => if p.val = 1 ∨ p.val = 2 * r - 1 then 1 else 0, ?_, fun _ _ => 1,
      h0, ?_, ?_, ?_, ?_⟩
    · intro p
      have := p.isLt
      show (if 2 * r - p.val = 1 ∨ 2 * r - p.val = 2 * r - 1 then 1 else 0) =
        (if p.val = 1 ∨ p.val = 2 * r - 1 then 1 else 0)
      split_ifs <;> omega
    · intro p j
      exact (map_one (starRingEnd ℂ)).symm
    · funext j
      have hj : j.val < (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 * r - 1 then 1 else 0) := j.isLt
      have hj' : j.val < 0 := lt_of_lt_of_eq hj h0
      omega
    · intro h
      have h1 := h ⟨1, by omega⟩ (by show 1 ≠ r; omega)
      have h10 : (1 : ℂ) = 0 := congrFun h1 ⟨0, lt_of_lt_of_eq Nat.zero_lt_one hd.symm⟩
      exact one_ne_zero h10
    · intro h
      have h1 := congrFun h (⟨1, by omega⟩ : Fin r)
      have h10 : (1 : ℂ) = 0 := congrFun h1 ⟨0, lt_of_lt_of_eq Nat.zero_lt_one hd.symm⟩
      exact one_ne_zero h10
  · intro r dim hsym H _ iota hreal
    have h4a : ∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0 := by
      intro h
      constructor
      · intro hh
        have hh' : IsHodgeRRClass (iota h) := hh
        funext p
        exact hh' ⟨p.val, Nat.lt_trans p.isLt
          (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩ (Nat.ne_of_lt p.isLt)
      · intro hz
        show IsHodgeRRClass (iota h)
        intro p hp
        by_cases hlt : p.val < r
        · exact congrFun hz ⟨p.val, hlt⟩
        · have hq : (oppIndex p).val < r := by
            show 2 * r - p.val < r
            have := p.isLt
            omega
          have h0 : iota h (oppIndex p) = 0 := congrFun hz ⟨(oppIndex p).val, hq⟩
          have h1 := hrz r dim hsym (iota h) (hreal h) (oppIndex p) h0
          have e : oppIndex (oppIndex p) = p := by
            apply Fin.ext
            show 2 * r - (2 * r - p.val) = p.val
            have := p.isLt
            omega
          rw [e] at h1
          exact h1
    refine ⟨h4a, ?_⟩
    let ψ : H →+ ((p : Fin r) →
        (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
          (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)) :=
      { toFun := fun h => projDeligne (iota h)
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun a b => by rw [map_add]; rfl }
    have hker : hodgeSubgroup iota ≤ ψ.ker :=
      fun h hh => AddMonoidHom.mem_ker.mpr ((h4a h).mp hh)
    refine ⟨QuotientAddGroup.lift (hodgeSubgroup iota) ψ hker, ?_⟩
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x
    refine QuotientAddGroup.induction_on x ?_
    intro h hx
    have hx' : projDeligne (iota h) = 0 := hx
    exact (QuotientAddGroup.eq_zero_iff h).mpr ((h4a h).mpr hx')
