import OMAStatements.S_mo_466282
import Mathlib

/-!
The code map is injective (parity separates the two summands, strict monotonicity
handles each summand), so its range is an infinite set of naturals. Composing the
bijection onto the range with the inverse of the increasing enumeration of that
range gives a bijection with the naturals that preserves the order of the codes.
The remaining properties follow by unfolding the code.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  have hinj : Function.Injective (OMA.S_mo_466282.code f g) := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [OMA.S_mo_466282.code] at h
        exact congrArg Sum.inl (hf.injective (by omega))
      | inr j' => simp only [OMA.S_mo_466282.code] at h; omega
    | inr j =>
      cases b with
      | inl i' => simp only [OMA.S_mo_466282.code] at h; omega
      | inr j' =>
        simp only [OMA.S_mo_466282.code] at h
        exact congrArg Sum.inr (hg.injective (by omega))
  have hinf : (Set.range (OMA.S_mo_466282.code f g)).Infinite :=
    Set.infinite_range_of_injective hinj
  have : Infinite (Set.range (OMA.S_mo_466282.code f g)) := hinf.to_subtype
  let e := Equiv.ofInjective _ hinj
  let O := Nat.Subtype.orderIsoOfNat (Set.range (OMA.S_mo_466282.code f g))
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := e.trans O.symm.toEquiv
  have hkey : ∀ a b, rank a < rank b ↔ OMA.S_mo_466282.code f g a < OMA.S_mo_466282.code f g b := by
    intro a b
    change O.symm (e a) < O.symm (e b) ↔ _
    rw [O.symm.lt_iff_lt, ← Subtype.coe_lt_coe]
    simp [e]
  refine ⟨rank, ?_, ?_, ?_, ?_, hkey⟩
  · intro i i' h
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    have := hf h
    omega
  · intro j j' h
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    have := hg h
    omega
  · intro i j
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    omega
  · intro i j
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    omega
