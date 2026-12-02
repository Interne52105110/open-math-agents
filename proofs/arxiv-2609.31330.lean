import OMAStatements.S_arxiv_2609_31330
import Mathlib

/-!
The class x of a in ZMod p is a unit. If p = 1 mod 3, write p - 1 = 3m: a cube has m-th power 1 by
Fermat, and conversely writing x = g ^ k for a generator g of the cyclic unit group, x ^ m = 1 forces
3m to divide km, so k = 3j and x = (g ^ j) ^ 3. Otherwise p = 2 mod 3, so 3 is coprime to the order
p - 1 of the unit group and cubing is a bijection there (powCoprime).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31330.main := by
  intro p _ hp3 a ha
  have hp : p.Prime := Fact.out
  have hx : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  obtain ⟨u, hu⟩ := hx.isUnit
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  unfold OMA.S_arxiv_2609_31330.cubicSymbol
  split_ifs with h1
  · obtain ⟨m, hm⟩ : 3 ∣ p - 1 := by omega
    have hmdiv : (p - 1) / 3 = m := by omega
    rw [hmdiv]
    have hm0 : 0 < m := by have := hp.two_le; omega
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [← hb] at hx
        simp at hx
      rw [← hb, ← pow_mul, ← hm]
      exact ZMod.pow_card_sub_one_eq_one hb0
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
      obtain ⟨k, hk⟩ := hg u
      have hk : g ^ k = u := hk
      have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_powers hg, hcard]
      have h2 : g ^ (k * m) = 1 := by
        apply Units.ext
        rw [pow_mul, hk, Units.val_pow_eq_pow_val, hu, Units.val_one]
        exact h
      have key : 3 * m ∣ k * m := by
        rw [← hm, ← hord]
        exact orderOf_dvd_of_pow_eq_one h2
      obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hm0 key
      refine ⟨((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [← hu, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm j 3, hk]
  · have h0 : p % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3).symm
    have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
      rw [hcard]
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      have := hp.two_le
      omega
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    refine ⟨(((powCoprime hc).symm u : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val ((powCoprime hc).apply_symm_apply u)
