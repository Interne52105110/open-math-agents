import OMAStatements.S_mo_353925
import Mathlib

/-!
The Nullstellensatz identifies the point tests with radical membership.
Reducedness then forces every simultaneous solution into the ideal.
Each necessary test cuts the remaining finite dimensional space strictly.
-/

open OMA.S_mo_353925 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  classical
  intro n G U _ R Y
  have locus : zeroLocus ℂ (J Y) = conormal Y := by
    unfold J
    rw [zeroLocus_span]
    ext z
    simp [conormal, moment]
  have rad (p : P n) : p ∈ (J Y).radical ↔ ∀ z ∈ conormal Y, aeval z p = 0 := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (J Y), locus, mem_vanishingIdeal_iff]
  have ker (p : P n) : proj Y p = 0 ↔ p ∈ J Y := Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro h
    have alltests (p : P n) (hp : ∀ i, p ∈ test R Y i) : p ∈ J Y := by
      have hf : p ∈ ⨅ g, fixed R Y g :=
        by
          rw [Algebra.mem_iInf]
          exact fun g => hp (.inl g)
      let x : reduction R Y := ⟨proj Y p, Subalgebra.mem_map.mpr ⟨p, hf, rfl⟩⟩
      have hr := (rad p).mpr (fun z hz => hp (.inr ⟨z, hz⟩))
      obtain ⟨m, hm⟩ := hr
      have hx : IsNilpotent x := by
        refine ⟨m, Subtype.ext ?_⟩
        change (proj Y p) ^ m = 0
        rw [← map_pow, ker]
        exact hm
      exact (ker p).mp (congrArg Subtype.val hx.eq_zero)
    have cut (k : ℕ) (S : Submodule ℂ (P n)) [FiniteDimensional ℂ S]
        (hk : Module.finrank ℂ S ≤ k) :
        ∃ s : Finset (G ⊕ ↥(conormal Y)), s.card ≤ k ∧
          ∀ p ∈ S, (∀ i ∈ s, p ∈ test R Y i) → p ∈ J Y := by
      induction k generalizing S with
      | zero =>
        have hs : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        subst S
        refine ⟨∅, le_rfl, ?_⟩
        intro p hp _
        rw [Submodule.mem_bot] at hp
        rw [hp]
        exact (J Y).zero_mem
      | succ k ih =>
        by_cases good : ∀ p ∈ S, p ∈ J Y
        · exact ⟨∅, Nat.zero_le _, fun p hp _ => good p hp⟩
        push Not at good
        obtain ⟨p, hp, bad⟩ := good
        have miss := mt (alltests p) bad
        obtain ⟨i, hi⟩ := not_forall.mp miss
        have lt : S ⊓ test R Y i < S :=
          lt_of_le_not_ge inf_le_left fun hle => hi (hle hp).2
        have drop := Submodule.finrank_lt_finrank_of_lt lt
        have : FiniteDimensional ℂ ↥(S ⊓ test R Y i) :=
          Submodule.finiteDimensional_of_le lt.le
        obtain ⟨s, hs, solve⟩ := ih (S ⊓ test R Y i) (by omega)
        refine ⟨insert i s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
        intro q hq t
        exact solve q ⟨hq, t i (Finset.mem_insert_self _ _)⟩
          fun j hj => t j (Finset.mem_insert_of_mem hj)
    intro d
    obtain ⟨s, hs, solve⟩ := cut _ (restrictTotalDegree (Coord n) ℂ d) le_rfl
    exact ⟨s, hs, fun p hp => solve p ((mem_restrictTotalDegree _ _ _).mpr hp)⟩
  · intro h
    rw [isReduced_iff]
    rintro ⟨x, hx⟩ ⟨m, hm⟩
    obtain ⟨p, hp, rfl⟩ := Subalgebra.mem_map.mp hx
    have hpow := congrArg Subtype.val hm
    change (proj Y p) ^ m = 0 at hpow
    rw [← map_pow, ker] at hpow
    have hv := (rad p).mp ⟨m, hpow⟩
    obtain ⟨s, _, solve⟩ := h p.totalDegree
    apply Subtype.ext
    apply (ker p).mpr
    apply solve p le_rfl
    intro i _
    cases i with
    | inl g => rw [Algebra.mem_iInf] at hp; exact hp g
    | inr z => exact hv z.val z.property
