import OMAStatements.S_mo_379909
import Mathlib

/-!
Let `K` be a field of characteristic zero and `k` a field in which the nonzero natural number
`p` is zero. A ring map `K → k` is injective and sends `p` to `0`, impossible. For a `K`-module
structure on `k`, the scalar `p` acts as the `p`-fold sum, so `p • 1 = 0`, and acting by the
inverse of `p` gives `1 = 0`. The residue field of the `p`-adic integers is such a `k`, since
`p` is not a unit there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379909.main := by
  have key : ∀ (K k : Type) [Field K] [Field k] [CharZero K] (p : ℕ), p ≠ 0 → (p : k) = 0 →
      (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k)) := by
    intro K k _ _ _ p hp hpk
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
    refine ⟨?_, ?_⟩
    · rintro ⟨φ⟩
      have h1 : φ (p : K) = 0 := by rw [map_natCast, hpk]
      exact hpK ((map_eq_zero φ).mp h1)
    · rintro ⟨m⟩
      have h1 : (p : K) • (1 : k) = 0 := by
        rw [Nat.cast_smul_eq_nsmul K, nsmul_one, hpk]
      have h2 := inv_smul_smul₀ hpK (1 : k)
      rw [h1, smul_zero] at h2
      exact zero_ne_one h2
  refine ⟨fun K k _ _ _ p _ hp => key K k p hp (CharP.cast_eq_zero k p), fun p hp => ?_⟩
  refine key (Padic p) (IsLocalRing.ResidueField (PadicInt p)) p hp.out.ne_zero ?_
  rw [← map_natCast (IsLocalRing.residue (PadicInt p)) p, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal]
  exact PadicInt.p_nonunit
