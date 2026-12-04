import OMAStatements.S_mo_63272
import Mathlib

/-!
Since `dF A = 0` and `dF` is affine with linear part `wedgeF`, we get `dF B = wedgeF (B -ᵥ A)` for
every `B`. All four claims follow: the zero set is the translate of the kernel, it is everything
when `wedgeF = 0`, a nonzero kernel vector gives an injective line of zeros, and the cyclic sum
of brackets with the zero tensor vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63272.main := by
  intro C T H _ _ _ _ _ A dF wedgeF hA hadd
  have key : ∀ B, dF B = wedgeF (B -ᵥ A) := by
    intro B
    have h := hadd A (B -ᵥ A)
    rw [vsub_vadd, hA, zero_add] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext B
    constructor
    · intro hB
      refine ⟨B -ᵥ A, ?_, vsub_vadd B A⟩
      show wedgeF (B -ᵥ A) = 0
      rw [← key]
      exact hB
    · rintro ⟨a, ha, rfl⟩
      show dF (a +ᵥ A) = 0
      rw [hadd, hA, zero_add]
      exact ha
  · intro h0
    refine Set.eq_univ_of_forall fun B => ?_
    show dF B = 0
    rw [key, h0, LinearMap.zero_apply]
  · intro a ha hne
    constructor
    · intro t s hts
      have h1 : t • a = s • a := vadd_right_cancel A hts
      exact smul_left_injective ℝ hne h1
    · intro t
      have h0 : wedgeF a = 0 := ha
      rw [hadd, hA, zero_add, map_smul, h0, smul_zero]
  · intro L V _ a x y z
    simp [OMA.S_mo_63272.cyc]
