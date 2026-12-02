import OMAStatements.S_mo_235835
import Mathlib

/-!
For `n = 0` the quotient ring is trivial and both memberships hold. For `n ≥ 1` the image of
the augmentation ideal in the quotient is a prime ideal (the augmentation ideal is the kernel of
a homomorphism onto the field of rationals and contains the `n`-th power), and each of its
elements has vanishing `n`-th power. Hence it is exactly the set of nilpotent elements of the
quotient, and nilpotency is preserved and reflected by any ring automorphism.
-/

private lemma mo_235835_nil (G : Type) [Group G] (n : ℕ) (hn : n ≠ 0)
    (x : MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ n) :
    x ∈ (OMA.S_mo_235835.augIdeal G).map
        (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n)) ↔ IsNilpotent x := by
  have hprime : (OMA.S_mo_235835.augIdeal G).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n)) ≤
      OMA.S_mo_235835.augIdeal G := by
    rw [Ideal.mk_ker]
    exact Ideal.pow_le_self hn
  have hP : ((OMA.S_mo_235835.augIdeal G).map
      (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hy n)
  · rintro ⟨m, hm⟩
    refine hP.mem_of_pow_mem m ?_
    rw [hm]
    exact Ideal.zero_mem _

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by rw [Submodule.pow_zero, Ideal.one_eq_top])
    have h0 : ∀ y : MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0,
        y ∈ (OMA.S_mo_235835.augIdeal G).map
          (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ 0)) := by
      intro y
      rw [Subsingleton.elim y 0]
      exact Ideal.zero_mem _
    exact ⟨fun _ => h0 x, fun _ => h0 (f x)⟩
  · rw [mo_235835_nil G n hn, mo_235835_nil G n hn]
    exact IsNilpotent.map_iff f.injective
