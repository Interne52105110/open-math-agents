import OMAStatements.S_mo_304199
import Mathlib

/-!
Since `p` is prime and coprime to `ℓ`, the number `ℓ` is nonzero. The additive group `R ⧸ V` is
finitely generated and killed by `ℓ`, because `ℓ • r = ℓ * r` lies in the ideal `V`; a finitely
generated torsion abelian group is finite, so the index is nonzero. If `p` divided the index,
Cauchy's theorem would give an element of additive order `p`, and then `p` would divide `ℓ`,
contradicting coprimality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hℓ
  have hℓ0 : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | h
    · exact absurd ((Nat.coprime_zero_right p).1 hcop) hp.ne_one
    · exact h
  have hkill : ∀ x : R ⧸ V.toAddSubgroup, ℓ • x = 0 := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]
    exact V.mul_mem_right r hℓ
  have hfg : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hfin : Finite (R ⧸ V.toAddSubgroup) :=
    AddCommGroup.finite_of_fg_isAddTorsion _ fun x =>
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ, hℓ0, hkill x⟩
  refine ⟨AddSubgroup.index_ne_zero_of_finite, ?_⟩
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd => ?_).symm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := R ⧸ V.toAddSubgroup) p hdvd
  have hpl : p ∣ ℓ := by
    rw [← hx]
    exact addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  exact hp.ne_one (hcop.eq_one_of_dvd hpl)
