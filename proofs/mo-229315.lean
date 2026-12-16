import OMAStatements.S_mo_229315
import Mathlib

/-!
A nonzero linear polynomial kills the unit of each nontrivial chart
quotient, contradicting torsion freeness. Thus the cycle must vanish,
but every principal divisor has total coefficient zero.
-/

open OMA.S_mo_229315 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  have bad (p : Option k) : ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p) := by
    intro h
    let I := chartIdeal k p
    let r : k[X] := X - C (p.getD 0)
    have hr : r ≠ 0 := X_sub_C_ne_zero _
    have mem : r ∈ I := by
      simp [I, chartIdeal, RingHom.mem_ker, r]
    have hz : r • (1 : k[X] ⧸ I) = 0 := by
      change Ideal.Quotient.mk I r * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact mem
    have e : (1 : k[X] ⧸ I) = 0 :=
      (smul_eq_zero.mp hz).resolve_left hr
    have one : (1 : k[X]) ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp
      ((map_one (Ideal.Quotient.mk I)).trans e)
    simp [I, chartIdeal, RingHom.mem_ker] at one
  refine ⟨inferInstance, bad, ?_⟩
  rintro ⟨D,hD,hf⟩
  have hd : D = 0 := by
    ext p
    exact by_contra fun hp => bad p (hf p hp)
  let L : (Option k →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
  have hs : principalDivisors k ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    simp [LinearMap.mem_ker, L]
  have he := LinearMap.mem_ker.mp (hs hD)
  simp [hd, L] at he
