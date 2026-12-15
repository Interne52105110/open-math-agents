import OMAStatements.S_mo_299637
import Mathlib

/-!
Remove irreducible factors in pairs. Separability makes each such factor
contribute exactly one at any of its complex roots. The remaining constant
is controlled by the leading coefficient.
-/

open OMA.S_mo_299637 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_299637.main := by
  classical
  intro f hf d
  have criterion (K : Type) [Field K] [CharZero K] [Algebra K ℂ]
      (γ : ParamCurve K d) (hp : pullbackSextic K f γ ≠ 0) :
      ((liftsOnK3 K f γ).Nonempty ↔
        (∀ x, Even (((pullbackSextic K f γ).map (algebraMap K ℂ)).rootMultiplicity x)) ∧
        ∃ r, (pullbackSextic K f γ).leadingCoeff = r ^ 2) ∧
      ((liftsOnK3 K f γ).Nonempty →
        ∃ a b, a ≠ b ∧ liftsOnK3 K f γ = {a, b}) := by
    let i := algebraMap K ℂ
    have nz (p : K[X]) (h : p ≠ 0) := (Polynomial.map_ne_zero_iff i.injective).mpr h
    have aux (p : K[X]) (h : p ≠ 0)
        (he : ∀ x, Even ((p.map i).rootMultiplicity x))
        (hl : ∃ r, p.leadingCoeff = r ^ 2) : ∃ g, g ^ 2 = p := by
      induction p using WellFounded.induction (measure (fun q : K[X] => q.natDegree)).wf with
      | h p ih =>
        obtain ⟨r, hr⟩ := hl
        by_cases hu : IsUnit p
        · have hd := natDegree_eq_zero_of_isUnit hu
          refine ⟨C r, ?_⟩
          rw [← map_pow, ← hr, leadingCoeff, hd, ← eq_C_of_natDegree_eq_zero hd]
        obtain ⟨q, hq, t, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu h
        have ht := right_ne_zero_of_mul h
        have hd := hq.natDegree_pos
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q
          (by intro e; rw [natDegree, e] at hd; simp at hd)
        have h1 : (q.map i).rootMultiplicity x = 1 := by
          apply le_antisymm (rootMultiplicity_le_one_of_separable hq.separable.map x)
          apply (rootMultiplicity_pos (nz q hq.ne_zero)).mpr
          exact (eval_map_algebraMap q x).trans hx
        have hm (a b : K[X]) (hab : a * b ≠ 0) (z : ℂ) :
            ((a * b).map i).rootMultiplicity z =
              (a.map i).rootMultiplicity z + (b.map i).rootMultiplicity z := by
          rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero
            (nz a (left_ne_zero_of_mul hab)) (nz b (right_ne_zero_of_mul hab)))]
        have ex := he x
        rw [hm q t h, h1] at ex
        have htx : 0 < (t.map i).rootMultiplicity x := by
          obtain ⟨k, hk⟩ := ex
          omega
        have hdiv : q ∣ t := (hq.dvd_iff_aeval_eq_zero hx).mp
          ((eval_map_algebraMap t x).symm.trans ((rootMultiplicity_pos (nz t ht)).mp htx))
        obtain ⟨s, rfl⟩ := hdiv
        have hs := right_ne_zero_of_mul ht
        have lt : s.natDegree < (q * (q * s)).natDegree := by
          rw [natDegree_mul hq.ne_zero ht, natDegree_mul hq.ne_zero hs]
          omega
        have ev (z : ℂ) : Even ((s.map i).rootMultiplicity z) := by
          obtain ⟨k, hk⟩ := he z
          rw [hm q _ h, hm q _ ht] at hk
          exact ⟨k - (q.map i).rootMultiplicity z, by omega⟩
        have lc : s.leadingCoeff = (r / q.leadingCoeff) ^ 2 := by
          rw [leadingCoeff_mul, leadingCoeff_mul] at hr
          rw [div_pow, eq_div_iff (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hq.ne_zero)), ← hr]
          ring
        obtain ⟨g, hg⟩ := ih s lt hs ev ⟨_, lc⟩
        exact ⟨q * g, by rw [mul_pow, hg]; ring⟩
    constructor
    · constructor
      · rintro ⟨g, _, hg⟩
        rw [← hg] at hp ⊢
        rw [sq] at hp ⊢
        refine ⟨fun x => ?_, g.leadingCoeff, by rw [leadingCoeff_mul, sq]⟩
        have hn := nz _ hp
        rw [Polynomial.map_mul] at hn ⊢
        exact ⟨_, rootMultiplicity_mul hn⟩
      · rintro ⟨he, hl⟩
        obtain ⟨g, hg⟩ := aux _ hp he hl
        refine ⟨g, ?_, hg⟩
        have bound : (pullbackSextic K f γ).natDegree ≤ 6 * d := by
          rw [pullbackSextic, MvPolynomial.eval₂_eq]
          apply natDegree_sum_le_of_forall_le
          intro s hs
          refine natDegree_mul_le.trans ?_
          rw [RingHom.comp_apply, natDegree_C, zero_add]
          refine (natDegree_prod_le _ _).trans ?_
          rw [hf.degree_eq_sum_deg_support hs, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => by
            rw [natDegree_pow]
            exact Nat.mul_le_mul_left _ (γ.deg_le j)
        rw [← hg, natDegree_pow] at bound
        omega
    · rintro ⟨g, hd, hg⟩
      have hne : g ≠ 0 := by intro e; simp [e, ← hg] at hp
      refine ⟨g, -g, fun e => hne ((mul_eq_zero.mp
        (show (2 : K[X]) * g = 0 by rw [two_mul, ← sub_neg_eq_add, e.symm, sub_self])).resolve_left
          (by norm_num)), ?_⟩
      ext t
      simp only [liftsOnK3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => sq_eq_sq_iff_eq_or_eq_neg.mp (h.2.trans hg.symm)
      · rintro (rfl | rfl)
        · exact ⟨hd, hg⟩
        · exact ⟨by rwa [natDegree_neg], by rwa [neg_sq]⟩
  constructor
  · intro γ hp
    obtain ⟨h, hpair⟩ := criterion ℂ γ hp
    have e : (liftsOnK3 ℂ f γ).Nonempty ↔ IsTotallyTangent f γ := by
      rw [h, Algebra.algebraMap_self, Polynomial.map_id]
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (pullbackSextic ℂ f γ).leadingCoeff zero_lt_two
      exact and_iff_left ⟨z, hz.symm⟩
    exact ⟨e, fun t => hpair (e.mpr t), fun t => Set.not_nonempty_iff_eq_empty.mp (mt e.mp t)⟩
  · intro γ hp
    have e : (pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ) =
        pullbackSextic ℂ f γ.baseChangeC := by
      simp [pullbackSextic, MvPolynomial.eval₂_eq, ParamCurve.baseChangeC,
        ← Polynomial.coe_mapRingHom]
    unfold IsTotallyTangent
    rw [← e]
    exact criterion ℚ γ hp
