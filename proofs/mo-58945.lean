import OMAStatements.S_mo_58945
import Mathlib

/-!
Use a linear equation of the plane. Conversely in a basis of the four points,
the intersection equality forces every exponent to vanish. An inverse substitution
then shows that the original polynomial was constant.
-/

open OMA.S_mo_58945 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_58945.main := by
  classical
  intro K _ p _ _
  have hC : algebraMap K (ProjectivePolynomial K) = C := rfl
  let e := Pi.basisFun K (Fin 4)
  have expand (φ : V K →ₗ[K] K) (v : V K) :
      ∑ i, φ (e i) * v i = φ v := by
    have h := congrArg φ (e.sum_repr v)
    simpa [e, mul_comm] using h
  constructor
  · intro hn
    obtain ⟨φ,hφ,hker⟩ := (Submodule.span K (Set.range p)).exists_le_ker_of_lt_top hn.lt_top
    let f : ProjectivePolynomial K := ∑ i, C (φ (e i)) * X i
    refine ⟨1, fun _ => 1, Or.inl one_ne_zero, ⟨f, ?_, ?_, ?_⟩, ?_⟩
    · intro hz
      apply hφ
      apply LinearMap.ext
      intro v
      change φ v = 0
      have h := congrArg (eval v) hz
      simpa only [f, map_sum, map_mul, eval_C, eval_X, map_zero, expand] using h
    · exact IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X K i).C_mul _)
    · intro b i j hj a ha
      have he : inBasis b f = ∑ k, C (φ (b k)) * X k := by
        simp only [inBasis, f, map_sum, map_mul, aeval_C, hC, aeval_X, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, expand]
      rw [he, mem_support_iff, coeff_sum] at ha
      have hz : φ (b j) = 0 := by
        rw [hj]
        exact hker (Submodule.subset_span (Set.mem_range_self i))
      suffices a j = 0 by simp [this]
      by_contra hnz
      apply ha
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : j = k
      · subst k
        simp [hz]
      · rw [coeff_C_mul, coeff_X, if_neg (fun hak => hnz (by
          rw [← hak, Finsupp.single_eq_of_ne h])), mul_zero]
    · norm_num [anticanonicalSquarePairing]
  · rintro ⟨d,m,hne,⟨f,hf,hh,hm⟩,hp⟩ htop
    have li : LinearIndependent K p :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
        (Module.finrank_fintype_fun_eq_card K).symm
    let b := Module.Basis.mk li htop.ge
    let q : ProjectivePolynomial K →ₐ[K] ProjectivePolynomial K :=
      aeval fun i => ∑ j, C (b.repr (e j) i) * X j
    have hinv : q.comp (inBasis b) = AlgHom.id K (ProjectivePolynomial K) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, q, inBasis, aeval_X, map_sum,
        map_mul, aeval_C, hC, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
        have h := congrFun (b.sum_repr (e i)) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at h
        rw [h]
        simp [e]
      · intro j _ hj
        simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
        have h := congrFun (b.sum_repr (e j)) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at h
        rw [h]
        simp [e, Ne.symm hj]
      · simp
    have hq : q (inBasis b f) = f := DFunLike.congr_fun hinv f
    simp only [anticanonicalSquarePairing, Fin.sum_univ_four] at hp
    have bounds (a) (ha : a ∈ (inBasis b f).support) :
        a = 0 ∧ ∀ i, m i = d := by
      have h (i) := hm b i i (by simp [b]) a ha
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      constructor
      · ext i
        fin_cases i <;> simp <;> omega
      · intro i
        fin_cases i <;> simp <;> omega
    obtain ⟨a,ha⟩ := support_nonempty.mpr (show inBasis b f ≠ 0 by
      intro h; rw [h, map_zero] at hq; exact hf hq.symm)
    have hs : (inBasis b f).support = {0} := by
      ext u
      rw [Finset.mem_singleton]
      exact ⟨fun h => (bounds u h).1, fun h => (by rw [h, ← (bounds a ha).1]; exact ha)⟩
    have hc := (inBasis b f).as_sum
    rw [hs, Finset.sum_singleton, ← C_apply] at hc
    unfold q at hq
    rw [hc, aeval_C, hC] at hq
    have hd := hh.totalDegree hf
    rw [← hq, totalDegree_C] at hd
    exact hne.elim (fun h => h hd.symm) (fun h => h (funext fun i => by
      rw [(bounds a ha).2, ← hd]; rfl))
