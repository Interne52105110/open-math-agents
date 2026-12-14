import OMAStatements.S_mo_322457
import Mathlib

/-!
Factor the reduction through the quotient by the dual unit. Taylor expansion then forces a separable root to be fixed. In positive characteristic translation by the dual unit preserves the inseparable relation.
-/

open OMA.S_mo_322457 Polynomial DualNumber in
theorem OMA.solution : type_of% @OMA.S_mo_322457.main := by
  constructor
  · intro K _ P hp φ hφ
    let i := algebraMap K (DualNumber K)
    let Q := P.map i
    let j := AdjoinRoot.of Q
    let r := AdjoinRoot.root Q
    let I := Ideal.span ({j ε} : Set (AdjoinRoot Q))
    let q := Ideal.Quotient.mk I
    have hr : Q.eval₂ j r = 0 := AdjoinRoot.eval₂_root Q
    have hq : P.eval₂ ((q.comp j).comp i) (q r) = 0 := by
      rw [← eval₂_map, ← hom_eval₂]
      exact (congrArg q hr).trans (map_zero q)
    let g := AdjoinRoot.lift ((q.comp j).comp i) (q r) hq
    have fac : g.comp (reduceModEps P) = q := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro x
        change g (reduceModEps P (AdjoinRoot.of Q x)) = q (j x)
        have red : reduceModEps P (AdjoinRoot.of Q x) = AdjoinRoot.of P x.fst :=
          AdjoinRoot.lift_of _
        rw [red]
        have eg : g (AdjoinRoot.of P x.fst) = q (j (i x.fst)) := AdjoinRoot.lift_of hq
        rw [eg]
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        have ex : i x.fst - x = i (-x.snd) * ε := by
          change TrivSqZeroExt.inl x.fst - x = TrivSqZeroExt.inl (-x.snd) * ε
          apply TrivSqZeroExt.ext <;> simp
        rw [ex, map_mul]
        exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
      · change g (reduceModEps P r) = q r
        have red : reduceModEps P r = AdjoinRoot.root P := AdjoinRoot.lift_root _
        rw [red]
        exact AdjoinRoot.lift_root hq
    have mem : φ r - r ∈ I := by
      apply Ideal.Quotient.eq.mp
      change q (φ r) = q r
      rw [← fac, RingHom.comp_apply, RingHom.comp_apply, hφ]
    have sqz : (φ r - r) ^ 2 = 0 := by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp mem
      rw [hb, mul_pow, ← map_pow, eps_pow_two, map_zero, zero_mul]
    have h0 : aeval r Q = 0 := hr
    have t := aeval_add_of_sq_eq_zero Q r (φ r - r) sqz
    rw [add_sub_cancel, aeval_algHom_apply, h0, map_zero, zero_add] at t
    obtain ⟨a,b,h⟩ := show Q.Separable from hp.map
    have e := congrArg (aeval r) h
    rw [map_add, map_mul, map_mul, map_one, h0, mul_zero, zero_add] at e
    apply AdjoinRoot.algHom_ext
    change φ r = r
    apply sub_eq_zero.mp
    calc
      _ = (aeval r b * aeval r (derivative Q)) * (φ r - r) := by rw [e, one_mul]
      _ = 0 := by rw [mul_assoc, ← t, mul_zero]
  · intro K _ p hp _ a
    let Q : K[X] := X ^ p - C a
    let i := algebraMap K (DualNumber K)
    let S := Q.map i
    let j := AdjoinRoot.of S
    let r := AdjoinRoot.root S
    let d := j ε
    have hd : d ^ 2 = 0 := by unfold d; rw [← map_pow, eps_pow_two, map_zero]
    have der : derivative Q = 0 := by simp [Q, derivative_X_pow]
    have rel (y : AdjoinRoot S) (hy : y ^ 2 = 0) : S.eval₂ j (r + y) = 0 := by
      unfold S
      rw [eval₂_map]
      change aeval (r + y) Q = 0
      rw [aeval_add_of_sq_eq_zero Q r y hy, der, map_zero, zero_mul, add_zero]
      exact (AdjoinRoot.aeval_eq_of_algebra S Q).trans AdjoinRoot.mk_self
    let L (y : AdjoinRoot S) (hy : y ^ 2 = 0) :=
      AdjoinRoot.liftAlgHom S (Algebra.ofId (DualNumber K) (AdjoinRoot S)) (r + y) (rel y hy)
    have lr (y : AdjoinRoot S) (hy : y ^ 2 = 0) : L y hy r = r + y :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    have ld (y : AdjoinRoot S) (hy : y ^ 2 = 0) : L y hy d = d := (L y hy).commutes ε
    have hn : (-d) ^ 2 = 0 := by rw [neg_sq, hd]
    have inv (y z : AdjoinRoot S) (hy : y ^ 2 = 0) (hz : z ^ 2 = 0)
        (he : L z hz y = -z) : Function.LeftInverse (L z hz) (L y hy) := by
      have e : (L z hz).comp (L y hy) = AlgHom.id (DualNumber K) _ := by
        apply AdjoinRoot.algHom_ext
        change L z hz (L y hy r) = r
        rw [lr y hy, map_add, he, lr z hz, add_neg_cancel_right]
      exact fun x => DFunLike.congr_fun e x
    let ψ := AlgEquiv.ofAlgHom (L d hd) (L (-d) hn)
      (by apply AlgHom.ext; intro x; exact inv (-d) d hn hd (by rw [map_neg, ld d hd]) x)
      (by apply AlgHom.ext; intro x; exact inv d (-d) hd hn (by rw [ld (-d) hn, neg_neg]) x)
    refine ⟨ψ, ?_, ?_⟩
    · have eq : (reduceModEps Q).comp (L d hd).toRingHom = reduceModEps Q := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext
          intro x
          exact congrArg (reduceModEps Q) ((L d hd).commutes x)
        · change reduceModEps Q (L d hd r) = reduceModEps Q r
          have red : reduceModEps Q d = AdjoinRoot.of Q (0 : K) := AdjoinRoot.lift_of _
          rw [lr d hd, map_add, red, map_zero, add_zero]
      exact fun x => DFunLike.congr_fun eq x
    · intro he
      have h : L d hd r = r := DFunLike.congr_fun he r
      rw [lr d hd, add_eq_left] at h
      have hmk : AdjoinRoot.mk S (C ε) = 0 := h
      obtain ⟨b,hb⟩ := AdjoinRoot.mk_eq_zero.mp hmk
      have nz : (ε : DualNumber K) ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)
      have bn : b ≠ 0 := by
        intro e
        rw [e, mul_zero] at hb
        exact nz (C_injective (hb.trans (map_zero C).symm))
      have mon : S.Monic := (monic_X_pow_sub_C a hp.out.ne_zero).map i
      have deg := congrArg natDegree hb
      rw [natDegree_C, mon.natDegree_mul' bn] at deg
      have ds : S.natDegree = p := by simp [S, Q]
      have := hp.out.pos
      omega