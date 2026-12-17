import OMAStatements.S_mo_115341
import Mathlib

/-!
The cocycle kills norms by conjugation and kills the other coset representative
by the square relation. Two lifts give the same character by multiplying both
by the conjugate of one of them.
-/

open OMA.S_mo_115341 in
theorem OMA.solution : type_of% @OMA.S_mo_115341.main := by
  intro E W C A a
  have cz (x) : C.mul x C.one = x := by rw [C.mul_comm, C.one_mul]
  have cancel (x y z) (h : C.mul x z = C.mul y z) : x = y := by
    have e := congrArg (fun t => C.mul t (C.inv z)) h
    rw [C.mul_assoc, C.mul_assoc, C.mul_inv, cz, cz] at e
    exact e
  have az (x) : E.add x E.zero = x := by rw [E.add_comm, E.zero_add]
  have ac (x y z) (h : E.add x z = E.add y z) : x = y := by
    have e := congrArg (fun t => E.add t (E.neg z)) h
    rw [E.add_assoc, E.add_assoc, E.add_neg, az, az] at e
    exact e
  have mz (x) : E.mul x E.zero = E.zero := by
    apply ac _ _ (E.mul x E.zero)
    rw [← E.left_distrib, E.zero_add, E.zero_add]
  have nz (x y) (hx : x ≠ E.zero) (hy : y ≠ E.zero) : E.mul x y ≠ E.zero := by
    intro e
    apply hx
    calc
      x = E.mul x E.one := by rw [E.mul_comm, E.one_mul]
      _ = E.zero := by rw [← E.mul_inv y hy, ← E.mul_assoc, e, E.mul_comm, mz]
  have sz : E.sigma E.zero = E.zero := by
    rw [← E.add_neg E.one, E.sigma_add, E.sigma_neg, E.add_neg, E.add_neg]
  have sn (x) (hx : x ≠ E.zero) : E.sigma x ≠ E.zero := by
    intro e
    exact hx (by rw [← E.sigma_invol x, e, sz])
  have prod (x y) (hx : x ≠ E.zero) (hy : y ≠ E.zero) :
      a.toFun (A.art (E.mul x y)) = C.mul (a.toFun (A.art x)) (a.toFun (A.art y)) := by
    rw [A.prod x y hx hy, a.cocycle, galActTorus, A.even x hx]
    rfl
  have norm (x) (hx : x ≠ E.zero) : a.toFun (A.art (normEF E x)) = C.one := by
    have e : W.mul (A.art (E.sigma x)) W.wSigma = W.mul W.wSigma (A.art x) := by
      rw [A.conj x hx, W.mul_assoc]
      have inv (w) : W.mul (W.inv w) w = W.one := by
        calc
          _ = W.mul (W.mul (W.inv w) w) (W.mul (W.inv w) (W.inv (W.inv w))) := by
            rw [W.mul_inv (W.inv w), W.mul_one]
          _ = W.one := by
            rw [W.mul_assoc, ← W.mul_assoc w, W.mul_inv, W.one_mul, W.mul_inv]
      rw [inv, W.mul_one]
    have f := congrArg a.toFun e
    rw [a.cocycle, a.cocycle, galActTorus, galActTorus, A.even _ (sn x hx),
      W.sgn_wSigma] at f
    unfold normEF
    rw [prod _ _ hx (sn x hx)]
    apply cancel _ _ (a.toFun W.wSigma)
    rw [C.mul_assoc, C.one_mul]
    have g : C.mul (a.toFun (A.art (E.sigma x))) (a.toFun W.wSigma) =
        C.mul (a.toFun W.wSigma) (C.inv (a.toFun (A.art x))) := f
    rw [g, C.mul_comm (a.toFun W.wSigma), ← C.mul_assoc, C.mul_inv, C.one_mul]
  have base (x) (hx : x ≠ E.zero) (hb : InBaseField E x) : a.toFun (A.art x) = C.one := by
    obtain ⟨y, hy, rfl | rfl⟩ := A.cosets x hx hb
    · exact norm y hy
    · rw [prod _ (normEF E y) A.hc (nz _ _ hy (sn y hy)), norm y hy, cz, A.square, a.cocycle,
        galActTorus, W.sgn_wSigma]
      exact C.mul_inv _
  have lift (t : E.carrier) (ht : E.mul t (E.sigma t) = E.one) :
      liftUnit E t ≠ E.zero ∧ E.mul t (E.sigma (liftUnit E t)) = liftUnit E t := by
    by_cases h : t = E.neg E.one
    · rw [show liftUnit E t = E.delta by simp [liftUnit, h]]
      refine ⟨E.delta_ne_zero, ?_⟩
      rw [h, E.sigma_delta]
      apply ac _ _ (E.mul E.one (E.neg E.delta))
      rw [E.mul_comm, E.mul_comm E.one, ← E.left_distrib, E.add_comm (E.neg E.one),
        E.add_neg, mz, E.mul_comm (E.neg E.delta), E.one_mul, E.add_neg]
    · rw [show liftUnit E t = E.add E.one t by simp [liftUnit, h]]
      constructor
      · intro e
        apply h
        apply ac _ _ E.one
        rw [E.add_comm t, e, E.add_comm, E.add_neg]
      · rw [E.sigma_add, E.sigma_one, E.left_distrib, ht, E.mul_comm t, E.one_mul, E.add_comm]
  have swap (s t u v) : E.mul (E.mul s t) (E.mul u v) = E.mul (E.mul s u) (E.mul t v) := by
    rw [E.mul_assoc, ← E.mul_assoc t, E.mul_comm t u, E.mul_assoc u, ← E.mul_assoc]
  have desc (t : E.carrier) (ht : InAnisoTorus E t) (u) (hu : u ≠ E.zero) (he : E.mul t (E.sigma u) = u) :
      value A a t = a.toFun (A.art u) := by
    obtain ⟨hv, hv'⟩ := lift t ht
    unfold value
    apply cancel _ _ (a.toFun (A.art (E.sigma u)))
    rw [← prod _ _ hv (sn u hu), ← prod _ _ hu (sn u hu)]
    refine Eq.trans ?_ (norm u hu).symm
    apply base _ (nz _ _ hv (sn u hu))
    unfold InBaseField
    rw [E.sigma_mul, E.sigma_invol, E.mul_comm _ u]
    calc
      _ = E.mul (E.mul t (E.sigma u)) (E.sigma (liftUnit E t)) := by rw [he]
      _ = _ := by rw [E.mul_assoc, E.mul_comm (E.sigma u), ← E.mul_assoc, hv']
  refine ⟨desc, ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨hu, eu⟩ := lift s hs
    obtain ⟨hv, ev⟩ := lift t ht
    have hst : InAnisoTorus E (E.mul s t) := by
      have es : E.mul s (E.sigma s) = E.one := hs
      have et : E.mul t (E.sigma t) = E.one := ht
      unfold InAnisoTorus normEF
      rw [E.sigma_mul, swap, es, et, E.one_mul]
    rw [desc _ hst _ (nz _ _ hu hv) (by rw [E.sigma_mul, swap, eu, ev]), prod _ _ hu hv]
    rfl
  · rintro b ⟨z, hz⟩ t ht
    unfold value
    rw [hz, galActTorus, A.even _ (lift t ht).1]
    exact (congrArg (C.mul _) (C.mul_inv z)).trans (cz _)
