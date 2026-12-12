import OMAStatements.S_mo_371724
import Mathlib

/-!
Parts 1-3 and the first two claims of part 4 are direct computations (evaluating dual
vectors pointwise; nondegeneracy uses that the dual of a vector space separates points).
For the nonexistence claim, a K-linear bijection K[x]/(x³) ≅ B ⊕ D(B) gives a linear
equivalence K³ ≃ B × D(B); then B is finite dimensional and 3 = 2 · dim B, impossible.
Part 5: the form equals twice an integer.
-/

open OMA.S_mo_371724 in
theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ B _ _
    have hL : ∀ (a : B) (q : Module.Dual K B) (x : B), dualLeftAct a q x = q (x * a) :=
      fun _ _ _ => rfl
    have hR : ∀ (q : Module.Dual K B) (a x : B), dualRightAct q a x = q (a * x) :=
      fun _ _ _ => rfl
    refine ⟨?_, fun u => ⟨?_, ?_⟩, fun q q' => ?_⟩
    · rintro ⟨a, q⟩ ⟨a', q'⟩ ⟨a'', q''⟩
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨mul_assoc a a' a'', LinearMap.ext fun x => ?_⟩
      simp only [LinearMap.add_apply, hL, hR, mul_assoc]
      abel
    · obtain ⟨a, q⟩ := u
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨one_mul a, LinearMap.ext fun x => ?_⟩
      simp only [LinearMap.add_apply, hL, hR, mul_one, LinearMap.zero_apply, add_zero]
    · obtain ⟨a, q⟩ := u
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨mul_one a, LinearMap.ext fun x => ?_⟩
      simp only [LinearMap.add_apply, hL, hR, one_mul, LinearMap.zero_apply, zero_add]
    · simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨mul_zero 0, LinearMap.ext fun x => ?_⟩
      simp only [LinearMap.add_apply, hL, hR, mul_zero, zero_mul, map_zero,
        LinearMap.zero_apply, add_zero]
  · intro K _ B _ _
    have hL : ∀ (a : B) (q : Module.Dual K B) (x : B), dualLeftAct a q x = q (x * a) :=
      fun _ _ _ => rfl
    have hR : ∀ (q : Module.Dual K B) (a x : B), dualRightAct q a x = q (a * x) :=
      fun _ _ _ => rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨a, q⟩ ⟨a', q'⟩
      simp only [trivExtTrace, trivExtMul, LinearMap.add_apply, hL, hR, one_mul, mul_one]
      exact add_comm _ _
    · rintro ⟨a, q⟩ h
      have hq : q = 0 := by
        refine LinearMap.ext fun x => ?_
        have := h ⟨x, 0⟩
        simpa [trivExtTrace, trivExtMul, hL, hR] using this
      have ha : a = 0 := (Module.forall_dual_apply_eq_zero_iff K a).mp fun f => by
        have := h ⟨0, f⟩
        simpa [trivExtTrace, trivExtMul, hL, hR] using this
      subst ha hq
      rfl
  · intro K _
    refine ⟨fun x => ⟨x.a0, x.a1 • LinearMap.id⟩, fun y => ⟨y.fst, y.snd 1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
    · rintro ⟨a, q⟩
      simp only [TrivExt.mk.injEq, true_and]
      refine LinearMap.ext fun x => ?_
      have hx : q x = x * q 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [hx, mul_comm]
    · rintro ⟨a0, a1⟩ ⟨b0, b1⟩
      simp only [dualNumMul, trivExtMul, TrivExt.mk.injEq, true_and]
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      show (a0 * b1 + a1 * b0) * x = b1 * (x * a0) + a1 * (b0 * x)
      ring
    · rintro c ⟨a0, a1⟩
      simp only [mul_smul]
    · rintro ⟨a0, a1⟩ ⟨b0, b1⟩
      simp only [add_smul]
  · intro K _
    refine ⟨fun u v => ?_, fun u hu => ?_, fun B _ _ f g => ?_⟩
    · simp only [truncPoly3Mul]
      ring
    · obtain ⟨u0, u1, u2⟩ := u
      have h1 : u0 * 1 + u1 * 0 + u2 * 0 = 0 := hu ⟨0, 0, 1⟩
      have h2 : u0 * 0 + u1 * 1 + u2 * 0 = 0 := hu ⟨0, 1, 0⟩
      have h3 : u0 * 0 + u1 * 0 + u2 * 1 = 0 := hu ⟨1, 0, 0⟩
      have e0 : u0 = 0 := by linear_combination h1
      have e1 : u1 = 0 := by linear_combination h2
      have e2 : u2 = 0 := by linear_combination h3
      subst e0 e1 e2
      rfl
    · rintro ⟨hgf, hfg, hadd, hsmul⟩
      have ext : ∀ s t : TrivExt K B, s.fst = t.fst → s.snd = t.snd → s = t := by
        rintro ⟨a, q⟩ ⟨b, r⟩ h1 h2
        dsimp only at h1 h2
        subst h1 h2
        rfl
      let F : (Fin 3 → K) →ₗ[K] B × Module.Dual K B :=
        { toFun := fun v => ((f ⟨v 0, v 1, v 2⟩).fst, (f ⟨v 0, v 1, v 2⟩).snd)
          map_add' := fun v w => by
            have := hadd ⟨v 0, v 1, v 2⟩ ⟨w 0, w 1, w 2⟩
            dsimp only at this
            simp only [Pi.add_apply]
            rw [this]
            rfl
          map_smul' := fun c v => by
            have := hsmul c ⟨v 0, v 1, v 2⟩
            dsimp only at this
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [this]
            rfl }
      have hinj : Function.Injective F := by
        intro v w h
        have h1 : f ⟨v 0, v 1, v 2⟩ = f ⟨w 0, w 1, w 2⟩ :=
          ext (f ⟨v 0, v 1, v 2⟩) (f ⟨w 0, w 1, w 2⟩) (congrArg Prod.fst h) (congrArg Prod.snd h)
        have h2 := congrArg g h1
        rw [hgf, hgf] at h2
        simp only [TruncPoly3.mk.injEq] at h2
        obtain ⟨e0, e1, e2⟩ := h2
        funext i
        fin_cases i
        exacts [e0, e1, e2]
      have hsurj : Function.Surjective F := by
        rintro ⟨b, q⟩
        refine ⟨![(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2], ?_⟩
        have h : f ⟨(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2⟩ = ⟨b, q⟩ := hfg ⟨b, q⟩
        show ((f ⟨(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2⟩).fst,
          (f ⟨(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2⟩).snd) = (b, q)
        rw [h]
      have e : (Fin 3 → K) ≃ₗ[K] B × Module.Dual K B := LinearEquiv.ofBijective F ⟨hinj, hsurj⟩
      have : FiniteDimensional K (B × Module.Dual K B) := LinearEquiv.finiteDimensional e
      have : FiniteDimensional K B :=
        Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B)) LinearMap.fst_surjective
      have h3 := e.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_prod, Subspace.dual_finrank_eq] at h3
      omega
  · intro r C v
    have h2 : (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) = ∑ i, ∑ j, v i * C i j * v j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
        2 * ∑ i, ∑ j, v i * C i j * v j := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, h2]
      ring
    refine ⟨⟨∑ i, ∑ j, v i * C i j * v j, by rw [h, two_mul]⟩, ?_⟩
    rw [h]
    omega
