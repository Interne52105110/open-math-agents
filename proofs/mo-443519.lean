import OMAStatements.S_mo_443519
import Mathlib

/-!
Part 1: the differential is constant on classes because u = (u - v) + v, so it descends
to the quotient by Quot.lift. Part 2 is linear arithmetic. Parts 3 and 4 are direct
computations from the field axioms (a * 0 = 0, (-a) * (-b) = a * b, and 2 is invertible).
-/

open OMA.S_mo_443519 in
theorem OMA.solution : type_of% @OMA.S_mo_443519.main := by
  have az : ∀ (F : FieldCharNe2) (a : F.K), F.add a F.zero = a := by
    intro F a
    rw [F.add_comm, F.zero_add]
  have mo : ∀ (F : FieldCharNe2) (a : F.K), F.mul a F.one = a := by
    intro F a
    rw [F.mul_comm, F.one_mul]
  have hcancel : ∀ (F : FieldCharNe2) (a b c : F.K), F.add a b = F.add a c → b = c := by
    intro F a b c h
    have h2 := congrArg (F.add (F.neg a)) h
    rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add,
      F.zero_add] at h2
    exact h2
  have mz : ∀ (F : FieldCharNe2) (a : F.K), F.mul a F.zero = F.zero := by
    intro F a
    have h1 := F.left_distrib a F.zero F.zero
    rw [F.zero_add] at h1
    exact hcancel F (F.mul a F.zero) _ _ (h1.symm.trans (az F _).symm)
  have zm : ∀ (F : FieldCharNe2) (a : F.K), F.mul F.zero a = F.zero := by
    intro F a
    rw [F.mul_comm, mz]
  have negzero : ∀ (F : FieldCharNe2), F.neg F.zero = F.zero := by
    intro F
    have h := F.add_neg F.zero
    rw [F.zero_add] at h
    exact h
  have hnm : ∀ (F : FieldCharNe2) (a b : F.K), F.mul b (F.neg a) = F.neg (F.mul b a) := by
    intro F a b
    have h1 := F.left_distrib b a (F.neg a)
    rw [F.add_neg, mz] at h1
    exact hcancel F (F.mul b a) _ _ (h1.symm.trans (F.add_neg _).symm)
  have negneg : ∀ (F : FieldCharNe2) (x : F.K), F.neg (F.neg x) = x := by
    intro F x
    exact hcancel F (F.neg x) _ _
      ((F.add_neg (F.neg x)).trans ((F.add_comm (F.neg x) x).trans (F.add_neg x)).symm)
  have hnn : ∀ (F : FieldCharNe2) (a b : F.K), F.mul (F.neg a) (F.neg b) = F.mul a b := by
    intro F a b
    rw [hnm, F.mul_comm, hnm, negneg, F.mul_comm]
  have htwo : ∀ (F : FieldCharNe2) (a : F.K),
      F.mul F.half (F.mul (F.mul (F.add F.one F.one) F.one) a) = a := by
    intro F a
    rw [mo, ← F.mul_assoc, F.mul_comm F.half, F.two_mul_half, F.one_mul]
  have hth : ∀ (F : FieldCharNe2) (x : F.K),
      F.mul (F.mul (F.add F.one F.one) F.one) (F.mul F.half x) = x := by
    intro F x
    rw [mo, ← F.mul_assoc, F.two_mul_half, F.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    have hk : ∀ u v : D.TX, OrbitRel D u v → D.dPhi u = D.dPhi v := by
      intro u v h
      have hu : D.addX (D.addX u (D.negX v)) v = u := by
        rw [D.addX_assoc, D.addX_comm (D.negX v) v, D.addX_neg, D.addX_comm, D.zero_addX]
      have h2 := D.dPhi_add (D.addX u (D.negX v)) v
      rw [hu, D.dPhi_orbit_zero _ h, D.zero_addW] at h2
      exact h2
    refine ⟨Quot.lift D.dPhi hk, fun u => rfl, ?_, ?_, ?_⟩
    · intro bar' h
      funext x
      exact Quot.ind (r := OrbitRel D)
        (β := fun x : Quot (OrbitRel D) => bar' x = Quot.lift D.dPhi hk x) (fun u => h u) x
    · intro hker x y
      refine Quot.ind (r := OrbitRel D)
        (β := fun x : Quot (OrbitRel D) =>
          Quot.lift D.dPhi hk x = Quot.lift D.dPhi hk y → x = y) (fun u => ?_) x
      refine Quot.ind (r := OrbitRel D)
        (β := fun y : Quot (OrbitRel D) =>
          Quot.lift D.dPhi hk (Quot.mk (OrbitRel D) u) = Quot.lift D.dPhi hk y →
            Quot.mk (OrbitRel D) u = y) (fun v => ?_) y
      intro hxy
      have hxy' : D.dPhi u = D.dPhi v := hxy
      apply Quot.sound
      show D.inOrbit (D.addX u (D.negX v))
      apply hker
      rw [D.dPhi_add, D.dPhi_neg, hxy', D.addW_neg]
    · intro hs w
      obtain ⟨u, hu⟩ := hs w
      exact ⟨Quot.mk _ u, hu⟩
  · intro dimX dimO dimKer rankD dimW dimTW h1 h2 h3 h4
    exact ⟨by omega, by omega, ⟨fun h => by omega, fun h => by omega⟩,
      fun h => ⟨by omega, by omega⟩⟩
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      simp only [phiA2, hnn]
    · intro p
      have e : F.mul (F.mul p.1 p.1) (F.mul p.2 p.2) = F.mul (F.mul p.1 p.2) (F.mul p.1 p.2) := by
        rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc p.1 p.2 p.2, ← F.mul_assoc p.2 p.1 p.2,
          F.mul_comm p.1 p.2]
      show F.add (F.mul (F.mul p.1 p.1) (F.mul p.2 p.2))
        (F.neg (F.mul (F.mul p.1 p.2) (F.mul p.1 p.2))) = F.zero
      rw [e, F.add_neg]
    · intro dp
      simp only [dPhiA2, mz, zm, F.zero_add]
    · intro dq
      simp only [dConeEq, mz, zm, F.zero_add, negzero]
    · intro dp
      simp only [dConeEq, phiA2, dPhiA2, mz, zm, F.zero_add, negzero]
    · intro dp₁ dp₂ h
      simp only [dPhiA2, Prod.mk.injEq, zm, F.zero_add, F.one_mul] at h
      obtain ⟨h1, h2, _⟩ := h
      have e1 : dp₁.1 = dp₂.1 :=
        (htwo F dp₁.1).symm.trans ((congrArg (F.mul F.half) h1).trans (htwo F dp₂.1))
      exact Prod.ext e1 h2
    · intro dq h
      simp only [dConeEq, phiA2, mz, zm, F.zero_add, negzero, F.one_mul, az] at h
      refine ⟨(F.mul F.half dq.1, dq.2.1), ?_⟩
      simp only [dPhiA2, zm, mz, F.zero_add, F.one_mul, hth]
      exact Prod.ext rfl (Prod.ext rfl h.symm)
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp only [phiA1, hnn]
    · intro du
      simp only [dPhiA1, mz, zm]
    · intro h
      obtain ⟨du, hdu⟩ := h F.one
      simp only [dPhiA1, mz, zm] at hdu
      exact F.one_ne_zero hdu.symm
    · intro a b h
      simp only [dPhiA1] at h
      exact (htwo F a).symm.trans ((congrArg (F.mul F.half) h).trans (htwo F b))
    · intro w
      exact ⟨F.mul F.half w, by simp only [dPhiA1, hth]⟩
