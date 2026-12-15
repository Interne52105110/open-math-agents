import OMAStatements.S_mo_270846
import Mathlib

/-!
The nonzero Euler number forces the first map to be onto.
Split the projection to the free group and identify its kernel
by descending the integer map modulo the absolute Euler number.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270846.main := by
  classical
  intro g hg H0 H1 H2 H3 K0 K1 _ _ _ _ _ _ i1 d1 i2 p2 hi hd he hk hp hs
  rintro ⟨e0⟩ ⟨e3⟩ ⟨k0⟩ ⟨k1⟩
  let F := Fin (2 * g) → ℤ
  let n := 2 * g - 2
  have hn : (n : ℤ) = -(2 - 2 * (g : ℤ)) := by unfold n; omega
  have hi' : Function.Surjective i1 := by
    intro x
    apply (hd x).mp
    exact (mul_eq_zero.mp ((he (d1 x)).mpr ⟨x, rfl⟩)).resolve_left (by omega)
  let e1 := (AddEquiv.ofBijective i1 ⟨hi, hi'⟩).symm
  have hz : i2 (n : ℤ) = 0 := (hk _).mpr ⟨-1, by rw [hn, mul_neg_one]⟩
  let j := ZMod.lift n ⟨i2, hz⟩
  have hj (m : ℤ) : j (m : ZMod n) = i2 m := ZMod.lift_coe _ _ _
  have pj (z : ZMod n) : p2 (j z) = 0 := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    exact (hp _).mpr ⟨m, (hj m).symm⟩
  have inj : Function.Injective j := by
    intro a b hab
    apply sub_eq_zero.mp
    have h : j (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (a - b)
    rw [← hm, hj] at h
    obtain ⟨t, ht⟩ := (hk m).mp h
    rw [← hm, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-t, by rw [hn, neg_mul_neg, ht]⟩
  let p : H2 →ₗ[ℤ] F := p2.toIntLinearMap
  obtain ⟨s, hsec⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have ps (x : F) : p2 (s x) = x := DFunLike.congr_fun hsec x
  let f : F × ZMod n →+ H2 :=
    { toFun := fun x => s x.1 + j x.2
      map_zero' := by simp
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ (h : s x + j a = s y + j b)
      have hxy := congrArg p2 h
      rw [map_add, map_add, ps, ps, pj, pj, add_zero, add_zero] at hxy
      subst y
      exact Prod.ext rfl (inj (add_left_cancel h))
    · intro x
      obtain ⟨m, hm⟩ := (hp (x - s (p2 x))).mp (by rw [map_sub, ps, sub_self])
      refine ⟨(p2 x, (m : ZMod n)), ?_⟩
      change s (p2 x) + j (m : ZMod n) = x
      rw [hj, hm, add_sub_cancel]
  let e2 := (AddEquiv.ofBijective f bij).symm
  let e : (Fin (2 * g + 1) → ℤ) ≃+ ℤ × F :=
    ((LinearEquiv.piCongrLeft ℤ (fun _ => ℤ) (finSuccEquiv (2 * g))).trans
      (LinearEquiv.piOptionEquivProd ℤ)).toAddEquiv
  exact ⟨⟨e1⟩, ⟨e2⟩,
    ⟨k0.trans ((e0.prodCongr e2).trans (AddEquiv.prodAssoc.symm.trans
      (e.symm.prodCongr (AddEquiv.refl _))))⟩,
    ⟨k1.trans ((e1.prodCongr e3).trans (AddEquiv.prodComm.trans e.symm))⟩⟩
