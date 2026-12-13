import OMAStatements.S_mo_250781
import Mathlib

/-!
Reversal gives an inverse on every state space map. The cylinder makes the product
of two dimensions one. Evaluate endomorphisms on the unit vector to compute scalars.
-/

open OMA.S_mo_250781 in
theorem OMA.solution : type_of% @OMA.S_mo_250781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k _ O H i c r t e v ev Z _ _ u m F ⟨hi,hc⟩ ⟨hl,hr⟩
    have bij {X Y : O} (f : H X Y) : Function.Bijective (F f) := by
      have l := hl f
      have g := hr f
      rw [hc, hi] at l g
      have lv : Function.LeftInverse (F (r f)) (F f) := fun x => DFunLike.congr_fun l x
      have rv : Function.RightInverse (F (r f)) (F f) := fun y => DFunLike.congr_fun g y
      exact ⟨lv.injective, rv.surjective⟩
    let p := partitionScalar k H e Z u F
    have pid : p (i e) = 1 := by simp [p, partitionScalar, hi]
    have pm (a b : H e e) : p (c a b) = p a * p b := by
      have eq : F a (u.symm 1) = p a • u.symm 1 := by
        apply u.injective
        rw [map_smul, u.apply_symm_apply, smul_eq_mul, mul_one]
        rfl
      change u (F (c a b) (u.symm 1)) = _
      have hab : F (c a b) = (F b).comp (F a) := hc a b
      rw [hab, LinearMap.comp_apply, eq, map_smul, map_smul]
      exact (smul_eq_mul (p a) (p b))
    refine ⟨@bij, ?_, ?_, pid, pm, ?_⟩
    · intro X
      have h := (((m X (v X)).symm.trans
        (LinearEquiv.ofBijective _ (bij (ev X)))).trans u).finrank_eq
      rw [Module.finrank_tensorProduct, Module.finrank_self] at h
      exact Nat.eq_one_of_dvd_one ⟨_, h.symm⟩
    · rintro X ⟨f⟩
      exact ⟨(LinearEquiv.ofBijective _ (bij f)).symm.trans u⟩
    · intro w
      have h : p (r w) * p w = 1 := by
        rw [← pm]
        change u (F (c (r w) w) (u.symm 1)) = 1
        have hw : F (c (r w) w) = LinearMap.id := (hr w).trans (hi e)
        rw [hw, LinearMap.id_apply, u.apply_symm_apply]
      exact ⟨⟨⟨p w, p (r w), (mul_comm _ _).trans h, h⟩, rfl⟩, h⟩
  · rintro k A _ _ _ ε ⟨h,ho⟩
    have l (a : A) : algebraMap k A (ε a) = a := by
      rw [Algebra.algebraMap_eq_smul_one, h]
    have r (c : k) : ε (algebraMap k A c) = c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ho, smul_eq_mul, mul_one]
    refine ⟨?_, ⟨AlgEquiv.ofBijective (Algebra.ofId k A)
      ⟨(show Function.LeftInverse ε (algebraMap k A) from r).injective,
        (show Function.RightInverse ε (algebraMap k A) from l).surjective⟩⟩,
      l, r⟩
    intro a ha
    specialize ha 1
    rw [mul_one] at ha
    simpa [ha] using (h a).symm
  · intro k _ _
    constructor
    · rintro ⟨x,y⟩ h
      have a := h (1,0)
      have b := h (0,1)
      simp [twoPointCounit] at a b
      exact Prod.ext a b
    · rintro ⟨ε,h,_⟩
      have a := congrArg Prod.fst (h (1,0))
      have b := congrArg Prod.snd (h (1,0))
      simp at a b
      exact one_ne_zero (a.symm.trans b)
  · intro k _
    exact ⟨fun a h => by simpa using h 1, fun a => mul_one a, rfl⟩
