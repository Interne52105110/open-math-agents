import OMAStatements.S_mo_235107
import Mathlib

/-!
At each stalk the module is free of rank one, so the endomorphism is multiplication by one
element `a` of the local ring (read through the trivialisation). Its `n`-th power is
multiplication by `a ^ n`, so nilpotence gives `a ^ n = 0`, hence `a = 0` because the ring is
reduced. Thus every germ vanishes and injectivity of `germ` gives `u = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n _ hu
  apply hinj
  rw [h0]
  funext p
  obtain ⟨a, ha⟩ : ∃ a : R p, a = line p (germ u p ((line p).symm 1)) := ⟨_, rfl⟩
  have key : ∀ m : M p, line p (germ u p m) = line p m * a := by
    intro m
    have hm : line p m • (line p).symm 1 = m := by
      apply (line p).injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rw [ha, ← smul_eq_mul, ← map_smul, ← map_smul, hm]
  have hpow : ∀ (k : ℕ) (m : M p), line p ((germ u p ^ k) m) = line p m * a ^ k := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, pow_zero, Module.End.one_apply, mul_one]
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, key m]
      ring
  have ha0 : a = 0 := by
    have h1 := hpow n ((line p).symm 1)
    have h2 : line p ((germ u p ^ n) ((line p).symm 1)) = 0 := by
      rw [hu p]
      exact map_zero _
    rw [h2, LinearEquiv.apply_symm_apply, one_mul] at h1
    exact IsNilpotent.eq_zero ⟨n, h1.symm⟩
  ext m
  apply (line p).injective
  rw [key m, ha0, mul_zero]
  exact (map_zero _).symm
