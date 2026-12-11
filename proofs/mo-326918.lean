import OMAStatements.S_mo_326918
import Mathlib

/-!
Let `T` be the trivial idempotent and `aug` the augmentation of `ℤ_p[Δ]`.  For every `α` one has
`α * T = T * α = aug(α) T`, and `aug T = 1`.  If `aug e = 1` then `T` and `e - T` are orthogonal
idempotents with sum `e`, so primitivity gives `T = 0` (impossible) or `e = T` (excluded); as
`aug e` is an idempotent of the domain `ℤ_p`, we get `aug e = 0`.  The first claim follows since
the augmentation of the image of `α` is the reduction of `aug α`.  For the second, the image of a
unit of `K` is fixed by `Δ`, so any `α` acts on it as `aug α`; hence `e` kills it, while `e` fixes
every component of an element of the `ρ`-eigenspace.
-/

open OMA.S_mo_326918 in
theorem OMA.solution : type_of% @OMA.S_mo_326918.main := by
  intro p _ K E F _ _ _ _ _ _ _ _ _ _ _ _ hcop e hprim hne n
  obtain ⟨hee, -, hprim3⟩ := hprim
  have haug : ∀ (δ : F ≃ₐ[E] F) (c : ℤ_[p]),
      augHom ℤ_[p] (F ≃ₐ[E] F) (MonoidAlgebra.single δ c) = c :=
    fun δ c => (MonoidAlgebra.liftNCRingHom_single _ _ _ δ c).trans (mul_one c)
  have haugG : ∀ (g : F ≃ₐ[K] F) (c : ZMod (p ^ n)),
      augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (MonoidAlgebra.single g c) = c :=
    fun g c => (MonoidAlgebra.liftNCRingHom_single _ _ _ g c).trans (mul_one c)
  have hu := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  obtain ⟨c0, hc0, he1⟩ : ∃ c0 : ℤ_[p], ((Fintype.card (F ≃ₐ[E] F) : ℕ) : ℤ_[p]) * c0 = 1 ∧
      trivialIdem p (F ≃ₐ[E] F) hcop = ∑ δ : F ≃ₐ[E] F, MonoidAlgebra.single δ c0 :=
    ⟨((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), hu.mul_val_inv, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F),
      T = ∑ δ : F ≃ₐ[E] F, MonoidAlgebra.single δ c0 := ⟨_, rfl⟩
  rw [he1, ← hT] at hne
  have hTl : ∀ (δ : F ≃ₐ[E] F) (c : ℤ_[p]),
      MonoidAlgebra.single δ c * T = MonoidAlgebra.single 1 c * T := by
    intro δ c
    rw [hT, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft δ) _ _ (fun δ' => ?_)
    exact (MonoidAlgebra.single_mul_single _ _ _ _).trans
      ((show MonoidAlgebra.single (δ * δ') (c * c0) =
          MonoidAlgebra.single (1 * (δ * δ')) (c * c0) by rw [one_mul]).trans
        (MonoidAlgebra.single_mul_single _ _ _ _).symm)
  have hTr : ∀ (δ : F ≃ₐ[E] F) (c : ℤ_[p]),
      T * MonoidAlgebra.single δ c = MonoidAlgebra.single 1 c * T := by
    intro δ c
    rw [hT, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ (fun δ' => ?_)
    exact (MonoidAlgebra.single_mul_single _ _ _ _).trans
      ((show MonoidAlgebra.single (δ' * δ) (c0 * c) =
          MonoidAlgebra.single (1 * (δ' * δ)) (c * c0) by rw [one_mul, mul_comm c c0]).trans
        (MonoidAlgebra.single_mul_single _ _ _ _).symm)
  have hl : ∀ α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F),
      α * T = MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) α) * T := by
    intro α
    induction α using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, MonoidAlgebra.single_zero]
    | add x y hx hy => rw [add_mul, hx, hy, map_add, MonoidAlgebra.single_add, add_mul]
    | single m r => rw [haug, hTl]
  have hr : ∀ α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F),
      T * α = MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) α) * T := by
    intro α
    induction α using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, MonoidAlgebra.single_zero, mul_zero, zero_mul]
    | add x y hx hy => rw [mul_add, hx, hy, map_add, MonoidAlgebra.single_add, add_mul]
    | single m r => rw [haug, hTr]
  have haugT : augHom ℤ_[p] (F ≃ₐ[E] F) T = 1 := by
    rw [hT, map_sum, Finset.sum_congr rfl (fun δ _ => haug δ c0), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hc0]
  have hTT : T * T = T := by
    rw [hl T, haugT, ← MonoidAlgebra.one_def, one_mul]
  have hc : augHom ℤ_[p] (F ≃ₐ[E] F) e = 0 := by
    have hcc : augHom ℤ_[p] (F ≃ₐ[E] F) e * augHom ℤ_[p] (F ≃ₐ[E] F) e =
        augHom ℤ_[p] (F ≃ₐ[E] F) e := by rw [← map_mul, hee]
    have h3 : augHom ℤ_[p] (F ≃ₐ[E] F) e * (augHom ℤ_[p] (F ≃ₐ[E] F) e - 1) = 0 := by
      linear_combination hcc
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact h0
    · exfalso
      have hc1 : augHom ℤ_[p] (F ≃ₐ[E] F) e = 1 := sub_eq_zero.mp h0
      have eT : e * T = T := by rw [hl e, hc1, ← MonoidAlgebra.one_def, one_mul]
      have Te : T * e = T := by rw [hr e, hc1, ← MonoidAlgebra.one_def, one_mul]
      have hb : (e - T) * (e - T) = e - T := by
        rw [mul_sub, sub_mul, sub_mul, hee, Te, eT, hTT, sub_self, sub_zero]
      have hab : T * (e - T) = 0 := by rw [mul_sub, Te, hTT, sub_self]
      rcases hprim3 T (e - T) hTT hb hab (by abel) with hT0 | hT0
      · have h5 := haugT
        rw [hT0, map_zero] at h5
        exact zero_ne_one h5
      · exact hne (sub_eq_zero.mp hT0)
  -- first claim
  have hφ : ∀ (δ : F ≃ₐ[E] F) (c : ℤ_[p]),
      padicToZModGroupHom K E F p n (MonoidAlgebra.single δ c) =
        MonoidAlgebra.single (δ.restrictScalars K) (PadicInt.toZModPow n c) := by
    intro δ c
    have h1 : padicToZModGroupHom K E F p n (MonoidAlgebra.single δ c) =
        MonoidAlgebra.single (1 : F ≃ₐ[K] F) (PadicInt.toZModPow n c) *
          MonoidAlgebra.single (δ.restrictScalars K) (1 : ZMod (p ^ n)) :=
      MonoidAlgebra.liftNCRingHom_single _ _ _ δ c
    rw [h1, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hall : ∀ α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F),
      augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (padicToZModGroupHom K E F p n α) =
        PadicInt.toZModPow n (augHom ℤ_[p] (F ≃ₐ[E] F) α) := by
    intro α
    induction α using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single m r => rw [hφ, haugG, haug]
  -- the action on fixed elements
  have hsingle : ∀ (k : ℕ) (δ : F ≃ₐ[E] F) (c : ℤ_[p]) (y : UnitModPow F p k),
      actModPow E F p k (MonoidAlgebra.single δ c) y =
        (PadicInt.toZModPow k c).val • (galActModPow E F p k δ y) := by
    intro k δ c y
    unfold OMA.S_mo_326918.actModPow
    rw [MonoidAlgebra.liftNCRingHom_single]
    rfl
  have hzero : ∀ (k : ℕ) (x : UnitModPow F p k), (∀ δ, galActModPow E F p k δ x = x) →
      actModPow E F p k e x = 0 := by
    intro k x hx
    have hfixed : ∀ α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F), actModPow E F p k α x =
        actModPow E F p k (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) α)) x := by
      intro α
      induction α using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero (augHom ℤ_[p] (F ≃ₐ[E] F)), MonoidAlgebra.single_zero]
      | add a b ha hb =>
        rw [map_add (augHom ℤ_[p] (F ≃ₐ[E] F)), MonoidAlgebra.single_add, map_add, map_add]
        show actModPow E F p k a x + actModPow E F p k b x =
          actModPow E F p k (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) a)) x +
            actModPow E F p k (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) b)) x
        rw [ha, hb]
      | single m r => rw [haug, hsingle, hsingle, hx m, hx 1]
    have h0 : actModPow E F p k (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) e)) = 0 := by
      rw [hc, MonoidAlgebra.single_zero, map_zero]
    exact (hfixed e).trans (DFunLike.congr_fun h0 x)
  have hδ : ∀ (δ : F ≃ₐ[E] F) (k : K), δ (algebraMap K F k) = algebraMap K F k := by
    intro δ k
    rw [IsScalarTower.algebraMap_apply K E F]
    exact δ.commutes _
  have hfix : ∀ (k : ℕ) (u : UnitAdd K) (δ : F ≃ₐ[E] F),
      galActModPow E F p k δ (mapOKModPow K F p k u) = mapOKModPow K F p k u := by
    intro k u δ
    have hg : galActUnit E F δ (inclUnits K F u) = inclUnits K F u := by
      apply Units.ext
      apply NumberField.RingOfIntegers.ext
      exact hδ δ (((Additive.toMul u : (NumberField.RingOfIntegers K)ˣ) :
        NumberField.RingOfIntegers K) : K)
    exact congrArg (fun v => (QuotientAddGroup.mk v : UnitModPow F p k)) hg
  refine ⟨?_, ?_⟩
  · intro y
    rw [RingHom.mem_ker, map_mul, hall e, hc, map_zero, zero_mul]
  · intro W hW
    refine ⟨?_, ?_⟩
    · intro u v
      refine QuotientAddGroup.induction_on v ?_
      intro w huv
      have hw : actPadic E F p e w.1 = w.1 := hW w.2
      have hwn : actModPow E F p n e (w.1.val n) = w.1.val n :=
        congrArg (fun z => PadicUnits.val z n) hw
      have huv' : mapOKModPow K F p n u = w.1.val n := huv
      rw [← huv'] at hwn
      exact hwn.symm.trans (hzero n _ (hfix n u))
    · intro u w hwW huw
      have hw : actPadic E F p e w = w := hW hwW
      have hz : ∀ m, w.val m = 0 := by
        intro m
        have h1 : mapOKModPow K F p m u = w.val m := congrArg (fun z => PadicUnits.val z m) huw
        have h2 : actModPow E F p m e (w.val m) = w.val m :=
          congrArg (fun z => PadicUnits.val z m) hw
        rw [← h1] at h2
        rw [← h1]
        exact h2.symm.trans (hzero m _ (hfix m u))
      clear hw huw hwW
      obtain ⟨val, compat⟩ := w
      have hval : val = fun _ => 0 := funext hz
      subst hval
      rfl
