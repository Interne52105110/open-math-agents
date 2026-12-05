import OMAStatements.S_mo_337443
import Mathlib

/-!
The statement is false because the surjection is only a ring homomorphism, not an
`A`-algebra map. Take `A = ℚ⟦t⟧`, `n = m = 1`, and let `F` be the ring automorphism of
`A⟦X⟧ = ℚ⟦t, X⟧` that swaps `t` and `X`. If `e` were an `A`-algebra automorphism with
`F (e X) = X = F (C t)`, injectivity of `F` would give `e X = C t = e (C t)`, so `X = C t`,
which is false (compare the coefficients of `X`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337443.main) := by
  intro h
  have hc : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℚ)) (PowerSeries ℚ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let ρ : MvPowerSeries (Fin 1) (PowerSeries ℚ) ≃+* MvPowerSeries PUnit.{1} (PowerSeries ℚ) :=
    RingEquivClass.toRingEquiv
      (MvPowerSeries.renameEquiv (PowerSeries ℚ) (Equiv.equivPUnit.{1, 1} (Fin 1)))
  let τ := MvPowerSeries.optionEquivLeft Unit ℚ
  let sw : MvPowerSeries (Option Unit) ℚ ≃ₐ[ℚ] MvPowerSeries (Option Unit) ℚ :=
    MvPowerSeries.renameEquiv ℚ (Equiv.swap none (some ()))
  let F : MvPowerSeries (Fin 1) (PowerSeries ℚ) ≃+* MvPowerSeries (Fin 1) (PowerSeries ℚ) :=
    ρ.trans ((τ.symm.trans (sw.trans τ)).toRingEquiv.trans ρ.symm)
  have e1 : ρ (MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ)) =
      PowerSeries.C (MvPowerSeries.X () : MvPowerSeries Unit ℚ) :=
    MvPowerSeries.rename_C ..
  have e2 : τ.symm (PowerSeries.C (MvPowerSeries.X () : MvPowerSeries Unit ℚ)) =
      MvPowerSeries.X (some ()) :=
    (AlgEquiv.symm_apply_eq _).mpr (MvPowerSeries.optionEquivLeft_X_some ()).symm
  have e3 : sw (MvPowerSeries.X (some ())) = MvPowerSeries.X none := by
    simp [sw]
  have e4 : τ (MvPowerSeries.X none) = PowerSeries.X := MvPowerSeries.optionEquivLeft_X_none
  have e5 : ρ.symm (PowerSeries.X : PowerSeries (PowerSeries ℚ)) = MvPowerSeries.X 0 :=
    (RingEquiv.symm_apply_eq _).mpr
      (MvPowerSeries.rename_X (R := PowerSeries ℚ) (Equiv.equivPUnit.{1, 1} (Fin 1)) 0).symm
  have h2 : F (MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ)) = MvPowerSeries.X 0 :=
    (congrArg (fun z => ρ.symm (τ (sw (τ.symm z)))) e1).trans
      ((congrArg (fun z => ρ.symm (τ (sw z))) e2).trans
        ((congrArg (fun z => ρ.symm (τ z)) e3).trans ((congrArg (fun z => ρ.symm z) e4).trans e5)))
  obtain ⟨e, he⟩ := h (PowerSeries ℚ) 1 1 F.toRingHom F.surjective
  have h1 : F (e (MvPowerSeries.X 0)) = MvPowerSeries.X 0 :=
    (he 0).trans (dif_pos (show ((0 : Fin 1) : ℕ) < 1 by decide))
  have h3 : e (MvPowerSeries.X 0) = MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ) :=
    F.injective (h1.trans h2.symm)
  have h4 : e (MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ)) =
      MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ) :=
    e.commutes PowerSeries.X
  have h5 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) (PowerSeries ℚ)) =
      MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ) :=
    e.injective (h3.trans h4.symm)
  have h6 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)) h5
  rw [MvPowerSeries.coeff_X, if_pos rfl, MvPowerSeries.coeff_C,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)] at h6
  exact one_ne_zero h6
