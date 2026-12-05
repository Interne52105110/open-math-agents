import OMAStatements.S_mo_325302
import Mathlib

/-!
A finite-dimensional algebra is Artinian and Noetherian, hence has a composition series of
submodules from bot to top. Each factor is simple, hence isomorphic to `A ⧸ m` for a maximal
ideal `m`. The k-dimension is additive along the series, so the dimension of `A` is the sum of
the dimensions of the factors, which we regroup by maximal ideal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_325302.main := by
  intro k A _ _ _ _
  classical
  have hArt : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hNoeth : IsNoetherian A A := isNoetherian_of_tower k inferInstance
  obtain ⟨s, hs0, hs1⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A A
  have hsimp : ∀ i : Fin s.length, ∃ I : Ideal A, I.IsMaximal ∧
      Nonempty ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ I) := fun i =>
    isSimpleModule_iff_quot_maximal.mp ((covBy_iff_quot_is_simple (s.step i).le).mp (s.step i))
  choose I hI he using hsimp
  let x : Fin s.length → MaximalSpectrum A := fun i => ⟨I i, hI i⟩
  have _ := Fintype.ofFinite (MaximalSpectrum A)
  refine ⟨Finset.univ, s, x, fun p => Finset.mem_univ p, hs0, hs1, he, ?_⟩
  have key : ∀ i : Fin s.length, Module.finrank k (s i.succ) =
      Module.finrank k (s i.castSucc) + Module.finrank k (A ⧸ (x i).asIdeal) := by
    intro i
    obtain ⟨e⟩ := he i
    have hle : s i.castSucc ≤ s i.succ := (s.step i).le
    have _ : Module.Finite k (s i.succ) :=
      Module.Finite.of_injective ((s i.succ).subtype.restrictScalars k) Subtype.val_injective
    have h1 : Module.finrank k (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)
        + Module.finrank k ((s i.castSucc).comap (s i.succ).subtype)
        = Module.finrank k (s i.succ) :=
      (((s i.castSucc).comap (s i.succ).subtype).restrictScalars k).finrank_quotient_add_finrank
    have h2 : Module.finrank k (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)
        = Module.finrank k (A ⧸ (x i).asIdeal) := (e.restrictScalars k).finrank_eq
    have h3 : Module.finrank k ((s i.castSucc).comap (s i.succ).subtype)
        = Module.finrank k (s i.castSucc) :=
      ((Submodule.comapSubtypeEquivOfLe hle).restrictScalars k).finrank_eq
    omega
  have tele : ∀ j (hj : j ≤ s.length), Module.finrank k (s ⟨j, Nat.lt_succ_of_le hj⟩) =
      ∑ i ∈ Finset.range j,
        (if h : i < s.length then Module.finrank k (A ⧸ (x ⟨i, h⟩).asIdeal) else 0) := by
    intro j hj
    induction j with
    | zero =>
      have h0 : s ⟨0, Nat.lt_succ_of_le hj⟩ = ⊥ := hs0
      rw [Finset.sum_range_zero, h0]
      exact Module.finrank_zero_of_subsingleton
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), dif_pos (by omega : j < s.length)]
      exact key ⟨j, by omega⟩
  have hlast : Module.finrank k A = ∑ i : Fin s.length, Module.finrank k (A ⧸ (x i).asIdeal) := by
    have h := tele s.length le_rfl
    have h' : s ⟨s.length, Nat.lt_succ_of_le le_rfl⟩ = ⊤ := hs1
    rw [h'] at h
    rw [← ((Submodule.topEquiv (R := A) (M := A)).restrictScalars k).finrank_eq, h,
      Finset.sum_range]
    exact Finset.sum_congr rfl (fun i _ => dif_pos i.2)
  rw [hlast, ← Finset.sum_fiberwise Finset.univ x (fun i => Module.finrank k (A ⧸ (x i).asIdeal))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hc : ∀ i ∈ Finset.univ.filter (fun i => x i = p),
      Module.finrank k (A ⧸ (x i).asIdeal) = Module.finrank k (A ⧸ p.asIdeal) :=
    fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  rfl
