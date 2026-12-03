import OMAStatements.S_mo_311727
import Mathlib

/-!
One-dimensional counterexample: V is the Euclidean line, the plane is the identity, B is the unit
segment and E is the countable set of decimal points of B. Every grid point of B lies in E, so the
grid mass is constantly 1, while E is countable and hence has Lebesgue measure zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311727.main := by
  classical
  let V := EuclideanSpace ℝ (Fin 1)
  let coords : V ≃ₗ[ℝ] (Fin 1 → ℝ) := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv
  let v1 : V := coords.symm (fun _ => 1)
  have hv1 : coords v1 = fun _ => 1 := coords.apply_symm_apply _
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  let Bs : Set V := convexHull ℝ ({0, v1} : Set V)
  have hB : ∀ x : V, x ∈ Bs ↔ 0 ≤ coords x 0 ∧ coords x 0 ≤ 1 := by
    intro x
    show x ∈ convexHull ℝ ({0, v1} : Set V) ↔ _
    rw [convexHull_pair]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have : coords (a • (0:V) + b • v1) 0 = b := by
        simp [hv1]
      rw [this]
      exact ⟨hb, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨1 - coords x 0, coords x 0, by linarith, h1, by ring, ?_⟩
      apply coords.injective
      funext i
      rw [h0 i]
      simp [hv1]
  have hG : ∀ r (x : V), x ∈ OMA.S_mo_311727.decimalGrid coords r ↔
      ∃ a : ℤ, coords x 0 = (a:ℝ) / 10 ^ r := by
    intro r x
    constructor
    · intro h
      exact h 0
    · intro h i
      rw [h0 i]
      exact h
  have hg0 : ∀ r, (0:V) ∈ OMA.S_mo_311727.decimalGrid coords r := fun r =>
    (hG r 0).2 ⟨0, by simp⟩
  have hg1 : ∀ r, v1 ∈ OMA.S_mo_311727.decimalGrid coords r := fun r =>
    (hG r v1).2 ⟨10 ^ r, by
      rw [hv1, Int.cast_pow, Int.cast_ofNat, div_self (pow_ne_zero _ (by norm_num))]⟩
  have hmem0 : ∀ r, (0:V) ∈ OMA.S_mo_311727.decimalGrid coords r ∩ Bs := fun r =>
    ⟨hg0 r, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
  have hfin : ∀ r, (OMA.S_mo_311727.decimalGrid coords r ∩ Bs).Finite := by
    intro r
    apply ((Set.finite_Icc (0:ℤ) (10 ^ r)).image (fun a : ℤ => ((a:ℝ) / 10 ^ r) • v1)).subset
    rintro x ⟨hx, hxB⟩
    obtain ⟨a, ha⟩ := (hG r x).1 hx
    obtain ⟨h1, h2⟩ := (hB x).1 hxB
    have hp : (0:ℝ) < 10 ^ r := by positivity
    rw [ha] at h1 h2
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · have : (0:ℝ) ≤ a := by
        have := mul_nonneg h1 hp.le
        rwa [div_mul_cancel₀ _ hp.ne'] at this
      exact_mod_cast this
    · have : (a:ℝ) ≤ 10 ^ r := by
        rwa [div_le_one hp] at h2
      exact_mod_cast this
    · show (((a:ℝ) / 10 ^ r) • v1) = x
      apply coords.injective
      funext i
      rw [h0 i]
      simp [hv1, ha]
  let E : Set V := Bs ∩ ⋃ r, OMA.S_mo_311727.decimalGrid coords r
  have hEc : E.Countable := by
    apply (Set.countable_iUnion fun r => (hfin r).countable).mono
    rintro x ⟨hxB, hx⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨r, hr, hxB⟩
  have hmass : ∀ r, OMA.S_mo_311727.gridMass coords Bs E r = 1 := by
    intro r
    have heq : OMA.S_mo_311727.decimalGrid coords r ∩ E =
        OMA.S_mo_311727.decimalGrid coords r ∩ Bs := by
      ext x
      constructor
      · rintro ⟨hx, hxB, -⟩
        exact ⟨hx, hxB⟩
      · rintro ⟨hx, hxB⟩
        exact ⟨hx, hxB, Set.mem_iUnion.2 ⟨r, hx⟩⟩
    have hne : (OMA.S_mo_311727.decimalGrid coords r ∩ Bs).ncard ≠ 0 :=
      Set.ncard_ne_zero_of_mem (hmem0 r) (hfin r)
    unfold OMA.S_mo_311727.gridMass
    rw [heq]
    exact div_self (Nat.cast_ne_zero.2 hne)
  have hcont : Continuous (fun x : V => coords x 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  have hopen : IsOpen ((fun x : V => coords x 0) ⁻¹' Set.Ioo 0 1) := isOpen_Ioo.preimage hcont
  have hsub : (fun x : V => coords x 0) ⁻¹' Set.Ioo 0 1 ⊆ Bs :=
    fun x hx => (hB x).2 ⟨hx.1.le, hx.2.le⟩
  have hhalf : ((1/2:ℝ) • v1) ∈ (fun x : V => coords x 0) ⁻¹' Set.Ioo 0 1 := by
    show 0 < coords ((1/2:ℝ) • v1) 0 ∧ coords ((1/2:ℝ) • v1) 0 < 1
    norm_num [hv1]
  have hne : (0:V) ≠ v1 := by
    intro h
    have := congrArg (fun x => coords x 0) h
    simp [hv1] at this
  have hBB : convexHull ℝ ((({0, v1} : Finset V)) : Set V) = Bs := by
    rw [Finset.coe_insert, Finset.coe_singleton]
  refine ⟨1, V, inferInstance, inferInstance, inferInstance, inferInstance, coords, 1,
    AffineIsometry.id, {0, v1}, E, 1, ?_⟩
  intro P B
  have hBB' : B = Bs := hBB
  have hP : P = Set.range (AffineIsometry.id : V →ᵃⁱ[ℝ] V) := rfl
  clear_value P B
  subst hBB' hP
  refine ⟨fun r => ⟨0, ⟨⟨0, rfl⟩, hg0 r⟩, v1, ⟨⟨v1, rfl⟩, hg1 r⟩, hne⟩, fun x _ => ⟨x, rfl⟩,
    ⟨_, interior_maximal hsub hopen hhalf⟩, fun r => ⟨hfin r, ⟨0, hmem0 r⟩⟩,
    Set.inter_subset_left, hEc.measurableSet, ?_, ?_⟩
  · have : OMA.S_mo_311727.gridMass coords Bs E = fun _ => 1 := funext hmass
    rw [this]
    exact tendsto_const_nhds
  · rw [show (AffineIsometry.id : V →ᵃⁱ[ℝ] V) ⁻¹' E = E from rfl, hEc.measure_zero,
      ENNReal.zero_div, ENNReal.toReal_zero]
    norm_num
