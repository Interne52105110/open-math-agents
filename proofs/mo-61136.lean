import OMAStatements.S_mo_61136
import Mathlib

/-!
Part 1: take any basis `b` of `P` and `v = P.subtype ∘ b`. A linearly independent family has a
nonzero wedge (push the wedge of a basis of its span, which pairs to `det = 1`, through the
injective map of exterior powers). `⋀^k P` has dimension `choose k k = 1`, so the range of the
induced map is the line through `z`. `x ∧ z` is the wedge of `Fin.cons x v`, which vanishes iff
that family is dependent, i.e. iff `x ∈ span v = P`. Forms are tested on basis tuples with
`Basis.ext_alternating`, and in degree `k` injective tuples are permutations (`map_perm`).
Part 2: compute the derivative of the jet componentwise with `fderiv_pi` and expand the
`2 × 2` determinants.
-/

open OMA.S_mo_61136 in
theorem OMA.solution : type_of% @OMA.S_mo_61136.main := by
  refine ⟨?_, ?_⟩
  · intro d k P hP
    have nz : ∀ (m : ℕ) (w : Fin m → Coord d), LinearIndependent ℝ w →
        exteriorPower.ιMulti ℝ m w ≠ 0 := by
      intro m w hw hz
      let W := Submodule.span ℝ (Set.range w)
      let Bw : Module.Basis (Fin m) ℝ W := Module.Basis.span hw
      have hmap : exteriorPower.map m W.subtype (exteriorPower.ιMulti ℝ m (⇑Bw)) =
          exteriorPower.ιMulti ℝ m w := by
        rw [exteriorPower.map_apply_ιMulti]
        congr 1
        funext i
        exact congrArg Subtype.val (Module.Basis.span_apply hw i)
      have h0 : exteriorPower.ιMulti ℝ m (⇑Bw) = 0 :=
        exteriorPower.map_injective_field (n := m) (Submodule.subtype_injective W)
          (by rw [hmap, hz, map_zero])
      have h1 := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti Bw.det (⇑Bw)
      rw [h0, map_zero, Module.Basis.det_self] at h1
      exact zero_ne_one h1
    let b : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hP
    refine ⟨b, ?_⟩
    intro v z
    have hvli : LinearIndependent ℝ v := b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
    have hspan : Submodule.span ℝ (Set.range v) = P := by
      have e : Set.range v = P.subtype '' Set.range b := by
        rw [← Set.range_comp]
        rfl
      rw [e, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hz : z ≠ 0 := nz k v hvli
    have hcarr : carrier z = (P : Set (Coord d)) := by
      ext x
      have e : ExteriorAlgebra.ι ℝ x * (z : ExteriorAlgebra ℝ (Coord d)) =
          ((exteriorPower.ιMulti ℝ (k + 1) (Fin.cons x v : Fin (k + 1) → Coord d)) :
            ExteriorAlgebra ℝ (Coord d)) := by
        rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_succ_apply]
        rfl
      show ExteriorAlgebra.ι ℝ x * (z : ExteriorAlgebra ℝ (Coord d)) = 0 ↔ x ∈ P
      rw [e, Submodule.coe_eq_zero]
      constructor
      · intro h
        by_contra hx
        have hli : LinearIndependent ℝ (Fin.cons x v : Fin (k + 1) → Coord d) :=
          linearIndependent_finCons.2 ⟨hvli, by rw [hspan]; exact hx⟩
        exact nz _ _ hli h
      · intro hx
        apply AlternatingMap.map_linearDependent
        intro hli
        exact (linearIndependent_finCons.1 hli).2 (by rw [hspan]; exact hx)
    have hline : tangentLine k P = Submodule.span ℝ {z} := by
      have hb0 : exteriorPower.ιMulti ℝ k (⇑b) ≠ 0 := by
        intro h0
        apply hz
        have h2 := exteriorPower.map_apply_ιMulti (n := k) P.subtype (⇑b)
        rw [h0, map_zero] at h2
        exact h2.symm
      have hfr : Module.finrank ℝ (⋀[ℝ]^k P) = 1 := by
        rw [exteriorPower.finrank_eq, hP, Nat.choose_self]
      have hall := (finrank_eq_one_iff_of_nonzero' _ hb0).1 hfr
      apply le_antisymm
      · intro w hw
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hw
        obtain ⟨c, rfl⟩ := hall y
        rw [map_smul, exteriorPower.map_apply_ιMulti]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (LinearMap.mem_range (f := exteriorPower.map k P.subtype)).2
          ⟨_, exteriorPower.map_apply_ιMulti _ _⟩
    have hj : ∀ (j : ℕ) (ω : Form d j), ω.compLinearMap P.subtype = 0 ↔
        ∀ s : Fin j → Fin k, Function.Injective s →
          exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.ιMulti ℝ j (v ∘ s)) = 0 := by
      intro j ω
      simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      constructor
      · intro h s _
        exact DFunLike.congr_fun h (fun i => b (s i))
      · intro h
        apply b.ext_alternating
        intro s hs
        exact h s hs
    refine ⟨hz, hline, hcarr, hj, ?_⟩
    intro ω
    rw [hj k ω]
    constructor
    · intro h
      exact h id Function.injective_id
    · intro h s hs
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have h2 := ω.map_perm v σ
      have h' : ω v = 0 := (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ω v).symm.trans h
      rw [h', smul_zero] at h2
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact h2
  · intro u x hu hd
    let φ : Fin 5 → Coord 2 → ℝ :=
      ![fun y => y 0, fun y => y 1, u, coordinateDeriv 0 u, coordinateDeriv 1 u]
    have hJ : firstJet u = fun y i => φ i y := by
      funext y i
      fin_cases i <;> rfl
    have hdiff : ∀ i, DifferentiableAt ℝ (φ i) x := by
      intro i
      fin_cases i
      · exact (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
      · exact (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
      · exact hu
      · exact hd 0
      · exact hd 1
    have hfd : fderiv ℝ (firstJet u) x = ContinuousLinearMap.pi (fun i => fderiv ℝ (φ i) x) := by
      rw [hJ]
      exact fderiv_pi hdiff
    have hcomp : ∀ (a : Fin 2) (c : Fin 5),
        fderiv ℝ (firstJet u) x (Pi.single a 1) c = fderiv ℝ (φ c) x (Pi.single a 1) := by
      intro a c
      rw [hfd]
      rfl
    have hproj : ∀ (a c : Fin 2),
        fderiv ℝ (fun y : Coord 2 => y c) x (Pi.single a 1) = (Pi.single a (1 : ℝ) : Coord 2) c := by
      intro a c
      rw [(hasFDerivAt_apply (𝕜 := ℝ) c x).fderiv]
      rfl
    have hD00 : fderiv ℝ (firstJet u) x (Pi.single 0 1) 0 = 1 := by
      rw [hcomp]
      exact (hproj 0 0).trans (by simp)
    have hD01 : fderiv ℝ (firstJet u) x (Pi.single 0 1) 1 = 0 := by
      rw [hcomp]
      exact (hproj 0 1).trans (by simp)
    have hD10 : fderiv ℝ (firstJet u) x (Pi.single 1 1) 0 = 0 := by
      rw [hcomp]
      exact (hproj 1 0).trans (by simp)
    have hD11 : fderiv ℝ (firstJet u) x (Pi.single 1 1) 1 = 1 := by
      rw [hcomp]
      exact (hproj 1 1).trans (by simp)
    have hD03 : fderiv ℝ (firstJet u) x (Pi.single 0 1) 3 =
        coordinateDeriv 0 (coordinateDeriv 0 u) x := by
      rw [hcomp]
      rfl
    have hD14 : fderiv ℝ (firstJet u) x (Pi.single 1 1) 4 =
        coordinateDeriv 1 (coordinateDeriv 1 u) x := by
      rw [hcomp]
      rfl
    have key : ∀ f : Fin 2 → Module.Dual ℝ (Coord 5),
        exteriorPower.alternatingMapToDual ℝ (Coord 5) 2 f (jetBivector u x) =
          f 0 (fderiv ℝ (firstJet u) x (Pi.single 0 1)) *
              f 1 (fderiv ℝ (firstJet u) x (Pi.single 1 1)) -
            f 1 (fderiv ℝ (firstJet u) x (Pi.single 0 1)) *
              f 0 (fderiv ℝ (firstJet u) x (Pi.single 1 1)) := by
      intro f
      rw [jetBivector, exteriorPower.alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two]
      rfl
    refine ⟨?_, ?_⟩
    · intro h0
      have h1 := key ![LinearMap.proj 0, LinearMap.proj 1]
      rw [h0, map_zero] at h1
      change (0 : ℝ) = fderiv ℝ (firstJet u) x (Pi.single 0 1) 0 *
          fderiv ℝ (firstJet u) x (Pi.single 1 1) 1 -
        fderiv ℝ (firstJet u) x (Pi.single 0 1) 1 * fderiv ℝ (firstJet u) x (Pi.single 1 1) 0
        at h1
      rw [hD00, hD11, hD01, hD10] at h1
      norm_num at h1
    · rw [laplacePairing, LinearMap.add_apply, key, key]
      change fderiv ℝ (firstJet u) x (Pi.single 0 1) 3 * fderiv ℝ (firstJet u) x (Pi.single 1 1) 1 -
          fderiv ℝ (firstJet u) x (Pi.single 0 1) 1 * fderiv ℝ (firstJet u) x (Pi.single 1 1) 3 +
          (fderiv ℝ (firstJet u) x (Pi.single 0 1) 0 * fderiv ℝ (firstJet u) x (Pi.single 1 1) 4 -
          fderiv ℝ (firstJet u) x (Pi.single 0 1) 4 * fderiv ℝ (firstJet u) x (Pi.single 1 1) 0) = _
      rw [hD03, hD11, hD01, hD00, hD14, hD10]
      ring
