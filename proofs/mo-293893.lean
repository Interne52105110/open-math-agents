import OMAStatements.S_mo_293893
import Mathlib

/-!
Disproof. The homology data force all groups of a point to vanish (the Lawson groups of a
point are trivial). The boundary of the one-disk is a finite discrete space, so its groups
vanish too. The exact sequences and the disk-collapse isomorphisms then give, step by step,
that the first group of the circle and the second group of the two-sphere vanish. The
two-sphere is homeomorphic to `OnePoint ℂ`, so its second group vanishes. But the weight-one
Lawson set of the projective line in degree two is the set of path components of a discrete
space with at least two points (the zero cycle and the class of the line), a contradiction.
-/

open OMA.S_mo_293893 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293893.main) := by
  rintro ⟨E, hU, hP⟩
  have hom : ∀ (n : ℕ) (X Y : TopCat.{0}), ContinuousMap.HomotopyEquiv X Y →
      Subsingleton (E.H n Y) → Subsingleton (E.H n X) := by
    intro n X Y h hY
    obtain ⟨e⟩ := E.homotopy n X Y h
    exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  have hgs : ∀ (N Y : Type) [TopologicalSpace Y] (y : Y), Subsingleton Y →
      Subsingleton (HomotopyGroup N Y y) := by
    intro N Y _ y hY
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => ?_⟩
    rw [GenLoop.ext p q (fun _ => Subsingleton.elim _ _)]
  have hCU : Subsingleton (Cycles Unit) := by
    have hC : IsEmpty (Curve Unit) := ⟨fun c => by
      obtain ⟨x, _, y, _, hxy⟩ := (Subtype.property c).2.2
      exact hxy (CofiniteTopology.of.symm.injective (Subsingleton.elim _ _))⟩
    refine ⟨fun a b => Quotient.inductionOn₂ (s₁ := cycleSetoid Unit) (s₂ := cycleSetoid Unit)
      a b fun x y => Quotient.sound ?_⟩
    exact Finsupp.ext fun c => isEmptyElim c
  have hpt : ∀ n, Subsingleton (E.H n (TopCat.of Unit)) := by
    intro n
    obtain ⟨e⟩ := hU n
    have hl : Subsingleton (lawsonOne Unit n) := by
      by_cases h : 2 ≤ n
      · rw [lawsonOne, if_pos h]
        exact hgs _ _ _ hCU
      · rw [lawsonOne, if_neg h]
        infer_instance
    exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  have hA : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X), Subsingleton (E.H (n + 1) X) →
      Subsingleton (E.H n (TopCat.of A)) → Subsingleton (E.R (n + 1) X A) := by
    intro n X A h1 h2
    have key : ∀ r : E.R (n + 1) X A, r = 0 := by
      intro r
      obtain ⟨x, hx⟩ := (E.exactRelative n X A r).1 (Subsingleton.elim _ _)
      rw [← hx, Subsingleton.elim x 0, map_zero]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  have hB : ∀ (n : ℕ) (X : TopCat.{0}) (A : Set X), Subsingleton (E.R n X A) →
      Subsingleton (E.H n (TopCat.of A)) → Subsingleton (E.H n X) := by
    intro n X A h1 h2
    have key : ∀ x : E.H n X, x = 0 := by
      intro x
      obtain ⟨a, ha⟩ := (E.exactAbsolute n X A x).1 (Subsingleton.elim _ _)
      rw [← ha, Subsingleton.elim a 0, map_zero]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  have hR : ∀ (n k : ℕ) (p : Sphere (k + 1)),
      Subsingleton (E.R n (TopCat.of (Disk (k + 1))) (diskBoundary k)) →
      Subsingleton (E.R n (TopCat.of (Sphere (k + 1))) {p}) := by
    intro n k p h
    obtain ⟨e⟩ := E.collapseDisk n k p
    exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  have hpts : ∀ (n k : ℕ) (p : Sphere (k + 1)),
      Subsingleton (E.H n (TopCat.of ({p} : Set (TopCat.of (Sphere (k + 1)))))) := by
    intro n k p
    exact hom n _ (TopCat.of Unit)
      (Homeomorph.homeomorphOfUnique ({p} : Set (Sphere (k + 1))) Unit).toHomotopyEquiv (hpt n)
  have hD : ∀ n k, Subsingleton (E.H n (TopCat.of (Disk k))) := by
    intro n k
    have : ContractibleSpace (Disk k) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).contractibleSpace
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Disk k)
    exact hom n (TopCat.of (Disk k)) (TopCat.of Unit) h (hpt n)
  -- the boundary of the one-disk is finite
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
    intro v
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hext : ∀ v w : EuclideanSpace ℝ (Fin 1), v 0 = w 0 → v = w := by
    intro v w h
    exact PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h
  have hfin : Finite ↥(diskBoundary 0) := by
    refine Finite.of_injective
      (fun x : ↥(diskBoundary 0) => decide (0 < (x.1.1 : EuclideanSpace ℝ (Fin 1)) 0)) ?_
    intro x y hxy
    have hx : |(x.1.1 : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rw [← hn]
      exact mem_sphere_zero_iff_norm.1 x.2
    have hy : |(y.1.1 : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rw [← hn]
      exact mem_sphere_zero_iff_norm.1 y.2
    have key : (x.1.1 : EuclideanSpace ℝ (Fin 1)) 0 = (y.1.1 : EuclideanSpace ℝ (Fin 1)) 0 := by
      rcases (abs_eq zero_le_one).1 hx with h1 | h1 <;>
        rcases (abs_eq zero_le_one).1 hy with h2 | h2 <;>
        simp only [h1, h2] at hxy ⊢ <;> norm_num at hxy
    exact Subtype.ext (Subtype.ext (hext _ _ key))
  have hS0 : Subsingleton (E.H 0 (TopCat.of ↥(diskBoundary 0))) :=
    E.finiteDiscrete 0 _ hfin (inferInstance : DiscreteTopology ↥(diskBoundary 0)) (hpt 0)
  have p1 : Sphere (0 + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have p2 : Sphere (1 + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hS1 : Subsingleton (E.H 1 (TopCat.of (Sphere (0 + 1)))) :=
    hB 1 _ {p1} (hR 1 0 p1 (hA 0 _ (diskBoundary 0) (hD 1 (0 + 1)) hS0)) (hpts 1 0 p1)
  let φ : ↥(diskBoundary 1) ≃ₜ ↥(Sphere (0 + 1)) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, Metric.sphere_subset_closedBall y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hb1 : Subsingleton (E.H 1 (TopCat.of ↥(diskBoundary 1))) :=
    hom 1 _ (TopCat.of (Sphere (0 + 1))) φ.toHomotopyEquiv hS1
  have hS2 : Subsingleton (E.H 2 (TopCat.of (Sphere (1 + 1)))) :=
    hB 2 _ {p2} (hR 2 1 p2 (hA 1 _ (diskBoundary 1) (hD 2 (1 + 1)) hb1)) (hpts 2 1 p2)
  let ψ : OnePoint ℂ ≃ₜ ↥(Sphere (1 + 1)) :=
    onePointEquivSphereOfFinrankEq (by rw [Complex.finrank_real_complex, Fintype.card_fin])
  have hP2 : Subsingleton (E.H 2 (TopCat.of (OnePoint ℂ))) :=
    hom 2 _ (TopCat.of (Sphere (1 + 1))) ψ.toHomotopyEquiv hS2
  -- the Lawson side has two distinct path components
  have hinf : Infinite (OnePoint ℂ) := Infinite.of_injective _ OnePoint.coe_injective
  have C : Curve (OnePoint ℂ) :=
    Subtype.mk (Set.univ : Set (CofiniteTopology (OnePoint ℂ)))
      ⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ _,
        ⟨CofiniteTopology.of ((0 : ℂ) : OnePoint ℂ), Set.mem_univ _,
          CofiniteTopology.of OnePoint.infty, Set.mem_univ _,
          CofiniteTopology.of.injective.ne (OnePoint.coe_ne_infty 0)⟩⟩
  let c1 : Cycles (OnePoint ℂ) :=
    Quotient.mk (cycleSetoid (OnePoint ℂ))
      ((Finsupp.single C 1 : Curve (OnePoint ℂ) →₀ ℕ), (0 : Curve (OnePoint ℂ) →₀ ℕ))
  have hdisc : DiscreteTopology (Cycles (OnePoint ℂ)) :=
    discreteTopology_iff_forall_isOpen.2 fun _ => isOpen_coinduced.2 (isOpen_discrete _)
  obtain ⟨e⟩ := hP 2
  have L2 : lawsonOne (OnePoint ℂ) 2 =
      HomotopyGroup (Fin 0) (Cycles (OnePoint ℂ)) (zeroCycle (OnePoint ℂ)) := by
    rw [lawsonOne, if_pos le_rfl]
  let f := (e.trans (Equiv.cast L2)).trans HomotopyGroup.pi0EquivZerothHomotopy
  have hZ : ZerothHomotopy.mk (zeroCycle (OnePoint ℂ)) = ZerothHomotopy.mk c1 :=
    f.symm.injective (Subsingleton.elim _ _)
  obtain ⟨γ⟩ : Joined (zeroCycle (OnePoint ℂ)) c1 := Quotient.exact hZ
  have hγ := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    γ.continuous (x := 0) (y := 1)
  rw [γ.source, γ.target] at hγ
  have h1 : (0 : Curve (OnePoint ℂ) →₀ ℕ) + 0 = Finsupp.single C 1 + 0 := Quotient.exact hγ
  have h2 := congrArg (fun g : Curve (OnePoint ℂ) →₀ ℕ => g C) h1
  simp at h2
