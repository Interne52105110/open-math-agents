import OMAStatements.S_mo_272171
import Mathlib

/-!
Every conjunct is checked directly. The dual of the square lattice is itself (pair with the
two unit vectors). The square lattice is a discrete subgroup, so the quotient map is a covering
map, hence a local homeomorphism, and products with the identity chart stay local
homeomorphisms. Translations have the identity as derivative. The flat hyperkähler triple is
I(b,θ) = (-θ,b), J = rotation on each factor, K = IJ, all checked coordinatewise. The mirror
map is (b,θ) ↦ (θ,-b), with the matching homeomorphism (b,[θ]) ↦ ([θ],-b).
-/

open OMA.S_mo_272171 in
theorem OMA.solution : type_of% @OMA.S_mo_272171.main := by
  intro L Ldual
  have hd : Ldual = L := by
    show dualLattice squareLattice = squareLattice
    ext v
    constructor
    · intro hv
      have hv' : ∀ u ∈ squareLattice, ∃ k : ℤ, dot u v = k := hv
      have h10 : ((1 : ℝ), (0 : ℝ)) ∈ squareLattice :=
        AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_zmultiples _, AddSubgroup.zero_mem _⟩
      have h01 : ((0 : ℝ), (1 : ℝ)) ∈ squareLattice :=
        AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_zmultiples _⟩
      obtain ⟨k1, hk1⟩ := hv' _ h10
      obtain ⟨k2, hk2⟩ := hv' _ h01
      have e1 : v.1 = k1 := by
        rw [← hk1]
        show v.1 = 1 * v.1 + 0 * v.2
        ring
      have e2 : v.2 = k2 := by
        rw [← hk2]
        show v.2 = 0 * v.1 + 1 * v.2
        ring
      exact AddSubgroup.mem_prod.2
        ⟨AddSubgroup.mem_zmultiples_iff.2 ⟨k1, by rw [zsmul_one, e1]⟩,
          AddSubgroup.mem_zmultiples_iff.2 ⟨k2, by rw [zsmul_one, e2]⟩⟩
    · intro hv
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hv
      obtain ⟨k1, hk1⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
      obtain ⟨k2, hk2⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
      show ∀ u ∈ squareLattice, ∃ k : ℤ, dot u v = k
      intro u hu
      obtain ⟨h3, h4⟩ := AddSubgroup.mem_prod.1 hu
      obtain ⟨m1, hm1⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
      obtain ⟨m2, hm2⟩ := AddSubgroup.mem_zmultiples_iff.1 h4
      refine ⟨m1 * k1 + m2 * k2, ?_⟩
      rw [zsmul_one] at hk1 hk2 hm1 hm2
      show u.1 * v.1 + u.2 * v.2 = _
      rw [← hk1, ← hk2, ← hm1, ← hm2, Int.cast_add, Int.cast_mul, Int.cast_mul]
  have hdisc : IsDiscrete ((squareLattice : AddSubgroup Plane) : Set Plane) := by
    rw [isDiscrete_iff_discreteTopology]
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : ((squareLattice : AddSubgroup Plane) : Set Plane) =>
        ((⟨x.1.1, (AddSubgroup.mem_prod.1 x.2).1⟩ : AddSubgroup.zmultiples (1 : ℝ)),
          (⟨x.1.2, (AddSubgroup.mem_prod.1 x.2).2⟩ : AddSubgroup.zmultiples (1 : ℝ))))
      (by fun_prop) ?_
    intro x y h
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))
  have hq : IsLocalHomeomorph (q L) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm _ hdisc).isCoveringMap.isLocalHomeomorph
  have hfib : IsLocalHomeomorph (fibredChart L) := fun v => by
    obtain ⟨e, hx, he⟩ := hq v.2
    exact ⟨(OpenPartialHomeomorph.refl Plane).prod e,
      show v.1 ∈ Set.univ ∧ v.2 ∈ e.source from ⟨Set.mem_univ _, hx⟩,
      funext fun w => Prod.ext rfl (congrFun he w.2)⟩
  have hcot : IsLocalHomeomorph (cotangentChart L) := fun v => by
    obtain ⟨e, hx, he⟩ := hq v.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl Plane),
      show v.1 ∈ e.source ∧ v.2 ∈ Set.univ from ⟨hx, Set.mem_univ _⟩,
      funext fun w => Prod.ext (congrFun he w.1) rfl⟩
  have htr : ∀ ℓ a : Plane,
      HasFDerivAt (fun θ : Plane => θ + ℓ) (ContinuousLinearMap.id ℝ Plane) a :=
    fun ℓ a => (hasFDerivAt_id a).add_const ℓ
  have hHK : ∃ I J K : Cover →ₗ[ℝ] Cover, FlatHyperkahler I J K := by
    let rot : Plane →ₗ[ℝ] Plane := (-(LinearMap.snd ℝ ℝ ℝ)).prod (LinearMap.fst ℝ ℝ ℝ)
    let rot' : Plane →ₗ[ℝ] Plane := (LinearMap.snd ℝ ℝ ℝ).prod (-(LinearMap.fst ℝ ℝ ℝ))
    let I : Cover →ₗ[ℝ] Cover :=
      (-(LinearMap.snd ℝ Plane Plane)).prod (LinearMap.fst ℝ Plane Plane)
    let J : Cover →ₗ[ℝ] Cover := LinearMap.prodMap rot rot'
    let K : Cover →ₗ[ℝ] Cover := I ∘ₗ J
    have hK : ∀ v, K v = ((-v.2.2, v.2.1), (-v.1.2, v.1.1)) :=
      fun v => Prod.ext (Prod.ext rfl (neg_neg _)) rfl
    refine ⟨I, J, K, ?_⟩
    unfold FlatHyperkahler
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      show 0 < v.1.1 * v.1.1 + v.1.2 * v.1.2 + (v.2.1 * v.2.1 + v.2.2 * v.2.2)
      by_contra h
      rw [not_lt] at h
      apply hv
      have h1 : v.1.1 * v.1.1 = 0 := by
        linarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2.1,
          mul_self_nonneg v.2.2]
      have h2 : v.1.2 * v.1.2 = 0 := by
        linarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2.1,
          mul_self_nonneg v.2.2]
      have h3 : v.2.1 * v.2.1 = 0 := by
        linarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2.1,
          mul_self_nonneg v.2.2]
      have h4 : v.2.2 * v.2.2 = 0 := by
        linarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2.1,
          mul_self_nonneg v.2.2]
      exact Prod.ext (Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2))
        (Prod.ext (mul_self_eq_zero.1 h3) (mul_self_eq_zero.1 h4))
    · intro v
      exact ⟨rfl, rfl, (hK (K v)).trans
        (congrArg (fun w : Cover => ((-w.2.2, w.2.1), (-w.1.2, w.1.1))) (hK v))⟩
    · intro v
      refine ⟨rfl, ?_⟩
      rw [hK v]
      exact Prod.ext (Prod.ext rfl rfl) (Prod.ext (neg_neg _).symm rfl)
    · intro u v
      refine ⟨?_, ?_, ?_⟩
      · show (-u.2.1) * (-v.2.1) + (-u.2.2) * (-v.2.2) + (u.1.1 * v.1.1 + u.1.2 * v.1.2) =
          u.1.1 * v.1.1 + u.1.2 * v.1.2 + (u.2.1 * v.2.1 + u.2.2 * v.2.2)
        ring
      · show (-u.1.2) * (-v.1.2) + u.1.1 * v.1.1 + (u.2.2 * v.2.2 + (-u.2.1) * (-v.2.1)) =
          u.1.1 * v.1.1 + u.1.2 * v.1.2 + (u.2.1 * v.2.1 + u.2.2 * v.2.2)
        ring
      · show (-u.2.2) * (-v.2.2) + (-(-u.2.1)) * (-(-v.2.1)) +
            ((-u.1.2) * (-v.1.2) + u.1.1 * v.1.1) =
          u.1.1 * v.1.1 + u.1.2 * v.1.2 + (u.2.1 * v.2.1 + u.2.2 * v.2.2)
        ring
    · intro u v
      show (-u.2.1) * v.1.1 + (-u.2.2) * v.1.2 + (u.1.1 * v.2.1 + u.1.2 * v.2.2) =
        u.1.1 * v.2.1 + u.1.2 * v.2.2 - (u.2.1 * v.1.1 + u.2.2 * v.1.2)
      ring
  have hSF : SpecialFibers := by
    intro u v
    have hvol : volume (0, u) (0, v) = ((-(u.1 * v.2 - v.1 * u.2) : ℝ) : ℂ) := by
      show ((((0 : ℝ) : ℂ) + Complex.I * (u.1 : ℂ)) * (((0 : ℝ) : ℂ) + Complex.I * (v.2 : ℂ)) -
          (((0 : ℝ) : ℂ) + Complex.I * (v.1 : ℂ)) * (((0 : ℝ) : ℂ) + Complex.I * (u.2 : ℂ))) =
        ((-(u.1 * v.2 - v.1 * u.2) : ℝ) : ℂ)
      push_cast
      linear_combination ((u.1 : ℂ) * (v.2 : ℂ) - (v.1 : ℂ) * (u.2 : ℂ)) * Complex.I_sq
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) * v.1 + 0 * v.2 - (u.1 * 0 + u.2 * 0) = 0
      ring
    · rw [hvol, Complex.ofReal_im]
    · rw [hvol, Complex.ofReal_re]
  clear_value Ldual L
  subst Ldual
  let e : FibredSpace L ≃ₜ CotangentTotal L :=
    { toFun := fun x => (x.2, -x.1)
      invFun := fun y => (-y.2, y.1)
      left_inv := fun x => Prod.ext (neg_neg _) rfl
      right_inv := fun y => Prod.ext rfl (neg_neg _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let s : Cover ≃ₗ[ℝ] Cover :=
    { toFun := fun v => (v.2, -v.1)
      invFun := fun v => (-v.2, v.1)
      map_add' := fun x y => Prod.ext rfl (neg_add x.1 y.1)
      map_smul' := fun c x => Prod.ext rfl (smul_neg c x.1).symm
      left_inv := fun x => Prod.ext (neg_neg _) rfl
      right_inv := fun x => Prod.ext rfl (neg_neg _) }
  refine ⟨rfl, hq, hfib, hfib, hcot, htr, hHK, hSF, e, s, fun v => rfl, fun u v => ?_⟩
  show u.2.1 * (-v.1.1) + u.2.2 * (-v.1.2) - ((-u.1.1) * v.2.1 + (-u.1.2) * v.2.2) =
    u.1.1 * v.2.1 + u.1.2 * v.2.2 - (u.2.1 * v.1.1 + u.2.2 * v.1.2)
  ring
