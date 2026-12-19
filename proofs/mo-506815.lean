import OMAStatements.S_mo_506815
import Mathlib

/-!
The map is the outer product `[(z,w)] ↦ z wᵀ`. It is well defined on scalar orbits, injective
(two factorizations of the same nonzero rank-one matrix differ by a scalar), equivariant, and
its image is the set of rank-at-most-one matrices of trace `c` (factor through a nonzero
diagonal entry). On the open set where the entry `(i,k)` is nonzero, the map
`A ↦ (A·k, A i· / A i k)` is an analytic local inverse. These local inverses show that the
map onto its image is open, so it is an embedding; the image is closed.
-/

open scoped Matrix.Norms.Elementwise in
open OMA.S_mo_506815 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_506815.main := by
  intro n c hc
  let B0 : V n →ₗ[ℂ] V n →ₗ[ℂ] Mat n := LinearMap.mk₂ ℂ (fun z w => vecMulVec z w)
    (fun z1 z2 w => Matrix.ext fun i j => add_mul (z1 i) (z2 i) (w j))
    (fun s z w => Matrix.ext fun i j => smul_mul_assoc s (z i) (w j))
    (fun z w1 w2 => Matrix.ext fun i j => mul_add (z i) (w1 j) (w2 j))
    (fun s z w => Matrix.ext fun i j => mul_smul_comm s (z i) (w j))
  let B : V n →L[ℂ] V n →L[ℂ] Mat n :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (V n →ₗ[ℂ] Mat n) ≃ₗ[ℂ] (V n →L[ℂ] Mat n)).toLinearMap
        ∘ₗ B0)
  have hF : AnalyticOnNhd ℂ (fun p : Pairs n => vecMulVec p.1 p.2) Set.univ :=
    B.analyticOnNhd_bilinear Set.univ
  let f : Level n c → Mat n := fun p => vecMulVec p.val.1 p.val.2
  have hwd : ∀ a b : Level n c, (scalarOrbits n c).r a b → f a = f b := by
    rintro a b ⟨s, -, hz, hw⟩
    ext i j
    show a.val.1 i * a.val.2 j = b.val.1 i * b.val.2 j
    rw [hz i, hw j]
    ring
  let e : Rotated n c → Mat n := Quotient.lift f hwd
  have hcf : Continuous f := (continuousOn_univ.1 hF.continuousOn).comp continuous_subtype_val
  have hcont : Continuous e := hcf.quotient_lift hwd
  let Gf : Fin (n + 1) → Fin (n + 1) → Mat n → Pairs n :=
    fun i k A => (fun a => A a k, fun b => A i b / A i k)
  have hloc : ∀ A ∈ affineLocus n c, ∀ i k, A i k ≠ 0 →
      (Gf i k A).1 ⬝ᵥ (Gf i k A).2 = c ∧ vecMulVec (Gf i k A).1 (Gf i k A).2 = A := by
    rintro A ⟨htr, hmin⟩ i k hik
    have hent : ∀ a b, A a k * (A i b / A i k) = A a b := fun a b => by
      rw [mul_div_assoc', div_eq_iff hik]
      exact hmin a i k b
    refine ⟨?_, ?_⟩
    · rw [← htr]
      exact Finset.sum_congr rfl fun a _ => hent a a
    · ext a b
      exact hent a b
  have hrange_sub : ∀ p : Level n c, f p ∈ affineLocus n c := by
    intro p
    show _ = c ∧ ∀ i j k l, p.val.1 i * p.val.2 k * (p.val.1 j * p.val.2 l) =
      p.val.1 i * p.val.2 l * (p.val.1 j * p.val.2 k)
    exact ⟨p.2, fun i j k l => by ring⟩
  have hdiag : ∀ A ∈ affineLocus n c, ∃ a, A a a ≠ 0 := by
    rintro A ⟨htr, -⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ a, A a a ≠ 0 by rw [← htr] at hc; exact hc)
    exact ⟨a, ha⟩
  have hinj : Function.Injective e := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun p q h => ?_)
    have H : ∀ a b, p.val.1 a * p.val.2 b = q.val.1 a * q.val.2 b :=
      fun a b => congrFun (congrFun h a) b
    obtain ⟨a0, -, ha0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ a, p.val.1 a * p.val.2 a ≠ 0 by rw [← p.2] at hc; exact hc)
    have hz0 : p.val.1 a0 ≠ 0 := left_ne_zero_of_mul ha0
    have hw0 : p.val.2 a0 ≠ 0 := right_ne_zero_of_mul ha0
    have hw'0 : q.val.2 a0 ≠ 0 :=
      right_ne_zero_of_mul (show q.val.1 a0 * q.val.2 a0 ≠ 0 by rw [← H a0 a0]; exact ha0)
    apply Quotient.sound
    show ∃ s : ℂ, s ≠ 0 ∧ (∀ i, q.val.1 i = s * p.val.1 i) ∧ (∀ i, p.val.2 i = s * q.val.2 i)
    refine ⟨p.val.2 a0 / q.val.2 a0, div_ne_zero hw0 hw'0, fun a => ?_, fun b => ?_⟩
    · have := H a a0
      rw [div_mul_eq_mul_div, eq_div_iff hw'0]
      linear_combination -this
    · have h1 : p.val.1 a0 * (p.val.2 b * q.val.2 a0 - p.val.2 a0 * q.val.2 b) = 0 := by
        linear_combination q.val.2 a0 * H a0 b - q.val.2 b * H a0 a0
      have h2 := (mul_eq_zero.1 h1).resolve_left hz0
      rw [div_mul_eq_mul_div, eq_div_iff hw'0]
      linear_combination h2
  have hrange : Set.range e = affineLocus n c := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      refine Quotient.inductionOn x (fun p => ?_)
      exact hrange_sub p
    · intro hA
      obtain ⟨a, ha⟩ := hdiag A hA
      obtain ⟨h1, h2⟩ := hloc A hA a a ha
      exact ⟨project ⟨Gf a a A, h1⟩, h2⟩
  have hclosed : IsClosed (affineLocus n c) := by
    have h2 : IsClosed {A : Mat n | ∀ i j k l, A i k * A j l = A i l * A j k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun l => isClosed_eq
          ((continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l))
          ((continuous_id.matrix_elem i l).mul (continuous_id.matrix_elem j k))
    exact (isClosed_eq continuous_id.matrix_trace continuous_const).inter h2
  have hequiv : ∀ (g : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : Level n c),
      e (project (unitaryLevel g p)) = g.val * e (project p) * star g.val := by
    intro g p
    show vecMulVec (g.val *ᵥ p.val.1) (p.val.2 ᵥ* star g.val) =
      g.val * vecMulVec p.val.1 p.val.2 * star g.val
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hlin : ∀ (L : Mat n →ₗ[ℂ] ℂ) (A : Mat n), AnalyticAt ℂ L A :=
    fun L A => (LinearMap.toContinuousLinearMap L).analyticAt A
  let ent : Fin (n + 1) → Fin (n + 1) → Mat n →ₗ[ℂ] ℂ := fun a k =>
    { toFun := fun A => A a k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hGan : ∀ i k, AnalyticOnNhd ℂ (Gf i k) {A | A i k ≠ 0} := by
    intro i k A hA
    exact AnalyticAt.prod (AnalyticAt.pi fun a => hlin (ent a k) A)
      (AnalyticAt.pi fun b => (hlin (ent i b) A).fun_div (hlin (ent i k) A) hA)
  have hpc : Continuous (project : Level n c → Rotated n c) := continuous_quotient_mk'
  let e' : Rotated n c → Set.range e := Set.rangeFactorization e
  have hopen : IsOpenMap e' := by
    intro W hW
    have hO : IsOpen ((project : Level n c → Rotated n c) ⁻¹' W) := hW.preimage hpc
    obtain ⟨O', hO', hOeq⟩ := isOpen_induced_iff.1 hO
    have key : e' '' W = Subtype.val ⁻¹'
        (⋃ ik : Fin (n + 1) × Fin (n + 1), {A : Mat n | A ik.1 ik.2 ≠ 0} ∩ Gf ik.1 ik.2 ⁻¹' O') := by
      ext ⟨A, hA⟩
      constructor
      · rintro ⟨x, hx, hxA⟩
        have hAe : e x = A := congrArg Subtype.val hxA
        have hAl : A ∈ affineLocus n c := hrange ▸ hA
        obtain ⟨a, ha⟩ := hdiag A hAl
        obtain ⟨h1, h2⟩ := hloc A hAl a a ha
        refine Set.mem_iUnion.2 ⟨(a, a), ha, ?_⟩
        have hpx : project ⟨Gf a a A, h1⟩ = x := hinj (h2.trans hAe.symm)
        have hmem : (⟨Gf a a A, h1⟩ : Level n c) ∈ (project : Level n c → Rotated n c) ⁻¹' W := by
          show project ⟨Gf a a A, h1⟩ ∈ W
          rw [hpx]
          exact hx
        rw [← hOeq] at hmem
        exact hmem
      · intro hA'
        obtain ⟨⟨i, k⟩, hik, hG⟩ := Set.mem_iUnion.1 hA'
        have hAl : A ∈ affineLocus n c := hrange ▸ hA
        obtain ⟨h1, h2⟩ := hloc A hAl i k hik
        have hmem : (⟨Gf i k A, h1⟩ : Level n c) ∈ (project : Level n c → Rotated n c) ⁻¹' W := by
          rw [← hOeq]
          exact hG
        exact ⟨project ⟨Gf i k A, h1⟩, hmem, Subtype.ext h2⟩
    rw [key]
    exact isOpen_induced (isOpen_iUnion fun ik =>
      (hGan ik.1 ik.2).continuousOn.isOpen_inter_preimage
        (isOpen_ne_fun (continuous_id.matrix_elem ik.1 ik.2) continuous_const) hO')
  have hemb : Topology.IsEmbedding e :=
    Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hcont.subtype_mk fun x => Set.mem_range_self x)
        (fun x y h => hinj (congrArg Subtype.val h)) hopen).isEmbedding
  refine ⟨e, ⟨hemb, ?_⟩, hrange, hequiv, ⟨fun p => vecMulVec p.1 p.2, hF, fun p => rfl⟩, ?_⟩
  · rw [hrange]
    exact hclosed
  · intro A hA
    obtain ⟨a, ha⟩ := hdiag A (hrange ▸ hA)
    refine ⟨{B | B a a ≠ 0}, isOpen_ne_fun (continuous_id.matrix_elem a a) continuous_const, ha,
      Gf a a, hGan a a, ?_⟩
    rintro B ⟨hBa, hBr⟩
    obtain ⟨h1, h2⟩ := hloc B (hrange ▸ hBr) a a hBa
    exact ⟨⟨Gf a a B, h1⟩, rfl, h2⟩
