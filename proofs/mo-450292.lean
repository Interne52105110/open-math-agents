import OMAStatements.S_mo_450292
import Mathlib

/-!
All parts are direct computations. `D² ∘ D¹ = 0`: the Hochschild part uses associativity, the
mixed part a bilinear identity for `tensorMul` checked on pure tensors, the Cartier part
coassociativity with the naturality of the associator. The cocycle and gauge characterizations
compare the components of the dual-number axioms at `(x, 0)` (and conversely expand them using
the undeformed axioms). The cohomology statement is `Submodule.Quotient.eq` plus the gauge
characterization. For the last part, the zero bialgebra on `R` with `Δ₁ x = 1 ⊗ x` works: a gauge
equivalence would force `1 ⊗ 1 = 0` in `R ⊗ R ≅ R`.
-/

open scoped TensorProduct in
open OMA.S_mo_450292 in
theorem OMA.solution : type_of% @OMA.S_mo_450292.main := by
  have P3 : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (H : BialgebraR R M)
      (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))),
      AreGaugeEquiv H d d' ↔ d' - d ∈ LinearMap.range (gsDiff1 H) := by
    intro R M _ _ _ H d d'
    constructor
    · rintro ⟨f, h1, h2⟩
      refine ⟨f, Prod.ext ?_ ?_⟩
      · ext x y
        have h := congrArg Prod.snd (h1 (x, 0) (y, 0))
        simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
        show f (H.mul x y) - H.mul x (f y) - H.mul (f x) y = d'.1 x y - d.1 x y
        linear_combination (norm := module) h
      · ext x
        have h := congrArg Prod.snd (h2 (x, 0))
        simp only [map_zero, zero_add] at h
        show TensorProduct.map f LinearMap.id (H.comul x) +
          TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x) = d'.2 x - d.2 x
        linear_combination (norm := module) h
    · rintro ⟨f, hf⟩
      have hf1 : ∀ x y, f (H.mul x y) - H.mul x (f y) - H.mul (f x) y = d'.1 x y - d.1 x y :=
        fun x y => congrArg (fun e => e.1 x y) hf
      have hf2 : ∀ x, TensorProduct.map f LinearMap.id (H.comul x) +
          TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x) = d'.2 x - d.2 x :=
        fun x => congrArg (fun e => e.2 x) hf
      refine ⟨f, fun x y => ?_, fun x => ?_⟩
      · obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        refine Prod.ext rfl ?_
        simp only [map_add, LinearMap.add_apply]
        linear_combination (norm := module) hf1 x1 y1
      · obtain ⟨x1, x2⟩ := x
        refine Prod.ext rfl ?_
        simp only [map_add]
        linear_combination (norm := module) hf2 x1
  refine ⟨?_, ?_, P3, ?_, ?_⟩
  -- D² ∘ D¹ = 0
  · intro R M _ _ _ H f
    have hco : ∀ x, TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (H.comul x))
        = TensorProduct.map LinearMap.id H.comul (H.comul x) := H.comul_coassoc
    have hδ : ∀ x y, (gsDiff1 H f).1 x y = f (H.mul x y) - H.mul x (f y) - H.mul (f x) y :=
      fun _ _ => rfl
    have hDx : ∀ z, (gsDiff1 H f).2 z = TensorProduct.map f LinearMap.id (H.comul z) +
        TensorProduct.map LinearMap.id f (H.comul z) - H.comul (f z) := fun _ => rfl
    have htm : ∀ (m₁ m₂ : M →ₗ[R] M →ₗ[R] M) (a b c e : M),
        tensorMul m₁ m₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] e) = m₁ a c ⊗ₜ[R] m₂ b e := fun _ _ _ _ _ _ => rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext x y z
      change H.mul x (f (H.mul y z) - H.mul y (f z) - H.mul (f y) z) -
          (f (H.mul (H.mul x y) z) - H.mul (H.mul x y) (f z) - H.mul (f (H.mul x y)) z) +
          (f (H.mul x (H.mul y z)) - H.mul x (f (H.mul y z)) - H.mul (f x) (H.mul y z)) -
          H.mul (f (H.mul x y) - H.mul x (f y) - H.mul (f x) y) z = 0
      simp only [map_sub, LinearMap.sub_apply, H.mul_assoc]
      abel
    · have KEY : ∀ u v : M ⊗[R] M,
          TensorProduct.map f LinearMap.id (tensorMul H.mul H.mul u v) +
            TensorProduct.map LinearMap.id f (tensorMul H.mul H.mul u v) =
          tensorMul H.mul H.mul u (TensorProduct.map f LinearMap.id v) +
            tensorMul H.mul H.mul u (TensorProduct.map LinearMap.id f v) +
            tensorMul H.mul H.mul (TensorProduct.map f LinearMap.id u) v +
            tensorMul H.mul H.mul (TensorProduct.map LinearMap.id f u) v +
            tensorMul (gsDiff1 H f).1 H.mul u v + tensorMul H.mul (gsDiff1 H f).1 u v := by
        intro u v
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul c e =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, htm, hδ,
              TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            abel
          | add v1 v2 ih1 ih2 =>
            simp only [map_add]
            linear_combination (norm := module) ih1 + ih2
        | add u1 u2 ih1 ih2 =>
          simp only [map_add, LinearMap.add_apply]
          linear_combination (norm := module) ih1 + ih2
      ext x y
      change H.comul ((gsDiff1 H f).1 x y) + (gsDiff1 H f).2 (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) ((gsDiff1 H f).2 y) -
          tensorMul H.mul H.mul ((gsDiff1 H f).2 x) (H.comul y) -
          tensorMul (gsDiff1 H f).1 H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul (gsDiff1 H f).1 (H.comul x) (H.comul y) = 0
      rw [hδ, hDx, hDx, hDx]
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, H.bialg_compat]
      linear_combination (norm := module) KEY (H.comul x) (H.comul y)
    · ext x
      change TensorProduct.assoc R M M M
          (TensorProduct.map H.comul LinearMap.id ((gsDiff1 H f).2 x) +
            TensorProduct.map (gsDiff1 H f).2 LinearMap.id (H.comul x)) -
          (TensorProduct.map LinearMap.id H.comul ((gsDiff1 H f).2 x) +
            TensorProduct.map LinearMap.id (gsDiff1 H f).2 (H.comul x)) = 0
      have hDl : ∀ w : M ⊗[R] M, TensorProduct.map (gsDiff1 H f).2 LinearMap.id w =
          TensorProduct.map (TensorProduct.map f LinearMap.id) LinearMap.id
              (TensorProduct.map H.comul LinearMap.id w) +
            TensorProduct.map (TensorProduct.map LinearMap.id f) LinearMap.id
              (TensorProduct.map H.comul LinearMap.id w) -
            TensorProduct.map H.comul LinearMap.id (TensorProduct.map f LinearMap.id w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, hDx, TensorProduct.sub_tmul,
            TensorProduct.add_tmul]
        | add w1 w2 ih1 ih2 =>
          simp only [map_add, ih1, ih2]
          abel
      have hDr : ∀ w : M ⊗[R] M, TensorProduct.map LinearMap.id (gsDiff1 H f).2 w =
          TensorProduct.map LinearMap.id (TensorProduct.map f LinearMap.id)
              (TensorProduct.map LinearMap.id H.comul w) +
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id f)
              (TensorProduct.map LinearMap.id H.comul w) -
            TensorProduct.map LinearMap.id H.comul (TensorProduct.map LinearMap.id f w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, hDx, TensorProduct.tmul_sub,
            TensorProduct.tmul_add]
        | add w1 w2 ih1 ih2 =>
          simp only [map_add, ih1, ih2]
          abel
      have e1 : TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id
            (TensorProduct.map LinearMap.id f (H.comul x))) =
          TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id f)
            (TensorProduct.map LinearMap.id H.comul (H.comul x)) := by
        rw [show TensorProduct.map H.comul LinearMap.id
            (TensorProduct.map LinearMap.id f (H.comul x)) =
            TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id) f
              (TensorProduct.map H.comul LinearMap.id (H.comul x)) by
          simp only [TensorProduct.map_map, TensorProduct.map_id, LinearMap.id_comp,
            LinearMap.comp_id]]
        rw [← TensorProduct.map_map_assoc, hco]
      have e3 : TensorProduct.assoc R M M M (TensorProduct.map (TensorProduct.map f LinearMap.id)
            LinearMap.id (TensorProduct.map H.comul LinearMap.id (H.comul x))) =
          TensorProduct.map LinearMap.id H.comul
            (TensorProduct.map f LinearMap.id (H.comul x)) := by
        rw [← TensorProduct.map_map_assoc, hco]
        simp only [TensorProduct.map_map, TensorProduct.map_id, LinearMap.id_comp,
          LinearMap.comp_id]
      have e4 : TensorProduct.assoc R M M M (TensorProduct.map (TensorProduct.map LinearMap.id f)
            LinearMap.id (TensorProduct.map H.comul LinearMap.id (H.comul x))) =
          TensorProduct.map LinearMap.id (TensorProduct.map f LinearMap.id)
            (TensorProduct.map LinearMap.id H.comul (H.comul x)) := by
        rw [← TensorProduct.map_map_assoc, hco]
      rw [hDl, hDr, hDx x]
      simp only [map_add, map_sub]
      rw [e1, e3, e4, hco (f x)]
      abel
  -- cocycle characterization
  · intro R M _ _ _ H μ₁ Δ₁
    have hco : ∀ x, TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (H.comul x))
        = TensorProduct.map LinearMap.id H.comul (H.comul x) := H.comul_coassoc
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨hA, hC, hB⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext x y z
        have h := congrArg Prod.snd (hA (x, 0) (y, 0) (z, 0))
        simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
        show H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z) - H.mul (μ₁ x y) z = 0
        linear_combination (norm := module) -h
      · ext x y
        have h := congrArg Prod.snd (hB (x, 0) (y, 0))
        simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
        show H.comul (μ₁ x y) + Δ₁ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ₁ y) -
          tensorMul H.mul H.mul (Δ₁ x) (H.comul y) -
          tensorMul μ₁ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ₁ (H.comul x) (H.comul y) = 0
        linear_combination (norm := module) h
      · ext x
        have h := congrArg Prod.snd (hC (x, 0))
        simp only [map_zero, zero_add] at h
        show TensorProduct.assoc R M M M
            (TensorProduct.map H.comul LinearMap.id (Δ₁ x) +
              TensorProduct.map Δ₁ LinearMap.id (H.comul x)) -
            (TensorProduct.map LinearMap.id H.comul (Δ₁ x) +
              TensorProduct.map LinearMap.id Δ₁ (H.comul x)) = 0
        exact sub_eq_zero.mpr h
    · intro hz
      have hH : ∀ x y z, H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z) -
          H.mul (μ₁ x y) z = 0 := fun x y z => congrArg (fun e => e.1 x y z) hz
      have hM : ∀ x y, H.comul (μ₁ x y) + Δ₁ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ₁ y) -
          tensorMul H.mul H.mul (Δ₁ x) (H.comul y) -
          tensorMul μ₁ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ₁ (H.comul x) (H.comul y) = 0 :=
        fun x y => congrArg (fun e => e.2.1 x y) hz
      have hC : ∀ x, TensorProduct.assoc R M M M
            (TensorProduct.map H.comul LinearMap.id (Δ₁ x) +
              TensorProduct.map Δ₁ LinearMap.id (H.comul x)) -
            (TensorProduct.map LinearMap.id H.comul (Δ₁ x) +
              TensorProduct.map LinearMap.id Δ₁ (H.comul x)) = 0 :=
        fun x => congrArg (fun e => e.2.2 x) hz
      refine ⟨fun x y z => ?_, fun x => ?_, fun x y => ?_⟩
      · obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        obtain ⟨z1, z2⟩ := z
        refine Prod.ext (H.mul_assoc x1 y1 z1) ?_
        simp only [map_add, LinearMap.add_apply, H.mul_assoc]
        linear_combination (norm := module) -(hH x1 y1 z1)
      · obtain ⟨x1, x2⟩ := x
        refine Prod.ext (hco x1) ?_
        have h := hC x1
        simp only [map_add] at h ⊢
        linear_combination (norm := module) hco x2 + h
      · obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        refine Prod.ext (H.bialg_compat x1 y1) ?_
        simp only [map_add, LinearMap.add_apply, H.bialg_compat]
        linear_combination (norm := module) hM x1 y1
  -- cohomology classes
  · intro R M _ _ _ H d d'
    refine Subtype.ext_iff.trans ?_
    show (LinearMap.range (gsDiff1 H)).mkQ d.1 = (LinearMap.range (gsDiff1 H)).mkQ d'.1 ↔ _
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      P3 R M H d.1 d'.1, ← neg_sub, Submodule.neg_mem_iff]
  -- the witness
  · intro R _ _
    refine ⟨R, inferInstance, inferInstance,
      ⟨0, fun x y z => by simp, 0, fun x => by simp, fun x y => by simp⟩,
      TensorProduct.mk R R R 1, ?_, ?_⟩
    · refine ⟨fun x y z => ?_, fun x => ?_, fun x y => ?_⟩ <;> simp
    · rintro ⟨f, -, h2⟩
      have h := congrArg Prod.snd (h2 (1, 0))
      simp at h
      have h' := congrArg (TensorProduct.lid R R) h
      simp at h'
