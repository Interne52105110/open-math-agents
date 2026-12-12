import OMAStatements.S_mo_489575
import Mathlib

/-!
The kernel `leibnizKernel L` is closed under both bracket slots and lies in the kernel of the
anchor, so the bracket and the anchor descend to `M ⧸ leibnizKernel L`, where squares vanish.
Any morphism to a Lie algebroid kills `leibnizKernel L`, which gives the universal property.
For `A = R` squares are left-central and their span is a two-sided ideal. The witness is
`M = (ℤ × ℤ) × (ℤ × ℤ)` with zero anchor and an explicit bracket; the functional
`v ↦ v.2.1 + v.1.2` kills every square but not `a • [x, x]`.
-/

open OMA.S_mo_489575 in
theorem OMA.solution : type_of% @OMA.S_mo_489575.main := by
  have kmin : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (L : LeibnizAlgebroid R A M) (I : Submodule A M),
      (∀ x : M, L.bracket x x ∈ I) → (∀ u ∈ I, ∀ y : M, L.bracket u y ∈ I) →
      (∀ y : M, ∀ u ∈ I, L.bracket y u ∈ I) → leibnizKernel L ≤ I := by
    intro R A M _ _ _ _ _ _ _ L I h1 h2 h3
    exact sInf_le (And.intro h1 (And.intro h2 h3))
  have kcl : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (L : LeibnizAlgebroid R A M),
      (∀ x : M, L.bracket x x ∈ leibnizKernel L) ∧
      (∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y ∈ leibnizKernel L) ∧
      (∀ y : M, ∀ u ∈ leibnizKernel L, L.bracket y u ∈ leibnizKernel L) := by
    intro R A M _ _ _ _ _ _ _ L
    refine ⟨fun x => Submodule.mem_sInf.2 fun I hI => hI.1 x,
      fun u hu y => Submodule.mem_sInf.2 fun I hI => hI.2.1 u (Submodule.mem_sInf.1 hu I hI) y,
      fun y u hu => Submodule.mem_sInf.2 fun I hI => hI.2.2 y u (Submodule.mem_sInf.1 hu I hI)⟩
  have kanchor : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (L : LeibnizAlgebroid R A M),
      leibnizKernel L ≤ LinearMap.ker L.anchor := by
    intro R A M _ _ _ _ _ _ _ L
    refine kmin R A M L _ (fun x => ?_) (fun u hu y => ?_) (fun y u hu => ?_)
    · rw [LinearMap.mem_ker]
      ext a
      simp only [L.anchor_bracket, sub_self, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker] at hu ⊢
      ext a
      simp only [L.anchor_bracket, hu, LinearMap.zero_apply, map_zero, sub_self]
    · rw [LinearMap.mem_ker] at hu ⊢
      ext a
      simp only [L.anchor_bracket, hu, LinearMap.zero_apply, map_zero, sub_self]
  have hp1 : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q) (L_Lie : LieAlgebroid R A Q)
        (π : LeibnizAlgebroidHom L L_Lie.toLeibnizAlgebroid),
        Function.Surjective π.toLinearMap ∧
        LinearMap.ker π.toLinearMap = leibnizKernel L ∧
        ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
          (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
          ∃! ψ : LeibnizAlgebroidHom L_Lie.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
            ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x := by
    intro R A M _ _ _ _ _ _ _ L
    obtain ⟨c1, c2, c3⟩ := kcl R A M L
    have hanc := kanchor R A M L
    let brQ : M ⧸ leibnizKernel L → M ⧸ leibnizKernel L → M ⧸ leibnizKernel L :=
      fun q₁ q₂ => Quotient.liftOn₂' q₁ q₂
        (fun x y => (Submodule.Quotient.mk (L.bracket x y) : M ⧸ leibnizKernel L))
        (fun x₁ y₁ x₂ y₂ h1 h2 => by
          show (Submodule.Quotient.mk (L.bracket x₁ y₁) : M ⧸ leibnizKernel L) =
            Submodule.Quotient.mk (L.bracket x₂ y₂)
          rw [Submodule.Quotient.eq]
          have hx := (Submodule.quotientRel_def _).1 h1
          have hy := (Submodule.quotientRel_def _).1 h2
          have e : L.bracket x₁ y₁ - L.bracket x₂ y₂ =
              L.bracket (x₁ - x₂) y₁ + L.bracket x₂ (y₁ - y₂) := by
            rw [map_sub, map_sub, LinearMap.sub_apply]
            abel
          rw [e]
          exact add_mem (c2 _ hx _) (c3 _ _ hy))
    have hB : ∀ x y : M, brQ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (L.bracket x y) := fun _ _ => rfl
    let bQ : (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) :=
      LinearMap.mk₂ R brQ
        (by
          intro q₁ q₂ q₃
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
          rw [← Submodule.Quotient.mk_add]
          simp only [hB]
          rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add])
        (by
          intro c q₁ q₂
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          rw [← Submodule.Quotient.mk_smul]
          simp only [hB]
          rw [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul])
        (by
          intro q₁ q₂ q₃
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
          rw [← Submodule.Quotient.mk_add]
          simp only [hB]
          rw [map_add, Submodule.Quotient.mk_add])
        (by
          intro c q₁ q₂
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          rw [← Submodule.Quotient.mk_smul]
          simp only [hB]
          rw [map_smul, Submodule.Quotient.mk_smul])
    have hb2 : ∀ x y : M, bQ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (L.bracket x y) := fun _ _ => rfl
    let aQ : (M ⧸ leibnizKernel L) →ₗ[A] (A →ₗ[R] A) := (leibnizKernel L).liftQ L.anchor hanc
    have ha2 : ∀ x : M, aQ (Submodule.Quotient.mk x) = L.anchor x := fun _ => rfl
    let LL : LieAlgebroid R A (M ⧸ leibnizKernel L) :=
      { bracket := bQ
        leibniz := by
          intro q₁ q₂ q₃
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
          simp only [hb2]
          rw [L.leibniz, Submodule.Quotient.mk_add]
        anchor := aQ
        anchor_deriv := by
          intro q a b
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact L.anchor_deriv x a b
        anchor_bracket := by
          intro q₁ q₂ a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          exact L.anchor_bracket x y a
        bracket_smul_right := by
          intro q₁ q₂ a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
          rw [← Submodule.Quotient.mk_smul (leibnizKernel L) a y]
          simp only [hb2, ha2]
          rw [L.bracket_smul_right, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_smul]
        alt := by
          intro q
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          rw [hb2]
          exact (Submodule.Quotient.mk_eq_zero _).2 (c1 x) }
    let π : LeibnizAlgebroidHom L LL.toLeibnizAlgebroid :=
      { toLinearMap := (leibnizKernel L).mkQ
        map_bracket := fun _ _ => rfl
        map_anchor := fun _ => rfl }
    refine ⟨M ⧸ leibnizKernel L, inferInstance, inferInstance, inferInstance, inferInstance,
      LL, π, Submodule.mkQ_surjective _, Submodule.ker_mkQ _, ?_⟩
    intro N _ _ _ _ L' φ
    have hφ : leibnizKernel L ≤ LinearMap.ker φ.toLinearMap := by
      refine kmin R A M L _ (fun x => ?_) (fun u hu y => ?_) (fun y u hu => ?_)
      · rw [LinearMap.mem_ker, φ.map_bracket, L'.alt]
      · rw [LinearMap.mem_ker] at hu ⊢
        rw [φ.map_bracket, hu, map_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker] at hu ⊢
        rw [φ.map_bracket, hu, map_zero]
    refine ⟨⟨(leibnizKernel L).liftQ φ.toLinearMap hφ, ?_, ?_⟩, fun x => rfl, ?_⟩
    · intro q₁ q₂
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact φ.map_bracket x y
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact φ.map_anchor x
    · rintro ⟨f, hf1, hf2⟩ hf
      have hfe : f = (leibnizKernel L).liftQ φ.toLinearMap hφ := by
        apply LinearMap.ext
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact hf x
      subst hfe
      rfl
  have hp2 : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∀ u ∈ leibnizKernel L, L.anchor u = 0 := by
    intro R A M _ _ _ _ _ _ _ L u hu
    exact LinearMap.mem_ker.1 (kanchor R A M L hu)
  have hp3 : ∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L' : LieAlgebroid R A M),
      leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
      (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
      (∀ (a : A) (x y : M),
        L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x) := by
    intro R A M _ _ _ _ _ _ _ L'
    have skew : ∀ x y : M, L'.bracket x y = -L'.bracket y x := by
      intro x y
      have h := L'.alt (x + y)
      simp only [map_add, LinearMap.add_apply, L'.alt, add_zero, zero_add] at h
      rw [eq_neg_iff_add_eq_zero]
      first
        | exact h
        | (rw [add_comm]; exact h)
    refine ⟨?_, skew, ?_⟩
    · refine eq_bot_iff.2 (kmin R A M L'.toLeibnizAlgebroid ⊥ (fun x => ?_)
        (fun u hu y => ?_) (fun y u hu => ?_))
      · rw [L'.alt]
        exact Submodule.zero_mem _
      · rw [(Submodule.mem_bot A).1 hu, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      · rw [(Submodule.mem_bot A).1 hu, map_zero]
        exact Submodule.zero_mem _
    · intro a x y
      rw [skew (a • x) y, L'.bracket_smul_right, skew y x, smul_neg]
      abel
  have hp4 : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
        (L : LeibnizAlgebroid R R M),
      leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
      ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0 := by
    intro R M _ _ _ L
    have hleft : ∀ x z : M, L.bracket (L.bracket x x) z = 0 :=
      fun x z => right_eq_add.1 (L.leibniz x x z)
    have hzero : ∀ u ∈ Submodule.span R (Set.range fun x : M => L.bracket x x), ∀ y : M,
        L.bracket u y = 0 := by
      intro u hu y
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x, rfl⟩ := hv
        exact hleft x y
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add v w _ _ hv hw => rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
      | smul c v _ hv => rw [map_smul, LinearMap.smul_apply, hv, smul_zero]
    have hP : leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) := by
      apply le_antisymm
      · refine kmin R R M L _ (fun x => Submodule.subset_span ⟨x, rfl⟩)
          (fun u hu y => ?_) (fun y u hu => ?_)
        · rw [hzero u hu y]
          exact Submodule.zero_mem _
        · induction hu using Submodule.span_induction with
          | mem v hv =>
            obtain ⟨x, rfl⟩ := hv
            show L.bracket y (L.bracket x x) ∈
              Submodule.span R (Set.range fun x : M => L.bracket x x)
            rw [L.leibniz y x x]
            have e : L.bracket (L.bracket y x) x + L.bracket x (L.bracket y x) =
                L.bracket (L.bracket y x + x) (L.bracket y x + x) -
                  L.bracket (L.bracket y x) (L.bracket y x) - L.bracket x x := by
              simp only [map_add, LinearMap.add_apply]
              abel
            rw [e]
            exact Submodule.sub_mem _
              (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
                (Submodule.subset_span ⟨_, rfl⟩))
              (Submodule.subset_span ⟨_, rfl⟩)
          | zero =>
            rw [map_zero]
            exact Submodule.zero_mem _
          | add v w _ _ hv hw =>
            rw [map_add]
            exact Submodule.add_mem _ hv hw
          | smul c v _ hv =>
            rw [map_smul]
            exact Submodule.smul_mem _ c hv
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact (kcl R R M L).1 x
    refine ⟨hP, fun u hu y => ?_⟩
    rw [hP] at hu
    exact hzero u hu y
  refine ⟨hp1, hp2, hp3, hp4, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ),
      ∀ x y, F x y = ((0, -(x.1.1 * y.1.2)), ((x.2.1 + x.1.2) * y.1.1 - x.1.1 * y.2.1, 0)) :=
    ⟨fun x y => ((0, -(x.1.1 * y.1.2)), ((x.2.1 + x.1.2) * y.1.1 - x.1.1 * y.2.1, 0)),
      fun _ _ => rfl⟩
  obtain ⟨gA, hg⟩ : ∃ gA : (ℤ × ℤ) × (ℤ × ℤ) →+ ℤ, ∀ v, gA v = v.2.1 + v.1.2 :=
    ⟨AddMonoidHom.mk' (fun v => v.2.1 + v.1.2)
      (fun v w => by simp only [Prod.fst_add, Prod.snd_add]; ring), fun _ => rfl⟩
  have hadd1 : ∀ x₁ x₂ y, F (x₁ + x₂) y = F x₁ y + F x₂ y := by
    intro x₁ x₂ y
    simp only [hF]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hadd2 : ∀ x y₁ y₂, F x (y₁ + y₂) = F x y₁ + F x y₂ := by
    intro x y₁ y₂
    simp only [hF]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hleib : ∀ x y z, F x (F y z) = F (F x y) z + F y (F x z) := by
    intro x y z
    simp only [hF]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hsm : ∀ (x y : (ℤ × ℤ) × (ℤ × ℤ)) (a : ℤ × ℤ), F x (a • y) = a • F x y := by
    intro x y a
    simp only [hF]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_mul,
      Prod.snd_mul] <;> ring
  refine ⟨(ℤ × ℤ) × (ℤ × ℤ), inferInstance, inferInstance,
    { bracket := LinearMap.mk₂ ℤ F hadd1
        (fun c m n => map_zsmul (AddMonoidHom.mk' (fun m => F m n)
          (fun m₁ m₂ => hadd1 m₁ m₂ n)) c m)
        hadd2
        (fun c m n => map_zsmul (AddMonoidHom.mk' (F m) (hadd2 m)) c n)
      leibniz := hleib
      anchor := 0
      anchor_deriv := fun _ _ _ => by
        simp only [LinearMap.zero_apply, zero_mul, mul_zero, add_zero]
      anchor_bracket := fun _ _ _ => by
        simp only [LinearMap.zero_apply, sub_self]
      bracket_smul_right := fun x y a => by
        rw [LinearMap.zero_apply, LinearMap.zero_apply, zero_smul, add_zero]
        exact hsm x y a },
    ((1, 1), (0, 0)), ((1, 0), (0, 0)), (1, 0), ?_, ?_⟩
  · intro hmem
    have key : gA (((1, 0) : ℤ × ℤ) • F ((1, 1), (0, 0)) ((1, 1), (0, 0))) = 0 := by
      refine Submodule.span_induction (p := fun w _ => gA w = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨u, rfl⟩
        show gA (F u u) = 0
        simp only [hg, hF]
        ring
      · exact map_zero gA
      · intro v w _ _ hv hw
        show gA (v + w) = 0
        rw [map_add, show gA v = 0 from hv, show gA w = 0 from hw, add_zero]
      · intro c v _ hv
        show gA (c • v) = 0
        exact (map_zsmul gA c v).trans (by rw [show gA v = 0 from hv, smul_zero])
    rw [hg, hF] at key
    revert key
    decide
  · show F (((1, 0) : ℤ × ℤ) • F ((1, 1), (0, 0)) ((1, 1), (0, 0))) ((1, 0), (0, 0)) ≠ 0
    rw [hF, hF]
    decide
