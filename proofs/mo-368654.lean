import OMAStatements.S_mo_368654
import Mathlib

/-!
Part 1: with a dense generating family, the closed graph subgroup of a continuous representation
is exactly its graph, so representations and tuples correspond; the conjugacy locus is a closed
subgroup containing the generators. Part 2: universal properties of free groups and quotients.
Part 3: two involutions whose product has trace `2 t`, a conjugacy invariant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368654.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G I k _ _ _ _ _ _ _ n s p hdense
    have key : ∀ K : Subgroup G, IsClosed (K : Set G) → (∀ i, s i ∈ K) → ∀ g, g ∈ K := by
      intro K hK hs g
      have h1 : Subgroup.closure (Set.range s) ≤ K :=
        (Subgroup.closure_le K).mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
      have h2 := Subgroup.topologicalClosure_minimal _ h1 hK
      rw [hdense] at h2
      exact h2 (Subgroup.mem_top g)
    have hP : ∀ ρ : G →* OMA.S_mo_368654.MatrixUnits n k, Continuous ρ →
        ∀ x : G × OMA.S_mo_368654.MatrixUnits n k,
          x ∈ OMA.S_mo_368654.closedGraph s (fun i => ρ (s i)) ↔ x.2 = ρ x.1 := by
      intro ρ hρ x
      constructor
      · intro hx
        have hΓ : IsClosed (ρ.graph : Set (G × OMA.S_mo_368654.MatrixUnits n k)) :=
          isClosed_eq (hρ.comp continuous_fst) continuous_snd
        have hcl : Subgroup.closure (Set.range fun i => (s i, ρ (s i))) ≤ ρ.graph :=
          (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact MonoidHom.mem_graph.mpr rfl)
        have hle := Subgroup.topologicalClosure_minimal _ hcl hΓ
        exact (MonoidHom.mem_graph.mp (hle hx)).symm
      · intro hx
        let K := (OMA.S_mo_368654.closedGraph s (fun i => ρ (s i))).comap
          ((MonoidHom.id G).prod ρ)
        have hK : IsClosed (K : Set G) :=
          IsClosed.preimage (continuous_id.prodMk hρ) (Subgroup.isClosed_topologicalClosure _)
        have hs : ∀ i, s i ∈ K := fun i =>
          show (s i, ρ (s i)) ∈ OMA.S_mo_368654.closedGraph s (fun i => ρ (s i)) from
            Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
        have h1 : (x.1, ρ x.1) ∈ OMA.S_mo_368654.closedGraph s (fun i => ρ (s i)) := key K hK hs x.1
        have hx' : x = (x.1, ρ x.1) := Prod.ext rfl hx
        rw [hx']
        exact h1
    refine ⟨?_, ?_⟩
    · have toT : ∀ ρ : OMA.S_mo_368654.Reps n s p,
          IsHomeomorph (OMA.S_mo_368654.first s (fun i => ρ.1 (s i))) := by
        intro ρ
        rw [isHomeomorph_iff_exists_inverse]
        refine ⟨continuous_fst.comp continuous_subtype_val,
          fun g => ⟨(g, ρ.1 g), (hP ρ.1 ρ.2.1 (g, ρ.1 g)).mpr rfl⟩, fun x => ?_, fun _ => rfl,
          Continuous.subtype_mk (continuous_id.prodMk ρ.2.1) _⟩
        apply Subtype.ext
        exact Prod.ext rfl ((hP ρ.1 ρ.2.1 x.1).mp x.2).symm
      let φ : OMA.S_mo_368654.Tuples n s p → (G →* OMA.S_mo_368654.MatrixUnits n k) := fun A =>
        (OMA.S_mo_368654.second s A.1).comp
          (MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).symm.toMonoidHom
      have φkey : ∀ (A : OMA.S_mo_368654.Tuples n s p) i, φ A (s i) = A.1 i := by
        intro A i
        have hm : (s i, A.1 i) ∈ OMA.S_mo_368654.closedGraph s A.1 :=
          Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
        have h1 : (MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).symm (s i)
            = ⟨(s i, A.1 i), hm⟩ := by
          rw [MulEquiv.symm_apply_eq]
          rfl
        show OMA.S_mo_368654.second s A.1
          ((MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).symm (s i)) = A.1 i
        rw [h1]
        rfl
      have φcont : ∀ A : OMA.S_mo_368654.Tuples n s p, Continuous (φ A) := by
        intro A
        have h1 : Continuous fun g =>
            (MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).symm g :=
          (A.2.2.homeomorph _).symm.continuous
        exact (continuous_snd.comp continuous_subtype_val).comp h1
      have φleft : ∀ (A : OMA.S_mo_368654.Tuples n s p) (ρ : G →* OMA.S_mo_368654.MatrixUnits n k),
          (∀ x ∈ OMA.S_mo_368654.closedGraph s A.1, x.2 = ρ x.1) → ∀ g, φ A g = ρ g := by
        intro A ρ h g
        let y := (MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).symm g
        have hy : y.1.1 = g :=
          (MulEquiv.ofBijective (OMA.S_mo_368654.first s A.1) A.2.2.bijective).apply_symm_apply g
        show y.1.2 = ρ g
        rw [← hy]
        exact h y.1 y.2
      refine ⟨⟨fun ρ => ⟨fun i => ρ.1 (s i), ρ.2.2, toT ρ⟩,
        fun A => ⟨φ A, φcont A, fun i => by rw [φkey A i]; exact A.2.1 i⟩, ?_, ?_⟩, fun _ _ => rfl⟩
      · intro ρ
        apply Subtype.ext
        apply MonoidHom.ext
        exact φleft _ ρ.1 (fun x hx => (hP ρ.1 ρ.2.1 x).mp hx)
      · intro A
        apply Subtype.ext
        funext i
        exact φkey A i
    · intro ρ τ U
      constructor
      · intro h i
        exact h (s i)
      · intro h
        let K := MonoidHom.eqLocus ((MulAut.conj U).toMonoidHom.comp ρ.1) τ.1
        have hc : IsClosed {g : G | U * ρ.1 g * U⁻¹ = τ.1 g} :=
          isClosed_eq ((continuous_const.mul ρ.2.1).mul continuous_const) τ.2.1
        exact key K hc h
  · intro k _ d r n R p
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨fun i => ρ (OMA.S_mo_368654.generator R i), hρ, fun j => ?_⟩
      have h : FreeGroup.lift (fun i => ρ (OMA.S_mo_368654.generator R i)) =
          ρ.comp (QuotientGroup.mk' _) :=
        FreeGroup.ext_hom _ _ (fun i => by rw [FreeGroup.lift_apply_of]; rfl)
      have h1 : (QuotientGroup.mk (R j) : OMA.S_mo_368654.WordGroup R) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
      rw [h]
      exact (congrArg ρ h1).trans (map_one ρ)
    · rintro ⟨A, hA, hR⟩
      have hle : Subgroup.normalClosure (Set.range R) ≤ (FreeGroup.lift A).ker :=
        Subgroup.normalClosure_le_normal (by rintro _ ⟨j, rfl⟩; exact MonoidHom.mem_ker.mpr (hR j))
      refine ⟨QuotientGroup.lift _ (FreeGroup.lift A) hle, fun i => ?_⟩
      have h : QuotientGroup.lift _ (FreeGroup.lift A) hle (OMA.S_mo_368654.generator R i) = A i :=
        FreeGroup.lift_apply_of
      rw [h]
      exact hA i
  · let mA : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let mB : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => !![t, 1; 1 - t ^ 2, -t]
    have m2 : ∀ a b c d a' b' c' d' : ℂ, a = a' → b = b' → c = c' → d = d' →
        !![a, b; c, d] = !![a', b'; c', d'] := by
      intro a b c d a' b' c' d' h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    have hA : mA * mA = 1 := by
      show !![(1 : ℂ), 0; 0, -1] * !![(1 : ℂ), 0; 0, -1] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      exact m2 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    have hB : ∀ t, mB t * mB t = 1 := by
      intro t
      show !![t, 1; 1 - t ^ 2, -t] * !![t, 1; 1 - t ^ 2, -t] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      exact m2 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
    let uA : OMA.S_mo_368654.MatrixUnits 2 ℂ := ⟨mA, mA, hA, hA⟩
    let uB : ℂ → OMA.S_mo_368654.MatrixUnits 2 ℂ := fun t => ⟨mB t, mB t, hB t, hB t⟩
    have hcp : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 → M.det = -1 →
        M.charpoly = Polynomial.X ^ 2 - 1 := by
      intro M htr hdet
      rw [Matrix.charpoly_fin_two, htr, hdet, map_zero, zero_mul, sub_zero, map_neg, map_one,
        ← sub_eq_add_neg]
    have htr2 : ∀ t, Matrix.trace (mA * mB t) = 2 * t := by
      intro t
      show Matrix.trace (!![(1 : ℂ), 0; 0, -1] * !![t, 1; 1 - t ^ 2, -t]) = 2 * t
      rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
      ring
    refine ⟨fun t => FreeGroup.lift (fun b : Bool => if b then uA else uB t), ?_, ?_⟩
    · intro t i
      simp only [FreeGroup.lift_apply_of]
      cases i
      · show (mB t).charpoly = Polynomial.X ^ 2 - 1
        refine hcp _ ?_ ?_
        · show Matrix.trace !![t, 1; 1 - t ^ 2, -t] = 0
          rw [Matrix.trace_fin_two_of]
          ring
        · show Matrix.det !![t, 1; 1 - t ^ 2, -t] = -1
          rw [Matrix.det_fin_two_of]
          ring
      · show mA.charpoly = Polynomial.X ^ 2 - 1
        refine hcp _ ?_ ?_
        · show Matrix.trace !![(1 : ℂ), 0; 0, -1] = 0
          rw [Matrix.trace_fin_two_of]
          ring
        · show Matrix.det !![(1 : ℂ), 0; 0, -1] = -1
          rw [Matrix.det_fin_two_of]
          ring
    · intro s t U h
      have h1 := h true
      have h0 := h false
      simp only [FreeGroup.lift_apply_of] at h1 h0
      have h1' : U * uA * U⁻¹ = uA := h1
      have h0' : U * uB s * U⁻¹ = uB t := h0
      have h2 : U * (uA * uB s) * U⁻¹ = uA * uB t := by
        calc U * (uA * uB s) * U⁻¹ = (U * uA * U⁻¹) * (U * uB s * U⁻¹) := by group
          _ = uA * uB t := by rw [h1', h0']
      have h3 : Matrix.trace (U.val * (mA * mB s) * U⁻¹.val) = Matrix.trace (mA * mB t) :=
        congrArg (fun V : OMA.S_mo_368654.MatrixUnits 2 ℂ => Matrix.trace V.val) h2
      rw [Matrix.trace_units_conj, htr2, htr2] at h3
      linear_combination h3 / 2
