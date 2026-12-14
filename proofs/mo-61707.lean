import OMAStatements.S_mo_61707
import Mathlib

/-!
Testing a divisor on each wall forces its local data to agree across the wall.
Connectivity then gives a principal divisor. Duality gives the curve statement.
For the example, take three cones sharing a ray and two independent wall differences.
-/

open OMA.S_mo_61707 in
theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  have hinj : ∀ {n : ℕ} (F : CompleteToricFan n), Function.Injective (picCurvePair F) := by
    intro n F
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨m, rfl⟩ := (PrincipalData F).mkQ_surjective x
    change Submodule.Quotient.mk m = (0 : PicQ F)
    rw [Submodule.Quotient.mk_eq_zero]
    have edge (t : Fin F.numWalls) : m.val (F.wallLeft t) = m.val (F.wallRight t) := by
      apply sub_eq_zero.mp
      apply F.wall_span t
      · intro r hr
        obtain ⟨hl, hr'⟩ := F.wall_subset t r hr
        have h := m.property _ _ r hl hr'
        simpa [dotQ, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h
      · have h := LinearMap.congr_fun hx (Pi.single t 1)
        change interPair F m (Pi.single t 1) = 0 at h
        simp [interPair, Pi.single_apply] at h
        exact h
    have same (a b : Fin F.numMaxCones) (h : WallReach F.wallLeft F.wallRight a b) :
        m.val a = m.val b := by
      induction h with
      | refl => rfl
      | step t ht _ ih =>
        apply Eq.trans _ ih
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact edge t
        · exact (edge t).symm
    exact ⟨m.val ⟨0, F.maxCones_nonempty⟩, fun a => same a _ (F.wall_connected _ _)⟩
  have upper {n : ℕ} (F : CompleteToricFan n) : Function.Bijective (picToN1Upper F) := by
    refine ⟨?_, (NumEquivDiv F).mkQ_surjective⟩
    rw [← LinearMap.ker_eq_bot, picToN1Upper, Submodule.ker_mkQ]
    exact LinearMap.ker_eq_bot.mpr (hinj F)
  have lower {n : ℕ} (F : CompleteToricFan n) : Function.Bijective (n1LowerToPicDual F) := by
    have hs : Function.Surjective (picCurvePair F).flip :=
      LinearMap.flip_surjective_iff₂.mpr (hinj F)
    exact ((picCurvePair F).flip.quotKerEquivOfSurjective hs).bijective
  refine ⟨fun F => ⟨LinearMap.ker_eq_bot.mpr (hinj F), upper F⟩, fun F => lower F, ?_, ?_⟩
  · intro n F R hR
    constructor
    · intro h
      refine le_antisymm hR fun x hx => ?_
      apply (Submodule.Quotient.mk_eq_zero R).mp
      apply h.1
      rw [map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    · rintro rfl
      have e : curveQuotToN1Lower F (NumEquivCurve F) hR = LinearMap.id := by
        apply LinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := (NumEquivCurve F).mkQ_surjective x
        rfl
      rw [e]
      exact Function.bijective_id
  · let F : CompleteToricFan 2 :=
      { numRays := 1
        rayGen := fun _ => ![1, 0]
        numMaxCones := 3
        maxCones_nonempty := by decide
        coneHasRay := fun _ _ => true
        numWalls := 2
        wallLeft := Fin.succ
        wallRight := fun _ => 0
        wallHasRay := fun _ _ => true
        wallStep := fun _ => ![0, 1]
        wall_subset := fun _ _ _ => ⟨rfl, rfl⟩
        wall_span := by
          intro t m h k
          have h0 := h 0 rfl
          simp [dotQ, Fin.sum_univ_two] at h0 k
          funext i
          fin_cases i
          · exact h0
          · exact k
        wall_connected := by
          intro a b
          have hb : WallReach (@Fin.succ 2) (fun _ => 0) 0 b := by
            refine Fin.cases (.refl _) (fun i => ?_) b
            exact .step i (.inr ⟨rfl, rfl⟩) (.refl _)
          refine Fin.cases hb (fun i => ?_) a
          exact .step i (.inl ⟨rfl, rfl⟩) hb }
    have hi : Function.Injective (picCurvePair F).flip := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro C hC
      have test (u v : ℚ) : C 0 * u + C 1 * v = 0 := by
        let m : CartierData F := ⟨![![0, 0], ![0, u], ![0, v]], by
          intro a b r _ _
          change Fin 3 at a b
          fin_cases a <;> fin_cases b <;> simp [F, dotQ, Fin.sum_univ_two]⟩
        have h := LinearMap.congr_fun hC ((PrincipalData F).mkQ m)
        change interPair F m C = 0 at h
        simpa [interPair, F, m, dotQ, Fin.sum_univ_two] using h
      change (Fin 2 → ℚ) at C
      funext i
      change Fin 2 at i
      fin_cases i
      · simpa using test 1 0
      · simpa using test 0 1
    let e := LinearEquiv.ofBijective (picCurvePair F).flip
      ⟨hi, LinearMap.flip_surjective_iff₂.mpr (hinj F)⟩
    have hd : Module.finrank ℚ (PicQ F) = Module.finrank ℚ (CurveSpace F) := by
      rw [← Subspace.dual_finrank_eq]
      exact e.finrank_eq.symm
    let p : PicQ F ≃ₗ[ℚ] CurveSpace F := LinearEquiv.ofFinrankEq _ _ hd
    exact ⟨F, ⟨p⟩, ⟨(LinearEquiv.ofBijective _ (upper F)).symm.trans p⟩,
      ⟨(LinearEquiv.ofBijective _ (lower F)).trans e.symm⟩⟩
