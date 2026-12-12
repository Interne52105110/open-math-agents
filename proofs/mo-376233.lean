import OMAStatements.S_mo_376233
import Mathlib

/-!
Everything is an explicit polynomial identity over `ℤ`. We prove the relative invariance of
`I` and `J`, the ring axioms, the discriminant identity `27 disc = 4 I^3 - J^2` and the
explicit form `t^3 = -J + 3 I t` of the cube of the centred generator by unfolding and `ring`.
The characterisations of `I = 0` and `J = 0` then follow from these closed forms, and the two
examples are finite computations.
-/

open OMA.S_mo_376233 in
theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  have hq : ∀ a b : QuarticElem, a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a.c3 = b.c3 →
      a = b := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h0 h1 h2 h3
    exact (QuarticElem.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨h0, h1, h2, h3⟩
  have hc : ∀ a b : CubicElem, a.d0 = b.d0 → a.d1 = b.d1 → a.d2 = b.d2 → a = b := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h0 h1 h2
    exact (CubicElem.mk.injEq _ _ _ _ _ _).mpr ⟨h0, h1, h2⟩
  have hIJ : ∀ (M : Mat2) (F : BinaryQuartic),
      invI (actMat2 M F) = M.det ^ 4 * invI F ∧ invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
    intro M F
    constructor
    · simp only [invI, actMat2, Mat2.det]
      ring
    · simp only [invJ, actMat2, Mat2.det]
      ring
  have hdisc : ∀ F, 27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
    intro F
    simp only [quarticDisc, det4, quarticTrace, quarticMul, invI, invJ]
    ring
  have hcd : ∀ F, cubicDisc F = quarticDisc F := by
    intro F
    simp only [cubicDisc, cubicTrace, cubicMul, quarticDisc, det4, quarticTrace, quarticMul]
    ring
  have T2 : ∀ F, cubicMul F (centeredGen F) (centeredGen F) = ⟨F.a2 ^ 2, -6 * F.a2, 9⟩ := by
    intro F
    apply hc <;> simp only [cubicMul, centeredGen] <;> ring
  have T3 : ∀ F, cubicMul F (cubicMul F (centeredGen F) (centeredGen F)) (centeredGen F) =
      ⟨-invJ F - 3 * invI F * F.a2, 9 * invI F, 0⟩ := by
    intro F
    rw [T2]
    apply hc <;> simp only [cubicMul, centeredGen, invI, invJ] <;> ring
  refine ⟨hIJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M F hM
    have h4 : M.det ^ 4 = 1 := by rcases hM with h | h <;> norm_num [h]
    have h6 : M.det ^ 6 = 1 := by rcases hM with h | h <;> norm_num [h]
    have hI : invI (actMat2 M F) = invI F := by rw [(hIJ M F).1, h4, one_mul]
    have hJ : invJ (actMat2 M F) = invJ F := by rw [(hIJ M F).2, h6, one_mul]
    refine ⟨hI, hJ, ?_⟩
    have e1 := hdisc (actMat2 M F)
    have e2 := hdisc F
    rw [hI, hJ] at e1
    linarith
  · intro F x y z
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply hq <;> simp only [quarticMul] <;> ring
    · apply hq <;> simp only [quarticMul] <;> ring
    · apply hq <;> simp only [quarticMul, QuarticElem.one] <;> ring
    · apply hq <;> simp only [quarticMul, QuarticElem.add] <;> ring
  · intro F x y z
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply hc <;> simp only [cubicMul] <;> ring
    · apply hc <;> simp only [cubicMul] <;> ring
    · apply hc <;> simp only [cubicMul, CubicElem.one] <;> ring
    · apply hc <;> simp only [cubicMul, CubicElem.add] <;> ring
  · intro F
    exact ⟨hdisc F, hcd F⟩
  · intro F
    dsimp only
    rw [T3, T2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [cubicTrace, centeredGen]
      ring
    · simp only [cubicTrace, invI]
      ring
    · simp only [cubicTrace]
      ring
    · apply hc <;> simp only [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen] <;> ring
  · intro F
    dsimp only
    rw [T3, T2]
    have htr : cubicTrace F ⟨F.a2 ^ 2, -6 * F.a2, 9⟩ = 6 * invI F := by
      simp only [cubicTrace, invI]
      ring
    rw [htr]
    refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · apply hc <;> simp only [CubicElem.smul, CubicElem.one, h] <;> ring
    · have h1 : 9 * invI F = -invJ F * 0 := congrArg CubicElem.d1 h
      omega
    · have e := hdisc F
      rw [h] at e
      constructor
      · linarith
      · linarith [sq_nonneg (invJ F)]
  · intro F
    dsimp only
    rw [T3, T2]
    have htr : cubicTrace F ⟨-invJ F - 3 * invI F * F.a2, 9 * invI F, 0⟩ = -3 * invJ F := by
      simp only [cubicTrace]
      ring
    have hT : cubicMul F (centeredGen F) ((⟨F.a2 ^ 2, -6 * F.a2, 9⟩ : CubicElem).add
        (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨-invJ F, 0, 0⟩ := by
      apply hc <;>
        simp only [cubicMul, centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one, invI,
          invJ] <;> ring
    rw [htr, hT]
    refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by simp [h], fun h => ?_⟩,
      fun h => ?_⟩
    · have h0 : -invJ F = 0 := congrArg CubicElem.d0 h
      omega
    · have e := hdisc F
      rw [h] at e
      linarith
  · intro F
    dsimp only
    rw [T3]
    constructor
    · rintro ⟨hI, hJ⟩
      simp [hI, hJ]
    · intro h
      have h1 : 9 * invI F = 0 := congrArg CubicElem.d1 h
      have h0 : -invJ F - 3 * invI F * F.a2 = 0 := congrArg CubicElem.d0 h
      have hI : invI F = 0 := by omega
      rw [hI] at h0
      exact ⟨hI, by linarith⟩
  · dsimp only
    refine ⟨⟨by decide, by decide, by decide, ?_⟩, ⟨by decide, by decide, by decide, ?_⟩⟩
    · apply hc <;> decide
    · apply hc <;> decide
