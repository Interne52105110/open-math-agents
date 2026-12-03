import OMAStatements.S_mo_237097
import Mathlib

/-!
The point [0:0:0:1] always lies on the intersection, and its only lift has zero first three
coordinates, so no map to the cubic can drop the last coordinate there. If some point of the
intersection lies over [0:0:1], the two quadrics have no z^2 term. Then, writing the equations
as a linear system in (x, y), every point off the axis x = y = 0 kills the determinant D of
that system, a quadratic form which does not vanish at [0:0:0:1]. Irreducibility makes the
two nonempty open parts (off the axis, off D = 0) meet, which is a contradiction.
-/

open OMA.S_mo_237097 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  intro p q hirr
  have h01 : ((0, 1) : SpaceCoords) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.snd h)
  have h0 : Projectivization.mk ℂ ((0, 1) : SpaceCoords) h01 ∈ intersection p q := by
    intro v hv hvP
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv h01).1 hvP
    subst ha
    simp [quad, xPart, yPart]
  refine ⟨?_, ?_⟩
  · intro P hP hdrop
    obtain ⟨v, hv, hfst, hvP, hvQ⟩ := hdrop
    rw [thirdPoint, Projectivization.mk_eq_mk_iff] at hvQ
    obtain ⟨a, ha⟩ := hvQ
    have hz : v.1 0 = 0 ∧ v.1 1 = 0 ∧ v.1 2 = a := by
      rw [← ha]
      simp [Units.smul_def]
    obtain ⟨hz0, hz1, hz2⟩ := hz
    have e := hP v hv hvP
    simp only [quad, xPart, yPart, hz0, hz1, hz2] at e
    have hpz : p.zz = 0 := by
      have h := e.1
      have h' : p.zz * (a : ℂ) ^ 2 = 0 := by linear_combination -h
      exact (mul_eq_zero.1 h').resolve_right (pow_ne_zero 2 a.ne_zero)
    have hqz : q.zz = 0 := by
      have h := e.2
      have h' : q.zz * (a : ℂ) ^ 2 = 0 := by linear_combination -h
      exact (mul_eq_zero.1 h').resolve_right (pow_ne_zero 2 a.ne_zero)
    obtain ⟨D, hD⟩ : ∃ D : MvPolynomial (Fin 4) ℂ,
        D = (C p.xx * X 0 + C p.xy * X 1 + C p.xz * X 2 - X 3) * (C q.yy * X 1 + C q.yz * X 2 - X 3)
          - (C p.yy * X 1 + C p.yz * X 2) * (C q.xx * X 0 + C q.xy * X 1 + C q.xz * X 2) :=
      ⟨_, rfl⟩
    have hDhom : D.IsHomogeneous 2 := by
      rw [hD]
      have h1 := (((isHomogeneous_C_mul_X p.xx (0 : Fin 4)).add (isHomogeneous_C_mul_X p.xy 1)).add
        (isHomogeneous_C_mul_X p.xz 2)).sub (isHomogeneous_X ℂ (3 : Fin 4))
      have h2 := ((isHomogeneous_C_mul_X q.yy (1 : Fin 4)).add
        (isHomogeneous_C_mul_X q.yz 2)).sub (isHomogeneous_X ℂ (3 : Fin 4))
      have h3 := (isHomogeneous_C_mul_X p.yy (1 : Fin 4)).add (isHomogeneous_C_mul_X p.yz 2)
      have h4 := ((isHomogeneous_C_mul_X q.xx (0 : Fin 4)).add
        (isHomogeneous_C_mul_X q.xy 1)).add (isHomogeneous_C_mul_X q.xz 2)
      exact (h1.mul h2).sub (h3.mul h4)
    have hkey : ∀ v : SpaceCoords, v.2 * v.1 0 = quad p v.1 → v.2 * v.1 1 = quad q v.1 →
        eval (coordinates v) D ≠ 0 → v.1 0 = 0 ∧ v.1 1 = 0 := by
      intro v e1 e2 hne
      have hev : eval (coordinates v) D =
          (p.xx * v.1 0 + p.xy * v.1 1 + p.xz * v.1 2 - v.2) * (q.yy * v.1 1 + q.yz * v.1 2 - v.2)
          - (p.yy * v.1 1 + p.yz * v.1 2) * (q.xx * v.1 0 + q.xy * v.1 1 + q.xz * v.1 2) := by
        rw [hD]
        simp [coordinates]
      simp only [quad, xPart, yPart, hpz] at e1
      simp only [quad, xPart, yPart, hqz] at e2
      have hx : v.1 0 * eval (coordinates v) D = 0 := by
        rw [hev]
        linear_combination (v.2 - (q.yy * v.1 1 + q.yz * v.1 2)) * e1
          + (p.yy * v.1 1 + p.yz * v.1 2) * e2
      have hy : v.1 1 * eval (coordinates v) D = 0 := by
        rw [hev]
        linear_combination (v.2 - (p.xx * v.1 0 + p.xy * v.1 1 + p.xz * v.1 2)) * e2
          + (q.xx * v.1 0 + q.xy * v.1 1 + q.xz * v.1 2) * e1
      exact ⟨(mul_eq_zero.1 hx).resolve_right hne, (mul_eq_zero.1 hy).resolve_right hne⟩
    have hopen : ∀ (g : MvPolynomial (Fin 4) ℂ) (d : ℕ), g.IsHomogeneous d →
        @IsOpen Space zariski (projectiveZeros g)ᶜ :=
      fun g d hg => TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, d, hg, rfl⟩
    have hU : @IsOpen Space zariski axisᶜ := by
      rw [axis, Set.compl_inter]
      exact @IsOpen.union Space _ _ zariski (hopen _ 1 (isHomogeneous_X ℂ 0))
        (hopen _ 1 (isHomogeneous_X ℂ 1))
    have hV := hopen D 2 hDhom
    have hP0D : Projectivization.mk ℂ ((0, 1) : SpaceCoords) h01 ∉ projectiveZeros D := by
      intro h
      have h' := h (0, 1) h01 rfl
      rw [hD] at h'
      simp [coordinates] at h'
    intro P1 hP1
    by_contra hax
    obtain ⟨P2, hP2s, hP2ax, hP2D⟩ := (@IsIrreducible.isPreirreducible Space zariski _ hirr) _ _ hU hV ⟨P1, hP1, hax⟩
      ⟨_, h0, hP0D⟩
    obtain ⟨w, hw, hwP, hne⟩ : ∃ (w : SpaceCoords) (hw : w ≠ 0),
        Projectivization.mk ℂ w hw = P2 ∧ eval (coordinates w) D ≠ 0 := by
      by_contra hc
      apply hP2D
      intro w hw hwP
      by_contra hne
      exact hc ⟨w, hw, hwP, hne⟩
    have ew := hP2s w hw hwP
    obtain ⟨hw0, hw1⟩ := hkey w ew.1 ew.2 hne
    apply hP2ax
    constructor
    · intro u hu huP
      obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ u w hu hw).1 (huP.trans hwP.symm)
      subst hb
      simp [coordinates, hw0]
    · intro u hu huP
      obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ u w hu hw).1 (huP.trans hwP.symm)
      subst hb
      simp [coordinates, hw1]
  · rintro ⟨f, hf⟩
    obtain ⟨v, hv, hfst, hvP, -⟩ := hf ⟨_, h0⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ v _ hv h01).1 hvP
    subst ha
    exact hfst (by simp)
