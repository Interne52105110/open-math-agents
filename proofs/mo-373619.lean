import OMAStatements.S_mo_373619
import Mathlib

/-!
Specialization commutes with monic division. The universal remainder has
degree below two, so its specialization vanishes precisely when evaluation
kills the chart ideal. Apply the universal property of the quotient.
-/

open OMA.S_mo_373619 in
theorem OMA.solution : type_of% @OMA.S_mo_373619.main := by
  intro K _ _ δ F _ _ A _ f s
  let e := MvPolynomial.eval₂Hom f s
  let b := MvPolynomial.map (σ := Fin 2) e
  have hd (a c : MvPolynomial (Fin 2) (Params K)) :
      (Polynomial.C a * Polynomial.X + Polynomial.C c).degree < (↑(2 : ℕ) : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_add_le_of_degree_le (n := 1)
      (Polynomial.degree_C_mul_X_le _) Polynomial.degree_C_lt.le)
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hm : (conic (R := Params K) MvPolynomial.X).Monic := by
    unfold conic
    dsimp only
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add (hd _ _)
  have deg : (conic (R := Params K) MvPolynomial.X).degree = ↑(2 : ℕ) := by
    unfold conic
    dsimp only
    rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact hd _ _
  have mc : (conic MvPolynomial.X).map b = conic s := by
    simp [conic, b, e]
  have ms : (planeSection MvPolynomial.C MvPolynomial.X F).map b = planeSection f s F := by
    have eq : (Polynomial.mapRingHom b).comp
        (MvPolynomial.eval₂Hom (scalar.comp MvPolynomial.C)
          (planeCoords (R := Params K) MvPolynomial.X)) =
        MvPolynomial.eval₂Hom (scalar.comp f) (planeCoords s) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [scalar, Polynomial.mapRingHom, b, e]
      · intro i
        fin_cases i <;> simp [planeCoords, scalar, u, v, Polynomial.mapRingHom, b, e]
    exact DFunLike.congr_fun eq F
  have mr : (chartRemainder F).map b =
      (planeSection f s F).modByMonic (conic s) := by
    unfold chartRemainder
    rw [Polynomial.map_modByMonic _ hm, mc, ms]
  have ha := hm.map b
  rw [mc] at ha
  have he : (chartRemainder F).map b = 0 ↔ chartIdeal F ≤ RingHom.ker e := by
    rw [chartIdeal, Ideal.span_le]
    constructor
    · rintro h _ ⟨⟨i,m⟩,rfl⟩
      change e (((chartRemainder F).coeff i.val).coeff m) = 0
      have hh := congrArg (fun P : PlanePoly A => (P.coeff i.val).coeff m) h
      simpa only [Polynomial.coeff_map, b, MvPolynomial.coeff_map,
        Polynomial.coeff_zero, MvPolynomial.coeff_zero] using hh
    · intro h
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hn : n < 2
      · apply MvPolynomial.ext
        intro m
        rw [MvPolynomial.coeff_zero]
        unfold b
        rw [MvPolynomial.coeff_map]
        exact h ⟨(⟨n,hn⟩,m), rfl⟩
      · have lt : (chartRemainder F).degree < ↑n := by
          apply lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hm)
          rw [deg]
          exact WithBot.coe_le_coe.mpr (le_of_not_gt hn)
        rw [Polynomial.coeff_eq_zero_of_degree_lt lt, map_zero]
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd ha, ← mr, he]
  constructor
  · intro h
    refine ⟨Ideal.Quotient.lift _ e (fun x hx => h hx), rfl, ?_⟩
    intro g hg
    apply Ideal.Quotient.ringHom_ext
    exact hg
  · rintro ⟨g,hg,_⟩ x hx
    rw [RingHom.mem_ker]
    change MvPolynomial.eval₂Hom f s x = 0
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
