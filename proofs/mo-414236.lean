import OMAStatements.S_mo_414236
import Mathlib

/-!
Counterexample: n = 1, m = 2, X = the whole line, Z = {0, 1}, Y = the hyperbola y0 * y1 = 1.
The map f sends 0 to (1, 1) and 1 to (2, 1/2); it is polynomial, and it extends continuously
by x ↦ (exp (c x), exp (- c x)) with exp c = 2. A polynomial extension (p 0, p 1) would satisfy
p 0 * p 1 = 1, so p 0 is a constant, which cannot take the values 1 and 2.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414236.main) := by
  intro h
  let Z : Set (Fin 1 → ℂ) := {z | z 0 = 0 ∨ z 0 = 1}
  let Y : Set (Fin 2 → ℂ) := {y | y 0 * y 1 = 1}
  have hX : OMA.S_mo_414236.IsAlgebraic (Set.univ : Set (Fin 1 → ℂ)) :=
    ⟨∅, fun x => by simp⟩
  have hZ : OMA.S_mo_414236.IsAlgebraic Z :=
    ⟨{MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)}, fun x => by simp [Z, sub_eq_zero]⟩
  have hY : OMA.S_mo_414236.IsAlgebraic Y :=
    ⟨{MvPolynomial.X 0 * MvPolynomial.X 1 - 1}, fun y => by simp [Y, sub_eq_zero]⟩
  let f : Z → Y := fun z => ⟨![z.val 0 + 1, 1 - 2⁻¹ * z.val 0], by
    rcases (z.property : z.val 0 = 0 ∨ z.val 0 = 1) with hz | hz <;> norm_num [Y, hz]⟩
  have hfv : ∀ z i, (f z).val i = ![z.val 0 + 1, 1 - 2⁻¹ * z.val 0] i := fun _ _ => rfl
  have hf : OMA.S_mo_414236.IsAlgebraicMap f := by
    refine ⟨![MvPolynomial.X 0 + 1, 1 - MvPolynomial.C 2⁻¹ * MvPolynomial.X 0],
      fun x i => ?_⟩
    rw [hfv]
    fin_cases i <;> simp
  obtain ⟨c, hc⟩ : ∃ c : ℂ, Complex.exp c = 2 := ⟨Complex.log 2, Complex.exp_log two_ne_zero⟩
  let F : ↥(Set.univ : Set (Fin 1 → ℂ)) → Y := fun x =>
    ⟨![Complex.exp (c * x.val 0), Complex.exp (-(c * x.val 0))], by
      show Complex.exp (c * x.val 0) * Complex.exp (-(c * x.val 0)) = 1
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩
  have hFv : ∀ x i, (F x).val i =
      ![Complex.exp (c * x.val 0), Complex.exp (-(c * x.val 0))] i := fun _ _ => rfl
  have hx0 : Continuous fun x : ↥(Set.univ : Set (Fin 1 → ℂ)) => c * x.val 0 :=
    continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)
  have hFc : Continuous F := Continuous.subtype_mk
    (Continuous.matrixVecCons (Complex.continuous_exp.comp hx0)
      (Continuous.matrixVecCons (Complex.continuous_exp.comp hx0.neg) continuous_const)) _
  obtain ⟨G, ⟨p, hp⟩, hG⟩ := h 1 2 Set.univ Z Y hX hZ hY (Set.subset_univ _) f hf
    ⟨F, hFc, fun z => by
      apply Subtype.ext
      funext i
      rw [hFv, hfv]
      rcases (z.property : z.val 0 = 0 ∨ z.val 0 = 1) with hz | hz
      · fin_cases i <;> simp [hz]
      · fin_cases i
        · norm_num [hz, hc]
        · norm_num [hz, hc, Complex.exp_neg]⟩
  have hprod : p 0 * p 1 = 1 := MvPolynomial.funext fun x => by
    have hy : (G ⟨x, trivial⟩).val 0 * (G ⟨x, trivial⟩).val 1 = 1 := (G ⟨x, trivial⟩).property
    have h0 : (G ⟨x, trivial⟩).val 0 = MvPolynomial.eval x (p 0) := hp _ 0
    have h1 : (G ⟨x, trivial⟩).val 1 = MvPolynomial.eval x (p 1) := hp _ 1
    rw [map_mul, map_one, ← h0, ← h1]
    exact hy
  obtain ⟨a, -, ha⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (IsUnit.of_mul_eq_one _ hprod)
  have e0 : (G ⟨fun _ => 0, Set.mem_univ _⟩).val 0 = (f ⟨fun _ => 0, Or.inl rfl⟩).val 0 :=
    congrArg (fun y : Y => y.val 0) (hG ⟨fun _ => 0, Or.inl rfl⟩)
  have e1 : (G ⟨fun _ => 1, Set.mem_univ _⟩).val 0 = (f ⟨fun _ => 1, Or.inr rfl⟩).val 0 :=
    congrArg (fun y : Y => y.val 0) (hG ⟨fun _ => 1, Or.inr rfl⟩)
  rw [hp, hfv, ha, MvPolynomial.eval_C] at e0 e1
  norm_num at e0 e1
  rw [e0] at e1
  norm_num at e1
