import OMAStatements.S_mo_413621

/-!
For real `s ≠ 0` let `P = !![1, 1, 1; 0, s, i s; 0, 0, s²]` and `d = (0, s², i s²)`. Then

* `A = P diag(d) P⁻¹ = !![0, s, 0; 0, s², i (i - 1) s; 0, 0, i s²]`,
* `B = P diag(conj d) P⁻¹ = !![0, s, -2 i; 0, s², i (-i - 1) s; 0, 0, -i s²]`.

With `s = 1 / (n + 1)` this gives `A → 0` while `B → !![0, 0, -2 i; 0, 0, 0; 0, 0, 0]`.
The other family is the zero one (`P = 1`, `d = 0`), whose limit is `0`.
-/

open OMA.S_mo_413621
open Filter Matrix
open scoped Topology

namespace MO413621

/-- The limit of the second family. -/
noncomputable def L1 : M := !![0, 0, -(2 * Complex.I); 0, 0, 0; 0, 0, 0]

/-- The matrices `A`, as a function of the parameter. -/
noncomputable def FA (s : ℂ) : M :=
  s • !![0, 1, 0; 0, 0, Complex.I * (Complex.I - 1); 0, 0, 0]
    + s ^ 2 • !![0, 0, 0; 0, 1, 0; 0, 0, Complex.I]

/-- The matrices `B`, as a function of the parameter. -/
noncomputable def FB (s : ℂ) : M :=
  L1 + s • !![0, 1, 0; 0, 0, Complex.I * (-Complex.I - 1); 0, 0, 0]
    + s ^ 2 • !![0, 0, 0; 0, 1, 0; 0, 0, -Complex.I]

/-- The eigenvector matrix. -/
noncomputable def PP (s : ℂ) : M := !![1, 1, 1; 0, s, Complex.I * s; 0, 0, s ^ 2]

/-- The parameter sequence. -/
noncomputable def sr (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem conjImage (s : ℝ) (hs : s ≠ 0) : ConjImage (FA s) (FB s) := by
  refine ⟨PP s, ![0, (s : ℂ) ^ 2, Complex.I * (s : ℂ) ^ 2], ?_, ?_, ?_⟩
  · have h : (PP s).det = (s : ℂ) ^ 3 := by
      rw [PP, Matrix.det_fin_three]
      simp
      ring
    rw [h]
    exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FA, PP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring
  · have hd : (fun j => star ((![0, (s : ℂ) ^ 2, Complex.I * (s : ℂ) ^ 2] : Fin 3 → ℂ) j))
        = ![0, (s : ℂ) ^ 2, -Complex.I * (s : ℂ) ^ 2] := by
      funext j
      fin_cases j <;> simp
    rw [hd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FB, L1, PP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring

theorem tend_s : Tendsto (fun n : ℕ => ((sr n : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Complex.ofReal_zero] at h
  exact h

theorem cont_FA : Continuous FA :=
  (continuous_id.smul continuous_const).add ((continuous_id.pow 2).smul continuous_const)

theorem cont_FB : Continuous FB :=
  (continuous_const.add (continuous_id.smul continuous_const)).add
    ((continuous_id.pow 2).smul continuous_const)

theorem FA_zero : FA 0 = 0 := by simp [FA]

theorem FB_zero : FB 0 = L1 := by simp [FB]

/-- The two families `A`. -/
noncomputable def AA (b : Bool) : ℕ → M :=
  match b with
  | true => fun n => FA (sr n)
  | false => fun _ => 0

/-- The two families `B`. -/
noncomputable def BB (b : Bool) : ℕ → M :=
  match b with
  | true => fun n => FB (sr n)
  | false => fun _ => 0

/-- The two limits. -/
noncomputable def LL (b : Bool) : M :=
  match b with
  | true => L1
  | false => 0

end MO413621

open MO413621 in
theorem OMA.solution : type_of% @OMA.S_mo_413621.main := by
  refine ⟨AA, BB, LL, ?_, ?_⟩
  · intro h
    have h1 : (0 : ℂ) = -(2 * Complex.I) := congrFun (congrFun h 0) 2
    simp at h1
  · intro b
    cases b
    · refine ⟨fun n => ⟨1, 0, ?_, ?_, ?_⟩, tendsto_const_nhds, tendsto_const_nhds⟩
      · simp
      · simp [AA]
      · simp [BB]
    · refine ⟨fun n => conjImage (sr n) (one_div_ne_zero (Nat.cast_add_one_ne_zero n)), ?_, ?_⟩
      · have h := (cont_FA.tendsto 0).comp tend_s
        rw [FA_zero] at h
        exact h
      · have h := (cont_FB.tendsto 0).comp tend_s
        rw [FB_zero] at h
        exact h
