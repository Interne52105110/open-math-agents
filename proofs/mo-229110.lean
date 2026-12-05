import OMAStatements.S_mo_229110
import Mathlib

/-!
Rotate the given unitary coframe by the phase on its first coordinate: this keeps the metric and
the Kähler form and multiplies the complex volume by the phase. Then the product coframe with the
circle coordinate sends the form ω ∧ dt + Re (phase Ω) to the standard positive 3-form, which is a
polynomial identity in the real coordinates.
-/

open OMA.S_mo_229110 in
theorem OMA.solution : type_of% @OMA.S_mo_229110.main := by
  intro M V _ _ g ω Ω hframe phase hphase p
  obtain ⟨e, hg, hω, hΩ⟩ := hframe p
  have hc : phase * (starRingEnd ℂ) phase = 1 := by
    rw [Complex.mul_conj, hphase, Complex.ofReal_one]
  have hc' : (starRingEnd ℂ) phase * phase = 1 := by rw [mul_comm, hc]
  have hext : ∀ f h : C3, f 0 = h 0 → f 1 = h 1 → f 2 = h 2 → f = h :=
    fun f h h0 h1 h2 => funext fun i => by fin_cases i; exacts [h0, h1, h2]
  let D : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ![phase * x 0, x 1, x 2]
      invFun := fun x => ![(starRingEnd ℂ) phase * x 0, x 1, x 2]
      map_add' := fun x y =>
        hext _ _ (by show phase * (x 0 + y 0) = phase * x 0 + phase * y 0; ring) rfl rfl
      map_smul' := fun r x =>
        hext _ _ (by
          show phase * (r • x 0) = r • (phase * x 0)
          rw [Complex.real_smul, Complex.real_smul]
          ring) rfl rfl
      left_inv := fun x =>
        hext _ _ (by
          show (starRingEnd ℂ) phase * (phase * x 0) = x 0
          rw [← mul_assoc, hc', one_mul]) rfl rfl
      right_inv := fun x =>
        hext _ _ (by
          show phase * ((starRingEnd ℂ) phase * x 0) = x 0
          rw [← mul_assoc, hc, one_mul]) rfl rfl }
  have hD0 : ∀ x, D x 0 = phase * x 0 := fun _ => rfl
  have hD1 : ∀ x, D x 1 = x 1 := fun _ => rfl
  have hD2 : ∀ x, D x 2 = x 2 := fun _ => rfl
  have hmet : ∀ x y, metric (D x) (D y) = metric x y := by
    intro x y
    simp only [metric, Fin.sum_univ_three, hD0, hD1, hD2]
    rw [map_mul, mul_mul_mul_comm, hc, one_mul]
  have hkah : ∀ x y, kahler (D x) (D y) = kahler x y := by
    intro x y
    simp only [kahler, Fin.sum_univ_three, hD0, hD1, hD2]
    rw [map_mul, mul_mul_mul_comm, hc', one_mul]
  have hvol : ∀ x y z, volume (D x) (D y) (D z) = phase * volume x y z := by
    intro x y z
    simp [volume, Matrix.det_fin_three, hD0, hD1, hD2]
    ring
  have hid : ∀ (a b c : C3) (s t r : ℝ), kahler a b * r + kahler b c * s + kahler c a * t +
      (volume a b c).re = positive (coords (a, s)) (coords (b, t)) (coords (c, r)) := by
    intro a b c s t r
    simp [kahler, volume, positive, wedge3, coords, Fin.sum_univ_three, Matrix.det_fin_three]
    ring
  let K : (C3 × ℝ) ≃ₗ[ℝ] R7 :=
    { toFun := coords
      invFun := fun r => (![⟨r 0, r 1⟩, ⟨r 2, r 3⟩, ⟨r 4, r 5⟩], r 6)
      map_add' := fun v w => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun c v => funext fun i => by fin_cases i <;> simp [coords]
      left_inv := fun v => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun r => funext fun i => by fin_cases i <;> rfl }
  refine ⟨⟨e.trans D, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩,
    ⟨(LinearEquiv.prodCongr (e.trans D) (LinearEquiv.refl ℝ ℝ)).trans K, fun u v w => ?_⟩⟩
  · rw [hg]
    exact (hmet (e x) (e y)).symm
  · rw [hω]
    exact (hkah (e x) (e y)).symm
  · rw [hΩ]
    exact (hvol (e x) (e y) (e z)).symm
  · have h := hid (D (e u.1)) (D (e v.1)) (D (e w.1)) u.2 v.2 w.2
    rw [hkah, hkah, hkah, hvol] at h
    rw [hω, hω, hω, hΩ]
    exact h
