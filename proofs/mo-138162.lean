import OMAStatements.S_mo_138162
import Mathlib

/-!
Flatten the matrices A i to vectors v i. Choose a maximal linearly independent family among
them, indexed by a finite set S; its span contains every v i, hence the flattened P - A₀.
Write P - A₀ as a combination with coefficients supported in S. The matrix B of the statement
has independent columns, so Bᵀ B is invertible, and the least-squares formula returns exactly
these coefficients since the flattened P - A₀ is B times the coefficient vector.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  intro n m A₀ P A _ hex
  obtain ⟨x0, hx0⟩ := hex
  obtain ⟨v, hvs⟩ : ∃ v : Fin m → Fin n × Fin n → ℝ,
      ∀ (r : ℝ) (i : Fin m) (p : Fin n × Fin n), (r • v i) p = r * A i p.1 p.2 :=
    ⟨fun i p => A i p.1 p.2, fun _ _ _ => rfl⟩
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℝ) (v := v)
    (s := ∅) (t := Set.univ) (linearIndepOn_empty ℝ v) (Set.empty_subset _)
  obtain ⟨S, hSb⟩ : ∃ S : Finset (Fin m), (↑S : Set (Fin m)) = b :=
    ⟨(Set.toFinite b).toFinset, Set.Finite.coe_toFinset _⟩
  have hli2 : LinearIndepOn ℝ v (↑S : Set (Fin m)) := by
    rw [hSb]
    exact hli
  have hliS : LinearIndependent ℝ (fun i : S => v i) := hli2
  have hmem : (fun p : Fin n × Fin n => (P - A₀) p.1 p.2) ∈ Submodule.span ℝ (v '' b) := by
    have hc : (fun p : Fin n × Fin n => (P - A₀) p.1 p.2) = ∑ i, x0 i • v i := by
      funext p
      calc (P - A₀) p.1 p.2 = (∑ i, x0 i • A i) p.1 p.2 := by rw [← hx0, add_sub_cancel_left]
        _ = ∑ i, (x0 i • A i) p.1 p.2 := Matrix.sum_apply _ _ _ _
        _ = ∑ i, (x0 i • v i) p := Finset.sum_congr rfl (fun i _ => (hvs _ _ _).symm)
        _ = (∑ i, x0 i • v i) p := (Finset.sum_apply _ _ _).symm
    rw [hc]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (hspan ⟨i, Set.mem_univ i, rfl⟩))
  obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem
  have hlS : l ∈ Finsupp.supported ℝ ℝ (↑S : Set (Fin m)) := by
    rw [hSb]
    exact hl
  have hsum : (S.sum fun i => l i • v i) = fun p : Fin n × Fin n => (P - A₀) p.1 p.2 :=
    (Finsupp.linearCombination_apply_of_mem_supported ℝ hlS).symm.trans hlc
  have hzero : ∀ i ∉ S, l i = 0 := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_coe.mp (hlS (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))))
  have hfull : ∑ i, l i • v i = fun p : Fin n × Fin n => (P - A₀) p.1 p.2 :=
    (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hzero i hi, zero_smul])).symm.trans hsum
  refine ⟨S, fun i => l i, ?_⟩
  intro B
  have hinj : Function.Injective (Bᵀ * B).mulVec := by
    intro y z hyz
    have h0 : (Bᴴ * B) *ᵥ (y - z) = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hyz
    have hBd := (Matrix.conjTranspose_mul_self_mulVec_eq_zero B (y - z)).mp h0
    have hd0 : ∑ i : S, (y - z) i • v i = 0 := by
      funext p
      have hp := congrFun hBd p
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl
        (fun i _ => (hvs ((y - z) i) i p).trans (mul_comm _ _))).trans hp
    have hall := Fintype.linearIndependent_iff.mp hliS (y - z) hd0
    exact sub_eq_zero.mp (funext hall)
  have hdet : IsUnit (Bᵀ * B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hBy : B *ᵥ (fun i : S => l i) = fun p : Fin n × Fin n => (P - A₀) p.1 p.2 := by
    funext p
    have h1 := congrFun hsum p
    rw [Finset.sum_apply] at h1
    rw [← h1, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl (fun i _ => (mul_comm _ _).trans (hvs _ _ _).symm)
  refine ⟨hdet, ?_, hzero, ?_⟩
  · intro i
    rw [← hBy, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · ext j k
    have e1 : (A₀ + ∑ i, l i • A i) j k = A₀ j k + ∑ i, l i * A i j k :=
      congrArg (fun z => A₀ j k + z) (Matrix.sum_apply j k Finset.univ (fun i => l i • A i))
    have e2 : ∑ i, l i * A i j k = (P - A₀) j k := by
      have h1 := congrFun hfull (j, k)
      rw [Finset.sum_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl (fun i _ => (hvs (l i) i (j, k)).symm)
    rw [e1, e2, Matrix.sub_apply]
    ring
