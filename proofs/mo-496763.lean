import OMAStatements.S_mo_496763
import Mathlib

/-!
Use a square-zero ideal of continuous functions, on which a derivation can act
by an arbitrary linear map. A continuous bijection would cover the affine slice
with scalar part one by Borel sets of bounded output. Baire category then
bounds the linear map on a ball, contradicting its values on coordinate functions.
-/

open OMA.S_mo_496763 TrivSqZeroExt Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496763.main) := by
  classical
  intro H
  let X := ULift (ℕ → Fin 2)
  let V := C(X, ℝ)
  let e : ℕ → V := fun i =>
    ⟨fun x => ((x.down i).val : ℝ),
      (continuous_of_discreteTopology (f := fun a : Fin 2 => (a.val : ℝ))).comp
        ((continuous_apply i).comp continuous_uliftDown)⟩
  have he (i : ℕ) : ‖e i‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ one_pos.le).2
    intro x
    change ‖((x.down i).val : ℝ)‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (show (x.down i).val ≤ 1 by omega)
  have hi : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s f hf i his
    let x : X := ULift.up (fun j => if i = j then 1 else 0)
    have h := congrArg (fun g : V => g x) hf
    change (∑ j ∈ s, f j • (e j : C(X, ℝ))) x = (0 : C(X, ℝ)) x at h
    rw [ContinuousMap.sum_apply, Finset.sum_eq_single_of_mem i his] at h
    · simpa [e, x, V] using h
    · intro j _ hj
      simp [e, x, V, Ne.symm hj]
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℝ e).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hi)
  let T : V →ₗ[ℝ] V := (Finsupp.linearCombination ℝ (fun i : ℕ => (i : ℝ) • (1 : V))).comp g
  have hT (i : ℕ) : T (e i) = (i : ℝ) • (1 : V) := by
    have h := LinearMap.congr_fun hg (Finsupp.single i 1)
    simp at h
    simp [T, h]
  let E := TrivSqZeroExt ℝ V
  let D : (TrivSqZeroExt ℝ V) →ₗ[ℝ] (TrivSqZeroExt ℝ V) :=
    { toFun := fun x => inr (T x.snd)
      map_add' := by intros; simp [inr_add]
      map_smul' := by intros; simp [inr_smul] }
  have hd (x : (TrivSqZeroExt ℝ V)) : D x = inr (T x.snd) := rfl
  let A : GuntherData 1 :=
    { E := (TrivSqZeroExt ℝ V)
      deriv := fun _ => D
      deriv_leibniz := by
        intro i x y
        apply TrivSqZeroExt.ext
        · simp [hd]
        · simp [hd, op_smul_eq_smul, add_comm]
      deriv_comm := by intros; rfl
      B := fun x y => x.fst • D y
      B_add_left := by intros; simp [add_smul]
      B_add_right := by intros; simp [smul_add]
      B_smul_left := by intros; simp [mul_smul]
      B_smul_right := by intros; rw [map_smul, smul_comm]
      divForm := by
        refine ⟨fun _ x y => x.fst • y, 1, ?_, ?_, ?_, ?_⟩
        · intros; simp [add_smul]
        · intros; simp [smul_add]
        · intro x; simp
        · intro i x
          rw [one_mul, sq]
          exact (norm_smul_le x.fst x).trans (mul_le_mul_of_nonneg_right
            (by rw [TrivSqZeroExt.norm_def x]; exact le_add_of_nonneg_right (norm_nonneg _))
            (norm_nonneg _)) }
  obtain ⟨φ, hc, hb, c, h⟩ := H 1 A
  change E → E at φ
  change Continuous φ at hc
  change Function.Bijective φ at hb
  change ∀ x : E, ‖(φ x).fst • D (φ x)‖ ≤ c * ‖x‖ ^ 2 at h
  have : SecondCountableTopology X := (Homeomorph.ulift : X ≃ₜ (ℕ → Fin 2)).secondCountableTopology
  have : SecondCountableTopology E := inferInstanceAs (SecondCountableTopology (ℝ × V))
  borelize E
  borelize V
  let a : V → E := fun v => 1 + inr v
  have ha : Continuous a := continuous_const.add continuous_inr
  let S (n : ℕ) := a ⁻¹' (φ '' Metric.closedBall 0 (n : ℝ))
  have hs (n : ℕ) : MeasurableSet (S n) :=
    ha.measurable ((hc.measurableEmbedding hb.1).measurableSet_image' measurableSet_closedBall)
  have bound (n : ℕ) (v : V) (hv : v ∈ S n) : ‖T v‖ ≤ |c| * (n : ℝ)^2 := by
    obtain ⟨u, hu, heq⟩ := hv
    have hh := h u
    rw [heq] at hh
    simp [a, hd, E] at hh
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact hh.trans (mul_le_mul (le_abs_self _) (by gcongr) (sq_nonneg _) (abs_nonneg _))
  choose U ho hu using fun n => (hs n).residualEq_isOpen
  have hr : ∀ᶠ v in residual V, ∀ n, v ∈ S n ↔ v ∈ U n :=
    eventually_countable_forall.mpr fun n => (hu n).mono fun _ hz => Iff.of_eq hz
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hr).nonempty
  obtain ⟨u, heq⟩ := hb.2 (a x)
  obtain ⟨n, hn⟩ := exists_nat_gt ‖u‖
  have hxu : x ∈ U n := (hx n).mp ⟨u, by simpa using hn.le, heq⟩
  obtain ⟨r, hrp, hrx⟩ := Metric.isOpen_iff.mp (ho n) x hxu
  let M := |c| * (n : ℝ)^2
  obtain ⟨i, hi⟩ := exists_nat_gt ((M + M) / (r / 2))
  let v := (r / 2) • e i
  have hv : x + v ∈ U n := by
    apply hrx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [he i]
  have ht : Tendsto (fun y : V => y + v) (residual V) (residual V) :=
    tendsto_residual_of_isOpenMap (continuous_id.add continuous_const) (Homeomorph.addRight v).isOpenMap
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (dense_of_mem_residual (hr.and (ht.eventually hr)) x)
    (U n ∩ (fun z => z + v) ⁻¹' U n)
    ((ho n).inter ((ho n).preimage (continuous_id.add continuous_const))) ⟨hxu, hv⟩
  have hle : ‖T v‖ ≤ M + M := by
    calc
      _ = ‖T (y + v) - T y‖ := by rw [map_add, add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        (bound n _ ((hy'.2 n).mpr hy.2)) (bound n _ ((hy'.1 n).mpr hy.1)))
  dsimp [v] at hle
  rw [map_smul, hT, norm_smul, norm_smul, norm_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_one, mul_comm] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ (by positivity)).mp hi)
