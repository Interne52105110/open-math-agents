import OMAStatements.S_mo_20171
import Mathlib

/-!
The cells of distinct grid points are disjoint (a point of a cell determines the anchor by
coordinatewise floors), measurable, and of volume one. On a cell, f x ≤ M f (anchor) and
f (anchor) ≤ M f x. The simplex of size n is covered by the cells (take floors), and every
cell lies in the simplex of size n + m. Integrating the pointwise bounds over the disjoint
union of the cells gives both inequalities.
-/

open MeasureTheory OMA.S_mo_20171 in
theorem OMA.solution : type_of% @OMA.S_mo_20171.main := by
  intro m n g L hg hL f S M
  have hf : Measurable f := (Real.measurable_exp.comp hg).ennreal_ofReal
  have hup : ∀ (a : Grid m n) x, x ∈ cell a → f x ≤ M * f (anchor a) := by
    intro a x hx
    have h := (abs_le.1 (hL a x hx)).2
    show ENNReal.ofReal (Real.exp (g x)) ≤
      ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (Real.exp (g (anchor a)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hdown : ∀ (a : Grid m n) x, x ∈ cell a → f (anchor a) ≤ M * f x := by
    intro a x hx
    have h := (abs_le.1 (hL a x hx)).1
    show ENNReal.ofReal (Real.exp (g (anchor a))) ≤
      ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (Real.exp (g x))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hvol : ∀ a : Grid m n, volume (cell a) = 1 := by
    intro a
    rw [show cell a = Set.univ.pi (fun i => Set.Ico (anchor a i) (anchor a i + 1)) from rfl,
      Real.volume_pi_Ico]
    simp
  have hmeas : ∀ a : Grid m n, MeasurableSet (cell a) :=
    fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hdisj : Pairwise (Function.onFun Disjoint (cell : Grid m n → Set (Fin m → ℝ))) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x hxa hxb => hab ?_
    apply Subtype.ext
    funext i
    apply Fin.ext
    have ha := Set.mem_univ_pi.1 hxa i
    have hb := Set.mem_univ_pi.1 hxb i
    have h0 : 0 ≤ x i := le_trans (Nat.cast_nonneg ((a.val i : ℕ))) ha.1
    have e1 : ⌊x i⌋₊ = (a.val i : ℕ) := (Nat.floor_eq_iff h0).2 ⟨ha.1, ha.2⟩
    have e2 : ⌊x i⌋₊ = (b.val i : ℕ) := (Nat.floor_eq_iff h0).2 ⟨hb.1, hb.2⟩
    exact e1.symm.trans e2
  have hU : ∀ h : (Fin m → ℝ) → ENNReal,
      ∫⁻ x in ⋃ a : Grid m n, cell a, h x =∑ a : Grid m n, ∫⁻ x in cell a, h x := by
    intro h
    rw [lintegral_iUnion hmeas hdisj, tsum_fintype]
  have hsub : simplex m n ⊆ ⋃ a : Grid m n, cell a := by
    intro x hx
    obtain ⟨hx0, hxs⟩ := hx
    have hfl : ∀ i, (⌊x i⌋₊ : ℝ) ≤ x i := fun i => Nat.floor_le (hx0 i)
    have hsum : ∑ i, ⌊x i⌋₊ ≤ n := by
      have : (∑ i, (⌊x i⌋₊ : ℝ)) ≤ n := (Finset.sum_le_sum fun i _ => hfl i).trans hxs
      exact_mod_cast this
    have hlt : ∀ i, ⌊x i⌋₊ < n + 1 := fun i => Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le ⌊x j⌋₊) (Finset.mem_univ i)).trans hsum)
    refine Set.mem_iUnion.2 ⟨⟨fun i => ⟨⌊x i⌋₊, hlt i⟩, hsum⟩, ?_⟩
    exact Set.mem_univ_pi.2 fun i => ⟨hfl i, Nat.lt_floor_add_one (x i)⟩
  have hsub2 : ⋃ a : Grid m n, cell a ⊆ simplex m ((n : ℝ) + m) := by
    intro x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    have hi := Set.mem_univ_pi.1 ha
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (n : ℝ) + m
    refine ⟨fun i => le_trans (Nat.cast_nonneg ((a.val i : ℕ))) (hi i).1, ?_⟩
    have h1 : ∑ i, x i ≤ ∑ i, (anchor a i + 1) := Finset.sum_le_sum fun i _ => (hi i).2.le
    have h2 : ∑ i, anchor a i ≤ n := by
      have : ∑ i, ((a.val i : ℕ)) ≤ n := a.2
      show ∑ i, (((a.val i : ℕ)) : ℝ) ≤ n
      exact_mod_cast this
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    linarith
  refine ⟨?_, ?_⟩
  · calc ∫⁻ x in simplex m n, f x ≤ ∫⁻ x in ⋃ a : Grid m n, cell a, f x := lintegral_mono_set hsub
      _ = ∑ a : Grid m n, ∫⁻ x in cell a, f x := hU f
      _ ≤ ∑ a : Grid m n, ∫⁻ _ in cell a, M * f (anchor a) :=
          Finset.sum_le_sum fun a _ => setLIntegral_mono measurable_const (hup a)
      _ = ∑ a : Grid m n, M * f (anchor a) := by simp only [setLIntegral_const, hvol, mul_one]
      _ = M * S := (Finset.mul_sum _ _ _).symm
  · show ∑ a : Grid m n, f (anchor a) ≤ M * ∫⁻ x in simplex m ((n : ℝ) + m), f x
    calc ∑ a : Grid m n, f (anchor a) = ∑ a : Grid m n, ∫⁻ _ in cell a, f (anchor a) := by
          simp only [setLIntegral_const, hvol, mul_one]
      _ ≤ ∑ a : Grid m n, ∫⁻ x in cell a, M * f x :=
          Finset.sum_le_sum fun a _ => setLIntegral_mono (hf.const_mul M) (hdown a)
      _ = ∫⁻ x in ⋃ a : Grid m n, cell a, M * f x := (hU _).symm
      _ = M * ∫⁻ x in ⋃ a : Grid m n, cell a, f x := lintegral_const_mul M hf
      _ ≤ M * ∫⁻ x in simplex m ((n : ℝ) + m), f x :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub2) zero_le
