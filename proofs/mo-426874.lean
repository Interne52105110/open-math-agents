import OMAStatements.S_mo_426874
import Mathlib

/-!
Take `I = Fin (m+2)` with `b (m+1) ≥ 2`, `δ = 1/2` and `ε` small. The box `[0,ε]^(m+2)` lies in `S`,
and on it every factor equals `(δ/ε)^b`, so the integrand is at least `((δ/ε)^2)^(m+2)`.
Hence the integral is at least `((δ/ε)^2 ε)^(m+2) = (δ^2/ε)^(m+2)`, which exceeds the fixed bound
once `ε` is small.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_426874.main := by
  intro b hb0 hb1 ⟨C, k, hC, hk, h⟩
  set m : ℕ := ⌈2 / b⌉₊ with hmdef
  have hm : 2 ≤ b * ((m + 1 : ℕ) : ℝ) := by
    have h1 : 2 / b ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hb0] at h1
    push_cast
    nlinarith
  set R : ℝ := C ^ Fintype.card (Fin (m + 2)) *
    (1 / 2 : ℝ) ^ (k * (Fintype.card (Fin (m + 2)) : ℝ)) with hRdef
  have hR : 0 ≤ R := by positivity
  set ε : ℝ := 1 / (4 * (R + 2)) with hεdef
  have hεpos : 0 < ε := by positivity
  have hεδ : ε < 1 / 2 := by
    rw [hεdef, div_lt_iff₀ (by positivity)]
    linarith
  have h1 := h (Fin (m + 2)) (1 / 2) ε hεpos hεδ (by norm_num)
  dsimp only at h1
  set x : ℝ := (1 / 2) / ε with hxdef
  have hx : x = 2 * (R + 2) := by
    rw [hxdef, hεdef]
    field_simp
    norm_num
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hbox : Set.Icc (0 : Fin (m + 2) → ℝ) (fun _ => ε) ⊆
      {a : Fin (m + 2) → ℝ | (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ i, ∃ j, j ≠ i ∧ |a i - a j| < 1 / 2} := by
    intro a ha
    have hai : ∀ i, 0 ≤ a i ∧ a i ≤ ε := fun i => ⟨ha.1 i, ha.2 i⟩
    refine ⟨fun i => ⟨(hai i).1, by linarith [(hai i).2]⟩, fun i => ?_⟩
    refine ⟨if i = 0 then 1 else 0, ?_, ?_⟩
    · split_ifs with hi
      · rw [hi]; exact Fin.zero_ne_one.symm
      · exact Ne.symm hi
    · have h2 := hai (if i = 0 then 1 else 0)
      rw [abs_sub_lt_iff]
      constructor <;> linarith [hai i]
  have hlow : ∀ a ∈ Set.Icc (0 : Fin (m + 2) → ℝ) (fun _ => ε),
      ENNReal.ofReal ((x ^ 2) ^ (m + 2)) ≤ ENNReal.ofReal
          (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (· ≠ i),
            ((1 / 2 : ℝ) / min (max ε |a i - a j|) (1 / 2)) ^ b) := by
    intro a ha
    apply ENNReal.ofReal_le_ofReal
    have hai : ∀ i, 0 ≤ a i ∧ a i ≤ ε := fun i => ⟨ha.1 i, ha.2 i⟩
    have heq : (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (· ≠ i),
        ((1 / 2 : ℝ) / min (max ε |a i - a j|) (1 / 2)) ^ b) =
        ∏ i : Fin (m + 2), ∏ _j ∈ Finset.univ.filter (· ≠ i), x ^ b := by
      refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
      have habs : |a i - a j| ≤ ε := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [hai i, hai j]
      rw [max_eq_left habs, min_eq_left hεδ.le, hxdef]
    rw [heq]
    have hcard : ∀ i : Fin (m + 2), (Finset.univ.filter (· ≠ i)).card = m + 1 := by
      intro i
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      rfl
    simp only [Finset.prod_const, hcard, Finset.card_univ, Fintype.card_fin]
    apply pow_le_pow_left₀ (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hm
  have hvol : volume (Set.Icc (0 : Fin (m + 2) → ℝ) (fun _ => ε)) =
      ENNReal.ofReal ε ^ (m + 2) := by
    rw [Real.volume_Icc_pi]
    simp
  have hchain : ENNReal.ofReal ((x ^ 2) ^ (m + 2)) * ENNReal.ofReal ε ^ (m + 2) ≤
      ENNReal.ofReal R := by
    rw [← hvol, ← setLIntegral_const]
    calc _ ≤ _ := lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hlow)
      _ ≤ _ := lintegral_mono_set hbox
      _ ≤ _ := h1
  rw [← ENNReal.ofReal_pow hεpos.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff hR, ← mul_pow] at hchain
  have hx2 : x ^ 2 * ε = R + 2 := by
    rw [hx, hεdef]
    field_simp
    ring
  rw [hx2] at hchain
  have h3 : R + 2 ≤ (R + 2) ^ (m + 2) := le_self_pow₀ (by linarith) (by omega)
  linarith
