import OMAStatements.S_mo_324975
import Mathlib

/-!
Every tableau weight is a product of unit numbers, so it has norm 1 (first bound).
Near the diagonal, each weight is within `n u` of `z ^ n` (with `z = t 0`), and for unit numbers
`Re (v * conj Z) = 1 - ‖v - Z‖² / 2`, which gives the second bound.
For the third, change one entry `i ↔ j` in the last nonempty column (of height `k < d`, so any
`k`-subset is allowed there): two tableaux with weights `t i * A` and `t j * A`, `‖A‖ = 1`,
whose sum has norm `‖t i + t j‖ = √(4 - ‖t i - t j‖²)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324975.main := by
  intro w d h hanti t ht u hu
  dsimp only
  have hcomp : ∀ v : ℂ, ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := fun v => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hunit : ∀ v : ℂ, ‖v‖ = 1 → v.re * v.re + v.im * v.im = 1 := fun v hv => by
    rw [← hcomp, hv]
    norm_num
  have hwt : ∀ T : OMA.S_mo_324975.Filling w d, ‖OMA.S_mo_324975.weight t T‖ = 1 := by
    intro T
    unfold OMA.S_mo_324975.weight
    rw [norm_prod]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [norm_prod]
    exact Finset.prod_eq_one fun x _ => ht x
  have hmem : ∀ T, T ∈ OMA.S_mo_324975.tabs d h ↔ OMA.S_mo_324975.Valid h T := by
    intro T
    simp [OMA.S_mo_324975.tabs]
  have hA : ‖OMA.S_mo_324975.schur h t‖ ≤ ((OMA.S_mo_324975.tabs d h).card : ℝ) := by
    unfold OMA.S_mo_324975.schur
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hwt]
  refine ⟨hA, fun hclose => ?_, fun hle hc0 hij => ?_⟩
  · have hD0 : (0:ℝ) ≤ ((OMA.S_mo_324975.tabs d h).card : ℝ) := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have hw1 : ∀ T : OMA.S_mo_324975.Filling w 0, OMA.S_mo_324975.weight t T = 1 := by
        intro T
        unfold OMA.S_mo_324975.weight
        refine Finset.prod_eq_one fun c _ => ?_
        rw [Finset.eq_empty_of_isEmpty (T c), Finset.prod_empty]
      have hs : OMA.S_mo_324975.schur h t = ((OMA.S_mo_324975.tabs 0 h).card : ℂ) := by
        unfold OMA.S_mo_324975.schur
        simp [hw1]
      rw [hs, Complex.norm_natCast]
      nlinarith [mul_nonneg hD0 (sq_nonneg ((∑ c, (h c : ℝ)) * u))]
    · have hz1 : ‖t ⟨0, hd⟩‖ = 1 := ht _
      have hZ1 : ‖∏ c, t ⟨0, hd⟩ ^ h c‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun c _ => by rw [norm_pow, hz1, one_pow]
      have G : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℂ), (∀ i, ‖f i‖ = 1) → (∀ i, ‖g i‖ = 1) →
          ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
        intro ι s f g hf hg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          have hP : ‖∏ i ∈ s, f i‖ = 1 := by
            rw [norm_prod]
            exact Finset.prod_eq_one fun i _ => hf i
          calc ‖f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i‖
              = ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by
                congr 1
                ring
            _ ≤ ‖(f a - g a) * ∏ i ∈ s, f i‖ + ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ :=
                norm_add_le _ _
            _ = ‖f a - g a‖ + ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
                rw [norm_mul, norm_mul, hP, hg a, mul_one, one_mul]
            _ ≤ ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := add_le_add le_rfl ih
      have hT : ∀ T ∈ OMA.S_mo_324975.tabs d h,
          ‖OMA.S_mo_324975.weight t T - ∏ c, t ⟨0, hd⟩ ^ h c‖ ≤ (∑ c, (h c : ℝ)) * u := by
        intro T hTm
        have hV := ((hmem T).mp hTm).1
        have e : ∏ c, t ⟨0, hd⟩ ^ h c = ∏ c, ∏ x ∈ T c, t ⟨0, hd⟩ := by
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [Finset.prod_const, hV c]
        rw [e]
        unfold OMA.S_mo_324975.weight
        refine (G Finset.univ (fun c => ∏ x ∈ T c, t x) (fun c => ∏ x ∈ T c, t ⟨0, hd⟩)
          (fun c => ?_) (fun c => ?_)).trans ?_
        · rw [norm_prod]
          exact Finset.prod_eq_one fun x _ => ht x
        · rw [norm_prod]
          exact Finset.prod_eq_one fun x _ => hz1
        · rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun c _ => ?_
          refine (G (T c) t (fun _ => t ⟨0, hd⟩) ht (fun _ => hz1)).trans ?_
          calc ∑ x ∈ T c, ‖t x - t ⟨0, hd⟩‖ ≤ ∑ _x ∈ T c, u :=
                Finset.sum_le_sum fun x _ => (hclose x ⟨0, hd⟩).le
            _ = (h c : ℝ) * u := by rw [Finset.sum_const, hV c, nsmul_eq_mul]
      have hre : ∀ v : ℂ, ‖v‖ = 1 → (v * (starRingEnd ℂ) (∏ c, t ⟨0, hd⟩ ^ h c)).re =
          1 - ‖v - ∏ c, t ⟨0, hd⟩ ^ h c‖ ^ 2 / 2 := by
        intro v hv
        have h1 := hunit v hv
        have h2 := hunit _ hZ1
        rw [hcomp, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im]
        linarith
      calc ((OMA.S_mo_324975.tabs d h).card : ℝ) * (1 - ((∑ c, (h c : ℝ)) * u) ^ 2 / 2)
          = ∑ _T ∈ OMA.S_mo_324975.tabs d h, (1 - ((∑ c, (h c : ℝ)) * u) ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ OMA.S_mo_324975.tabs d h,
            (OMA.S_mo_324975.weight t T * (starRingEnd ℂ) (∏ c, t ⟨0, hd⟩ ^ h c)).re := by
            refine Finset.sum_le_sum fun T hTm => ?_
            rw [hre _ (hwt T)]
            have := pow_le_pow_left₀ (norm_nonneg _) (hT T hTm) 2
            linarith
        _ = (OMA.S_mo_324975.schur h t * (starRingEnd ℂ) (∏ c, t ⟨0, hd⟩ ^ h c)).re := by
            unfold OMA.S_mo_324975.schur
            rw [Finset.sum_mul, Complex.re_sum]
        _ ≤ ‖OMA.S_mo_324975.schur h t * (starRingEnd ℂ) (∏ c, t ⟨0, hd⟩ ^ h c)‖ :=
            Complex.re_le_norm _
        _ = ‖OMA.S_mo_324975.schur h t‖ := by
            rw [norm_mul, Complex.norm_conj, hZ1, mul_one]
  · obtain ⟨c0, hc0pos, hc0lt⟩ := hc0
    obtain ⟨i, j, hij⟩ := hij
    have hne : i ≠ j := by
      rintro rfl
      simp at hij
      linarith
    classical
    have hPne : (Finset.univ.filter (fun c : Fin w => 0 < h c)).Nonempty :=
      ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0pos⟩⟩
    obtain ⟨cs, hcsdef⟩ : ∃ cs, cs = (Finset.univ.filter (fun c : Fin w => 0 < h c)).max' hPne :=
      ⟨_, rfl⟩
    have hcs : 0 < h cs := by
      rw [hcsdef]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hPne)).2
    have hcsmax : ∀ c, 0 < h c → c ≤ cs := fun c hc => by
      rw [hcsdef]
      exact Finset.le_max' _ c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hzero : ∀ e, cs < e → h e = 0 := fun e he => by
      by_contra hne'
      exact absurd (hcsmax e (Nat.pos_of_ne_zero hne')) (not_le.mpr he)
    have hkd : h cs < d := lt_of_le_of_lt (hanti (hcsmax c0 hc0pos)) hc0lt
    let base : Fin w → Finset (Fin d) := fun c => Finset.univ.filter (fun x : Fin d => x.val < h c)
    have hbb : ∀ c K, OMA.S_mo_324975.below (base c) K = min (h c) K := by
      intro c K
      simp only [OMA.S_mo_324975.below, base, Finset.filter_filter]
      have : Finset.univ.filter (fun x : Fin d => x.val < h c ∧ x.val < K) =
          Finset.univ.filter (fun x : Fin d => x.val < min (h c) K) :=
        Finset.filter_congr fun x _ => lt_min_iff.symm
      rw [this, Fin.card_filter_val_lt]
      have := hle c
      omega
    have hbl : ∀ (S : Finset (Fin d)) (K : ℕ), OMA.S_mo_324975.below S K ≤ min S.card K := by
      intro S K
      unfold OMA.S_mo_324975.below
      refine le_min (Finset.card_filter_le _ _) ?_
      calc (S.filter (fun x => x.val < K)).card
          ≤ (Finset.univ.filter (fun x : Fin d => x.val < K)).card := by
            refine Finset.card_le_card fun x hx => ?_
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨Finset.mem_univ _, hx.2⟩
        _ = min d K := Fin.card_filter_val_lt
        _ ≤ K := min_le_right _ _
    have hcardE : ((Finset.univ.erase i).erase j).card = d - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ.erase i).erase j) (n := h cs - 1) (by rw [hcardE]; omega)
    have hiR : i ∉ R := fun hi => by
      have := hRsub hi
      simp at this
    have hjR : j ∉ R := fun hj => by
      have := hRsub hj
      simp at this
    let F : Finset (Fin d) → OMA.S_mo_324975.Filling w d := fun S c => if c = cs then S else base c
    have hFv : ∀ S : Finset (Fin d), S.card = h cs → F S ∈ OMA.S_mo_324975.tabs d h := by
      intro S hS
      rw [hmem]
      refine ⟨fun c => ?_, fun c e hce K => ?_⟩
      · by_cases hc : c = cs
        · simp only [F, if_pos hc]
          rw [hS, hc]
        · simp only [F, if_neg hc, base]
          rw [Fin.card_filter_val_lt]
          have := hle c
          omega
      · by_cases he : e = cs
        · have hc : c ≠ cs := fun hc => by
            rw [hc, he] at hce
            exact lt_irrefl _ hce
          simp only [F, if_pos he, if_neg hc]
          rw [hbb]
          have h1 := hbl S K
          have h2 := hanti (show c ≤ cs by rw [← he]; exact hce.le)
          rw [hS] at h1
          omega
        · by_cases hc : c = cs
          · simp only [F, if_neg he, if_pos hc]
            rw [hbb, hzero e (by rw [← hc]; exact hce)]
            omega
          · simp only [F, if_neg he, if_neg hc]
            rw [hbb, hbb]
            have := hanti hce.le
            omega
    have hwF : ∀ S, OMA.S_mo_324975.weight t (F S) =
        (∏ x ∈ S, t x) * ∏ c ∈ Finset.univ.erase cs, ∏ x ∈ base c, t x := by
      intro S
      unfold OMA.S_mo_324975.weight
      rw [← Finset.mul_prod_erase Finset.univ (fun c => ∏ x ∈ F S c, t x) (Finset.mem_univ cs)]
      congr 1
      · simp [F]
      · refine Finset.prod_congr rfl fun c hc => ?_
        simp [F, Finset.ne_of_mem_erase hc]
    have hS0 : (insert i R).card = h cs := by
      rw [Finset.card_insert_of_notMem hiR, hRcard]
      omega
    have hS1 : (insert j R).card = h cs := by
      rw [Finset.card_insert_of_notMem hjR, hRcard]
      omega
    have hT0 := hFv _ hS0
    have hT1 := hFv _ hS1
    have hF01 : F (insert i R) ≠ F (insert j R) := by
      intro heq
      have hi : i ∈ F (insert j R) cs := heq ▸ (by simp [F] : i ∈ F (insert i R) cs)
      simp [F, hne, hiR] at hi
    have hpair : ‖OMA.S_mo_324975.weight t (F (insert i R)) +
        OMA.S_mo_324975.weight t (F (insert j R))‖ = ‖t i + t j‖ := by
      rw [hwF, hwF, Finset.prod_insert hiR, Finset.prod_insert hjR]
      have hA : ‖∏ x ∈ R, t x‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun x _ => ht x
      have hB : ‖∏ c ∈ Finset.univ.erase cs, ∏ x ∈ base c, t x‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun c _ => by
          rw [norm_prod]
          exact Finset.prod_eq_one fun x _ => ht x
      generalize (∏ x ∈ R, t x) = A at hA ⊢
      generalize (∏ c ∈ Finset.univ.erase cs, ∏ x ∈ base c, t x) = B at hB ⊢
      rw [show t i * A * B + t j * A * B = (t i + t j) * (A * B) by ring, norm_mul, norm_mul, hA,
        hB, mul_one, mul_one]
    have hpar : ‖t i + t j‖ ^ 2 = 4 - ‖t i - t j‖ ^ 2 := by
      rw [hcomp, hcomp]
      have h1 := hunit _ (ht i)
      have h2 := hunit _ (ht j)
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      linarith
    have hsq : ‖t i + t j‖ ≤ Real.sqrt (4 - u ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (t i + t j))]
      apply Real.sqrt_le_sqrt
      rw [hpar]
      nlinarith [norm_nonneg (t i - t j)]
    have h1' : F (insert j R) ∈ (OMA.S_mo_324975.tabs d h).erase (F (insert i R)) :=
      Finset.mem_erase.mpr ⟨hF01.symm, hT1⟩
    have hsplit : OMA.S_mo_324975.schur h t = (OMA.S_mo_324975.weight t (F (insert i R)) +
        OMA.S_mo_324975.weight t (F (insert j R))) + ∑ T ∈ ((OMA.S_mo_324975.tabs d h).erase
          (F (insert i R))).erase (F (insert j R)), OMA.S_mo_324975.weight t T := by
      unfold OMA.S_mo_324975.schur
      rw [← Finset.add_sum_erase _ _ hT0, ← Finset.add_sum_erase _ _ h1', add_assoc]
    have hrest : ‖∑ T ∈ ((OMA.S_mo_324975.tabs d h).erase (F (insert i R))).erase
        (F (insert j R)), OMA.S_mo_324975.weight t T‖ ≤
        ((((OMA.S_mo_324975.tabs d h).erase (F (insert i R))).erase (F (insert j R))).card : ℝ) :=
      (norm_sum_le _ _).trans (le_of_eq (by simp [hwt]))
    have hc2 : (((OMA.S_mo_324975.tabs d h).erase (F (insert i R))).erase (F (insert j R))).card
        + 2 = (OMA.S_mo_324975.tabs d h).card := by
      have e1 := Finset.card_erase_of_mem h1'
      have e2 := Finset.card_erase_of_mem hT0
      have p1 : 0 < ((OMA.S_mo_324975.tabs d h).erase (F (insert i R))).card :=
        Finset.card_pos.mpr ⟨_, h1'⟩
      omega
    have hc2' : ((OMA.S_mo_324975.tabs d h).card : ℝ) = (((OMA.S_mo_324975.tabs d h).erase
        (F (insert i R))).erase (F (insert j R))).card + 2 := by
      exact_mod_cast hc2.symm
    rw [hsplit]
    have := norm_add_le (OMA.S_mo_324975.weight t (F (insert i R)) +
        OMA.S_mo_324975.weight t (F (insert j R))) (∑ T ∈ ((OMA.S_mo_324975.tabs d h).erase
          (F (insert i R))).erase (F (insert j R)), OMA.S_mo_324975.weight t T)
    rw [hpair] at this
    linarith
