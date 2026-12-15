import OMAStatements.S_mo_464723
import Mathlib

/-!
Bézout gives one associate and parametrizes both signs of the determinant.
Minimize along the real and integer lines, then round the real minimizer.
The Markoff equation is invariant under the two steps, and the first
coordinates have uniformly positive second differences.
-/

open OMA.S_mo_464723 in
theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  have assoc : (∀ v : Fin 2 → ℤ, IsPrimitive v →
      (∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀) ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → IsPrimitive w) ∧
      (∀ w₀ w : Fin 2 → ℤ, IsAssociated v w₀ →
        (IsAssociated v w ↔
          ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v))) := by
    intro v hv
    obtain ⟨a,b,hab⟩ := hv
    have signs {s t : ℤ} (h : |s| = |t|) : s = t ∨ s = -t := by
      rcases le_total 0 s with hs|hs <;> rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg hs, abs_of_nonneg ht] at h; exact Or.inl h
      · rw [abs_of_nonneg hs, abs_of_nonpos ht] at h; exact Or.inr h
      · rw [abs_of_nonpos hs, abs_of_nonneg ht] at h; omega
      · rw [abs_of_nonpos hs, abs_of_nonpos ht] at h; omega
    have shift (w : Fin 2 → ℤ) (k : ℤ) : det2 v (w + k • v) = det2 v w := by
      simp [det2]
      ring
    have same (u w : Fin 2 → ℤ) (h : det2 v w = det2 v u) :
        ∃ k : ℤ, w = u + k • v := by
      refine ⟨a * (w 0 - u 0) + b * (w 1 - u 1), ?_⟩
      unfold det2 at h
      funext i
      fin_cases i <;> simp
      · linear_combination -(w 0 - u 0) * hab - b * h
      · linear_combination -(w 1 - u 1) * hab + a * h
    refine ⟨⟨![ -b, a], ?_⟩, ?_, ?_⟩
    · have he : det2 v ![-b,a] = 1 := by
        simp [det2]
        linear_combination hab
      simp [IsAssociated, he]
    · intro w hw
      unfold IsAssociated at hw
      rcases signs (hw.trans (abs_one : |(1 : ℤ)| = 1).symm) with h|h
      · exact ⟨-v 1, v 0, by unfold det2 at h; linear_combination h⟩
      · exact ⟨v 1, -v 0, by unfold det2 at h; linear_combination -h⟩
    · intro u w hu
      unfold IsAssociated at *
      have hn : det2 v (-u) = -det2 v u := by simp [det2]; ring
      constructor
      · intro hw
        rcases signs (hw.trans hu.symm) with h|h
        · obtain ⟨k,hk⟩ := same u w h
          exact ⟨k, Or.inl hk⟩
        · obtain ⟨k,hk⟩ := same (-u) w (h.trans hn.symm)
          exact ⟨k, Or.inr hk⟩
      · rintro ⟨k,rfl|rfl⟩
        · rwa [shift]
        · rwa [shift, hn, abs_neg]
  refine ⟨assoc, ?_, ?_⟩
  · intro N hN v hv
    obtain ⟨⟨u,hu⟩,_,H⟩ := assoc v hv
    have V : 0 < N (toR2 v) := by
      refine lt_of_le_of_ne (apply_nonneg N _) ?_
      intro h
      have hz := hN _ h.symm
      have hz' : v = 0 := by
        funext i
        simpa [toR2] using congrFun hz i
      simp [IsAssociated, det2, hz'] at hu
    let F (t : ℝ) := N (toR2 u + t • toR2 v)
    have hc : Continuous F :=
      (continuousOn_univ.mp (N.convexOn.continuousOn isOpen_univ)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨m,hm⟩ := exists_nat_gt (2 * N (toR2 u) / N (toR2 v))
    have far (t : ℝ) (ht : (m : ℝ) ≤ |t|) : F 0 ≤ F t := by
      have hh := (div_lt_iff₀ V).mp (hm.trans_le ht)
      have hh' := map_sub_le_add N (toR2 u + t • toR2 v) (toR2 u)
      rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs] at hh'
      unfold F
      rw [zero_smul, add_zero]
      linarith
    have hm0 : (0 : ℝ) ∈ Set.Icc (-(m : ℝ)) m := ⟨by simp, by simp⟩
    obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMinOn ⟨0,hm0⟩ hc.continuousOn
    have R (t : ℝ) : F r ≤ F t := by
      by_cases ht : t ∈ Set.Icc (-(m : ℝ)) m
      · exact hr ht
      · exact (hr hm0).trans (far t (le_of_not_gt fun h => ht (abs_le.mp h.le)))
    have hmz : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := by simp
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ (fun k : ℤ => F k) ⟨0,hmz⟩
    have J (k : ℤ) : F j ≤ F k := by
      by_cases hk : k ∈ Finset.Icc (-(m : ℤ)) m
      · exact hj k hk
      · have hb : (m : ℤ) ≤ |k| := le_of_not_gt fun h => hk (Finset.mem_Icc.mpr (abs_le.mp h.le))
        have hh := hj 0 hmz
        rw [Int.cast_zero] at hh
        exact hh.trans (far k (by exact_mod_cast hb))
    have plus (k : ℤ) : toR2 (u + k • v) = toR2 u + (k : ℝ) • toR2 v := by
      ext i
      simp [toR2]
    have minus (k : ℤ) : toR2 (-u + k • v) = -toR2 u + (k : ℝ) • toR2 v := by
      ext i
      simp [toR2]
    let w := u + j • v
    have hw : IsAssociated v w := (H u w hu).mpr ⟨j,Or.inl rfl⟩
    have ew : N (toR2 w) = F j := by unfold w F; rw [plus]
    have best (z) (hz : IsAssociated v z) : N (toR2 w) ≤ N (toR2 z) := by
      rw [ew]
      obtain ⟨k,rfl|rfl⟩ := (H u z hu).mp hz
      · rw [plus]; exact J k
      · rw [minus, ← map_neg_eq_map N]
        rw [neg_add, neg_neg, ← neg_smul]
        simpa only [F, Int.cast_neg] using J (-k)
    refine ⟨w,hw,best,best _ ((H w _ hw).mpr ⟨1,Or.inl (by simp)⟩),
      best _ ((H w _ hw).mpr ⟨-1,Or.inl (by simp [sub_eq_add_neg])⟩), F r, ?_, ?_, ?_, ?_⟩
    · intro z hz t
      obtain ⟨k,rfl|rfl⟩ := (H u z hu).mp hz
      · rw [plus, add_assoc, ← add_smul]; exact R _
      · rw [minus, add_assoc, ← add_smul, ← map_neg_eq_map N, neg_add, neg_neg, ← neg_smul]
        exact R _
    · refine ⟨r - j, ?_⟩
      unfold w F
      rw [plus, add_assoc, ← add_smul, add_sub_cancel]
    · rw [ew]; exact R _
    · rw [ew]
      refine (J (round r)).trans ?_
      have ht := map_sub_le_add N (toR2 u + r • toR2 v) ((r - round r) • toR2 v)
      rw [add_sub_assoc, ← sub_smul, sub_sub_cancel, map_smul_eq_mul, Real.norm_eq_abs] at ht
      unfold F
      linarith [mul_le_mul_of_nonneg_right (abs_sub_round r) V.le]
  have step (x y z : ℝ) (hx : 2 < x) (hz : 2 < z)
      (he : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
      2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
    have e : x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
      linear_combination he
    refine ⟨?_,e⟩
    by_contra! h
    have hp : 0 < x * z := mul_pos (by linarith) (by linarith)
    have hq : x * z - y ≠ 0 := by
      intro hh
      rw [hh] at e
      nlinarith [sq_nonneg z]
    nlinarith only [e, sq_pos_of_ne_zero hq, sq_nonneg (x-z),
      mul_le_mul_of_nonneg_left h hp.le]
  constructor
  · intro x y z hx hy hz he
    obtain ⟨ha,hb⟩ := step x z y hx hy (by linarith)
    have hd : 4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by
      nlinarith only [sq_nonneg (x*y-2*z), he]
    refine ⟨step x y z hx hz he, ⟨ha, by linarith⟩, ?_, ?_⟩
    · have xp : 0 < x := by linarith
      have yp : 0 < y := by linarith
      field_simp
      linarith
    · rintro l m hl hm rfl rfl
      rw [mul_pow, mul_pow, Real.cosh_sq, Real.cosh_sq] at hd
      have hp := mul_pos (Real.sinh_pos_iff.mpr (half_pos hl)) (Real.sinh_pos_iff.mpr (half_pos hm))
      nlinarith only [hd,hp]
  intro x y z hx hy hz he
  let p := vietaOrbit x y z
  let f (i : ℤ) := (p i).1
  have inv (i : ℤ) : 2 < (p i).1 ∧ 2 < (p i).2 ∧
      x ^ 2 + (p i).1 ^ 2 + (p i).2 ^ 2 = x * (p i).1 * (p i).2 := by
    cases i with
    | ofNat n =>
      induction n with
      | zero => exact ⟨hy,hz,he⟩
      | succ n ih =>
        simp only [p, vietaOrbit, Function.iterate_succ_apply'] at *
        exact ⟨ih.2.1, step _ _ _ hx ih.2.1 ih.2.2⟩
    | negSucc n =>
      have back (k : ℕ) :
          let q := (vietaPrev x)^[k] (y,z)
          2 < q.1 ∧ 2 < q.2 ∧ x ^ 2 + q.1 ^ 2 + q.2 ^ 2 = x * q.1 * q.2 := by
        induction k with
        | zero => exact ⟨hy,hz,he⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨h1,h2,h3⟩ := ih
          obtain ⟨h4,h5⟩ := step x ((vietaPrev x)^[k] (y,z)).2
            ((vietaPrev x)^[k] (y,z)).1 hx h1 (by linarith)
          exact ⟨h4,h1,by simp only [vietaPrev]; linarith⟩
      exact back (n+1)
  have link (i : ℤ) : p (i+1) = vietaStep x (p i) := by
    cases i with
    | ofNat n => exact Function.iterate_succ_apply' (vietaStep x) n (y,z)
    | negSucc n =>
      have hh : p (Int.negSucc n + 1) = (vietaPrev x)^[n] (y,z) := by
        cases n <;> rfl
      rw [hh]
      change _ = vietaStep x ((vietaPrev x)^[n+1] (y,z))
      rw [Function.iterate_succ_apply']
      simp [vietaStep, vietaPrev]
  have gap (i : ℤ) : f i - f (i-1) + (x-2) < f (i+1) - f i := by
    have h := link (i-1)
    rw [sub_add_cancel] at h
    have h' : (p i).1 = (p (i-1)).2 := congrArg Prod.fst h
    have h'' : (p i).2 = x * (p (i-1)).2 - (p (i-1)).1 := congrArg Prod.snd h
    rw [← h'] at h''
    unfold f
    rw [link i]
    simp only [vietaStep]
    nlinarith [(inv i).1]
  have globalMin (i : ℤ) (hi : f i ≤ f (i+1) ∧ f i ≤ f (i-1)) (j : ℤ) : f i ≤ f j := by
    have both (n : ℕ) : (f i ≤ f (i+n) ∧ f (i+n) ≤ f (i+n+1)) ∧
        (f i ≤ f (i-n) ∧ f (i-n) ≤ f (i-n-1)) := by
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have a := gap (i+n+1)
        have b := gap (i-n-1)
        rw [add_sub_cancel_right] at a
        rw [sub_add_cancel] at b
        rw [Nat.cast_succ, ← add_assoc, ← sub_sub]
        exact ⟨⟨ih.1.1.trans ih.1.2, by linarith [ih.1.2]⟩,
          ih.2.1.trans ih.2.2, by linarith [ih.2.2]⟩
    rcases le_total i j with hij|hij
    · convert (both (j-i).toNat).1.1 using 2
      omega
    · convert (both (i-j).toNat).2.1 using 2
      omega
  refine ⟨inv, ?_, fun i => ⟨globalMin i, fun h => ⟨h _, h _⟩⟩⟩
  by_contra h
  have no (i : ℤ) (a : f i ≤ f (i-1)) : f (i+1) < f i :=
    lt_of_not_ge fun b => h ⟨i,globalMin i ⟨b,a⟩⟩
  have no' (i : ℤ) (a : f i ≤ f (i+1)) : f (i-1) < f i :=
    lt_of_not_ge fun b => h ⟨i,globalMin i ⟨a,b⟩⟩
  have pos : 0 < x-2 := by linarith
  rcases le_total (f 0) (f (0-1)) with ha|ha
  · have down (n : ℕ) : f n ≤ f ((n : ℤ)-1) ∧
        f 0 - f (0-1) + n * (x-2) ≤ f n - f ((n : ℤ)-1) := by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [Nat.cast_succ, Nat.cast_succ, add_sub_cancel_right]
        exact ⟨(no _ ih.1).le, by linarith [gap n, ih.2]⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ((f (0-1)-f 0)/(x-2))
    linarith [(div_lt_iff₀ pos).mp hn, (down n).1, (down n).2]
  · have up (n : ℕ) : f (-(n : ℤ)-1) ≤ f (-(n : ℤ)) ∧
        f (0-1) - f 0 + n * (x-2) ≤ f (-(n : ℤ)-1) - f (-(n : ℤ)) := by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        have a := gap (-(n : ℤ)-1)
        have b := no' (-(n : ℤ)-1) (by rw [sub_add_cancel]; exact ih.1)
        rw [sub_add_cancel] at a
        rw [Nat.cast_succ, Nat.cast_succ, show -((n : ℤ)+1) = -(n : ℤ)-1 by omega]
        exact ⟨b.le, by linarith [ih.2]⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ((f 0-f (0-1))/(x-2))
    linarith [(div_lt_iff₀ pos).mp hn, (up n).1, (up n).2]
