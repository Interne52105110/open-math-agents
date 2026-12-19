import OMAStatements.S_mo_236203
import Mathlib

/-!
Write `g = Pos f`, `h = Pos g`, and `C u v n` for the number of `x ∈ [1, n]` with `u x = v`, so
that `Pos u n = C u (u n) n`. A position of rank `k = g n` has, before it, exactly one position of
each rank `i ≤ k` with the same `f`-value. Hence `C g k n ≤ C g i n` for `1 ≤ i ≤ k`, and
`C g i x < C g k n` for `i > k`, `x ≤ n`. So `x ↦ g x` is a bijection from `{x ≤ n | h x = h n}`
onto `[1, k]`, which gives `Pos (Pos g) n = g n`.
-/

open OMA.S_mo_236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  have pos_eq : ∀ (u : ℕ → ℕ) (n : ℕ),
      Pos u n = ((Finset.Icc 1 n).filter (fun x => u x = u n)).card := fun _ _ => rfl
  have C_zero : ∀ (u : ℕ → ℕ) (v : ℕ),
      ((Finset.Icc 1 0).filter (fun x => u x = v)).card = 0 := by
    intro u v
    simp
  have C_mono : ∀ (u : ℕ → ℕ) (v n m : ℕ), n ≤ m →
      ((Finset.Icc 1 n).filter (fun x => u x = v)).card
        ≤ ((Finset.Icc 1 m).filter (fun x => u x = v)).card :=
    fun _ _ _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))
  have C_succ : ∀ (u : ℕ → ℕ) (v n : ℕ),
      ((Finset.Icc 1 (n + 1)).filter (fun x => u x = v)).card
        = ((Finset.Icc 1 n).filter (fun x => u x = v)).card + if u (n + 1) = v then 1 else 0 := by
    intro u v n
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_add_left 1 n), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [add_zero]
  have C_lt : ∀ (u : ℕ → ℕ) (x y : ℕ), x < y →
      ((Finset.Icc 1 x).filter (fun z => u z = u y)).card
        < ((Finset.Icc 1 y).filter (fun z => u z = u y)).card := by
    intro u x y hxy
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    have h1 := C_mono u (u (m + 1)) x m (Nat.lt_succ_iff.mp hxy)
    rw [C_succ, if_pos rfl]
    omega
  have pos_pos : ∀ (u : ℕ → ℕ) (n : ℕ), 1 ≤ n → 1 ≤ Pos u n := by
    intro u n hn
    have h := C_lt u 0 n hn
    rw [pos_eq]
    omega
  have C_ivt : ∀ (u : ℕ → ℕ) (v n j : ℕ), 1 ≤ j →
      j ≤ ((Finset.Icc 1 n).filter (fun x => u x = v)).card →
      ∃ x, 1 ≤ x ∧ x ≤ n ∧ u x = v ∧ ((Finset.Icc 1 x).filter (fun z => u z = v)).card = j := by
    intro u v n
    induction n with
    | zero =>
      intro j h1 h2
      rw [C_zero] at h2
      omega
    | succ n ih =>
      intro j h1 h2
      by_cases hj : j ≤ ((Finset.Icc 1 n).filter (fun x => u x = v)).card
      · obtain ⟨x, hx1, hx2, hx3, hx4⟩ := ih j h1 hj
        exact ⟨x, hx1, by omega, hx3, hx4⟩
      · rw [C_succ] at h2
        by_cases hu : u (n + 1) = v
        · rw [if_pos hu] at h2
          refine ⟨n + 1, by omega, le_rfl, hu, ?_⟩
          rw [C_succ, if_pos hu]
          omega
        · rw [if_neg hu] at h2
          omega
  have pos_inj : ∀ (u : ℕ → ℕ) (x y : ℕ), u x = u y → Pos u x = Pos u y → x = y := by
    intro u x y h1 h2
    rcases lt_trichotomy x y with h | h | h
    · have h3 := C_lt u x y h
      rw [pos_eq, pos_eq, h1] at h2
      omega
    · exact h
    · have h3 := C_lt u y x h
      rw [pos_eq, pos_eq, ← h1] at h2
      omega
  have occ : ∀ (u : ℕ → ℕ) (z i : ℕ), 1 ≤ i → i ≤ Pos u z →
      ∃ y, 1 ≤ y ∧ y ≤ z ∧ u y = u z ∧ Pos u y = i := by
    intro u z i hi hiz
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ := C_ivt u (u z) z i hi hiz
    exact ⟨y, hy1, hy2, hy3, by rw [pos_eq, hy3, hy4]⟩
  have level_le : ∀ (f : ℕ → ℕ) (n i k : ℕ), 1 ≤ i → i ≤ k →
      ((Finset.Icc 1 n).filter (fun x => Pos f x = k)).card
        ≤ ((Finset.Icc 1 n).filter (fun x => Pos f x = i)).card := by
    intro f n i k hi hik
    have H : ∀ z ∈ (Finset.Icc 1 n).filter (fun x => Pos f x = k),
        ∃ y, 1 ≤ y ∧ y ≤ z ∧ f y = f z ∧ Pos f y = i := by
      intro z hz
      exact occ f z i hi (by rw [(Finset.mem_filter.mp hz).2]; exact hik)
    choose! φ hφ using H
    refine Finset.card_le_card_of_injOn φ (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
    · obtain ⟨h1, h2, -, h4⟩ := hφ z hz
      have hzn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h4⟩
    · have e1 := (hφ z hz).2.2.1
      have e2 := (hφ z' hz').2.2.1
      have e3 : f z = f z' := by rw [← e1, ← e2, hzz]
      exact pos_inj f z z' e3 (by rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz').2])
  have level_lt : ∀ (f : ℕ → ℕ) (n x i : ℕ), 1 ≤ n → x ≤ n → Pos f n < i →
      ((Finset.Icc 1 x).filter (fun z => Pos f z = i)).card
        < ((Finset.Icc 1 n).filter (fun z => Pos f z = Pos f n)).card := by
    intro f n x i hn hx hi
    have hk1 := pos_pos f n hn
    have hnT : n ∈ (Finset.Icc 1 n).filter (fun z => Pos f z = Pos f n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩
    have H : ∀ y ∈ (Finset.Icc 1 x).filter (fun y => Pos f y = i),
        ∃ z, 1 ≤ z ∧ z ≤ y ∧ f z = f y ∧ Pos f z = Pos f n := by
      intro y hy
      exact occ f y (Pos f n) hk1 (by rw [(Finset.mem_filter.mp hy).2]; exact hi.le)
    choose! ψ hψ using H
    have hle : ((Finset.Icc 1 x).filter (fun z => Pos f z = i)).card
        ≤ (((Finset.Icc 1 n).filter (fun z => Pos f z = Pos f n)).erase n).card := by
      refine Finset.card_le_card_of_injOn ψ (fun y hy => ?_) (fun y hy y' hy' hyy => ?_)
      · obtain ⟨h1, h2, -, h4⟩ := hψ y hy
        have hyx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hyi := (Finset.mem_filter.mp hy).2
        refine Finset.mem_erase.mpr ⟨fun hψn => ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, h4⟩⟩
        have hyn : y = n := by omega
        rw [hyn] at hyi
        omega
      · have e1 := (hψ y hy).2.2.1
        have e2 := (hψ y' hy').2.2.1
        have e3 : f y = f y' := by rw [← e1, ← e2, hyy]
        exact pos_inj f y y' e3 (by rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hy').2])
    exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem hnT)
  intro f n hn
  have hcard : (Finset.Icc 1 (Pos f n)).card = Pos f n := by
    rw [Nat.card_Icc]
    omega
  show ((Finset.Icc 1 n).filter (fun x => Pos (Pos f) x = Pos (Pos f) n)).card = Pos f n
  refine Eq.trans (Finset.card_bij (fun x _ => Pos f x) (fun x hx => ?_)
    (fun x hx y hy hxy => ?_) (fun i hi => ?_)) hcard
  · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx3, hx4⟩ := Finset.mem_Icc.mp hx1
    refine Finset.mem_Icc.mpr ⟨pos_pos f x hx3, ?_⟩
    by_contra hcon
    have h := level_lt f n x (Pos f x) hn hx4 (not_le.mp hcon)
    rw [pos_eq (Pos f) x, pos_eq (Pos f) n] at hx2
    omega
  · have e1 := (Finset.mem_filter.mp hx).2
    have e2 := (Finset.mem_filter.mp hy).2
    exact pos_inj (Pos f) x y hxy (by rw [e1, e2])
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have h1 := level_le f n i (Pos f n) hi1 hi2
    have h2 := pos_pos (Pos f) n hn
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := C_ivt (Pos f) i n (Pos (Pos f) n) h2 h1
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, ?_⟩, hx3⟩
    rw [pos_eq (Pos f) x, hx3, hx4]
