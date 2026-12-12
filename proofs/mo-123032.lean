import OMAStatements.S_mo_123032
import Mathlib

/-!
We extend the coefficient functions to integer exponents (`Q`, `F`, zero for negative exponents),
prove the two q-Pascal rules for `Q`, the recurrence of the finite product `F`, and then the
finite Jacobi triple product by induction on `N`, by case analysis on the charge `m`.
The vacuum energies are computed by induction, the Weyl group statements by induction on words,
and stabilisation follows from the two Pascal rules.
-/

set_option maxHeartbeats 1000000 in
open OMA.S_mo_123032 in
theorem OMA.solution : type_of% @OMA.S_mo_123032.main := by
  -- energies
  have hpe : ∀ k : ℕ, 2 * (particleEnergySum k : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k
    induction k with
    | zero => simp [particleEnergySum]
    | succ k ih =>
      simp only [particleEnergySum]
      push_cast
      linear_combination ih
  have hhe : ∀ k : ℕ, 2 * (holeEnergySum k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simp [holeEnergySum]
    | succ k ih =>
      simp only [holeEnergySum]
      push_cast
      linear_combination ih
  have hdve : ∀ m : ℤ, 2 * (diracVacuumEnergy m : ℤ) = m * (m - 1) := by
    intro m
    by_cases h : 0 ≤ m
    · rw [diracVacuumEnergy, if_pos h, hpe, Int.toNat_of_nonneg h]
    · rw [diracVacuumEnergy, if_neg h, hhe, Int.toNat_of_nonneg (by omega : 0 ≤ -m)]
      ring
  have htri : ∀ m : ℤ, triEnergy m = diracVacuumEnergy m := by
    intro m
    rw [triEnergy, ← hdve]
    omega
  have hT2x : ∀ m : ℤ, 2 * (triEnergy m : ℤ) = m * (m - 1) := by
    intro m
    rw [htri]
    exact hdve m
  have hT1 : ∀ m : ℤ, (triEnergy (m - 1) : ℤ) = triEnergy m - (m - 1) := by
    intro m
    have h1 := hT2x (m - 1)
    have h2 := hT2x m
    have h3 : 2 * (triEnergy (m - 1) : ℤ) = 2 * (triEnergy m - (m - 1)) := by
      linear_combination h1 - h2
    omega
  have hT2 : ∀ m : ℤ, (triEnergy (m + 1) : ℤ) = triEnergy m + m := by
    intro m
    have h1 := hT2x (m + 1)
    have h2 := hT2x m
    have h3 : 2 * (triEnergy (m + 1) : ℤ) = 2 * (triEnergy m + m) := by
      linear_combination h1 - h2
    omega
  have hs1 : ∀ m : ℤ, paritySign (m - 1) = - paritySign m := by
    intro m
    simp only [paritySign]
    split_ifs <;> omega
  have hs2 : ∀ m : ℤ, paritySign (m + 1) = - paritySign m := by
    intro m
    simp only [paritySign]
    split_ifs <;> omega
  -- q-binomials with integer exponent
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℤ → ℤ, ∀ n k e,
      Q n k e = if 0 ≤ e then qBinom n k e.toNat else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hQ0 : ∀ n k e, e < 0 → Q n k e = 0 := by
    intro n k e he
    rw [hQ, if_neg (by omega)]
  have hQnat : ∀ n k (d : ℕ), Q n k d = qBinom n k d := by
    intro n k d
    rw [hQ, if_pos (by omega)]
    congr 1
  have hQsub : ∀ n k (d t : ℕ), Q n k ((d : ℤ) - t) = if t ≤ d then qBinom n k (d - t) else 0 := by
    intro n k d t
    rw [hQ]
    by_cases h : t ≤ d
    · rw [if_pos (by omega), if_pos h]
      congr 1
      omega
    · rw [if_neg (by omega), if_neg h]
  have hQk0 : ∀ n e, Q n 0 e = if e = 0 then 1 else 0 := by
    intro n e
    rw [hQ]
    by_cases h : 0 ≤ e
    · rw [if_pos h]
      simp only [qBinom]
      split_ifs <;> omega
    · rw [if_neg h, if_neg (by omega)]
  have hQk0' : ∀ n k e, k = 0 → Q n k e = if e = 0 then 1 else 0 := by
    intro n k e hk
    rw [hk, hQk0]
  have hT0 : triEnergy 0 = 0 := by
    have := hT2x 0
    omega
  have hp0 : paritySign 0 = 1 := by
    rw [paritySign, if_pos (Int.zero_emod 2)]
  have hqbig : ∀ n k d, n < k → qBinom n k d = 0 := by
    intro n
    induction n with
    | zero =>
      intro k d hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [qBinom]
    | succ n ih =>
      intro k d hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [qBinom]
      rw [ih (k' + 1) d (by omega), zero_add]
      split_ifs
      · exact ih k' _ (by omega)
      · rfl
  have hQbig : ∀ n k e, n < k → Q n k e = 0 := by
    intro n k e hk
    rw [hQ]
    split_ifs
    · exact hqbig n k _ hk
    · rfl
  have hP1 : ∀ n k e, k ≤ n → Q (n + 1) (k + 1) e = Q n (k + 1) e + Q n k (e - n + k) := by
    intro n k e hk
    by_cases he : 0 ≤ e
    · lift e to ℕ using he
      rw [hQnat, hQnat, show (e : ℤ) - n + k = (e : ℤ) - ((n - k : ℕ) : ℤ) by omega, hQsub]
      simp only [qBinom]
    · rw [hQ0 _ _ _ (by omega), hQ0 _ _ _ (by omega), hQ0 _ _ _ (by omega), add_zero]
  have hP2 : ∀ n k e, Q (n + 1) (k + 1) e = Q n k e + Q n (k + 1) (e - ((k : ℤ) + 1)) := by
    intro n
    induction n with
    | zero =>
      intro k e
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hP1 0 0 e le_rfl, hQbig 0 (0 + 1) e (by omega), hQbig 0 (0 + 1) _ (by omega)]
        simp only [Nat.cast_zero, sub_zero, add_zero, zero_add]
      · rw [hQbig 1 (k + 1) e (by omega), hQbig 0 k e (by omega), hQbig 0 (k + 1) _ (by omega),
          add_zero]
    | succ n ih =>
      intro k e
      rcases k with _ | k
      · rw [hP1 (n + 1) 0 e (Nat.zero_le _), ih 0 e, hP1 n 0 _ (Nat.zero_le _)]
        simp only [hQk0]
        push_cast
        split_ifs <;> omega
      · by_cases hk : k + 1 ≤ n
        · rw [hP1 (n + 1) (k + 1) e (by omega), ih (k + 1) e, ih k, hP1 n k e (by omega),
            hP1 n (k + 1) _ hk]
          push_cast
          ring_nf
        · by_cases hk' : k = n
          · subst hk'
            rw [hP1 (k + 1) (k + 1) e le_rfl, ih (k + 1) e, ih k, hP1 k k e le_rfl,
              hQbig (k + 1) (k + 1 + 1) _ (by omega), hQbig k (k + 1 + 1) _ (by omega),
              hQbig k (k + 1) _ (by omega), hQbig k (k + 1) _ (by omega)]
            push_cast
            ring_nf
          · rw [hQbig (n + 1 + 1) (k + 1 + 1) e (by omega), hQbig (n + 1) (k + 1) e (by omega),
              hQbig (n + 1) (k + 1 + 1) _ (by omega), add_zero]
  -- the finite product with integer exponent
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ → ℤ → ℤ, ∀ N m e,
      F N m e = if 0 ≤ e then fermionProd N m e.toNat else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hFnat : ∀ N m (d : ℕ), F N m d = fermionProd N m d := by
    intro N m d
    rw [hF, if_pos (by omega)]
    congr 1
  have hFsub : ∀ N m (d t : ℕ), F N m ((d : ℤ) - t) =
      if t ≤ d then fermionProd N m (d - t) else 0 := by
    intro N m d t
    rw [hF]
    by_cases h : t ≤ d
    · rw [if_pos (by omega), if_pos h]
      congr 1
      omega
    · rw [if_neg (by omega), if_neg h]
  have hrec : ∀ N m e, F (N + 1) m e = F N m e - F N (m - 1) (e - N) -
      F N (m + 1) (e - N - 1) + F N m (e - 2 * N - 1) := by
    intro N m e
    by_cases he : 0 ≤ e
    · lift e to ℕ using he
      rw [show (e : ℤ) - N - 1 = (e : ℤ) - ((N + 1 : ℕ) : ℤ) by push_cast; ring,
        show (e : ℤ) - 2 * N - 1 = (e : ℤ) - ((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
        hFnat, hFnat, hFsub, hFsub, hFsub]
      simp only [fermionProd, mulOneMinusUInvQ, mulOneMinusUQ, add_sub_cancel_right]
      rw [show e - (N + 1) - N = e - (2 * N + 1) by omega]
      split_ifs <;> omega
    · have h1 : ¬ (0 ≤ e - N) := by omega
      have h2 : ¬ (0 ≤ e - N - 1) := by omega
      have h3 : ¬ (0 ≤ e - 2 * N - 1) := by omega
      simp only [hF, he, h1, h2, h3, ↓reduceIte, sub_self, add_zero]
  -- the finite Jacobi triple product
  have hmain : ∀ N m e, F N m e = if -(N : ℤ) ≤ m ∧ m ≤ N then
      paritySign m * Q (2 * N) ((N : ℤ) + m).toNat (e - triEnergy m) else 0 := by
    intro N
    induction N with
    | zero =>
      intro m e
      rw [hF]
      simp only [fermionProd]
      by_cases hm : m = 0
      · subst hm
        rw [hT0, hp0, hQk0' _ _ _ ?_]
        · split_ifs <;> omega
        · omega
      · split_ifs <;> omega
    | succ N ih =>
      intro m e
      rw [hrec, ih, ih, ih, ih, hs1, hs2, hT1, hT2]
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
      by_cases hA : m < -(N : ℤ) - 1 ∨ (N : ℤ) + 1 < m
      · simp (disch := omega) only [if_neg, sub_self, add_zero]
      by_cases hB : m = (N : ℤ) + 1
      · simp (disch := omega) only [if_pos, if_neg]
        rw [show (((N + 1 : ℕ) : ℤ) + m).toNat = 2 * N + 1 + 1 by omega,
          show ((N : ℤ) + (m - 1)).toNat = 2 * N by omega,
          hP2 (2 * N + 1) (2 * N + 1), hP2 (2 * N) (2 * N),
          hQbig (2 * N + 1) (2 * N + 1 + 1) _ (by omega), hQbig (2 * N) (2 * N + 1) _ (by omega)]
        subst hB
        ring_nf
      by_cases hC : m = -(N : ℤ) - 1
      · simp (disch := omega) only [if_pos, if_neg]
        rw [show (((N + 1 : ℕ) : ℤ) + m).toNat = 0 by omega,
          show ((N : ℤ) + (m + 1)).toNat = 0 by omega, hQk0, hQk0]
        subst hC
        ring_nf
      -- now -N ≤ m ≤ N
      by_cases hD : m = -(N : ℤ)
      · -- k = 0
        by_cases hN : N = 0
        · subst hN
          simp (disch := omega) only [if_pos, if_neg]
          rw [show (((0 + 1 : ℕ) : ℤ) + m).toNat = 0 + 1 by omega,
            show (((0 : ℕ) : ℤ) + m).toNat = 0 by omega,
            hP1 (2 * 0 + 1) 0 _ (by omega), hP2 (2 * 0) 0, hQk0, hQk0, hQk0,
            hQbig (2 * 0) (0 + 1) _ (by omega)]
          subst hD
          push_cast
          ring_nf
        · simp (disch := omega) only [if_pos, if_neg]
          rw [show (((N + 1 : ℕ) : ℤ) + m).toNat = 0 + 1 by omega,
            show ((N : ℤ) + m).toNat = 0 by omega,
            show ((N : ℤ) + (m + 1)).toNat = 0 + 1 by omega,
            hP1 (2 * N + 1) 0 _ (by omega), hP2 (2 * N) 0, hQk0, hQk0, hQk0]
          subst hD
          push_cast
          ring_nf
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) + 1 = N + m := ⟨(N + m - 1).toNat, by omega⟩
        by_cases hE : m = (N : ℤ)
        · simp (disch := omega) only [if_pos, if_neg]
          rw [show (((N + 1 : ℕ) : ℤ) + m).toNat = j + 1 + 1 by omega,
            show ((N : ℤ) + m).toNat = j + 1 by omega,
            show ((N : ℤ) + (m - 1)).toNat = j by omega,
            hP1 (2 * N + 1) (j + 1) _ (by omega), hP2 (2 * N) (j + 1), hP2 (2 * N) j,
            hQbig (2 * N) (j + 1 + 1) _ (by omega)]
          obtain rfl : m = (j : ℤ) + 1 - N := by omega
          push_cast
          ring_nf
        · simp (disch := omega) only [if_pos]
          rw [show (((N + 1 : ℕ) : ℤ) + m).toNat = j + 1 + 1 by omega,
            show ((N : ℤ) + m).toNat = j + 1 by omega,
            show ((N : ℤ) + (m - 1)).toNat = j by omega,
            show ((N : ℤ) + (m + 1)).toNat = j + 1 + 1 by omega,
            hP1 (2 * N + 1) (j + 1) _ (by omega), hP2 (2 * N) (j + 1), hP2 (2 * N) j]
          obtain rfl : m = (j : ℤ) + 1 - N := by omega
          push_cast
          ring_nf
  -- statement 1 in the original form
  have hJTP : ∀ (N : Nat) (m : Int) (d : Nat),
      fermionProd N m d =
        if - (N : Int) ≤ m ∧ m ≤ (N : Int) ∧ triEnergy m ≤ d then
          paritySign m * qBinom (2 * N) (N + m).toNat (d - triEnergy m)
        else 0 := by
    intro N m d
    rw [← hFnat, hmain, hQsub]
    by_cases h1 : -(N : ℤ) ≤ m ∧ m ≤ N
    · by_cases h2 : triEnergy m ≤ d
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2.2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  -- stabilisation of q-binomials
  have hstab : ∀ (N : Nat) (m : Int) (d : Nat), - (N : Int) ≤ m → m ≤ (N : Int) →
      d + m.natAbs ≤ N →
      qBinom (2 * (N + 1)) (N + 1 + m).toNat d = qBinom (2 * N) (N + m).toNat d := by
    intro N m d h1 h2 h3
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = N + m := ⟨(N + m).toNat, by omega⟩
    rw [← hQnat, ← hQnat, show ((N : ℤ) + 1 + m).toNat = k + 1 by omega,
      show ((N : ℤ) + m).toNat = k by omega, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      hP1 (2 * N + 1) k _ (by omega), hP2 (2 * N) k, hQ0 (2 * N) (k + 1) _ (by omega),
      hQ0 (2 * N + 1) k _ (by omega), add_zero, add_zero]
  refine ⟨hJTP, fun m => ⟨(htri m).symm, hdve m⟩, ?_, ?_⟩
  · -- Weyl group
    have hcs : ∀ g w, coxeterSign (g :: w) = - coxeterSign w := by
      intro g w
      simp only [coxeterSign, List.length_cons]
      split_ifs <;> omega
    have hg0 : ∀ p : ℤ × ℤ, applyGen .s0 p = (-1 - p.1, p.2 + 2 * p.1 + 1) := fun _ => rfl
    have hg1 : ∀ p : ℤ × ℤ, applyGen .s1 p = (1 - p.1, p.2) := fun _ => rfl
    have hinv : ∀ w : List AffineGen,
        2 * (applyWord w (0, 0)).2 = (applyWord w (0, 0)).1 * ((applyWord w (0, 0)).1 - 1) ∧
        coxeterSign w = paritySign (applyWord w (0, 0)).1 := by
      intro w
      induction w with
      | nil => simp [applyWord, coxeterSign, paritySign]
      | cons g w ih =>
        show 2 * (applyGen g (applyWord w (0, 0))).2 =
            (applyGen g (applyWord w (0, 0))).1 * ((applyGen g (applyWord w (0, 0))).1 - 1) ∧
          coxeterSign (g :: w) = paritySign (applyGen g (applyWord w (0, 0))).1
        obtain ⟨ih1, ih2⟩ := ih
        rw [hcs, ih2]
        cases g
        · rw [hg0]
          refine ⟨by linear_combination ih1, ?_⟩
          simp only [paritySign]
          split_ifs <;> omega
        · rw [hg1]
          refine ⟨by linear_combination ih1, ?_⟩
          simp only [paritySign]
          split_ifs <;> omega
    have hsnd : ∀ w : List AffineGen,
        (applyWord w (0, 0)).2 = (diracVacuumEnergy (applyWord w (0, 0)).1 : Int) := by
      intro w
      have h1 := (hinv w).1
      have h2 := hdve (applyWord w (0, 0)).1
      omega
    have hex : ∀ n : ℕ, ∀ m : ℤ, m.natAbs = n →
        ∃ w : List AffineGen, w.length = n ∧ (applyWord w (0, 0)).1 = m := by
      intro n
      induction n with
      | zero =>
        intro m hm
        exact ⟨[], rfl, by simp [applyWord]; omega⟩
      | succ n ih =>
        intro m hm
        by_cases hpos : 0 < m
        · obtain ⟨w, hw1, hw2⟩ := ih (1 - m) (by omega)
          refine ⟨.s1 :: w, by simp [hw1], ?_⟩
          show (applyGen .s1 (applyWord w (0, 0))).1 = m
          rw [hg1, hw2]
          ring
        · obtain ⟨w, hw1, hw2⟩ := ih (-1 - m) (by omega)
          refine ⟨.s0 :: w, by simp [hw1], ?_⟩
          show (applyGen .s0 (applyWord w (0, 0))).1 = m
          rw [hg0, hw2]
          ring
    refine ⟨fun g p => ?_, fun w => ⟨hsnd w, (hinv w).2⟩, fun m => ?_⟩
    · obtain ⟨a, b⟩ := p
      cases g
      · rw [hg0, hg0]
        ext <;> simp only <;> ring
      · rw [hg1, hg1]
        ext <;> simp only
        ring
    · obtain ⟨w, hw1, hw2⟩ := hex m.natAbs m rfl
      refine ⟨w, hw1, Prod.ext hw2 (by rw [hsnd, hw2]), ?_⟩
      rw [(hinv w).2, hw2]
  · intro N m d h1 h2
    refine ⟨fun h3 => hstab N m d h1 h2 h3, fun h4 h5 => ?_⟩
    rw [hJTP, hJTP, if_pos ⟨by omega, by omega, h4⟩, if_pos ⟨h1, h2, h4⟩]
    push_cast
    rw [hstab N m _ h1 h2 h5]
