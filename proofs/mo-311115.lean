import OMAStatements.S_mo_311115
import Mathlib

/-!
The pair products commute and square to zero. Expand the powers by adjoining
one pair at a time and use the omitted factors to evaluate the remaining products.
-/

open OMA.S_mo_311115 in
theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  constructor
  · intro n hn
    let A := ExteriorAlgebra ℝ (DarbouxSpace n)
    let P : Fin n → A := pairForm
    let S (l : List (Fin n)) := (l.map P).sum
    let V (l : List (Fin n)) := (l.map P).prod
    let H (l : List (Fin n)) := (l.map fun i => V (l.filter (· ≠ i))).sum
    have swap (x y : DarbouxSpace n) :
        ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
          -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    have comm (x : DarbouxSpace n) (i : Fin n) :
        Commute (ExteriorAlgebra.ι ℝ x) (P i) := by
      unfold P pairForm eForm fForm
      unfold Commute SemiconjBy
      rw [← mul_assoc, swap x, neg_mul, mul_assoc, swap x, mul_neg, neg_neg, mul_assoc]
    have pc (i j : Fin n) : Commute (P i) (P j) :=
      (comm _ j).mul_left (comm _ j)
    have ez (i : Fin n) : eForm i * P i = 0 := by
      change eForm i * (eForm i * fForm i) = 0
      rw [← mul_assoc, eForm, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have fz (i : Fin n) : fForm i * P i = 0 := by
      rw [show fForm i * P i = P i * fForm i from (comm _ i).eq]
      change (eForm i * fForm i) * fForm i = 0
      rw [mul_assoc, fForm, ExteriorAlgebra.ι_sq_zero, mul_zero]
    have sq (i : Fin n) : P i * P i = 0 := by
      change (eForm i * fForm i) * P i = 0
      rw [mul_assoc, fz, mul_zero]
    have vm (a : Fin n) (l) : V (a :: l) = P a * V l := by simp [V]
    have sm (a : Fin n) (l) : S (a :: l) = P a + S l := by simp [S]
    have dist (x : A) (f : Fin n → A) (l : List (Fin n)) :
        x * (l.map f).sum = (l.map fun i => x * f i).sum := by
      induction l with
      | nil => simp
      | cons a l ih => simp [mul_add, ih]
    have hm (a : Fin n) (l : List (Fin n)) (ha : a ∉ l) :
        H (a :: l) = V l + P a * H l := by
      have fil : l.filter (· ≠ a) = l := List.filter_eq_self.mpr (by
        intro b hb
        simp [show b ≠ a from fun e => ha (e ▸ hb)])
      unfold H
      rw [List.map_cons, List.sum_cons, dist]
      congr 1
      · rw [List.filter_cons_of_neg (by simp), fil]
      · congr 1
        apply List.map_congr_left
        intro i hi
        simp [show a ≠ i from fun e => ha (e ▸ hi), vm]
    have cs (i : Fin n) (l) : Commute (P i) (S l) := by
      induction l with
      | nil => exact Commute.zero_right _
      | cons a l ih => rw [sm]; exact (pc i a).add_right ih
    have kill (x : A) (hc : ∀ i, Commute x (P i)) (l : List (Fin n))
        (i : Fin n) (hi : i ∈ l) (hz : x * P i = 0) : x * V l = 0 := by
      induction l with
      | nil => simp at hi
      | cons a l ih =>
        rw [vm, ← mul_assoc]
        rcases List.mem_cons.mp hi with rfl | h
        · rw [hz, zero_mul]
        · rw [(hc a).eq, mul_assoc, ih h, mul_zero]
    have ph (l : List (Fin n)) (hd : l.Nodup) (i : Fin n) (hi : i ∈ l) :
        P i * H l = V l := by
      induction l with
      | nil => simp at hi
      | cons a l ih =>
        obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
        rw [hm a l ha, vm, mul_add, ← mul_assoc]
        rcases List.mem_cons.mp hi with rfl | h
        · rw [sq, zero_mul, add_zero]
        · rw [kill _ (pc i) l i h (sq i), zero_add, (pc i a).eq, mul_assoc, ih hl h]
    have expansion (i : Fin n) (l) (k : ℕ) :
        (P i + S l) ^ (k+1) = S l ^ (k+1) + (k+1 : ℕ) • (P i * S l ^ k) := by
      induction k with
      | zero => simp [add_comm]
      | succ k ih =>
        rw [pow_succ' _ (k+1), ih, add_mul, mul_add, mul_add, mul_smul_comm,
          ← mul_assoc, sq, zero_mul, smul_zero, add_zero, mul_smul_comm,
          ← mul_assoc (S l) (P i), (cs i l).symm.eq, mul_assoc, ← pow_succ',
          ← pow_succ', succ_nsmul (P i * S l ^ (k+1)) (k+1), ← add_assoc (S l ^ (k+1+1)),
          add_comm (P i * S l ^ (k+1))]
    have powers (l : List (Fin n)) (hd : l.Nodup) :
        S l ^ l.length = l.length.factorial • V l ∧
        (0 < l.length → S l ^ (l.length-1) = (l.length-1).factorial • H l) := by
      induction l with
      | nil => simp [V]
      | cons a l ih =>
        obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
        obtain ⟨top, nextPow⟩ := ih hl
        have vanish : S l * V l = 0 := by
          suffices ∀ t : List (Fin n), t ⊆ l → S t * V l = 0 from this l (by simp)
          intro t
          induction t with
          | nil => simp [S]
          | cons i t ht =>
            intro h
            rw [sm, add_mul, kill _ (pc i) l i (h (by simp)) (sq i),
              ht (fun _ hx => h (List.mem_cons_of_mem _ hx)), zero_add]
        rw [List.length_cons, sm, vm, hm a l ha, Nat.add_sub_cancel]
        constructor
        · rw [expansion, pow_succ' (S l), top, mul_smul_comm, vanish, smul_zero,
            zero_add, mul_smul_comm, smul_smul, Nat.factorial_succ]
        · intro _
          by_cases h : l.length = 0
          · simp [List.length_eq_zero_iff.mp h, H, V]
          · have e := expansion a l (l.length-1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ l.length), top, nextPow (by omega),
              mul_smul_comm, smul_smul] at e
            rw [e, smul_add]
            have fac := Nat.factorial_succ (l.length-1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ l.length)] at fac
            rw [fac]
    let L := List.finRange n
    have hd : L.Nodup := List.nodup_finRange n
    have len : L.length = n := List.length_finRange
    have mem (i : Fin n) : i ∈ L := List.mem_finRange i
    obtain ⟨top, low⟩ := powers L hd
    rw [len] at top low
    have vanishPair (x y : A) (i j : Fin n) (hne : i ≠ j)
        (cx : ∀ a, Commute x (P a)) (cy : ∀ a, Commute y (P a))
        (xi : x * P i = 0) (yj : y * P j = 0) : x * y * H L = 0 := by
      unfold H
      rw [dist]
      have z (a : Fin n) : x * y * V (L.filter (· ≠ a)) = 0 := by
        by_cases h : j = a
        · apply kill _ (fun b => (cx b).mul_left (cy b)) _ i
          · simp [mem, ← h, hne]
          · rw [mul_assoc, (cy i).eq, ← mul_assoc, xi, zero_mul]
        · apply kill _ (fun b => (cx b).mul_left (cy b)) _ j
          · simp [mem, h]
          · rw [mul_assoc, yj, mul_zero]
      simp only [z]
      simp
    refine ⟨?_, ?_, fun i => ph L hd i (mem i), ?_, ?_, ?_⟩
    · rw [Nat.cast_smul_eq_nsmul]
      exact top
    · change (((n-1).factorial : ℝ)⁻¹) • S L ^ (n-1) = H L
      rw [low hn, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
      positivity
    · intro i j
      by_cases h : i = j
      · rw [h, eForm, ExteriorAlgebra.ι_sq_zero, zero_mul]
      exact vanishPair _ _ i j h (comm _) (comm _) (ez i) (ez j)
    · intro i j
      by_cases h : i = j
      · rw [h, fForm, ExteriorAlgebra.ι_sq_zero, zero_mul]
      exact vanishPair _ _ i j h (comm _) (comm _) (fz i) (fz j)
    · intro i j h
      exact vanishPair _ _ i j h (comm _) (comm _) (ez i) (fz j)
  · intro A _ _ d star s c n w hd h1 hw hs
    have z (k : ℕ) : d (w ^ k) = 0 := by
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ, hd, ih, hw, zero_mul, mul_zero, add_zero]
    have h : d (star w) = 0 := by rw [hs, map_smul, z, smul_zero]
    dsimp only
    simp [h, hw]
