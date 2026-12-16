import OMAStatements.S_mo_263852
import Mathlib

/-!
Index the free entries by dependent pairs and enumerate them using
their cardinalities. Balanced rectangular blocks maximize the product.
The triangular bound is strict when the block size drops below g.
-/

open OMA.S_mo_263852 in
theorem OMA.solution : type_of% @OMA.S_mo_263852.main := by
  classical
  have sf (n) (f : Fin n → ℕ) : sumFin n f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl
  have tri (m : ℕ) : 2 * ∑ i : Fin m, i.val = m * (m-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.add_sub_cancel]
      cases m with
      | zero => rfl
      | succ k => rw [Nat.succ_sub_one]; ring
  have bal (n : ℕ) : n/2 * (n - n/2) = n*n/4 := by
    rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
    · rw [show n / 2 = k by omega, show n-k = k by omega, h]
      ring_nf
      omega
    · rw [show n / 2 = k by omega, show n-k = k+1 by omega, h]
      ring_nf
      omega
  have bound (e d m : ℕ) (r s : Fin e → ℕ) (h : ∀ i, r i + s i = m*d) :
      sumFin e (fun i => r i * s i) ≤ e * (m*d*(m*d)/4) := by
    rw [sf]
    calc
      _ ≤ ∑ _i : Fin e, m*d*(m*d)/4 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← h i, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
        nlinarith [sq_nonneg ((r i : ℤ) - s i)]
      _ = _ := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e m G _
    let T := Σ i : Fin m, Fin (i.val + 1)
    have card : Fintype.card (Fin e × T) = e * (m * (m+1) / 2) := by
      simp only [T, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      congr 1
      have h := tri m
      rw [Nat.mul_sub, mul_one] at h
      rw [Nat.mul_add, mul_one]
      have : m ≤ m*m := by nlinarith
      omega
    let E := Fintype.equivFinOfCardEq card
    let get (A : SymTuple e m G) (t : Fin e × T) :=
      A.1 t.1 t.2.1 ⟨t.2.2.val, by omega⟩
    let put (f : Fin e × T → G) : SymTuple e m G :=
      ⟨fun ν i j => if h : j ≤ i then f ⟨ν,i,⟨j.val,Nat.lt_succ_of_le h⟩⟩
        else f ⟨ν,j,⟨i.val,by omega⟩⟩,
        by
          intro ν i j
          rcases lt_trichotomy i j with h | h | h
          · simp [h.not_ge, h.le]
          · subst j
            rfl
          · simp [h.not_ge, h.le]⟩
    refine ⟨⟨fun A k => get A (E.symm k), fun f => put (f ∘ E), ?_, ?_, fun _ _ => rfl⟩⟩
    · intro A
      apply Subtype.ext
      funext ν i j
      dsimp only [put, Function.comp_apply]
      split
      · rw [E.symm_apply_apply]
      · rw [E.symm_apply_apply]
        exact A.2 ν j i
    · intro f
      funext k
      obtain ⟨⟨ν,i,j⟩, rfl⟩ := E.surjective k
      rw [E.symm_apply_apply]
      dsimp only [get, put]
      rw [dif_pos (show (⟨j.val, by omega⟩ : Fin m) ≤ i from Nat.le_of_lt_succ j.isLt)]
      rfl
  · intro e m G _
    let T := Σ i : Fin m, Fin i.val
    have card : Fintype.card (Fin e × T) = e * (m * (m-1) / 2) := by
      simp only [T, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
      rw [← tri, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    let E := Fintype.equivFinOfCardEq card
    let get (A : SkewTuple e m G) (t : Fin e × T) :=
      A.1 t.1 t.2.1 ⟨t.2.2.val, by omega⟩
    let put (f : Fin e × T → G) : SkewTuple e m G :=
      ⟨fun ν i j => if h : j < i then f ⟨ν, i, ⟨j.val, h⟩⟩
        else if h : i < j then -f ⟨ν, j, ⟨i.val, h⟩⟩ else 0,
        by
          constructor
          · intro ν i j
            rcases lt_trichotomy i j with h | h | h
            · simp [h, h.not_gt]
            · simp [h]
            · simp [h, h.not_gt]
          · intro ν i
            simp⟩
    refine ⟨⟨fun A k => get A (E.symm k), fun f => put (f ∘ E), ?_, ?_, fun _ _ => rfl⟩⟩
    · intro A
      apply Subtype.ext
      funext ν i j
      dsimp only [put, Function.comp_apply]
      split
      · rw [E.symm_apply_apply]
      · split
        · rw [E.symm_apply_apply]
          exact (A.2.1 ν i j).symm
        · have : i = j := by omega
          subst j
          exact (A.2.2 ν i).symm
    · intro f
      funext k
      obtain ⟨⟨ν,i,j⟩, rfl⟩ := E.surjective k
      rw [E.symm_apply_apply]
      dsimp only [get, put]
      rw [dif_pos (show (⟨j.val, by omega⟩ : Fin m) < i from j.isLt)]
      rfl
  · intro e r s G _
    have card : Fintype.card (Σ i, Fin (r i) × Fin (s i)) = sumFin e (fun i => r i*s i) := by
      simp [sf]
    let E := Fintype.equivFinOfCardEq card
    refine ⟨⟨fun A k => A (E.symm k).1 (E.symm k).2.1 (E.symm k).2.2,
      fun f ν i j => f (E ⟨ν,i,j⟩), ?_, ?_, fun _ _ => rfl⟩⟩
    · intro A
      funext ν i j
      exact congrArg (fun t : Σ i, Fin (r i) × Fin (s i) => A t.1 t.2.1 t.2.2)
        (E.symm_apply_apply ⟨ν,i,j⟩)
    · intro f
      funext k
      exact congrArg f (E.apply_symm_apply k)
  · intro e d m _ _ _
    refine ⟨bound e d m, fun _ => m*d/2, fun _ => m*d-m*d/2, fun _ => by dsimp only; omega, ?_⟩
    simp [pelDim, sf, bal]
  · rintro P g ⟨hg,h⟩
    have big (e m : ℕ) (_he : 0 < e) (_hm : 0 < m) (heq : e*m ≤ g) (hs : m < g) :
        e * (m*(m+1)/2) < g*(g+1)/2 := by
      have t := tri g
      rw [Nat.mul_sub, mul_one] at t
      have gg : g ≤ g*g := by nlinarith
      have even : g*(g+1) = 2 * ((∑ i : Fin g, i.val) + g) := by
        rw [mul_add g, mul_one, mul_add 2]
        omega
      have a : 2 * (e * (m*(m+1)/2)) ≤ g * (m+1) := by
        calc
          _ = e * (2 * (m*(m+1)/2)) := by ring
          _ ≤ e * (m*(m+1)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
          _ ≤ g * (m+1) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ heq
      have b := Nat.mul_lt_mul_of_pos_left (show m+1 < g+1 by omega) hg
      omega
    have pos (e m : ℕ) (he : 1 ≤ e) (hm : 1 ≤ m) : 0 < e * (m*(m+1)/2) := by
      apply Nat.mul_pos he
      apply Nat.div_pos <;> nlinarith
    cases P with
    | typeI e =>
      obtain ⟨he,hd⟩ := h
      have eq := Nat.mul_div_cancel' hd
      have hm : 1 ≤ g/e := Nat.div_pos (Nat.le_of_dvd hg hd) he
      by_cases h1 : e = 1
      · subst e
        have a := pos 1 g le_rfl hg
        simp [pelDim, isRigidDatum, Nat.ne_of_gt (show 0 < g*((g+1))/2 by simpa using a)]
      · have lt := big e (g/e) he hm eq.le (by
          have : 2 ≤ e := by omega
          nlinarith)
        change _ ∧ (_ ↔ AlbertDatum.typeI e = .typeI 1) ∧ (_ ↔ False)
        rw [AlbertDatum.typeI.injEq]
        exact ⟨lt.le, iff_of_false lt.ne h1, iff_of_false (pos e _ he hm).ne' id⟩
    | typeII e =>
      obtain ⟨he,hd⟩ := h
      have eq := Nat.mul_div_cancel' hd
      have hm : 1 ≤ g/(2*e) := Nat.div_pos (Nat.le_of_dvd hg hd) (by omega)
      have lt := big e _ he hm (by nlinarith) (by nlinarith)
      exact ⟨lt.le, iff_of_false lt.ne (by simp), iff_of_false (pos e _ he hm).ne' id⟩
    | typeIII e =>
      obtain ⟨he,hd⟩ := h
      let m := g/(2*e)
      have eq : 2*e*m = g := Nat.mul_div_cancel' hd
      have hm : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hg hd) (by omega)
      have lt := big e m he hm (by nlinarith) (by nlinarith)
      have lt' : e*(m*(m-1)/2) < g*(g+1)/2 := lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega)))) lt
      refine ⟨lt'.le, iff_of_false lt'.ne (by simp), ?_⟩
      change e*(m*(m-1)/2) = 0 ↔ g = 2*e
      constructor
      · intro z
        by_cases k : m = 1
        · rw [k, mul_one] at eq
          exact eq.symm
        · have mp : 2 ≤ m := by omega
          have a := Nat.mul_le_mul mp (show 1 ≤ m-1 by omega)
          have b : 0 < e*(m*(m-1)/2) := Nat.mul_pos he (by omega)
          omega
      · intro ge
        have k : m = 1 := by nlinarith
        simp [k]
    | typeIV e d r s =>
      obtain ⟨he,hd,hdiv,hr⟩ := h
      let m := g/(e*d*d)
      have eq : e*d*d*m = g := Nat.mul_div_cancel' hdiv
      have hm : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hg hdiv) (by positivity)
      have a : e*(m*d) ≤ g := by
        rw [← eq, show e*d*d*m = e*(m*d)*d by ring]
        exact Nat.le_mul_of_pos_right _ hd
      have b : m*d ≤ g := le_trans (Nat.le_mul_of_pos_left _ he) a
      have c : e*(m*d*(m*d)/4) < g*(g+1)/2 := by
        have h1 := Nat.mul_le_mul a b
        rw [mul_assoc e] at h1
        have h2 := Nat.mul_le_mul_left e (Nat.mul_div_le (m*d*(m*d)) 4)
        rw [← mul_assoc, mul_comm e 4, mul_assoc] at h2
        rw [mul_add g, mul_one]
        have gg : 1 ≤ g*g := Nat.mul_pos hg hg
        omega
      have lt := lt_of_le_of_lt (bound e d m r s hr) c
      refine ⟨lt.le, iff_of_false lt.ne (by simp), ?_⟩
      simp [pelDim, isRigidDatum, sf, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
