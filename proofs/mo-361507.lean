import OMAStatements.S_mo_361507
import Mathlib

/-!
Expansion at the first row gives a common determinant recurrence.
Squares certify the finite and affine cases. To test a larger connected
diagram, extend a column of the inverse or a null vector by one at
an adjacent vertex and zero elsewhere.
-/

open OMA.S_mo_361507 in
theorem OMA.solution : type_of% @OMA.S_mo_361507.main := by
  classical
  have recDet (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
      (a : M 0 0 = 2) (b : M 0 (Fin.succ 0) = -1) (c : M (Fin.succ 0) 0 = -1)
      (z : ∀ i : Fin n, M 0 i.succ.succ = 0 ∧ M i.succ.succ 0 = 0) :
      M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
        (M.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
    let B := M.submatrix Fin.succ (Fin.succ 0).succAbove
    have d : B.det = -(M.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have h : B 0 0 = -1 := by simp only [B, Matrix.submatrix_apply, Fin.succ_succAbove_zero, c]
      have h' (i : Fin n) : B i.succ 0 = 0 := by
        simp only [B, Matrix.submatrix_apply, Fin.succ_succAbove_zero, (z i).2]
      have hb : B.submatrix (0 : Fin (n+1)).succAbove Fin.succ =
          M.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ) := by
        ext i j
        simp [B]
      simp only [h,h',hb, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Fin.val_zero,pow_zero,one_mul,neg_one_mul]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h (i : Fin n) := (z i).1
    simp only [a,b,h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Fin.val_zero, Fin.val_succ, pow_zero, Nat.zero_add, pow_one, one_mul, neg_mul_neg]
    change 2 * (M.submatrix Fin.succ Fin.succ).det + B.det = _
    rw [d, sub_eq_add_neg]
  have connected {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
      (link : ∀ i j : Fin n, i.val + 1 = j.val → M i j ≠ 0 ∧ M j i ≠ 0) :
      IsIndecomposable M := by
    rintro S ⟨i,hi⟩ ⟨j,hj⟩
    by_contra bad
    obtain _|n := n
    · exact Fin.elim0 i
    have same (a : Fin (n+1)) : S a ↔ S ⟨0, by omega⟩ := by
      induction a using Fin.induction with
      | zero => rfl
      | succ k ih =>
        obtain ⟨h,g⟩ := link k.castSucc k.succ rfl
        exact Iff.trans ⟨fun u => Classical.byContradiction fun v => bad ⟨_,_,u,v,g⟩,
          fun u => Classical.byContradiction fun v => bad ⟨_,_,u,v,h⟩⟩ ih
    exact hj ((same j).mpr ((same i).mp hi))
  have extend {n m : ℕ} [NeZero m] (M : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
      (G : IsGeneralizedCartanMatrix M) (C : IsIndecomposable M) (D : IsSymmetrizer M d)
      (e : Fin m → Fin n) (he : Function.Injective e) (lt : m < n)
      (r : ℤ) (test : ∀ i, ∃ x : Fin m → ℤ, (∀ a, 0 ≤ x a) ∧ 2 ≤ x i ∧
        ∀ a, ∑ b, M (e a) (e b) * x b = if a = i then r else 0) (hr : r = 0 ∨ r = 1) :
      ∃ y : Fin n → ℤ, (∃ j, y j ≠ 0) ∧ cartanForm d M y ≤ 0 ∧
        (r = 0 → cartanForm d M y < 0) := by
    have out : ∃ j, j ∉ Set.range e := by
      by_contra! h
      have l := Fintype.card_le_of_surjective e h
      simp at l
      omega
    obtain ⟨_,j,⟨i,rfl⟩,hj,hij⟩ := C (fun a => a ∈ Set.range e) ⟨_,0,rfl⟩ out
    obtain ⟨x,hx,xi,row⟩ := test i
    let y := fun a => if a = j then (1 : ℤ) else Function.extend e x (fun _ => 0) a
    have ne (a) : e a ≠ j := fun h => hj ⟨a,h⟩
    have ye (a) : y (e a) = x a := by simp [y,ne,he.extend_apply]
    have yj : y j = 1 := by simp [y]
    have splitSum (f : Fin n → ℤ) :
        ∑ a, f a * y a = f j + ∑ a, f (e a) * x a := by
      let S := Finset.univ.image e
      have hj' : j ∉ S := by simpa [S, Set.mem_range] using hj
      rw [← Finset.sum_subset (Finset.subset_univ (insert j S)) ?_, Finset.sum_insert hj', yj,
        mul_one]
      · unfold S
        rw [Finset.sum_image he.injOn]
        simp_rw [ye]
      · intro a _ ha
        simp [S] at ha
        rw [show y a = 0 by
          unfold y
          rw [if_neg ha.1, Function.extend_apply' _ _ _ (by simpa using ha.2)],mul_zero]
    let w := fun a => d (e a) * M (e a) j * x a
    have W : ∑ a, w a ≤ w i := by
      rw [← Finset.add_sum_erase _ w (Finset.mem_univ i)]
      apply add_le_of_nonpos_right
      apply Finset.sum_nonpos
      intro a _
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (D.1 _).le (G.2.1 _ _ (ne a))) (hx a)
    have form : cartanForm d M y = 2*d j + 2*(∑ a, w a) + d (e i)*r*x i := by
      have q : cartanForm d M y = ∑ a, d a * (∑ b, M a b * y b) * y a := by
        unfold cartanForm
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [q,splitSum (fun a => d a * (∑ b, M a b * y b))]
      have edge : d j * (∑ b, M j (e b) * x b) = ∑ a, w a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [← mul_assoc,D.2]
      simp_rw [splitSum, G.1 j, row, mul_add, add_mul]
      rw [edge,Finset.sum_add_distrib]
      simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      unfold w
      ring
    have vi : w i ≤ -(d (e i)*x i) := by
      have a := G.2.1 _ _ (ne i)
      unfold w
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show M (e i) j ≤ -1 by omega) (D.1 (e i)).le) (hx i)]
    have vj : w i ≤ -(2*d j) := by
      have a := G.2.1 _ _ (ne i).symm
      have nz := mt (G.2.2 _ _).mpr hij
      unfold w
      rw [D.2]
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show M j (e i) ≤ -1 by omega) (D.1 j).le) (hx i), D.1 j]
    refine ⟨y,⟨j,by simp [yj]⟩, ?_, ?_⟩
    · rcases hr with h|h <;> rw [form,h] <;> linarith [D.1 j]
    · intro h
      rw [form,h]
      linarith [D.1 j]
  have family (k : ℕ) [NeZero k]
      (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℤ) (d : ∀ n, Fin n → ℤ)
      (tail : ∀ n (i j : Fin n), A (n+1) i.succ j.succ = A n i j)
      (basic : ∀ n, IsGeneralizedCartanMatrix (A n) ∧ IsIndecomposable (A n) ∧
        IsSymmetrizer (A n) (d n))
      (det : ∀ n, k ≤ n → (A n).det = (k:ℤ)+1-n)
      (pos : IsFiniteType (A k) (d k))
      (aff : IsAffineType (A (k+1)) (d (k+1)))
      (n : ℕ) (hn : k ≤ n) :
      IsGeneralizedCartanMatrix (A n) ∧ IsIndecomposable (A n) ∧
      (A n).det = (k:ℤ)+1-n ∧
      (IsFiniteType (A n) (d n) ↔ n = k) ∧
      (IsAffineType (A n) (d n) ↔ n = k+1) ∧
      (IsIndefiniteType (A n) (d n) ↔ k+2 ≤ n) := by
    obtain ⟨G,C,D⟩ := basic n
    refine ⟨G,C,det n hn,?_⟩
    have excl : ¬ (IsFiniteType (A n) (d n) ∧ IsAffineType (A n) (d n)) := by
      rintro ⟨f,_,_,u,hu,zero⟩
      have nz : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have h := f.2 u ⟨⟨0,by omega⟩,(hu _).ne'⟩
      have eq : cartanForm (d n) (A n) u = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        convert congrArg (fun z => d n i * z * u i) (zero i) using 1
        · simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        · simp
      omega
    have nonneg (h : IsFiniteType (A n) (d n)) : ¬ IsIndefiniteType (A n) (d n) := by
      rintro ⟨_,x,hx⟩
      by_cases e : ∃ i, x i ≠ 0
      · exact (h.2 x e).not_gt hx
      push Not at e
      simp [cartanForm,e] at hx
    have sem (h : IsAffineType (A n) (d n)) : ¬ IsIndefiniteType (A n) (d n) := by
      rintro ⟨_,x,hx⟩
      exact (h.2.1 x).not_gt hx
    by_cases h : n = k
    · subst n
      exact ⟨iff_of_true pos rfl, iff_of_false (fun a => excl ⟨pos,a⟩) (by omega),
        iff_of_false (nonneg pos) (by omega)⟩
    by_cases h' : n = k+1
    · subst n
      exact ⟨iff_of_false (fun f => excl ⟨f,aff⟩) (by omega), iff_of_true aff rfl,
        iff_of_false (sem aff) (by omega)⟩
    have sub (l : ℕ) (hl : k+1 ≤ l) : ∃ e : Fin (k+1) → Fin l, Function.Injective e ∧
        ∀ i j, A l (e i) (e j) = A (k+1) i j := by
      induction l,hl using Nat.le_induction with
      | base => exact ⟨id,Function.injective_id,fun _ _ => rfl⟩
      | succ l _ ih =>
        obtain ⟨e,he,eq⟩ := ih
        exact ⟨fun i => (e i).succ, fun _ _ h => he (Fin.succ_inj.mp h),
          fun i j => (tail _ _ _).trans (eq i j)⟩
    obtain ⟨e,he,eq⟩ := sub n (by omega)
    obtain ⟨u,hu,zero⟩ := aff.2.2
    obtain ⟨y,_,_,hy⟩ := extend _ _ G C D e he (by omega) 0 (by
      intro i
      refine ⟨fun a => 2*u a, fun a => by change 0 ≤ 2*u a; have := hu a; omega,
        by change 2 ≤ 2*u i; have := hu i; omega, ?_⟩
      intro a
      simp_rw [eq, mul_left_comm (A (k+1) a _) 2, ← Finset.mul_sum, zero]
      simp) (Or.inl rfl)
    have neg : IsIndefiniteType (A n) (d n) := ⟨D,y,hy rfl⟩
    exact ⟨iff_of_false (fun f => nonneg f neg) h, iff_of_false (fun a => sem a neg) h',
      iff_of_true neg (by omega)⟩
  have dets (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (k : ℤ)
      (tail : ∀ n (i j : Fin n), A (n+1) i.succ j.succ = A n i j)
      (a : (A m).det = k-m) (b : (A (m+1)).det = k-((m:ℤ)+1))
      (row : ∀ n, m ≤ n → A (n+2) 0 0 = 2 ∧ A (n+2) 0 (Fin.succ 0) = -1 ∧
        A (n+2) (Fin.succ 0) 0 = -1 ∧
        ∀ i : Fin n, A (n+2) 0 i.succ.succ = 0 ∧ A (n+2) i.succ.succ 0 = 0)
      (n : ℕ) (hn : m ≤ n) : (A n).det = k-n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n = m
      · subst n; exact a
      by_cases h' : n = m+1
      · subst n; simpa using b
      obtain _|(_|n) := n
      · omega
      · omega
      obtain ⟨x,y,z,t⟩ := row n (by omega)
      have e : (A (n+2)).submatrix Fin.succ Fin.succ = A (n+1) := Matrix.ext (tail _)
      have f : (A (n+2)).submatrix (fun i : Fin n => i.succ.succ)
          (fun i : Fin n => i.succ.succ) = A n := by
        ext i j
        simp only [Matrix.submatrix_apply,tail]
      rw [recDet n _ x y z t,e,f,ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]
      omega
  have tailF (n : ℕ) (i j : Fin n) : cartanF (n+1) i.succ j.succ = cartanF n i j := by
    simp [cartanF]
  have basicF (n : ℕ) : IsGeneralizedCartanMatrix (cartanF n) ∧
      IsIndecomposable (cartanF n) ∧ IsSymmetrizer (cartanF n) (symF n) := by
    refine ⟨⟨fun i => by simp [cartanF], ?_, ?_⟩, connected _ ?_, ?_, ?_⟩
    · intro i j h
      have := mt Fin.ext h
      unfold cartanF
      split_ifs <;> omega
    · intro i j
      unfold cartanF
      constructor <;> intro H <;> split_ifs at * <;> omega
    · intro i j h
      unfold cartanF
      split_ifs <;> omega
    · intro i
      unfold symF
      split_ifs <;> omega
    · intro i j
      unfold symF cartanF
      split_ifs <;> omega
  have detF (n : ℕ) (hn : 4 ≤ n) : (cartanF n).det = (4:ℤ)+1-n := by
    refine dets cartanF 2 (4+1) tailF ?_ ?_ ?_ n (by omega)
    · rw [Matrix.det_fin_two]; decide
    · rw [Matrix.det_fin_three]; decide
    · intro l hl
      refine ⟨?_,?_,?_,?_⟩
      · rfl
      · rfl
      · simp only [cartanF, Fin.val_zero, Fin.val_succ]
        split_ifs <;> omega
      · intro i
        have a : (0 : Fin (l+2)).val ≠ i.succ.succ.val := by
          change 0 ≠ i.val + 1 + 1
          omega
        have b : (0 : Fin (l+2)).val + 1 ≠ i.succ.succ.val := by
          change 0 + 1 ≠ i.val + 1 + 1
          omega
        have c : i.succ.succ.val + 1 ≠ (0 : Fin (l+2)).val := by
          change i.val + 1 + 1 + 1 ≠ 0
          omega
        unfold cartanF
        constructor
        · rw [if_neg a, if_neg b, if_neg c]
        · rw [if_neg a.symm, if_neg c, if_neg b]
  have posF : IsFiniteType (cartanF 4) (symF 4) := by
    refine ⟨(basicF _).2.2, ?_⟩
    clear family recDet dets connected extend
    rintro x ⟨i,hi⟩
    by_contra! h
    norm_num [cartanForm, symF, cartanF, Fin.sum_univ_succ] at h
    have H : (2*x 0-x 1)^2 + (3*x 1-2*x 2)^2 + (2*x 2-3*x 3)^2 + (x 3)^2 ≤ (0:ℤ) := by
      linarith! only [h, sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (2*x 2-3*x 3), sq_nonneg (x 3)]
    have z (a : ℤ) (ha : a^2 ≤ 0) : a = 0 := by nlinarith
    have e0 := z (2*x 0-x 1) (by linarith only [H, sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (2*x 2-3*x 3), sq_nonneg (x 3)])
    have e1 := z (3*x 1-2*x 2) (by linarith only [H, sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (2*x 2-3*x 3), sq_nonneg (x 3)])
    have e2 := z (2*x 2-3*x 3) (by linarith only [H, sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (2*x 2-3*x 3), sq_nonneg (x 3)])
    have e3 := z (x 3) (by linarith only [H, sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (2*x 2-3*x 3), sq_nonneg (x 3)])
    fin_cases i <;> apply hi <;> linarith!
  have affF : IsAffineType (cartanF 5) (symF 5) := by
    refine ⟨(basicF _).2.2, ?_, ![1,2,3,4,2], ?_, ?_⟩
    · intro x
      norm_num [cartanForm, symF, cartanF, Fin.sum_univ_succ]
      linarith! only [sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2), sq_nonneg (4*x 2-3*x 3), sq_nonneg (x 3-2*x 4)]
    · decide
    · intro i
      fin_cases i <;> simp only [Fin.sum_univ_succ] <;> decide
  have tailG (n : ℕ) (i j : Fin n) : cartanG (n+1) i.succ j.succ = cartanG n i j := by
    simp [cartanG]
  have basicG (n : ℕ) : IsGeneralizedCartanMatrix (cartanG n) ∧
      IsIndecomposable (cartanG n) ∧ IsSymmetrizer (cartanG n) (symG n) := by
    refine ⟨⟨fun i => by simp [cartanG], ?_, ?_⟩, connected _ ?_, ?_, ?_⟩
    · intro i j h
      have := mt Fin.ext h
      unfold cartanG
      split_ifs <;> omega
    · intro i j
      unfold cartanG
      constructor <;> intro H <;> split_ifs at * <;> omega
    · intro i j h
      unfold cartanG
      split_ifs <;> omega
    · intro i
      unfold symG
      split_ifs <;> omega
    · intro i j
      unfold symG cartanG
      split_ifs <;> omega
  have detG (n : ℕ) (hn : 2 ≤ n) : (cartanG n).det = (2:ℤ)+1-n := by
    refine dets cartanG 1 (2+1) tailG ?_ ?_ ?_ n (by omega)
    · rw [Matrix.det_fin_one]; decide
    · rw [Matrix.det_fin_two]; decide
    · intro l hl
      refine ⟨?_,?_,?_,?_⟩
      · rfl
      · rfl
      · simp only [cartanG, Fin.val_zero, Fin.val_succ]
        split_ifs <;> omega
      · intro i
        have a : (0 : Fin (l+2)).val ≠ i.succ.succ.val := by
          change 0 ≠ i.val + 1 + 1
          omega
        have b : (0 : Fin (l+2)).val + 1 ≠ i.succ.succ.val := by
          change 0 + 1 ≠ i.val + 1 + 1
          omega
        have c : i.succ.succ.val + 1 ≠ (0 : Fin (l+2)).val := by
          change i.val + 1 + 1 + 1 ≠ 0
          omega
        unfold cartanG
        constructor
        · rw [if_neg a, if_neg b, if_neg c]
        · rw [if_neg a.symm, if_neg c, if_neg b]
  have posG : IsFiniteType (cartanG 2) (symG 2) := by
    refine ⟨(basicG _).2.2, ?_⟩
    clear family recDet dets connected extend
    rintro x ⟨i,hi⟩
    by_contra! h
    norm_num [cartanForm, symG, cartanG, Fin.sum_univ_succ] at h
    have H : (3*x 0-2*x 1)^2 + (x 0)^2 ≤ (0:ℤ) := by
      linarith! only [h, sq_nonneg (3*x 0-2*x 1), sq_nonneg (x 0)]
    have z (a : ℤ) (ha : a^2 ≤ 0) : a = 0 := by nlinarith
    have e0 := z (3*x 0-2*x 1) (by linarith only [H, sq_nonneg (3*x 0-2*x 1), sq_nonneg (x 0)])
    have e1 := z (x 0) (by linarith only [H, sq_nonneg (3*x 0-2*x 1), sq_nonneg (x 0)])
    fin_cases i <;> apply hi <;> linarith!
  have affG : IsAffineType (cartanG 3) (symG 3) := by
    refine ⟨(basicG _).2.2, ?_, ![1,2,3], ?_, ?_⟩
    · intro x
      norm_num [cartanForm, symG, cartanG, Fin.sum_univ_succ]
      linarith! only [sq_nonneg (2*x 0-x 1), sq_nonneg (3*x 1-2*x 2)]
    · decide
    · intro i
      fin_cases i <;> simp only [Fin.sum_univ_succ] <;> decide
  refine ⟨family 4 cartanF symF tailF basicF detF posF affF,
    family 2 cartanG symG tailG basicG detG posG affG, ?_, ?_⟩
  · intro n A d e hn G C he eq h
    obtain ⟨x,hx,le,_⟩ := extend A d G C h.1 e he hn 1 (by
      intro i
      simp_rw [eq]
      fin_cases i
      · refine ⟨![2,3,4,2], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide
      · refine ⟨![3,6,8,4], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide
      · refine ⟨![2,4,6,3], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide
      · refine ⟨![1,2,3,2], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide) (Or.inr rfl)
    exact (h.2 x hx).not_ge le
  · intro n A d e hn G C he eq h
    obtain ⟨x,hx,le,_⟩ := extend A d G C h.1 e he hn 1 (by
      intro i
      simp_rw [eq]
      fin_cases i
      · refine ⟨![2,3], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide
      · refine ⟨![1,2], by decide, by decide, ?_⟩
        intro a
        fin_cases a <;> simp only [Fin.sum_univ_succ] <;> decide) (Or.inr rfl)
    exact (h.2 x hx).not_ge le
