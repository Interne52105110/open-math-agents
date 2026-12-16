import OMAStatements.S_mo_512160
import Mathlib

/-!
Work on all subsets at once. Two successive insertions cancel in opposite orders.
Setting a variable to zero and discarding components containing its index
preserves cycles. The difference is a boundary by division by that variable
on components missing the index. Iterate and restrict to the requested degree.
-/

open OMA.S_mo_512160 Finset MvPolynomial TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_512160.main := by
  classical
  let c {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) (J : Finset (Fin n)) (i : Fin n) :=
    if i ∈ J then 0 else (-1 : A) ^ (J.filter (· < i)).card * f i
  let D {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) (x : Finset (Fin n) → A)
      (J : Finset (Fin n)) := ∑ i, c f J i * x (insert i J)
  have dd {A : Type} [CommRing A] {n : ℕ} (f : Fin n → A) (x : Finset (Fin n) → A)
      (J : Finset (Fin n)) : D f (D f x) J = 0 := by
    simp only [D, mul_sum]
    rw [← sum_product']
    refine sum_ninvolution Prod.swap ?_ ?_ (fun _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩)
      (fun _ => rfl)
    · rintro ⟨i,j⟩
      change c f J i * (c f (insert i J) j * x (insert j (insert i J))) +
        c f J j * (c f (insert j J) i * x (insert i (insert j J))) = 0
      by_cases hi : i ∈ J
      · simp [c, hi]
      by_cases hj : j ∈ J
      · simp [c, hj]
      rw [insert_comm j i]
      rcases lt_trichotomy i j with h|h|h
      · simp [c, hi, hj, h.ne, h.ne', filter_insert, h, h.not_gt, pow_succ]
        ring
      · subst j
        simp [c]
      · simp [c, hi, hj, h.ne, h.ne', filter_insert, h, h.not_gt, pow_succ]
        ring
    · rintro ⟨i,j⟩ hn he
      have : j = i := congrArg Prod.fst he
      subst j
      simp [c] at hn
  let extd {A : Type} [CommRing A] {n p : ℕ} (x : KoszulMod A n p) (J : Finset (Fin n)) :=
    if h : J.card = p then x ⟨J,h⟩ else 0
  have link {A : Type} [CommRing A] {n p : ℕ} (f : Fin n → A)
      (x : Finset (Fin n) → A) (J : {s : Finset (Fin n) // s.card = p}) :
      koszulDiff A n f p (fun I => x I.val) J = D f x J.val := by
    simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, D]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ J.val <;> simp [h, c]
  have liftD {A : Type} [CommRing A] {n p : ℕ} (f : Fin n → A)
      (x : KoszulMod A n (p+1)) :
      D f (extd x) = extd (koszulDiff A n f p x) := by
    funext J
    by_cases h : J.card = p
    · have he : (fun I : {s : Finset (Fin n) // s.card = p+1} => extd x I.val) = x := by
        funext I
        simp [extd, I.property]
      have hl := link f (extd x) (⟨J,h⟩ : {s : Finset (Fin n) // s.card = p})
      rw [he] at hl
      simpa only [extd, dif_pos h] using hl.symm
    · unfold D
      rw [show extd (koszulDiff A n f p x) J = 0 from dif_neg h]
      apply sum_eq_zero
      intro i _
      by_cases hi : i ∈ J
      · simp [c, hi]
      · simp [extd, card_insert_of_notMem hi, h]
  refine ⟨?_, ?_, ?_⟩
  · intro A _ n f p x
    funext J
    have e := dd f (extd x) J.val
    rw [liftD, liftD] at e
    simpa [extd, J.property] using e
  · intro n
    let R := MvPolynomial (Fin n) ℤ
    let F : Fin n → R := X
    let E (s : Finset (Fin n)) : R →+* R :=
      (aeval (fun i => if i ∈ s then (0 : R) else F i) : R →ₐ[ℤ] R).toRingHom
    have ex (s : Finset (Fin n)) (i : Fin n) :
        E s (F i) = if i ∈ s then 0 else F i := by
      exact aeval_X (R := ℤ) (fun j => if j ∈ s then (0 : R) else F j) i
    have ec (s : Finset (Fin n)) (a : ℤ) : E s (C a) = C a := by
      simp [E, R]
    have divi (s : Finset (Fin n)) (i : Fin n) (a : R) :
        F i ∣ E s a - E (insert i s) a := by
      induction a using MvPolynomial.induction_on with
      | C a => rw [ec, ec, sub_self]; exact dvd_zero _
      | add a b ha hb =>
        rw [map_add, map_add, add_sub_add_comm]
        exact dvd_add ha hb
      | mul_X a j ha =>
        change F i ∣ E s (a * F j) - E (insert i s) (a * F j)
        rw [map_mul, map_mul, ex, ex]
        by_cases h : j = i
        · subst j
          by_cases hi : i ∈ s <;> simp [hi]
        · simp only [mem_insert, h, false_or, ← sub_mul]
          exact dvd_mul_of_dvd_left ha _
    have solve (x : Finset (Fin n) → R) (hx : ∀ J, D F x J = 0)
        (hz : eval (0 : Fin n → ℤ) (x ∅) = 0) : ∃ y, D F y = x := by
      let P (s J : Finset (Fin n)) := if Disjoint J s then E s (x J) else 0
      have cyc (s J : Finset (Fin n)) : D F (P s) J = 0 := by
        by_cases h : Disjoint J s
        · have e := congrArg (E s) (hx J)
          simp only [D, map_sum, map_zero] at e
          refine Eq.trans ?_ e
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ J
          · simp [c, hi]
          by_cases hs : i ∈ s <;> simp [P, disjoint_insert_left, h, hs, c, hi, ex]
        · apply sum_eq_zero
          intro i _
          simp [P, disjoint_insert_left, h]
      have step (s : Finset (Fin n)) (i : Fin n) :
          ∃ y, D F y = P s - P (insert i s) := by
        let z := P s - P (insert i s)
        have hd (J : Finset (Fin n)) (hi : i ∉ J) : F i ∣ z J := by
          by_cases h : Disjoint J s
          · simpa [z, P, disjoint_insert_right, hi, h] using divi s i (x J)
          · simp [z, P, disjoint_insert_right, h]
        let q (J : Finset (Fin n)) := if h : i ∉ J then (hd J h).choose else 0
        let y (J : Finset (Fin n)) := if i ∈ J then
          (-1 : R) ^ ((J.erase i).filter (· < i)).card * q (J.erase i) else 0
        have matchJ (J : Finset (Fin n)) (hi : i ∉ J) : D F y J = z J := by
          unfold D
          rw [sum_eq_single i]
          · simp only [c, if_neg hi, y, mem_insert_self, if_true, erase_insert hi]
            have hq : z J = F i * q J := by
              unfold q
              rw [dif_pos hi]
              exact (hd J hi).choose_spec
            rw [hq]
            generalize (J.filter (· < i)).card = k
            have hh : (-1 : R)^k * (-1)^k = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
            linear_combination F i * q J * hh
          · intro j _ hj
            simp [y, hi, Ne.symm hj]
          · simp
        refine ⟨y, ?_⟩
        funext J
        change D F y J = z J
        by_cases hi : i ∈ J
        · let K := J.erase i
          have hk : i ∉ K := notMem_erase _ _
          have ez : D F z K = 0 := by
            simp only [z, D, Pi.sub_apply, mul_sub, sum_sub_distrib]
            exact sub_eq_zero.mpr ((cyc s K).trans (cyc (insert i s) K).symm)
          have e := (dd F y K).trans ez.symm
          unfold D at e
          rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single i] at e
          · rw [← mul_sub, show insert i K = J from insert_erase hi] at e
            exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by
              unfold c
              rw [if_neg hk]
              exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (MvPolynomial.X_ne_zero i)))
          · intro j _ hj
            exact sub_eq_zero.mpr (congrArg (c F K j * ·) (matchJ (insert j K) (by simp [hk, Ne.symm hj])))
          · simp
        · exact matchJ J hi
      have accum (s : Finset (Fin n)) : ∃ y, D F y = x - P s := by
        induction s using Finset.induction_on with
        | empty =>
          have ee (a : R) : E ∅ a = a := by
            induction a using MvPolynomial.induction_on with
            | C a => exact ec _ _
            | add a b ha hb => rw [map_add, ha, hb]
            | mul_X a j ha => rw [map_mul, ha, show E ∅ (X j) = X j by simpa using ex ∅ j]
          exact ⟨0, by funext J; simp [D, P, ee]⟩
        | @insert i s _ ih =>
          obtain ⟨a,ha⟩ := ih
          obtain ⟨b,hb⟩ := step s i
          refine ⟨a+b, ?_⟩
          rw [show D F (a+b) = D F a + D F b by
                funext J; simp [D, mul_add, sum_add_distrib], ha, hb, sub_add_sub_cancel]
      have eu (a : R) : E univ a = C (eval (0 : Fin n → ℤ) a) := by
        induction a using MvPolynomial.induction_on with
        | C a => rw [ec, eval_C]
        | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
        | mul_X a j _ =>
          rw [map_mul, show E univ (X j) = 0 by simpa using ex univ j]
          simp
      have pu : P univ = 0 := by
        funext J
        by_cases h : J = ∅
        · subst J
          unfold P
          rw [if_pos (disjoint_empty_left _), eu, hz, map_zero]
          rfl
        · have hn : ¬ Disjoint J (univ : Finset (Fin n)) := by
            obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
            exact fun hd => Finset.disjoint_left.mp hd hi (mem_univ i)
          simp only [P, if_neg hn, Pi.zero_apply]
      simpa [pu] using accum univ
    have finish (p : ℕ) (x : KoszulMod R n p) (h : ∀ J, D F (extd x) J = 0)
        (e : eval (0 : Fin n → ℤ) (extd x ∅) = 0) :
        ∃ y, koszulDiff R n F p y = x := by
      obtain ⟨y,hy⟩ := solve _ h e
      refine ⟨fun I => y I.val, ?_⟩
      funext J
      rw [link, hy]
      simp [extd, J.property]
    constructor
    · intro p x h
      apply finish (p+1) x
      · intro J
        rw [liftD, show koszulDiff R n F p x = 0 from h]
        simp [extd]
      · simp [extd]
    · intro x
      constructor
      · intro h
        apply finish 0 x
        · intro J
          apply sum_eq_zero
          intro i _
          simp [extd]
        · simpa [extd] using h
      · rintro ⟨y,rfl⟩
        simp [koszulDiff]
  · intro n A _ _ f hf
    let R := MvPolynomial (Fin n) ℤ
    refine ⟨fun p => piScalarRight R A A {s : Finset (Fin n) // s.card = p}, ?_⟩
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | tmul a x =>
      rw [LinearMap.lTensor_tmul, piScalarRight_apply, piScalarRightHom_tmul,
        piScalarRight_apply, piScalarRightHom_tmul]
      funext J
      simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]
      apply sum_congr rfl
      intro i _
      split_ifs
      · simp
      · simp only [R, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, hf, mul_assoc]
