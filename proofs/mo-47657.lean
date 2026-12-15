import OMAStatements.S_mo_47657
import Mathlib

/-!
An alternating sum of mixed second derivatives at zero kills every total
derivative and separates each new square. For the basis obstruction, powers
of every variable lie in the ideal, whereas differentiation raises the
highest variable and leaves its partial derivative unchanged up to shift.
-/

set_option maxHeartbeats 1600000 in
open OMA.S_mo_47657 MvPolynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_47657.main := by
  classical
  intro K _ _
  let P := MvPolynomial ℕ K
  let D := diffOp K
  let c : MvPolynomial ℕ K →+* K := constantCoeff
  have cx (i : ℕ) : c (X i) = 0 := constantCoeff_X K i
  have dx (i : ℕ) : D (X i) = X (i + 1) := mkDerivation_X K (fun k : ℕ => X (k+1)) i
  have dc (f : P) : c (D f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [derivation_C, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, zero_add]
    | mul_X f i _ => simp [Derivation.leibniz, smul_eq_mul, dx, cx]
  have comm (i : ℕ) (f : P) :
      pderiv i (D f) = D (pderiv i f) + if i = 0 then 0 else pderiv (i-1) f := by
    cases i with
    | zero =>
      have h : ⁅(pderiv (0 : ℕ) : Derivation K P P), D⁆ = 0 := by
        apply derivation_ext
        intro j
        simp [Derivation.commutator_apply, dx, pderiv_X, Pi.single_apply]
        split <;> simp
      simp only [if_true, add_zero]
      exact sub_eq_zero.mp (congrArg (fun d : Derivation K P P => d f) h)
    | succ i =>
      have h : ⁅(pderiv (i+1) : Derivation K P P), D⁆ = pderiv i := by
        apply derivation_ext
        intro j
        simp [Derivation.commutator_apply, dx, pderiv_X, Pi.single_apply]
        split_ifs <;> simp
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [add_comm (D _)]
      exact sub_eq_iff_eq_add.mp (congrArg (fun d : Derivation K P P => d f) h)
  let B (f : P) (i j : ℕ) := c (pderiv i (pderiv j f))
  let A (n : ℕ) (f : P) := ∑ i ∈ range (n+1), (-1 : K)^i * B f i (n-i)
  have kill (n : ℕ) (f : P) : A n (D f) = 0 := by
    have e (i j : ℕ) : B (D f) i j =
        (if i = 0 then 0 else B f (i-1) j) + (if j = 0 then 0 else B f i (j-1)) := by
      unfold B
      rw [comm, map_add, comm, map_add, map_add, dc, zero_add]
      split_ifs <;> simp
    unfold A
    simp_rw [e, mul_add]
    rw [sum_add_distrib, sum_range_succ', sum_range_succ]
    simp only [if_true, mul_zero, add_zero, tsub_self, Nat.succ_ne_zero,
      if_false, Nat.add_sub_cancel]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have h : n - i ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hi)
    rw [if_neg h, Nat.sub_sub, pow_succ]
    ring
  have sq (n k : ℕ) : A n (X k ^ 2) =
      if k+k = n then (-1 : K)^k * 2 else 0 := by
    unfold A
    have e (i j : ℕ) : B (X k ^ 2) i j = if i = k ∧ j = k then 2 else 0 := by
      by_cases hj : j = k
      · subst j
        by_cases hi : i = k
        · subst i
          simp [B, sq]
          norm_num
        · simp [B, sq, pderiv_X_of_ne (Ne.symm hi), hi]
      · simp [B, sq, pderiv_X_of_ne (Ne.symm hj), hj]
    simp_rw [e]
    rw [sum_eq_single k]
    · by_cases h : k+k = n
      · subst n
        simp
      · by_cases hk : k ≤ n
        · simp [h, show n-k ≠ k by omega]
        · have hz : n-k ≠ k := by omega
          simp [h, hz]
    · intro i _ hi
      simp [hi]
    · intro hk
      simp only [mem_range] at hk
      simp [show n-k ≠ k by omega]
  let I (m : ℕ) := diffIdealGen {p : P | ∃ k ≤ m, p = X k ^ 2}
  let good (n : ℕ) (f : P) := c f = 0 ∧ (∀ i, c (pderiv i f) = 0) ∧ A n f = 0
  have jets (m n : ℕ) (hm : m+m < n) (f : P) (hf : f ∈ I m) : good n f := by
    unfold I diffIdealGen at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨_, ⟨k, hk, rfl⟩, r, rfl⟩ := hf
      induction r with
      | zero =>
        change good n (X k ^ 2)
        refine ⟨by simp [cx], fun i => ?_, by rw [sq, if_neg (by omega)]⟩
        simp [pow_two, cx]
      | succ r ih =>
        rw [diffPow, Function.iterate_succ_apply']
        refine ⟨dc _, fun i => ?_, kill _ _⟩
        change c (pderiv i (D (diffPow r (X k ^ 2)))) = 0
        rw [comm, map_add, dc, zero_add]
        split
        · exact map_zero c
        · exact ih.2.1 _
    | zero => simp [good, A, B]
    | add f g _ _ hf hg =>
      refine ⟨by rw [map_add, hf.1, hg.1, zero_add], fun i => ?_, ?_⟩
      · rw [map_add, map_add, hf.2.1, hg.2.1, zero_add]
      · simp only [A, B, map_add, mul_add, sum_add_distrib]
        exact (congrArg₂ (· + ·) hf.2.2 hg.2.2).trans (zero_add _)
    | smul a f _ hf =>
      change good n (a * f)
      refine ⟨by rw [map_mul, hf.1, mul_zero], fun i => ?_, ?_⟩
      · simp [hf.1, hf.2.1]
      · have e (i j : ℕ) : B (a*f) i j = c a * B f i j := by
          simp [B, hf.1, hf.2.1]
        unfold A
        have swap (i : ℕ) (b : K) := mul_left_comm ((-1 : K)^i) (c a) b
        simp_rw [e, swap]
        rw [← mul_sum]
        exact congrArg (c a * ·) hf.2.2 |>.trans (mul_zero _)
  constructor
  · intro m
    change I m < I (m+1)
    apply lt_of_le_not_ge
    · apply Ideal.span_mono
      rintro f ⟨g, ⟨k, hk, h⟩, r, hr⟩
      exact ⟨g, ⟨k, by omega, h⟩, r, hr⟩
    intro h
    have hx : (X (m+1) ^ 2 : P) ∈ I (m+1) :=
      Ideal.subset_span ⟨_, ⟨m+1, le_rfl, rfl⟩, 0, rfl⟩
    have bad := (jets m (m+1+(m+1)) (by omega) _ (h hx)).2.2
    rw [sq, if_pos rfl] at bad
    exact (by norm_num : (2 : K) ≠ 0) ((mul_eq_zero.mp bad).resolve_left (by simp))
  clear kill sq dc cx
  intro G hG
  let J := diffIdealGen ({X 0 ^ 2} : Set P)
  have he : J = I 0 := by
    unfold J I
    congr 1
    ext f
    simp
  have stable (f : P) (hf : f ∈ J) : D f ∈ J := by
    unfold J diffIdealGen at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, r, rfl⟩ := hf
      exact Ideal.subset_span ⟨g, hg, r+1, (Function.iterate_succ_apply' D r g).symm⟩
    | zero => rw [map_zero]; exact J.zero_mem
    | add f g _ _ hf hg => rw [map_add]; exact J.add_mem hf hg
    | smul a f hf ih =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_right _ hf)
  have powers (i : ℕ) : ∃ k : ℕ, (X i ^ k : P) ∈ J := by
    induction i with
    | zero => exact ⟨2, Ideal.subset_span ⟨_, rfl, 0, rfl⟩⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      suffices hh : ∀ l : ℕ, ∃ t : ℕ, (X i ^ (k-l) * X (i+1) ^ t : P) ∈ J by
        simpa using hh k
      intro l
      induction l with
      | zero => exact ⟨0, by simpa using hk⟩
      | succ l ih =>
        obtain ⟨t, ht⟩ := ih
        by_cases hl : l < k
        · let a : P := X i
          let b : P := X (i+1)
          let u := k-(l+1)
          have hu : k-l = u+1 := by unfold u; omega
          rw [hu] at ht
          have hd := stable _ ht
          rw [Derivation.leibniz, Derivation.leibniz_pow D (X i) (u+1), dx,
            Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hd
          have hh := J.sub_mem (J.mul_mem_left (b^t) hd) (J.mul_mem_right (D (b^t)) ht)
          have eq : b^t * (a^(u+1) * D (b^t) + b^t * ((↑(u+1 : ℕ) : P) * (a^u * b))) -
              a^(u+1) * b^t * D (b^t) = (↑(u+1 : ℕ) : P) * (a^u * b^(t+t+1)) := by
            rw [pow_succ b (t+t), pow_add b t t]
            ring
          rw [eq] at hh
          have hn : (↑(u+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero u
          refine ⟨t+t+1, ?_⟩
          rw [← map_natCast (C : K →+* P)] at hh
          have h := J.mul_mem_left (C (↑(u+1 : ℕ) : K)⁻¹) hh
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at h
        · exact ⟨t, by rwa [show k-(l+1) = k-l by omega]⟩
  let V := G.biUnion (fun g => g.vars)
  let N := V.sup id + 1
  obtain ⟨k, hk⟩ := powers N
  have lm : IsLeadingMonomial (X N ^ k : P) (Finsupp.single N k) := by
    unfold IsLeadingMonomial
    rw [support_X_pow]
    simp
  obtain ⟨g, hg, r, m, hm, hle⟩ := hG.2 _ hk (pow_ne_zero _ (X_ne_zero _)) _ lm
  let p := diffPow r g
  have hzero (i : ℕ) (hi : i ≠ N) : m i = 0 := by
    exact Nat.eq_zero_of_le_zero ((hle i).trans_eq (Finsupp.single_eq_of_ne hi))
  have em : m = Finsupp.single N (m N) := by
    ext i
    by_cases h : i = N
    · simp [h]
    · rw [hzero i h, Finsupp.single_eq_of_ne h]
  have high (i : ℕ) (hi : N < i) : pderiv i p = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    rw [mem_vars_iff_mem_support]
    rintro ⟨u, hu, hiu⟩
    rw [Finsupp.mem_support_iff] at hiu
    by_cases heq : u = m
    · exact hiu ((congrArg (fun v : ℕ →₀ ℕ => v i) heq).trans (hzero i hi.ne'))
    obtain ⟨j, hj, hj'⟩ := hm.2 u hu heq
    have ej : j = N := by
      by_contra hn
      rw [hzero j hn] at hj
      exact Nat.not_lt_zero _ hj
    exact hiu ((hj' i (ej.symm ▸ hi)).trans (hzero i hi.ne'))
  have pp : pderiv N (pderiv N p) = 0 := by
    unfold p diffPow at high ⊢
    cases r with
    | zero =>
      have hn : N ∉ g.vars := by
        intro h
        have hmem : N ∈ V := mem_biUnion.mpr ⟨g, hg, h⟩
        exact Nat.not_succ_le_self _ (le_sup (f := id) hmem)
      change pderiv N (pderiv N g) = 0
      rw [pderiv_eq_zero_of_notMem_vars hn, map_zero]
    | succ r =>
      let f := D^[r] g
      have hh (i : ℕ) (hi : N < i) : pderiv i (D f) = 0 := by
        simpa only [Function.iterate_succ_apply'] using high i hi
      have low (i : ℕ) (hi : N ≤ i) : pderiv i f = 0 := by
        suffices aux : ∀ t j : ℕ, f.vars.sup id < j + t → N ≤ j → pderiv j f = 0 from
          aux (f.vars.sup id + 1) i (by omega) hi
        intro t
        induction t with
        | zero =>
          intro j hj _
          apply pderiv_eq_zero_of_notMem_vars
          intro h
          exact (not_lt_of_ge (le_sup (f := id) h)) hj
        | succ t ih =>
          intro j hj hjN
          have h := hh (j+1) (by omega)
          rw [comm, ih (j+1) (by omega) (by omega), map_zero, zero_add,
            if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h
          exact h
      rw [Function.iterate_succ_apply']
      change pderiv N (pderiv N (D f)) = 0
      rw [comm, low N le_rfl, map_zero, zero_add, if_neg (Nat.succ_ne_zero _)]
      have hc : ⁅(pderiv N : Derivation K P P), (pderiv (N-1) : Derivation K P P)⁆ = 0 := by
        apply derivation_ext
        intro j
        simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
        split_ifs <;> simp
      have h := congrArg (fun d : Derivation K P P => d f) hc
      change pderiv N (pderiv (N-1) f) - pderiv (N-1) (pderiv N f) = 0 at h
      rwa [low N le_rfl, map_zero, sub_zero] at h
  have hp : p ∈ J := by
    suffices h : ∀ t : ℕ, D^[t] g ∈ J from h r
    intro t
    induction t with
    | zero => exact hG.1 hg
    | succ r ih => rw [Function.iterate_succ_apply']; exact stable _ ih
  rw [he] at hp
  have hz := jets 0 1 (by decide) p hp
  have hc : coeff (Finsupp.single N (m N)) p ≠ 0 := by
    have h : coeff m p ≠ 0 := mem_support_iff.mp hm.1
    rwa [em] at h
  generalize m N = l at hc
  cases l with
  | zero =>
    rw [Finsupp.single_zero] at hc
    exact hc hz.1
  | succ l =>
    cases l with
    | zero =>
      have h : coeff 0 (pderiv N p) = 0 := hz.2.1 N
      simp only [coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, mul_one] at h
      exact hc h
    | succ l =>
      have h := congrArg (coeff (Finsupp.single N l)) pp
      rw [coeff_pderiv, coeff_pderiv, coeff_zero, ← Finsupp.single_add, ← Finsupp.single_add] at h
      have hne (x : ℕ) : (x : K) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x)
      exact (mul_ne_zero (mul_ne_zero hc (hne _)) (hne _)) h
