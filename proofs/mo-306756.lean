import OMAStatements.S_mo_306756
import Mathlib

/-!
Sum the deficits up to saturation and telescope triangular numbers. Split degrees by parity.
-/

open OMA.S_mo_306756 in
theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  have form (m : ℕ) (h : ℕ → ℕ) :
      deltaFromHilbert m h = ∑ i ∈ Finset.range m, (m - h i) := by
    suffices ∀ n : ℕ, (List.range n).foldl (fun acc d => acc + (m - h d)) 0 =
        ∑ i ∈ Finset.range n, (m - h i) from this m
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]; rfl
  have tri (n : ℕ) : 2 * (n * (n+1) / 2) = n * (n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
      omega
  have bound (i : ℕ) : i ≤ i*(i+1)/2 := by
    have := tri i
    cases i with
    | zero => decide
    | succ i => nlinarith
  have total (m k : ℕ) (h : ℕ → ℕ) (l : ∀ i < k, h i ≤ m) :
      (∑ i ∈ Finset.range k, (m - min m (h i))) + (∑ i ∈ Finset.range k, h i) = k*m := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ Finset.range k, m := by
        apply Finset.sum_congr rfl
        intro i hi
        have := l i (Finset.mem_range.mp hi)
        omega
      _ = _ := by simp
  have castel (d : ℕ) (hd : 2 ≤ d) :
      4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2)^2 else (d - 1)*(d - 3) := by
    let n := d/2 - 1
    unfold castelnuovoP3
    split
    · rw [show (d+1)/2-1 = n by omega, show d-2 = 2*n by omega]
      change 4*(n*n) = _
      ring
    · rw [show (d+1)/2-1 = n+1 by omega, show d-1 = 2*(n+1) by omega,
        show d-3 = 2*n by omega]
      change 4*(n*(n+1)) = _
      ring
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,castel,?_,?_⟩
  · intro m h hm hh
    rw [form]
    conv_lhs => rw [← hh]
    exact Finset.single_le_sum (f := fun i => m - h i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hm)
  · intro m
    have e : 2 * (∑ i ∈ Finset.range m, planeDim i) = m*(m+1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, planeDim]
        ring
    rw [form]
    unfold planeHilbert
    have t := total m m planeDim (fun i hi => hi)
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one]; nlinarith
  · intro m h l
    rw [form,form]
    apply Finset.sum_le_sum
    intro i _
    have := l i
    change m - min m (spaceDim i) ≤ m - h i
    omega
  · intro k r hr
    let m := k*(k+1)/2+r
    have km : k ≤ m := (bound k).trans (Nat.le_add_right _ _)
    have lo (i : ℕ) (hi : i < k) : spaceDim i ≤ m := by
      unfold spaceDim
      exact (Nat.div_le_div_right (Nat.mul_le_mul hi (Nat.succ_le_succ hi))).trans
        (Nat.le_add_right _ _)
    have up (i : ℕ) (hi : k ≤ i) : m ≤ spaceDim i := by
      have u : spaceDim k ≤ spaceDim i :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      apply le_trans _ u
      unfold spaceDim m
      rw [show (k+1)*(k+2) = k*(k+1)+2*(k+1) by ring]
      omega
    have e : 6 * (∑ i ∈ Finset.range k, spaceDim i) = k*(k+1)*(k+2) := by
      clear lo up km hr m
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        unfold spaceDim
        have h : 2 * ((k+1)*(k+2)/2) = (k+1)*(k+2) := tri (k+1)
        nlinarith
    change 6 * deltaFromHilbert m (spaceGenHilbert m) = 6*k*m - k*(k+1)*(k+2)
    rw [form, ← Finset.sum_subset (Finset.range_mono km) (f := fun i => m - spaceGenHilbert m i)
      (by
        intro i _ hi
        have h := up i (by simp at hi; omega)
        change m - min m (spaceDim i) = 0
        omega)]
    change 6 * (∑ i ∈ Finset.range k, (m - min m (spaceDim i))) = _
    have t := total m k spaceDim lo
    rw [mul_assoc 6]
    omega
  · intro m hm
    rw [form,form]
    apply Finset.sum_lt_sum
    · intro i _
      have h : i+1 ≤ spaceDim i := bound (i+1)
      change m - min m (spaceDim i) ≤ m - min m (i+1)
      omega
    · exact ⟨1,Finset.mem_range.mpr (by omega),by
        change m - min m (spaceDim 1) < m - min m (planeDim 1)
        rw [show spaceDim 1 = 3 by decide,show planeDim 1 = 2 by decide]
        omega⟩
  · intro u
    refine ⟨u,?_⟩
    funext i
    fin_cases i
    · change u 0*1 + u 1*0 + u 2*0 = u 0
      ring
    · change u 0*0 + u 1*1 + u 2*0 = u 1
      ring
    · change u 0*0 + u 1*0 + u 2*1 = u 2
      ring
  · rintro ⟨L,h⟩
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    change L 0*1 + L 1*0 + L 2*0 = 0 at a
    change L 0*0 + L 1*1 + L 2*0 = 0 at b
    change L 0*1 + L 1*1 + L 2*0 = 1 at c
    omega
  · intro u
    refine ⟨u 0,u 2-u 0-u 1,u 1,?_⟩
    funext i
    fin_cases i
    · change u 0*1*1 + (u 2-u 0-u 1)*1*0 + u 1*0*0 = u 0
      ring
    · change u 0*0*0 + (u 2-u 0-u 1)*0*1 + u 1*1*1 = u 1
      ring
    · change u 0*1*1 + (u 2-u 0-u 1)*1*1 + u 1*1*1 = u 2
      ring
  · intro k n
    constructor
    · rintro ⟨a,b,c,rfl⟩
      by_cases h : b = 0
      · subst b
        by_cases l : c = 0
        · subst c; simp
        · right
          have := Nat.mul_le_mul_left (3*k+2) (show 1 ≤ c by omega)
          omega
      · right
        have := Nat.mul_le_mul_left (3*k+1) (show 1 ≤ b by omega)
        omega
    · rintro (h|h)
      · exact ⟨n/3,0,0,by simp; omega⟩
      by_cases a : n%3 = 0
      · exact ⟨n/3,0,0,by simp; omega⟩
      by_cases b : n%3 = 1
      · exact ⟨n/3-k,1,0,by simp; omega⟩
      exact ⟨n/3-k,0,1,by simp; omega⟩
  · intro k
    unfold gapCount3
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, List.range_succ,List.range_succ,List.range_succ]
      simp [List.filter_append,ih,show (3*k+1)%3 = 1 by omega,show (3*k+1+1)%3 = 2 by omega]
      omega
  · intro d a b e ha hb
    have t := castel d (by omega)
    have u : (d-2)^2 = (a-1+(b-1))^2 := by rw [show d-2 = a-1+(b-1) by omega]
    have v : 4*((a-1)*(b-1)) ≤ (d-2)^2 := by
      rw [u]
      rcases le_total (a-1) (b-1) with l | l
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
        rw [hk]
        nlinarith
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le l
        rw [hk]
        nlinarith
    split at t
    · omega
    · have l : (d-2)^2 = (d-1)*(d-3)+1 := by
        have h : d-1 = d-3+2 := by omega
        rw [h,show d-2 = d-3+1 by omega]
        ring
      omega
  · intro d hd
    have t := castel d (by omega)
    unfold planeMaxGenus
    rw [show d-1 = d-3+2 by omega,show d-2 = d-3+1 by omega] at t ⊢
    have h : 1 ≤ d-3 := by omega
    split at t <;> nlinarith [Nat.mod_add_div ((d-3+2)*(d-3+1)) 2,
      Nat.mod_lt ((d-3+2)*(d-3+1)) (by decide : 0 < 2)]
