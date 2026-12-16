import OMAStatements.S_mo_434068
import Mathlib

/-!
Both differentials are shifts. Compute their commutators and characterize their
images by initial zeros. Sum all coordinates for parity and telescope the chain.
-/

open OMA.S_mo_434068 in
theorem OMA.solution : type_of% @OMA.S_mo_434068.main := by
  have shift (p r : ℕ) (hr : 1 ≤ r) (hp : r < p) (w : Fin p → ℤ) (i : Fin p) :
      (hAct p (r-1 : ℤ) (d1Map p r w) i - d1Map p r (hAct p (p-1-r : ℤ) w) i) % (p : ℤ) = 0 ∧
      fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
      (eAct p (r-1 : ℤ) (d1Map p r w) i - d1Map p r (eAct p (p-1-r : ℤ) w) i) % (p : ℤ) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hAct,d1Map]
      split
      · rename_i h
        rw [Nat.cast_sub h]
        apply Int.emod_eq_zero_of_dvd
        exact ⟨-w ⟨i.val-r,by omega⟩, by ring⟩
      · simp
    · simp only [fAct,d1Map]
      by_cases h : r < i.val
      · rw [dif_pos (show 0 < i.val by omega),dif_pos (show r ≤ i.val-1 by omega),
          dif_pos h.le,dif_pos (show 0 < i.val-r by omega)]
        exact congrArg w (Fin.ext (by dsimp; omega))
      · split_ifs <;> omega
    · simp only [eAct,d1Map]
      by_cases h : r ≤ i.val
      · rw [dif_pos h, dif_pos (show i.val-r+1 < p by omega)]
        by_cases k : i.val + 1 < p
        · rw [dif_pos k, dif_pos (show r ≤ i.val+1 by omega)]
          rw [show (⟨i.val+1-r,by omega⟩ : Fin p) = ⟨i.val-r+1,by omega⟩ from Fin.ext (by dsimp; omega)]
          push_cast [Nat.cast_sub h]
          apply Int.emod_eq_zero_of_dvd
          exact ⟨-((i.val : ℤ)-r+1)*w ⟨i.val-r+1,by omega⟩, by ring⟩
        · rw [dif_neg k, Nat.cast_sub h]
          have e : (p : ℤ)-1-r-((i.val : ℤ)-r) = 0 := by omega
          simp [e]
      · rw [dif_neg h, dif_pos (show i.val+1 < p by omega)]
        split
        · have e : (r : ℤ)-1-i.val = 0 := by omega
          simp [e]
        · simp
  have imageShift (p r : ℕ) (v : Fin p → ℤ) :
      (∀ i : Fin p, i.val < r → v i = 0) ↔ ∃ w, d1Map p r w = v := by
    constructor
    · intro h
      refine ⟨fun i => if k : i.val+r < p then v ⟨i.val+r,k⟩ else 0, ?_⟩
      funext i
      unfold d1Map
      split
      · dsimp only
        rw [dif_pos (by omega)]
        congr 1
        exact Fin.ext (by dsimp; omega)
      · exact (h i (by omega)).symm
    · rintro ⟨w,rfl⟩ i hi
      unfold d1Map
      rw [dif_neg (by omega)]
  have kerShift (p r : ℕ) (v : Fin p → ℤ) :
      (∀ i, d1Map p r v i = 0) ↔ ∃ w, d1Map p (p-r) w = v := by
    rw [← imageShift]
    constructor
    · intro h i hi
      specialize h ⟨i.val+r,by omega⟩
      unfold d1Map at h
      dsimp only at h
      rw [dif_pos (by omega)] at h
      simp only [Nat.add_sub_cancel] at h
      exact h
    · intro h i
      unfold d1Map
      split
      · exact h _ (by dsimp; omega)
      · rfl
  have sum (g : ℕ → ℤ) (n) : intSum g n = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp [intSum]
    | succ n ih => rw [intSum, ih, Finset.sum_range_succ]
  refine ⟨?_,?_,?_,?_⟩
  · intro p l v i
    refine ⟨?_,?_,?_⟩
    · have a : eAct p l (fAct p v) i =
          ((i.val : ℤ)+1)*(l-i.val)*v i -
          (if i.val+1 < p then 0 else (p : ℤ)*(l-i.val)*v i) := by
        unfold eAct fAct
        split
        · simp
        · rw [show (i.val : ℤ)+1 = p by omega, sub_self]
      have b : fAct p (eAct p l v) i = (i.val : ℤ)*(l-(i.val-1 : ℤ))*v i := by
        unfold fAct eAct
        split
        · rename_i h
          dsimp only
          rw [dif_pos (by omega)]
          simp [Nat.sub_add_cancel h, Nat.cast_sub h]
        · rw [show (i.val : ℤ) = 0 by omega, zero_mul, zero_mul]
      rw [a,b,hAct]
      apply Int.emod_eq_zero_of_dvd
      split
      · exact ⟨0,by ring⟩
      · exact ⟨-(l-i.val)*v i,by ring⟩
    · simp only [hAct,eAct]
      split <;> push_cast <;> apply Int.emod_eq_zero_of_dvd <;> exact ⟨0,by ring⟩
    · simp only [hAct,fAct]
      split
      · rename_i h
        rw [Nat.cast_sub h,Nat.cast_one]
        exact Int.emod_eq_zero_of_dvd ⟨0,by ring⟩
      · simp
  · intro p r hr hp
    dsimp only
    refine ⟨shift p r hr hp, ?_, ?_, ?_, ?_, kerShift p r, ?_⟩
    · have k := shift p (p-r) (by omega) (by omega)
      rw [Nat.cast_sub hp.le,
        show (p : ℤ)-r-1 = p-1-r by ring, show (p : ℤ)-1-(p-r) = r-1 by ring] at k
      exact k
    · intro v i
      refine ⟨rfl,?_,?_⟩
      · simp only [projMap,fAct]
      · simp only [projMap,eAct]
        rw [dif_pos (show i.val+1 < p by omega)]
        split
        · rfl
        · rw [show (r : ℤ)-1-i.val = 0 by omega, mul_zero, zero_mul]
    · intro u
      exact ⟨fun i => if h : i.val < r then u ⟨i.val,h⟩ else 0, funext fun i => dif_pos i.isLt⟩
    · intro v
      rw [← imageShift]
      exact ⟨fun h i hi => h ⟨i.val,hi⟩, fun h i => h _ i.isLt⟩
    · intro v
      have k := kerShift p (p-r) v
      rw [show p-(p-r) = r by omega] at k
      exact k
  · rintro n m Z k he ⟨c,hc⟩
    have e : (2 : ℤ) ∣ ∑ j ∈ Finset.range n,
        ∑ i ∈ Finset.range m, c i * (if h : j < n then Z i ⟨j,h⟩ else 0) := by
      rw [Finset.sum_comm]
      apply Finset.dvd_sum
      intro i hi
      rw [← Finset.mul_sum]
      have h := he i (Finset.mem_range.mp hi)
      rw [sum] at h
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _
    have f : (∑ j ∈ Finset.range n,
        ∑ i ∈ Finset.range m, c i * (if h : j < n then Z i ⟨j,h⟩ else 0)) = 1 := by
      trans ∑ j ∈ Finset.range n, if j = k.val then (1 : ℤ) else 0
      · apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.mem_range.mp hj
        simp only [dif_pos h]
        simpa only [sum,simpleClass,Fin.ext_iff] using hc ⟨j,h⟩
      · simp
    rw [f] at e
    norm_num at e
  · intro n k j
    have tel (m : ℕ) (hm : k.val+m ≤ n) :
        intSum (fun s => if hs : k.val+s < n then
          altOne s * openChainVerma n ⟨k.val+s,hs⟩ j else 0) m =
          simpleClass n k j - altOne m * (if j.val = k.val+m then 1 else 0) := by
      induction m with
      | zero => simp [intSum,altOne,simpleClass,Fin.ext_iff]
      | succ m ih =>
        rw [intSum,ih (by omega),dif_pos (by omega)]
        have neg : altOne (m+1) = -altOne m := by
          unfold altOne
          split_ifs <;> omega
        rw [neg,openChainVerma,← Nat.add_assoc]
        dsimp only
        ring
    rw [tel _ (by omega),if_neg (show j.val ≠ k.val + (n-k.val) by omega),mul_zero,sub_zero]
