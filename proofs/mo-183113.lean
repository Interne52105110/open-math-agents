import OMAStatements.S_mo_183113
import Mathlib

/-!
Count marked positions by the cardinality of a filtered finite set.
For realization, increment the first coordinate at each unmarked step
and use the index as the second coordinate.
-/

open OMA.S_mo_183113 in
theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  let supp {m : ℕ} (S : Fin m → Bool) := Finset.univ.filter (fun i => S i = true)
  have mem {m : ℕ} (S : Fin m → Bool) (i : Fin m) : i ∈ supp S ↔ S i = true := by
    simp [supp]
  have inj {m : ℕ} (S T : Fin m → Bool) (h : supp S = supp T) : S = T := by
    funext i
    exact Bool.eq_iff_iff.mpr (by rw [← mem, ← mem, h])
  have card (n : ℕ) (S : Fin (n-1) → Bool) : cellDim (n := n) S = (supp S).card := by
    have aux (k : ℕ) (hk : k ≤ n-1) :
        countPrefix S k hk = ((supp S).filter (fun i => i.val < k)).card := by
      induction k with
      | zero => simp [countPrefix]
      | succ k ih =>
        rw [countPrefix, ih]
        let i : Fin (n-1) := ⟨k,hk⟩
        cases e : S i with
        | false =>
          have eq : (supp S).filter (fun j => j.val < k+1) =
              (supp S).filter (fun j => j.val < k) := by
            ext j
            simp only [Finset.mem_filter,mem]
            by_cases h : j.val = k
            · have : j = i := Fin.ext h
              simp [this,e]
            · exact and_congr_right (fun _ => by omega)
          rw [eq]
          simp
        | true =>
          have eq : (supp S).filter (fun j => j.val < k+1) =
              insert i ((supp S).filter (fun j => j.val < k)) := by
            ext j
            simp only [Finset.mem_insert,Finset.mem_filter,mem]
            by_cases h : j.val = k
            · have : j = i := Fin.ext h
              rw [this]
              simp [e,show i.val = k from rfl] 
            · have ne : j ≠ i := fun t => h (congrArg Fin.val t)
              simp only [ne,false_or]
              exact and_congr_right (fun _ => by omega)
          rw [eq, Finset.card_insert_of_notMem (show i ∉ (supp S).filter (fun j => j.val < k) by simp [i])]
          simp
    unfold cellDim
    rw [aux,Finset.filter_true_of_mem (fun i _ => i.isLt)]
  have one (n : ℕ) (i : Fin (n-1)) : supp (oneCell n i) = {i} := by
    ext j
    simp [mem,oneCell]
  have two (n : ℕ) (i j : Fin (n-1)) : supp (twoCell n i j) = {i,j} := by
    ext k
    simp [mem,twoCell]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n S
    let f (k : ℕ) := if h : k < n-1 then if S ⟨k,h⟩ then 0 else 1 else 0
    let x (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, f j
    have mono : Monotone x := by
      apply monotone_nat_of_le_succ
      intro k
      simp [x,Finset.sum_range_succ]
    refine ⟨⟨fun i => (x i.val,i.val),?_⟩,?_⟩
    · intro i j h
      have := mono h.le
      simp only [lexLt]
      omega
    · funext i
      simp only [fnStratum,x,Finset.sum_range_succ]
      cases h : S i <;> simp [f,i.isLt,h]
  · intro n S
    rw [card,Finset.card_eq_zero]
    constructor
    · intro h
      apply inj
      rw [h]
      simp [supp] 
    · rintro rfl
      simp [supp]
  · intro n S
    rw [card,Finset.card_eq_one]
    exact ⟨fun ⟨i,h⟩ => ⟨i,inj _ _ (h.trans (one n i).symm)⟩,
      fun ⟨i,h⟩ => ⟨i,by rw [h,one]⟩⟩
  · intro n i j h
    simpa [one] using congrArg supp h
  · intro n S
    rw [card,Finset.card_eq_two]
    constructor
    · rintro ⟨i,j,ne,h⟩
      rcases lt_or_gt_of_ne ne with a | a
      · exact ⟨i,j,a,inj _ _ (h.trans (two n i j).symm)⟩
      · exact ⟨j,i,a,inj _ _ (by rw [h,two,Finset.pair_comm])⟩
    · rintro ⟨i,j,h,rfl⟩
      exact ⟨i,j,ne_of_lt (show i < j from h),two n i j⟩
  · intro n a b c d hab hcd e
    have f := congrFun e a
    have g := congrFun e b
    simp [twoCell] at f g
    omega
  · intro n i j h
    by_cases e : j.val = i.val + 1
    · simp [classifyTwoCell,boundaryWord,e,expSum]
    · have l : i.val + 2 ≤ j.val := by omega
      simp [classifyTwoCell,boundaryWord,e,l,expSum]
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold choose2
    rw [show 2+k-2 = k by omega,show 2+k-1 = k+1 by omega,Nat.add_sub_cancel]
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one]
      ring_nf
      omega
