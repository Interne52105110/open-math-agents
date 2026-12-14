import OMAStatements.S_mo_229100
import Mathlib

/-!
Test against differences of matrix units on the same anti-diagonal.
Conversely regroup the pairing by anti-diagonals. In the matrix model
the middle generator squares to the identity and the outer two detect scalars.
-/

open OMA.S_mo_229100 in
theorem OMA.solution : type_of% @OMA.S_mo_229100.main := by
  classical
  constructor
  · intro K _ d b
    have fold (f : Fin (d+1) → K) :
        (List.finRange (d+1)).foldl (fun x i => x + f i) 0 = ∑ i, f i := by
      have h : (List.finRange (d+1)).toFinset = Finset.univ := by ext; simp
      have e := List.sum_toFinset f (List.nodup_finRange (d+1))
      rw [h, List.sum_eq_foldl, List.foldl_map] at e
      exact e.symm
    dsimp only
    simp only [fold]
    constructor
    · intro h
      have eq (i j k l : Fin (d+1)) (e : i.val + j.val = k.val + l.val) :
          b i j = b k l := by
        let u := fun (p q x y : Fin (d+1)) => if p = x then (if q = y then (1 : K) else 0) else 0
        have test (w : Fin (d+1) → Fin (d+1) → K) (p q) :
            (∑ x, ∑ y, w x y * u p q x y) = w p q := by
          simp [u, mul_ite]
        have ha (s : ℕ) :
            (∑ x : Fin (d+1), ∑ y : Fin (d+1), if x.val + y.val = s then u i j x y - u k l x y else 0) = 0 := by
          let w := fun (x y : Fin (d+1)) => if x.val + y.val = s then (1 : K) else 0
          have aux (x y : Fin (d+1)) (z : K) :
              (if x.val + y.val = s then z else 0) = w x y * z := by simp [w, ite_mul]
          simp only [aux, mul_sub, Finset.sum_sub_distrib, test]
          simp [w, e]
        have hb := h (fun x y => u i j x y - u k l x y) ha
        simpa only [mul_sub, Finset.sum_sub_distrib, test, sub_eq_zero] using hb
      have ex (s : ℕ) : ∃ v : K, ∀ i j : Fin (d+1), i.val + j.val = s → b i j = v := by
        by_cases hs : ∃ i j : Fin (d+1), i.val + j.val = s
        · obtain ⟨i, j, rfl⟩ := hs
          exact ⟨b i j, fun k l he => eq k l i j he⟩
        · exact ⟨0, fun i j he => (hs ⟨i, j, he⟩).elim⟩
      choose c hc using ex
      exact ⟨c, fun i j => hc _ i j rfl⟩
    · rintro ⟨c, hc⟩ a ha
      let S := Finset.range (2*d+1)
      calc
        _ = ∑ i : Fin (d+1), ∑ j : Fin (d+1), ∑ s ∈ S, c s * (if i.val + j.val = s then a i j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          have mem : i.val + j.val ∈ S := Finset.mem_range.mpr (by omega)
          simp [mul_ite, mem, hc]
        _ = ∑ s ∈ S, c s * (∑ i : Fin (d+1), ∑ j : Fin (d+1), if i.val + j.val = s then a i j else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm (s := S)]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = 0 := by simp [ha]
  · intro K _ Mat Z I add neg sm mul pw Y0 Y1 Y2 B
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · simp [mul, add, Y0, Y1, Y2, Z]
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      change a + d = 0 at h
      refine ⟨a, -b, c, ?_⟩
      have hd : d = -a := by linear_combination h
      simp [add, sm, Y0, Y1, Y2, hd]
    · intro m
      have hp : pw Y1 m = I ∨ pw Y1 m = Y1 := by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          change mul (pw Y1 m) Y1 = I ∨ mul (pw Y1 m) Y1 = Y1
          rcases ih with h | h <;> rw [h] <;> simp [mul, I, Y1]
      rintro ⟨⟨a,b⟩,c,d⟩
      rcases hp with h | h
      · rw [h]
        exact ⟨-a,-b,c,-d, by simp [add, sm, mul, I, Y0, Y1, Y2]⟩
      · rw [h]
        exact ⟨-a,b,c,d, by simp [add, sm, mul, Y0, Y1, Y2]⟩
    · intro z w
      constructor
      · simp [z, w, mul, add, neg, I, Y0, Y1, Y2]
      intro ht n M hm
      have center :
          (mul M Y0 = mul Y0 M ∧ mul M Y1 = mul Y1 M ∧ mul M Y2 = mul Y2 M) ↔
          ∃ c, M = sm c I := by
        constructor
        · rintro ⟨h, _, k⟩
          simp [mul, Y0] at h
          simp [mul, Y2] at k
          refine ⟨M.1.1, ?_⟩
          simp [sm, I]
          grind
        · rintro ⟨c, rfl⟩
          simp [mul, sm, I, Y0, Y1, Y2]
      rw [center]
      match n with
      | 0 => exact Iff.rfl
      | 1 =>
        change M.1.1 + M.2.2 = 0 at hm
        change (∃ c, M = sm c I) ↔ M = Z
        constructor
        · rintro ⟨c, rfl⟩
          simp [sm, I] at hm
          simp [ht c hm, sm, I, Z]
        · rintro rfl
          exact ⟨0, by simp [Z, sm]⟩
      | _ + 2 => exact Iff.rfl
