import OMAStatements.S_mo_104870
import Mathlib

/-!
Use symmetry and the row sums for the spectral estimates. Apply Cauchy
Schwarz after deleting a coordinate. On two cliques use opposite signs,
then a difference of two coordinate vectors in the first clique.
-/

open OMA.S_mo_104870 in
theorem OMA.solution : type_of% @OMA.S_mo_104870.main := by
  have sum {n : ℕ} (f : Fin n → ℚ) : finSum f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      rw [finSum, Fin.sum_univ_castSucc, ih]
      rfl
  have count {n : ℕ} (f : Fin n → Bool) :
      (finCount f : ℚ) = ∑ i, if f i then (1 : ℚ) else 0 := by
    induction n with
    | zero => simp [finCount]
    | succ n ih =>
      rw [finCount, Fin.sum_univ_castSucc, Nat.cast_add, ih]
      simp [Fin.last]
  have row {n d : ℕ} (G : RegGraph n d) (i : Fin n) (x : ℚ) :
      (∑ j, if G.adj i j then x else 0) = d * x := by
    conv_rhs => rw [← G.deg_eq i, count, Finset.sum_mul]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro n d G
    have sym (u v : Fin n → ℚ) :
        innerProd (adjMul G u) v = innerProd u (adjMul G v) := by
      simp only [innerProd, adjMul, sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [G.symm j i]
      split <;> simp
    have one (i : Fin n) : adjMul G (fun _ => 1) i = d := by
      rw [adjMul, sum, row, mul_one]
    refine ⟨sym, one, ?_, ?_⟩
    · rintro l v ⟨⟨j, hj⟩, h⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
        ⟨j, Finset.mem_univ _⟩
      have hp := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (Finset.mem_univ _))
      have bound : |l| * |v i| ≤ (d : ℚ) * |v i| := by
        rw [← abs_mul, ← h, adjMul, sum, ← row G i]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        split
        · exact hi k hk
        · simp
      have hl := le_of_mul_le_mul_right bound hp
      nlinarith [abs_nonneg l, sq_abs l]
    · intro l v h hn
      have e := sym v (fun _ => 1)
      simp only [innerProd, h.2, one, mul_one, sum, ← Finset.mul_sum,
        ← Finset.sum_mul] at e
      rw [sum]
      exact (mul_eq_zero.mp (show (l - (d : ℚ)) * (∑ i, v i) = 0 by
        rw [sub_mul, e, mul_comm, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  · intro n v hv
    rw [sum] at hv
    refine ⟨?_, ?_, ?_⟩
    · intro hn
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v i * v i)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      refine ⟨i, ?_⟩
      rw [normSq, sum]
      simpa using (Finset.sum_le_sum hi)
    · intro hn i
      have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := v)
      have e := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
      have e' := Finset.sum_erase_add Finset.univ (fun j => v j * v j) (Finset.mem_univ i)
      rw [hv] at e
      rw [show (∑ j ∈ Finset.univ.erase i, v j) = -v i by linarith,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn, Nat.cast_one, neg_sq] at cs
      simp only [sq] at cs
      rw [normSq, sum, ← e', Nat.cast_sub hn, Nat.cast_one]
      linarith
    · simpa [normSq, fourthSum, sum, sq] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => v i * v i))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d v hn hz
      refine ⟨hn, ?_⟩
      intro i
      rw [sum] at hz
      rw [adjMul, sum]
      have he (j : Fin (d+1)) :
          (if (completeRegGraph d).adj i j then v j else 0) =
            v j - (if i = j then v j else 0) := by
        by_cases h : i = j <;> simp [completeRegGraph, ← Fin.ext_iff, h]
      simp_rw [he]
      rw [Finset.sum_sub_distrib, hz, Fintype.sum_ite_eq]
      ring
    · refine ⟨![1, 1, -1, -1], ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
    · refine ⟨![3, -1, -1, -1], ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
    · refine ⟨![1, -1, 1, -1, 1, -1, 1, -1], ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩,
        by decide +kernel, by decide +kernel⟩
    · intro d hd
      let G := twoCliqueGraph d
      let v : Fin ((d+1)+(d+1)) → ℚ := fun i => if i.val < d+1 then 1 else -1
      have sqv (i) : v i * v i = 1 := by unfold v; split <;> norm_num
      constructor
      · refine ⟨v, ⟨⟨0, by simp [v]⟩, ?_⟩, ?_, ?_⟩
        · intro i
          rw [adjMul, sum, ← row G i]
          apply Finset.sum_congr rfl
          intro j _
          change (if G.adj i j then v j else 0) = _
          split
          next h =>
            simp only [G, twoCliqueGraph, decide_eq_true_eq] at h
            unfold v
            simp only [show j.val < d+1 ↔ i.val < d+1 by omega]
          · rfl
        · rw [sum, Fin.sum_univ_add]
          have vl (i : Fin (d+1)) : v (Fin.castAdd (d+1) i) = 1 :=
            if_pos i.isLt
          have vr (i : Fin (d+1)) : v (Fin.natAdd (d+1) i) = -1 :=
            if_neg (show ¬ d+1+i.val < d+1 by omega)
          simp_rw [vl, vr]
          simp
        · simp [fourthSum, normSq, sum, sqv]
      · let a : Fin ((d+1)+(d+1)) := ⟨0, by omega⟩
        let b : Fin ((d+1)+(d+1)) := ⟨1, by omega⟩
        let w := fun i => (if i = a then (1 : ℚ) else 0) - (if i = b then 1 else 0)
        have hab : a ≠ b := by simp [a, b]
        have sqw (i) : w i * w i =
            (if i = a then (1 : ℚ) else 0) + (if i = b then 1 else 0) := by
          unfold w
          split <;> split <;> norm_num
          grind
        have four (i) : w i * w i * (w i * w i) = w i * w i := by
          unfold w
          split <;> split <;> norm_num
        refine ⟨w, ⟨⟨a, by simp [w, hab]⟩, ?_⟩, ?_, ?_⟩
        · intro i
          rw [adjMul, sum]
          have he (j) : (if G.adj i j then w j else 0) =
              (if j = a then (if G.adj i a then (1 : ℚ) else 0) else 0) -
              (if j = b then (if G.adj i b then (1 : ℚ) else 0) else 0) := by
            by_cases ha : j = a
            · subst j
              simp [w, hab]
            by_cases hb : j = b
            · subst j
              simp [w, hab.symm]
              split <;> simp
            simp [w, ha, hb]
          change (∑ j, if G.adj i j then w j else 0) = _
          simp_rw [he]
          rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
          simp only [G, twoCliqueGraph, decide_eq_true_eq, w, Fin.ext_iff, a, b]
          split_ifs <;> norm_num <;> omega
        · norm_num [normSq, sum, sqw, Finset.sum_add_distrib]
        · rw [fourthSum, sum]
          simp_rw [four, sqw]
          norm_num [Finset.sum_add_distrib]
