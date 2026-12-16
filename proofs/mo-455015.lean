import OMAStatements.S_mo_455015
import Mathlib

/-!
A prefix counting argument kills every determinant term outside containment.
On the diagonal the matrix is triangular. Minimal nonzero coefficients then
give containment and uniqueness. Expand the two-row determinants directly.
-/

open OMA.S_mo_455015 in
theorem OMA.solution : type_of% @OMA.S_mo_455015.main := by
  classical
  have hz (x k : ℕ) (h : x < k) : fall x k = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [fall]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
      · rw [e, sub_self, mul_zero]
      · rw [ih e, zero_mul]
  have hp (x k : ℕ) (h : k ≤ x) : 0 < fall x k := by
    induction k with
    | zero => simp [fall]
    | succ k ih =>
      rw [fall]
      exact mul_pos (ih (by omega)) (sub_pos.mpr (by exact_mod_cast h))
  have vanish (n : ℕ) (u v : Fin n → ℕ) (hu : IsPartition n u) (hv : IsPartition n v)
      (h : ¬ PartLe u v) : shiftedSchur n u (partEval v) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    unfold shiftedSchur
    suffices (altMat n u (partEval v)).det = 0 by rw [this, zero_div]
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    have hex : ∃ j ≤ i, i ≤ σ j := by
      by_contra! hno
      have hc : (Finset.Iic i).card ≤ (Finset.Iio i).card :=
        Finset.card_le_card_of_injOn σ
          (fun j hj => Finset.mem_Iio.mpr (hno j (Finset.mem_Iic.mp hj))) σ.injective.injOn
      exact (Finset.card_lt_card (show Finset.Iio i ⊂ Finset.Iic i from
        ⟨fun j hj => Finset.mem_Iic.mpr (Finset.mem_Iio.mp hj).le,
         fun he => lt_irrefl i (Finset.mem_Iio.mp (he (Finset.mem_Iic.mpr le_rfl)))⟩)).not_ge hc
    obtain ⟨j,hj,hij⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j) _, smul_zero]
    simp only [altMat, Matrix.of_apply, partEval, ← Nat.cast_add]
    apply hz
    have := hu j i hj
    have := hv i (σ j) hij
    omega
  have pos (n : ℕ) (u : Fin n → ℕ) (hu : IsPartition n u) :
      0 < shiftedSchur n u (partEval u) := by
    have ht : (altMat n u (partEval u)).IsUpperTriangular := by
      intro i j h
      change j < i at h
      simp only [altMat, Matrix.of_apply, partEval, ← Nat.cast_add]
      apply hz
      have := hu j i h.le
      omega
    unfold shiftedSchur
    rw [Matrix.det_of_isUpperTriangular ht]
    apply div_pos
    · apply Finset.prod_pos
      intro i _
      simp only [altMat, Matrix.of_apply, partEval, ← Nat.cast_add]
      exact hp _ _ le_rfl
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      split
      · rename_i h
        have := hu i j h.le
        apply sub_pos.mpr
        unfold partEval
        exact_mod_cast (show u j + (n - 1 - j.val) < u i + (n - 1 - i.val) by omega)
      · exact one_pos
  have coeff (n : ℕ) (S : Finset (Fin n → ℕ)) (hs : ∀ u ∈ S, IsPartition n u)
      (c : (Fin n → ℕ) → ℚ) (P : (Fin n → ℕ) → Prop)
      (down : ∀ u v, PartLe u v → P v → P u)
      (zero : ∀ v ∈ S, P v → ∑ u ∈ S, c u * shiftedSchur n u (partEval v) = 0)
      (v : Fin n → ℕ) (hv : v ∈ S) (pv : P v) : c v = 0 := by
    by_contra hn
    let T := S.filter fun u => P u ∧ c u ≠ 0
    obtain ⟨w, hw, hmin⟩ := T.exists_min_image partSize ⟨v, Finset.mem_filter.mpr ⟨hv,pv,hn⟩⟩
    obtain ⟨ws,pw,cw⟩ := Finset.mem_filter.mp hw
    have he := zero w ws pw
    rw [Finset.sum_eq_single_of_mem w ws] at he
    · exact (mul_ne_zero cw (pos n w (hs w ws)).ne') he
    intro u us une
    by_cases h : PartLe u w
    · suffices c u = 0 by rw [this, zero_mul]
      by_contra nc
      have hl := hmin u (Finset.mem_filter.mpr ⟨us,down u w h pw,nc⟩)
      obtain ⟨i,hi⟩ := Function.ne_iff.mp une
      exact hl.not_gt (Finset.sum_lt_sum (fun j _ => h j)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i) hi⟩)
    · rw [vanish n u w (hs u us) (hs w ws) h, mul_zero]
  have two (a b : ℕ) (x : Fin 2 → ℚ) :
      shiftedSchur 2 (pairPart a b) x =
      (fall (x 0 + 1) (a+1) * fall (x 1) b - fall (x 0 + 1) b * fall (x 1) (a+1)) /
        (x 0 + 1 - x 1) := by
    norm_num [shiftedSchur, Matrix.det_fin_two, altMat, vandProd, Fin.prod_univ_two, pairPart]
  have one (x : Fin 2 → ℚ) (hx : x 0 + 1 ≠ x 1) :
      shiftedSchur 2 (pairPart 1 0) x = x 0 + x 1 := by
    rw [two, div_eq_iff (sub_ne_zero.mpr hx)]
    norm_num [fall]
    ring
  refine ⟨fun n u v hu hv => ⟨vanish n u v hu hv, pos n u hu⟩, ?_, ⟨one, ?_⟩, ?_⟩
  · intro n u v S c hu hv hs he
    constructor
    · intro w hw nw
      have both : PartLe u w ∧ PartLe v w := by
        by_contra h
        apply nw
        refine coeff n S hs c (fun t => ¬ (PartLe u t ∧ PartLe v t)) ?_ ?_ w hw h
        · exact fun a b hab hb ha => hb ⟨fun i => (ha.1 i).trans (hab i),
            fun i => (ha.2 i).trans (hab i)⟩
        intro t ht nt
        rw [← he t (hs t ht)]
        by_cases h' : PartLe u t
        · rw [vanish n v t hv (hs t ht) (fun h'' => nt ⟨h',h''⟩), mul_zero]
        · rw [vanish n u t hu (hs t ht) h', zero_mul]
      exact ⟨both.1,both.2,max_le (Finset.sum_le_sum fun i _ => both.1 i)
        (Finset.sum_le_sum fun i _ => both.2 i)⟩
    intro d hd w hw
    apply sub_eq_zero.mp
    refine coeff n S hs (fun t => d t - c t) (fun _ => True) (by simp) ?_ w hw trivial
    intro t ht _
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← hd t (hs t ht), ← he t (hs t ht), sub_self]
  · intro a b hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [one x hx]
      simp only [two, fall, Nat.cast_add, Nat.cast_one]
      split
      · ring
      · have : b = a := by omega
        subst b
        ring
    all_goals
      simp only [IsKlyachkoShifted2]
      omega
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      intro x hx
    all_goals
      try simp only [IsKlyachkoShifted2, Prod.mk.injEq] <;> omega
    all_goals
      have hd := sub_ne_zero.mpr hx
      norm_num [two, fall]
      field_simp
      ring
