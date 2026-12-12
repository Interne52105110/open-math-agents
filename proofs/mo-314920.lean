import OMAStatements.S_mo_314920
import Mathlib

/-!
Inserting or erasing a smaller index changes the exterior sign.
This gives the three anticommutation identities. Extend them by
linearity to the Clifford action and commute it past the quadratic
terms. The scalar trace correction drops out of the commutator.
-/

open OMA.S_mo_314920 in
theorem OMA.solution : type_of% @OMA.S_mo_314920.main := by
  intro k _ h2 n v ξ A φ S
  let a (i : Fin n) : (Finset (Fin n) → k) →ₗ[k] (Finset (Fin n) → k) :=
    { toFun := annihilate i
      map_add' := by
        intro f g
        funext s
        by_cases hi : i ∈ s <;> simp [annihilate, hi, mul_add]
      map_smul' := by
        intro c f
        funext s
        by_cases hi : i ∈ s <;> simp [annihilate, hi, mul_left_comm] }
  let c (i : Fin n) : (Finset (Fin n) → k) →ₗ[k] (Finset (Fin n) → k) :=
    { toFun := create i
      map_add' := by
        intro f g
        funext s
        by_cases hi : i ∈ s <;> simp [create, hi, mul_add]
      map_smul' := by
        intro d f
        funext s
        by_cases hi : i ∈ s <;> simp [create, hi, mul_left_comm] }
  have ins (i j : Fin n) (s : Finset (Fin n)) (hj : j ∉ s) :
      sgn i (insert j s) = (if j < i then (-1 : k) else 1) * sgn i s := by
    unfold sgn
    rw [Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ']
    · rw [one_mul]
  have era (i j : Fin n) (s : Finset (Fin n)) (hj : j ∈ s) :
      sgn i (s.erase j) = (if j < i then (-1 : k) else 1) * sgn i s := by
    have e := ins i j (s.erase j) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hj] at e
    rw [e]
    split <;> simp
  have swap (i j : Fin n) (ne : i ≠ j) (s : Finset (Fin n)) (x : k) :
      sgn i s * (((if i < j then (-1 : k) else 1) * sgn j s) * x) =
      -(sgn j s * (((if j < i then (-1 : k) else 1) * sgn i s) * x)) := by
    rcases lt_or_gt_of_ne ne with e | e
    · rw [if_pos e, if_neg e.not_gt]; ring
    · rw [if_neg e.not_gt, if_pos e]; ring
  have aa (i j : Fin n) (p : (Finset (Fin n) → k)) : a i (a j p) = -a j (a i p) := by
    funext s
    change annihilate i (annihilate j p) s = -annihilate j (annihilate i p) s
    by_cases ne : i = j
    · subst j; simp [annihilate]
    by_cases hi : i ∈ s
    · simp [annihilate, hi]
    by_cases hj : j ∈ s
    · simp [annihilate, hj]
    simp only [annihilate, Finset.mem_insert, ne, Ne.symm ne, hi, hj, or_self,
      not_false_eq_true, if_true]
    rw [ins j i s hi, ins i j s hj, Finset.insert_comm j i]
    exact swap i j ne s _
  have cc (i j : Fin n) (p : (Finset (Fin n) → k)) : c i (c j p) = -c j (c i p) := by
    funext s
    change create i (create j p) s = -create j (create i p) s
    by_cases ne : i = j
    · subst j; simp [create]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · have ji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne, hj⟩
        have ij : i ∈ s.erase j := Finset.mem_erase.mpr ⟨ne, hi⟩
        simp only [create, hi, hj, ji, ij, if_true]
        rw [era j i s hi, era i j s hj, Finset.erase_right_comm]
        exact swap i j ne s _
      · simp [create, hj]
    · simp [create, hi]
  have ac (i j : Fin n) (p : (Finset (Fin n) → k)) : a i (c j p) + c j (a i p) = if i = j then p else 0 := by
    funext s
    change annihilate i (create j p) s + create j (annihilate i p) s =
      (if i = j then p else 0) s
    by_cases ne : i = j
    · subst j
      have sqs : sgn i s * sgn i s = (1 : k) := by
        unfold sgn
        rw [← mul_pow]
        simp
      by_cases hi : i ∈ s
      · simp [annihilate, create, hi, era i i s hi, ← mul_assoc, sqs]
      · simp [annihilate, create, hi, ins i i s hi, Finset.erase_insert hi, ← mul_assoc, sqs]
    rw [if_neg ne]
    by_cases hi : i ∈ s
    · simp [annihilate, create, hi, ne]
    by_cases hj : j ∈ s
    · simp only [annihilate, create, Finset.mem_insert, Finset.mem_erase, hi, hj,
        or_true, and_false, not_false_eq_true, if_true, Pi.zero_apply]
      rw [ins j i s hi, era i j s hj, Finset.erase_insert_of_ne ne, swap i j ne, neg_add_cancel]
    · simp [annihilate, create, hj, Ne.symm ne]
  let L : (Finset (Fin n) → k) →ₗ[k] (Finset (Fin n) → k) := (∑ i, v i • a i) + ∑ i, ξ i • c i
  have expand (p : (Finset (Fin n) → k)) : L p = (∑ i, v i • a i p) + ∑ i, ξ i • c i p := by
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  have eval (p : (Finset (Fin n) → k)) : L p = cliffAct v ξ p := by
    rw [expand]
    funext s
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have mix (T : (Finset (Fin n) → k) →ₗ[k] (Finset (Fin n) → k)) (p : (Finset (Fin n) → k)) :
      T (L p) + L (T p) = (∑ i, v i • (T (a i p) + a i (T p))) +
        ∑ i, ξ i • (T (c i p) + c i (T p)) := by
    rw [expand, expand, map_add]
    simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib]
    abel
  have al (i : Fin n) (p : (Finset (Fin n) → k)) : a i (L p) + L (a i p) = ξ i • p := by
    rw [mix]
    have z (j : Fin n) : a i (a j p) + a j (a i p) = 0 := by rw [aa, neg_add_cancel]
    simp [z, ac, smul_ite]
  have cl (i : Fin n) (p : (Finset (Fin n) → k)) : c i (L p) + L (c i p) = v i • p := by
    rw [mix]
    have z (j : Fin n) : c i (c j p) + c j (c i p) = 0 := by rw [cc, neg_add_cancel]
    have e (j : Fin n) : c i (a j p) + a j (c i p) = if j = i then p else 0 :=
      (add_comm _ _).trans (ac j i p)
    simp [z, e, smul_ite]
  let D (p : (Finset (Fin n) → k)) : (Finset (Fin n) → k) := -(∑ i, ∑ j, A i j • c j (a i p))
  have de (p : (Finset (Fin n) → k)) (s : Finset (Fin n)) : D p s = extAct A p s := by
    simp only [D, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  let t := (2 : k)⁻¹ * ∑ i, A i i
  have spin (p : (Finset (Fin n) → k)) : spinAct A p = D p + t • p := by
    funext s
    have e (i j : Fin n) :
        A i j * (annihilate i (create j p) s - create j (annihilate i p) s) =
          (if i = j then A i j * p s else 0) - 2 * (A i j * create j (annihilate i p) s) := by
      have h := congrFun (ac i j p) s
      change annihilate i (create j p) s + create j (annihilate i p) s =
        (if i = j then p else 0) s at h
      split <;> rename_i hij
      · rw [if_pos hij] at h
        linear_combination A i j * h
      · rw [if_neg hij, Pi.zero_apply] at h
        linear_combination A i j * h
    rw [Pi.add_apply, de, Pi.smul_apply, smul_eq_mul]
    unfold spinAct extAct t
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_sub, ← mul_assoc (2 : k)⁻¹ 2, inv_mul_cancel₀ h2, one_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h := mix L φ
    have ea (i : Fin n) : L (a i φ) + a i (L φ) = ξ i • φ := (add_comm _ _).trans (al i φ)
    have ec (i : Fin n) : L (c i φ) + c i (L φ) = v i • φ := (add_comm _ _).trans (cl i φ)
    have vc (i : Fin n) : ξ i * v i = v i * ξ i := mul_comm _ _
    simp only [ea, ec, smul_smul, vc, ← Finset.sum_smul] at h
    have hh := congrFun h S
    rw [← eval, ← eval]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
    apply mul_left_cancel₀ h2
    linear_combination hh
  · rw [spin, Pi.add_apply, de, Pi.smul_apply, smul_eq_mul]
  · have comm (i j : Fin n) :
        L (c j (a i φ)) - c j (a i (L φ)) = v j • a i φ - ξ i • c j φ := by
      have e := congrArg (c j) (al i φ)
      rw [map_add, map_smul] at e
      rw [← cl j (a i φ), ← e]
      abel
    have h : D (L φ) - L (D φ) =
        ∑ i, ∑ j, A i j • (v j • a i φ - ξ i • c j φ) := by
      simp only [D, map_neg, map_sum, map_smul, ← comm, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [← eval, spin, spin, ← eval]
    have e : D (L φ) + t • L φ - L (D φ + t • φ) = D (L φ) - L (D φ) := by
      rw [map_add, map_smul]
      abel
    change (D (L φ) + t • L φ - L (D φ + t • φ)) S = _
    rw [e, h]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    unfold cliffAct
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    rfl
