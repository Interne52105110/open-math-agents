import OMAStatements.S_mo_133615
import Mathlib

/-!
Let `L` be the last index.
(1) `Γ` is closed: last row of `AB` is `∑ A_Lj B_jk`; every term off `j = L` lies in `I`, and
`A_LL B_LL - 1 = (A_LL - 1) B_LL + (B_LL - 1)`. For the inverse `N`, from `A N = 1` we get
`N_Lk - δ_Lk = ∑_j (δ_Lj - A_Lj) N_jk ∈ I`.
(2) `diag(1, …, 1, u)` lies in `P` but not in `Γ`.
(3) For `2 × 2` matrices the only entry below the diagonal is in the last row.
(4) The permutation matrix of the swap of `0` and `1` lies in `Γ` (its last row is `e_L`)
but its entry `(1, 0)` equals `1 ∉ I`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133615.main := by
  intro R _ I m Γ P
  have hLsum : ∀ f : Fin (m + 1) → R,
      f (Fin.last m) = ∑ j, if j = Fin.last m then f j else 0 := fun f => by
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last m) f, if_pos (Finset.mem_univ _)]
  have h1sum : (1 : R) = ∑ j : Fin (m + 1), if j = Fin.last m then (1 : R) else 0 :=
    hLsum (fun _ => 1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun j hj => ?_, ?_⟩
    · rw [Units.val_one, Matrix.one_apply_ne (Ne.symm hj)]
      exact I.zero_mem
    · rw [Units.val_one, Matrix.one_apply_eq, sub_self]
      exact I.zero_mem
  · rintro A ⟨hA1, hA2⟩ B ⟨hB1, hB2⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      refine Ideal.sum_mem _ fun j _ => ?_
      by_cases hj : j = Fin.last m
      · rw [hj]
        exact I.mul_mem_left _ (hB1 k hk)
      · exact I.mul_mem_right _ (hA1 j hj)
    · rw [Units.val_mul, Matrix.mul_apply, h1sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun j _ => ?_
      by_cases hj : j = Fin.last m
      · rw [hj, if_pos rfl]
        have e : A.1 (Fin.last m) (Fin.last m) * B.1 (Fin.last m) (Fin.last m) - 1 =
            (A.1 (Fin.last m) (Fin.last m) - 1) * B.1 (Fin.last m) (Fin.last m) +
              (B.1 (Fin.last m) (Fin.last m) - 1) := by ring
        rw [e]
        exact I.add_mem (I.mul_mem_right _ hA2) hB2
      · rw [if_neg hj, sub_zero]
        exact I.mul_mem_right _ (hA1 j hj)
  · rintro A ⟨hA1, hA2⟩
    have hAN : A.1 * (A⁻¹).1 = 1 := A.mul_inv
    have key : ∀ k, (A⁻¹).1 (Fin.last m) k - (A.1 * (A⁻¹).1) (Fin.last m) k ∈ I := by
      intro k
      rw [Matrix.mul_apply, hLsum (fun j => (A⁻¹).1 j k), ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun j _ => ?_
      by_cases hj : j = Fin.last m
      · rw [hj, if_pos rfl]
        have e : (A⁻¹).1 (Fin.last m) k - A.1 (Fin.last m) (Fin.last m) * (A⁻¹).1 (Fin.last m) k =
            -((A.1 (Fin.last m) (Fin.last m) - 1) * (A⁻¹).1 (Fin.last m) k) := by ring
        rw [e]
        exact I.neg_mem (I.mul_mem_right _ hA2)
      · rw [if_neg hj, zero_sub]
        exact I.neg_mem (I.mul_mem_right _ (hA1 j hj))
    refine ⟨fun k hk => ?_, ?_⟩
    · have := key k
      rw [hAN, Matrix.one_apply_ne (Ne.symm hk), sub_zero] at this
      exact this
    · have := key (Fin.last m)
      rw [hAN, Matrix.one_apply_eq] at this
      exact this
  · rintro ⟨u, hu⟩ hPG
    obtain ⟨d, hd⟩ : ∃ d : Fin (m + 1) → R,
        ∀ t, d t = if t = Fin.last m then (u : R) else 1 :=
      ⟨fun t => if t = Fin.last m then (u : R) else 1, fun _ => rfl⟩
    have hdu : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro t
      rw [hd]
      by_cases ht : t = Fin.last m
      · rw [if_pos ht]
        exact u.isUnit
      · rw [if_neg ht]
        exact isUnit_one
    have hDP : hdu.unit ∈ P := by
      intro i j hji
      rw [IsUnit.unit_spec, Matrix.diagonal_apply_ne _ (ne_of_lt hji).symm]
      exact I.zero_mem
    have h2 := (hPG hDP).2
    rw [IsUnit.unit_spec, Matrix.diagonal_apply_eq, hd, if_pos rfl] at h2
    exact hu h2
  · intro hm
    subst hm
    rintro A ⟨hA1, _⟩ i j hji
    have hi : i = Fin.last 1 := Fin.ext (by
      rw [Fin.val_last]
      have h1 := i.isLt
      have h2 : j.val < i.val := hji
      omega)
    have hj : j ≠ Fin.last 1 := fun h => by
      rw [h, hi] at hji
      exact lt_irrefl _ hji
    rw [hi]
    exact hA1 j hj
  · intro hm hI hΓP
    obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1), a = ⟨0, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (m + 1), b = ⟨1, by omega⟩ := ⟨_, rfl⟩
    have hav : a.val = 0 := by rw [ha]
    have hbv : b.val = 1 := by rw [hb]
    have hσσ : ∀ x, Equiv.swap a b (Equiv.swap a b x) = x := fun x => Equiv.swap_apply_self a b x
    obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R,
        Q = Matrix.of fun i j => if Equiv.swap a b i = j then 1 else 0 := ⟨_, rfl⟩
    have hQQ : Q * Q = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [hQ, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hσσ]
    have hQu : IsUnit Q := ⟨⟨Q, Q, hQQ, hQQ⟩, rfl⟩
    have hLa : Fin.last m ≠ a := fun h => by
      have h' : (Fin.last m).val = a.val := congrArg Fin.val h
      rw [Fin.val_last] at h'
      omega
    have hLb : Fin.last m ≠ b := fun h => by
      have h' : (Fin.last m).val = b.val := congrArg Fin.val h
      rw [Fin.val_last] at h'
      omega
    have hσL : Equiv.swap a b (Fin.last m) = Fin.last m := Equiv.swap_apply_of_ne_of_ne hLa hLb
    have hDΓ : hQu.unit ∈ Γ := by
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [IsUnit.unit_spec, hQ, Matrix.of_apply, hσL, if_neg (Ne.symm hj)]
        exact I.zero_mem
      · rw [IsUnit.unit_spec, hQ, Matrix.of_apply, hσL, if_pos rfl, sub_self]
        exact I.zero_mem
    have hab : a < b := by
      show a.val < b.val
      omega
    have hmem := hΓP hDΓ b a hab
    rw [IsUnit.unit_spec, hQ, Matrix.of_apply, Equiv.swap_apply_right, if_pos rfl] at hmem
    exact hI ((Ideal.eq_top_iff_one I).2 hmem)
