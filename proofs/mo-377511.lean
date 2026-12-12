import OMAStatements.S_mo_377511
import Mathlib

/-!
If a nonzero tensor is invariant, apply the central element `ζ • 1` of `SU(N)`, with `ζ` a
primitive `N`-th root of unity: it acts by `ζ ^ n`, so `ζ ^ n = 1` and `N ∣ n`.
Conversely, if `n = N * m`, cut the `n` indices into `m` blocks of `N` indices and take the
product over the blocks of the determinant tensor `d f = det (e_{f 0}, ..., e_{f (N-1)})`.
By multilinearity of the determinant, `∑ f, (∏ r, A r (f r)) * d f = det A`, and applied to the
rows `j r` of `g` this gives `d j * det g = d j`; the sum over all indices factors over the blocks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_377511.main := by
  intro N hN n _
  constructor
  · rintro ⟨v, hv, hinv⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
    generalize Complex.exp (2 * Real.pi * Complex.I / N) = ζ at hζ
    have hnorm : ζ * star ζ = 1 := by
      have h1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne'
      have h2 := Complex.mul_conj' ζ
      rw [h1] at h2
      simpa using h2
    have hmem : Matrix.diagonal (fun _ : Fin N => ζ) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
        Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.det_diagonal]
      constructor
      · exact (congrArg Matrix.diagonal (funext fun _ => hnorm)).trans Matrix.diagonal_one
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact hζ.pow_eq_one
    have h := congrFun (hinv _ hmem) j
    have hact : OMA.S_mo_377511.act (Matrix.diagonal (fun _ : Fin N => ζ)) n v j = ζ ^ n * v j := by
      show ∑ i : Fin n → Fin N,
        (∏ k : Fin n, Matrix.diagonal (fun _ : Fin N => ζ) (j k) (i k)) * v i = ζ ^ n * v j
      rw [Finset.sum_eq_single j]
      · have hd : ∀ k : Fin n, Matrix.diagonal (fun _ : Fin N => ζ) (j k) (j k) = ζ :=
          fun k => Matrix.diagonal_apply_eq _ _
        simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro i _ hij
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
        have hz : ∏ k : Fin n, Matrix.diagonal (fun _ : Fin N => ζ) (j k) (i k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ (Ne.symm hk))
        rw [hz, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ j) h'
    rw [hact] at h
    have h1 : ζ ^ n = 1 := by
      have h2 : (ζ ^ n - 1) * v j = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact sub_eq_zero.mp h3
      · exact absurd h3 hj
    exact hζ.dvd_of_pow_eq_one n h1
  · rintro ⟨m, rfl⟩
    have e : Fin m × Fin N ≃ Fin (N * m) := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm])
    obtain ⟨d, hd⟩ : ∃ d : (Fin N → Fin N) → ℂ, ∀ f, d f =
        Matrix.det (Matrix.of fun r : Fin N => (Pi.single (f r) (1 : ℂ) : Fin N → ℂ)) :=
      ⟨_, fun _ => rfl⟩
    have hd' : ∀ f : Fin N → Fin N, d f =
        (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap
          (fun r : Fin N => (Pi.single (f r) (1 : ℂ) : Fin N → ℂ)) := fun f => hd f
    have K : ∀ A : Matrix (Fin N) (Fin N) ℂ,
        ∑ f : Fin N → Fin N, (∏ r, A r (f r)) * d f = A.det := by
      intro A
      have hA : A = fun r => ∑ c, A r c • (Pi.single c (1 : ℂ) : Fin N → ℂ) := by
        funext r c'
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have e1 : (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap
          (fun r => ∑ c, A r c • (Pi.single c (1 : ℂ) : Fin N → ℂ)) = A.det :=
        congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => B.det) hA.symm
      have h := (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum
        (fun (r : Fin N) (c : Fin N) => A r c • (Pi.single c (1 : ℂ) : Fin N → ℂ))
      have h2 : ∀ f : Fin N → Fin N,
          (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap
            (fun i => A i (f i) • (Pi.single (f i) (1 : ℂ) : Fin N → ℂ)) =
          (∏ i, A i (f i)) • (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap
            (fun i => (Pi.single (f i) (1 : ℂ) : Fin N → ℂ)) :=
        fun f => MultilinearMap.map_smul_univ _ (fun i => A i (f i))
          (fun i => (Pi.single (f i) (1 : ℂ) : Fin N → ℂ))
      rw [← e1, h]
      exact Finset.sum_congr rfl (fun f _ => by rw [h2 f, hd' f, smul_eq_mul])
    have K2 : ∀ (g : Matrix (Fin N) (Fin N) ℂ) (j : Fin N → Fin N),
        ∑ f : Fin N → Fin N, (∏ r, g (j r) (f r)) * d f = d j * g.det := by
      intro g j
      have hB : ∀ r c, (Matrix.of (fun r : Fin N => (Pi.single (j r) (1 : ℂ) : Fin N → ℂ)) * g) r c
          = g (j r) c := by
        intro r c
        simp [Matrix.mul_apply, Pi.single_apply]
      have h := K (Matrix.of (fun r : Fin N => (Pi.single (j r) (1 : ℂ) : Fin N → ℂ)) * g)
      simp only [hB] at h
      rw [h, Matrix.det_mul, hd]
    have hd1 : d (fun r => r) = 1 := by
      have h1 : Matrix.of (fun r : Fin N => (Pi.single r (1 : ℂ) : Fin N → ℂ)) = 1 := by
        ext r c
        by_cases h : r = c
        · subst h
          simp
        · simp [h, Ne.symm h]
      rw [hd, h1, Matrix.det_one]
    refine ⟨fun i => ∏ b : Fin m, d (fun r => i (e (b, r))), ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 (fun k => (e.symm k).2)
      simp only [Equiv.symm_apply_apply, hd1, Finset.prod_const_one, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · intro g hg
      have hdet : g.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hg).2
      funext j
      show ∑ i : Fin (N * m) → Fin N,
          (∏ k, g (j k) (i k)) * ∏ b : Fin m, d (fun r => i (e (b, r))) =
        ∏ b : Fin m, d (fun r => j (e (b, r)))
      have hterm : ∀ i : Fin (N * m) → Fin N,
          (∏ k, g (j k) (i k)) * ∏ b : Fin m, d (fun r => i (e (b, r))) =
          ∏ b : Fin m, ((∏ r : Fin N, g (j (e (b, r))) (i (e (b, r)))) *
            d (fun r => i (e (b, r)))) := by
        intro i
        have h1 : ∏ k, g (j k) (i k) =
            ∏ b : Fin m, ∏ r : Fin N, g (j (e (b, r))) (i (e (b, r))) := by
          rw [← Equiv.prod_comp e (fun k => g (j k) (i k))]
          exact Fintype.prod_prod_type (fun p : Fin m × Fin N => g (j (e p)) (i (e p)))
        rw [h1]
        exact Finset.prod_mul_distrib.symm
      have hsum : ∑ i : Fin (N * m) → Fin N,
          ∏ b : Fin m, ((∏ r : Fin N, g (j (e (b, r))) (i (e (b, r)))) *
            d (fun r => i (e (b, r)))) =
          ∑ p : Fin m → Fin N → Fin N,
            ∏ b : Fin m, ((∏ r : Fin N, g (j (e (b, r))) (p b r)) * d (p b)) :=
        Fintype.sum_equiv
          ((Equiv.arrowCongr e.symm (Equiv.refl (Fin N))).trans
            (Equiv.curry (Fin m) (Fin N) (Fin N))) _ _ (fun i => rfl)
      have hps := Finset.prod_univ_sum
        (fun _ : Fin m => (Finset.univ : Finset (Fin N → Fin N)))
        (fun (b : Fin m) (f : Fin N → Fin N) => (∏ r : Fin N, g (j (e (b, r))) (f r)) * d f)
      rw [Fintype.piFinset_univ] at hps
      refine (Fintype.sum_congr _ _ hterm).trans (hsum.trans (hps.symm.trans ?_))
      refine Finset.prod_congr rfl (fun b _ => ?_)
      have h3 := K2 g (fun r => j (e (b, r)))
      rw [hdet, mul_one] at h3
      exact h3
