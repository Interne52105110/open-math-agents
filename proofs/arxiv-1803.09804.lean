import OMAStatements.S_arxiv_1803_09804
import Mathlib

/-!
Every presented algebra has an augmentation to K (all generators to 0), so an isomorphism
would give a K-algebra map ψ : S → K. Applying ψ to the skein laws, the nonseparating values
are 0 or ±(A + A⁻¹), and an alternating sum of the three handle equations gives a polynomial
identity in A which fails at A = 2 (25 does not divide 136).
-/

open OMA.S_arxiv_1803_09804 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_09804.main) := by
  rintro ⟨⟨n, meet, words, S, ring, alg, laws, iso⟩⟩
  -- Step 1: the augmentation
  obtain ⟨ε0, hε0ι⟩ : ∃ f : FreeAlgebra K (Fin n) →ₐ[K] K, ∀ j, f (FreeAlgebra.ι K j) = 0 :=
    ⟨FreeAlgebra.lift K (fun _ => 0), fun j => FreeAlgebra.lift_ι_apply _ _⟩
  have htw : ∀ t : Letter n, ε0.comp (twist meet t) = ε0 := by
    intro t
    ext j
    show ε0 (twist meet t (FreeAlgebra.ι K j)) = ε0 (FreeAlgebra.ι K j)
    simp only [twist, FreeAlgebra.lift_ι_apply]
    split_ifs <;> simp [bracket, hε0ι]
  have hact : ∀ (w : List (Letter n)) (x : FreeAlgebra K (Fin n)),
      ε0 (act meet w x) = ε0 x := by
    intro w x
    induction w with
    | nil => rfl
    | cons t w ih =>
      show ε0 (twist meet t (act meet w x)) = ε0 x
      rw [← AlgHom.comp_apply, htw, ih]
  have hle : ringConGen (Relations meet words) ≤ RingCon.ker ε0.toRingHom := by
    rw [RingCon.ringConGen_le]
    intro a b hab
    rw [RingCon.ker_apply]
    cases hab with
    | relator w _ i => exact hact w _
    | inverse j i => exact hact _ _
    | disjoint i j _ =>
      show ε0 _ = ε0 _
      simp [hε0ι]
  obtain ⟨ψ⟩ : Nonempty (S →ₐ[K] K) := ⟨(RingCon.liftₐ _ ε0 hle).comp iso.symm.toAlgHom⟩
  -- Step 2
  have hψb : ∀ a b : S, ψ (bracket a b) = (A - A⁻¹) * (ψ a * ψ b) := by
    intro a b
    simp only [bracket, map_sub, map_smul, map_mul, smul_eq_mul]
    ring
  -- Step 3
  have hA : A ≠ 0 := RatFunc.X_ne_zero
  have hAinv : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  have tr : ∀ p q : Polynomial ℚ, Polynomial.aeval A p = Polynomial.aeval A q →
      p.eval 2 = q.eval 2 := by
    intro p q h
    have hA' : A = algebraMap (Polynomial ℚ) K Polynomial.X := RatFunc.algebraMap_X.symm
    rw [hA', Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply, Polynomial.aeval_X_left_apply] at h
    rw [IsFractionRing.injective (Polynomial ℚ) K h]
  have hc : A - A⁻¹ ≠ 0 := by
    intro h
    have h2 : A ^ 2 = 1 := by linear_combination A * h + hAinv
    have := tr (Polynomial.X ^ 2) 1 (by simpa using h2)
    norm_num at this
  have hs : A + A⁻¹ ≠ 0 := by
    intro h
    have h2 : A ^ 2 = -1 := by linear_combination A * h - hAinv
    have := tr (Polynomial.X ^ 2) (-1) (by simpa using h2)
    norm_num at this
  -- Step 4
  have hval : ∀ j i, ∃ e : ℤ, ψ (laws.nonsep j i) = e * (A + A⁻¹) := by
    intro j i
    obtain ⟨h1, h2⟩ := laws.intersects j i
    have e1 := congrArg ψ h1
    have e2 := congrArg ψ h2
    rw [hψb, hψb, map_smul, smul_eq_mul] at e1 e2
    generalize ψ (laws.nonsep j i) = x at e1 e2 ⊢
    generalize ψ (laws.partner j i) = y at e1 e2
    have f1 : (A - A⁻¹) ^ 2 * (x * (y ^ 2 - (A + A⁻¹) ^ 2)) = 0 := by linear_combination e1
    have f2 : (A - A⁻¹) ^ 2 * (y * (x ^ 2 - (A + A⁻¹) ^ 2)) = 0 := by linear_combination e2
    have hc2 : (A - A⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have g1 := (mul_eq_zero.mp f1).resolve_left hc2
    have g2 := (mul_eq_zero.mp f2).resolve_left hc2
    rcases mul_eq_zero.mp g1 with hx | hy
    · exact ⟨0, by rw [hx]; simp⟩
    have hy0 : y ≠ 0 := by
      intro hy0
      exact hs (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -hy + y * hy0))
    have g3 := (mul_eq_zero.mp g2).resolve_left hy0
    have g4 : (x - (A + A⁻¹)) * (x + (A + A⁻¹)) = 0 := by linear_combination g3
    rcases mul_eq_zero.mp g4 with hx | hx
    · exact ⟨1, by push_cast; linear_combination hx⟩
    · exact ⟨-1, by push_cast; linear_combination hx⟩
  choose e he using hval
  -- Step 5
  have hb0 : ψ (laws.boundary 0) = -(A ^ 2 + (A⁻¹) ^ 2) := by
    rw [laws.left, AlgHom.commutes]
    rfl
  have hb3 : ψ (laws.boundary 3) = -(A ^ 2 + (A⁻¹) ^ 2) := by
    rw [laws.right, AlgHom.commutes]
    rfl
  have hH : ∀ j : Fin 3, ((e j 0 : K) * e j 1) * (A + A⁻¹) ^ 2 =
      A ^ 2 * ((e j 2 : K) * e j 3 * (A + A⁻¹) ^ 2) +
      (A⁻¹) ^ 2 * ((e j 4 : K) * e j 5 * (A + A⁻¹) ^ 2) +
      ψ (laws.boundary j.succ) + ψ (laws.boundary j.castSucc) := by
    intro j
    have h := congrArg ψ (laws.handle j)
    simp only [map_add, map_mul, map_smul, smul_eq_mul, he] at h
    linear_combination h
  have H0 := hH 0
  have H1 := hH 1
  have H2 := hH 2
  rw [show (0 : Fin 3).succ = 1 from rfl, show (0 : Fin 3).castSucc = 0 from rfl] at H0
  rw [show (1 : Fin 3).succ = 2 from rfl, show (1 : Fin 3).castSucc = 1 from rfl] at H1
  rw [show (2 : Fin 3).succ = 3 from rfl, show (2 : Fin 3).castSucc = 2 from rfl] at H2
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = e 0 0 * e 0 1 - e 1 0 * e 1 1 + e 2 0 * e 2 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = e 0 2 * e 0 3 - e 1 2 * e 1 3 + e 2 2 * e 2 3 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e 0 4 * e 0 5 - e 1 4 * e 1 5 + e 2 4 * e 2 5 := ⟨_, rfl⟩
  have hPK : (P : K) = (e 0 0 : K) * e 0 1 - (e 1 0 : K) * e 1 1 + (e 2 0 : K) * e 2 1 := by
    simp [hP]
  have hQK : (Q : K) = (e 0 2 : K) * e 0 3 - (e 1 2 : K) * e 1 3 + (e 2 2 : K) * e 2 3 := by
    simp [hQ]
  have hRK : (R : K) = (e 0 4 : K) * e 0 5 - (e 1 4 : K) * e 1 5 + (e 2 4 : K) * e 2 5 := by
    simp [hR]
  have hsum : ((P : K) - A ^ 2 * Q - (A⁻¹) ^ 2 * R) * (A + A⁻¹) ^ 2 =
      -2 * (A ^ 2 + (A⁻¹) ^ 2) := by
    rw [hPK, hQK, hRK]
    linear_combination H0 - H1 + H2 + hb0 + hb3
  have hsum' : ((P : K) - A ^ 2 * Q - (A⁻¹) ^ 2 * R) * (A ^ 2 + 2 + (A⁻¹) ^ 2) =
      -2 * (A ^ 2 + (A⁻¹) ^ 2) := by
    linear_combination hsum - 2 * ((P : K) - A ^ 2 * Q - (A⁻¹) ^ 2 * R) * hAinv
  have htu : A ^ 2 * (A⁻¹) ^ 2 = 1 := by linear_combination (A * A⁻¹ + 1) * hAinv
  have hfin : ((P : K) * A ^ 2 - Q * A ^ 4 - R) * (A ^ 2 + 1) ^ 2 = -2 * A ^ 2 * (A ^ 4 + 1) := by
    linear_combination (A ^ 2) ^ 2 * hsum' -
      (((P : K) * A ^ 2 - Q * A ^ 4 - R) - R * (A ^ 2 + 1) ^ 2 -
        R * (A ^ 2 * (A⁻¹) ^ 2 - 1) + 2 * A ^ 2) * htu
  -- Step 6
  have key := tr (((P : Polynomial ℚ) * Polynomial.X ^ 2 - (Q : Polynomial ℚ) * Polynomial.X ^ 4 -
      (R : Polynomial ℚ)) *
      (Polynomial.X ^ 2 + 1) ^ 2) (-2 * Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 1)) (by
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_intCast, map_one, map_ofNat,
      Polynomial.aeval_X]
    exact hfin)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_intCast, Polynomial.eval_one,
    Polynomial.eval_ofNat] at key
  have key2 : (P * 4 - Q * 16 - R) * 25 = -136 := by
    have : (((P * 4 - Q * 16 - R) * 25 : ℤ) : ℚ) = ((-136 : ℤ) : ℚ) := by
      push_cast
      linear_combination key
    exact_mod_cast this
  omega
