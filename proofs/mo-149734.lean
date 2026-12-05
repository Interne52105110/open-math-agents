import OMAStatements.S_mo_149734
import Mathlib

/-!
Counterexample: the Koszul sequence 0 → O(-2) → O(-1)² → O → 0 on the projective line,
with i a = (T a, -a) and p (b₀, b₁) = b₀ + T b₁. Here O is 0-regular and O(-1)² is
1-regular, but O(-2) is not 1-regular: T⁻¹ does not split into the two chart pieces.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  have hT1 : ∀ (x : LaurentPolynomial ℚ) (k : ℤ),
      (LaurentPolynomial.T 1 * x).coeff k = x.coeff (k - 1) := by
    intro x k
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1
    ring
  have hTm1 : ∀ (x : LaurentPolynomial ℚ) (k : ℤ),
      (LaurentPolynomial.T (-1) * x).coeff k = x.coeff (k + 1) := by
    intro x k
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1
    ring
  have hadd : ∀ (x y : LaurentPolynomial ℚ) (k : ℤ), (x + y).coeff k = x.coeff k + y.coeff k := by
    intro x y k
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hneg : ∀ (x : LaurentPolynomial ℚ) (k : ℤ), (-x).coeff k = -(x.coeff k) := by
    intro x k
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  have hzero : ∀ k : ℤ, (0 : LaurentPolynomial ℚ).coeff k = 0 := by
    intro k
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hsplit : ∀ x : LaurentPolynomial ℚ, ∃ y z : LaurentPolynomial ℚ,
      (∀ k, k < 0 → y.coeff k = 0) ∧ (∀ k, 0 ≤ k → z.coeff k = 0) ∧ x = y + z := by
    intro x
    refine ⟨AddMonoidAlgebra.ofCoeff (x.coeff.filter (fun k => 0 ≤ k)),
      AddMonoidAlgebra.ofCoeff (x.coeff.filter (fun k => ¬ 0 ≤ k)), ?_, ?_, ?_⟩
    · intro k hk
      simp [not_le.mpr hk]
    · intro k hk
      simp [hk]
    · apply LaurentPolynomial.ext
      intro k
      rw [hadd]
      rw [AddMonoidAlgebra.coeff_ofCoeff, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply,
        Finsupp.filter_apply]
      by_cases hk : 0 ≤ k
      · rw [if_pos hk, if_neg (not_not.mpr hk), add_zero]
      · rw [if_neg hk, if_pos hk, zero_add]
  choose y z hy hz hyz using hsplit
  obtain ⟨i, hi⟩ : ∃ i : (Fin 1 → LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (Fin 2 → LaurentPolynomial ℚ), ∀ a, i a = ![LaurentPolynomial.T 1 * a 0, -a 0] :=
    ⟨LinearMap.pi ![(LinearMap.mulLeft (LaurentPolynomial ℚ) (LaurentPolynomial.T 1)).comp
      (LinearMap.proj 0), -LinearMap.proj 0], fun a => by funext j; fin_cases j <;> rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : (Fin 2 → LaurentPolynomial ℚ) →ₗ[LaurentPolynomial ℚ]
      (Fin 1 → LaurentPolynomial ℚ), ∀ b, p b = fun _ => b 0 + LaurentPolynomial.T 1 * b 1 :=
    ⟨{ toFun := fun b _ => b 0 + LaurentPolynomial.T 1 * b 1
       map_add' := fun b b' => by
         funext j
         show b 0 + b' 0 + LaurentPolynomial.T 1 * (b 1 + b' 1) =
           b 0 + LaurentPolynomial.T 1 * b 1 + (b' 0 + LaurentPolynomial.T 1 * b' 1)
         ring
       map_smul' := fun c b => by
         funext j
         show c * b 0 + LaurentPolynomial.T 1 * (c * b 1) =
           c * (b 0 + LaurentPolynomial.T 1 * b 1)
         ring }, fun _ => rfl⟩
  have hinj : Function.Injective i := by
    intro a a' haa
    have h1 : -a 0 = -a' 0 := by
      have := congrFun haa 1
      rw [hi, hi] at this
      exact this
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact neg_inj.mp h1
  have hpi : ∀ a, p (i a) = 0 := by
    intro a
    funext j
    rw [hp, hi]
    show LaurentPolynomial.T 1 * a 0 + LaurentPolynomial.T 1 * (-a 0) = 0
    rw [mul_neg, add_neg_cancel]
  have hker : ∀ b, p b = 0 →
      i (fun _ => -b 1) = b ∧ b 0 = -(LaurentPolynomial.T 1 * b 1) := by
    intro b h0
    have e0 : b 0 + LaurentPolynomial.T 1 * b 1 = 0 := by
      have := congrFun h0 0
      rw [hp] at this
      exact this
    have e1 := eq_neg_of_add_eq_zero_left e0
    refine ⟨?_, e1⟩
    rw [hi]
    funext j
    fin_cases j
    · show LaurentPolynomial.T 1 * -b 1 = b 0
      rw [mul_neg, e1]
    · show - -b 1 = b 1
      exact neg_neg _
  have hSES : OMA.S_mo_149734.SES (fun _ : Fin 1 => (-2 : ℤ)) (fun _ : Fin 2 => (-1 : ℤ))
      (fun _ : Fin 1 => (0 : ℤ)) i p := by
    intro t v
    cases v
    · refine ⟨?_, ?_, hinj, ?_, ?_⟩
      · intro a ha j k (hk : k < 0)
        rw [hi]
        fin_cases j
        · show (LaurentPolynomial.T 1 * a 0).coeff k = 0
          rw [hT1]
          exact ha 0 (k - 1) (show k - 1 < 0 by omega)
        · show (-a 0).coeff k = 0
          rw [hneg, ha 0 k hk, neg_zero]
      · intro b hb j k (hk : k < 0)
        rw [hp]
        show (b 0 + LaurentPolynomial.T 1 * b 1).coeff k = 0
        rw [hadd, hT1, hb 0 k hk, hb 1 (k - 1) (show k - 1 < 0 by omega), add_zero]
      · intro b hb
        constructor
        · intro h0
          refine ⟨fun _ => -b 1, ?_, (hker b h0).1⟩
          intro j k (hk : k < 0)
          show (-b 1).coeff k = 0
          rw [hneg, hb 1 k hk, neg_zero]
        · rintro ⟨a, -, rfl⟩
          exact hpi a
      · intro c hc
        refine ⟨![c 0, 0], ?_, ?_⟩
        · intro j k (hk : k < 0)
          fin_cases j
          · exact hc 0 k hk
          · exact hzero k
        · rw [hp]
          funext j
          rw [Fin.fin_one_eq_zero j]
          show c 0 + LaurentPolynomial.T 1 * 0 = c 0
          rw [mul_zero, add_zero]
    · refine ⟨?_, ?_, hinj, ?_, ?_⟩
      · intro a ha j k (hk : -1 + t < k)
        rw [hi]
        fin_cases j
        · show (LaurentPolynomial.T 1 * a 0).coeff k = 0
          rw [hT1]
          exact ha 0 (k - 1) (show -2 + t < k - 1 by omega)
        · show (-a 0).coeff k = 0
          rw [hneg, ha 0 k (show -2 + t < k by omega), neg_zero]
      · intro b hb j k (hk : 0 + t < k)
        rw [hp]
        show (b 0 + LaurentPolynomial.T 1 * b 1).coeff k = 0
        rw [hadd, hT1, hb 0 k (show -1 + t < k by omega),
          hb 1 (k - 1) (show -1 + t < k - 1 by omega), add_zero]
      · intro b hb
        constructor
        · intro h0
          refine ⟨fun _ => -b 1, ?_, (hker b h0).1⟩
          intro j k (hk : -2 + t < k)
          show (-b 1).coeff k = 0
          have e2 : (b 0).coeff (k + 1) = (-(LaurentPolynomial.T 1 * b 1)).coeff (k + 1) := by
            rw [(hker b h0).2]
          rw [hneg, hT1, hb 0 (k + 1) (show -1 + t < k + 1 by omega), add_sub_cancel_right] at e2
          rw [hneg]
          exact e2.symm
        · rintro ⟨a, -, rfl⟩
          exact hpi a
      · intro c hc
        refine ⟨![0, LaurentPolynomial.T (-1) * c 0], ?_, ?_⟩
        · intro j k (hk : -1 + t < k)
          fin_cases j
          · exact hzero k
          · show (LaurentPolynomial.T (-1) * c 0).coeff k = 0
            rw [hTm1]
            exact hc 0 (k + 1) (show 0 + t < k + 1 by omega)
        · rw [hp]
          funext j
          rw [Fin.fin_one_eq_zero j]
          show 0 + LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) * c 0) = c 0
          rw [zero_add, ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, one_mul]
  have hf : OMA.S_mo_149734.reg (fun _ : Fin 1 => (0 : ℤ)) (1 - 1) := by
    intro a
    refine ⟨fun j => y (a j), fun j => z (a j), ?_, ?_, funext fun j => hyz (a j)⟩
    · intro j k (hk : k < 0)
      exact hy _ k hk
    · intro j k (hk : 0 + (1 - 1 - 1) < k)
      exact hz _ k (by omega)
  have he : OMA.S_mo_149734.reg (fun _ : Fin 2 => (-1 : ℤ)) 1 := by
    intro a
    refine ⟨fun j => y (a j), fun j => z (a j), ?_, ?_, funext fun j => hyz (a j)⟩
    · intro j k (hk : k < 0)
      exact hy _ k hk
    · intro j k (hk : -1 + (1 - 1) < k)
      exact hz _ k (by omega)
  obtain ⟨b, c, hb, hc, habc⟩ := @h 1 2 1 (fun _ => -2) (fun _ => -1) (fun _ => 0) i p 1 hSES hf he
    (fun _ => LaurentPolynomial.T (-1))
  have h1 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ).coeff (-1) = (b 0 + c 0).coeff (-1) :=
    congrArg (fun x : LaurentPolynomial ℚ => x.coeff (-1)) (congrFun habc 0)
  rw [LaurentPolynomial.T_apply, if_pos rfl, hadd, hb 0 (-1) (show (-1 : ℤ) < 0 by omega),
    hc 0 (-1) (show (-2 : ℤ) + (1 - 1) < -1 by omega), add_zero] at h1
  exact one_ne_zero h1
