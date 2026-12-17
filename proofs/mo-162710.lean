import OMAStatements.S_mo_162710
import Mathlib

/-!
Proof idea:
- Part 1: the Weyl matrices are Vandermonde matrices in the powers of ζ; primitivity makes
  these powers distinct, so the denominator is nonzero (`det_vandermonde_ne_zero_iff`).
  If μ mod n is not injective two rows coincide; if it is injective, the numerator is a row
  permutation of the denominator (`det_permute`), giving the sign. The shift-matrix
  eigenvector identity is a direct computation.
- Parts 2b, 3, 4b (finite facts): `decide` over the finite matrix groups / permutation groups.
  For the A₅ class-function claim, every element is conjugate to its inverse and to one of
  five representatives (all checked by `decide`), so the norm expands as
  9 + 15a² + 20b² + 12c² + 12d² = 60, which has no integer solution (mod 3, bounds, mod 4).
- Parts 2a, 4a: explicit diagonal conjugation and a parity computation.
-/

set_option maxHeartbeats 20000000 in
open OMA.S_mo_162710 in
theorem OMA.solution : type_of% @OMA.S_mo_162710.main := by
  have hdenom : ∀ (n : ℕ) (K : Type) [Field K] (ζ : K),
      1 ≤ n → IsPrimitiveNthRoot n ζ → weylCoxeterDenom n ζ ≠ 0 := by
    intro n K _ ζ hn hζ
    have hζn : ζ ^ n = 1 := hζ.1
    have hζ0 : ζ ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.ne_of_gt hn)] at hζn
      exact one_ne_zero hζn.symm
    have hpow_inj : ∀ a b : ℕ, a < n → b < n → ζ ^ a = ζ ^ b → a = b := by
      intro a b ha hb hab
      have aux : ∀ x y : ℕ, x ≤ y → y < n → ζ ^ x = ζ ^ y → x = y := by
        intro x y hxy hy h
        have h1 : ζ ^ (y - x) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero x hζ0)
          rw [← pow_add, Nat.add_sub_cancel' hxy, h, mul_one]
        by_cases h0 : y - x = 0
        · omega
        · exact absurd h1 (hζ.2 (y - x) (Nat.pos_of_ne_zero h0) (by omega))
      rcases Nat.le_total a b with h | h
      · exact aux a b h hb hab
      · exact (aux b a h ha hab.symm).symm
    have hv_inj : Function.Injective (fun i : Fin n => ζ ^ (n - 1 - i.val)) := by
      intro i j hij
      have h := hpow_inj (n - 1 - i.val) (n - 1 - j.val) (by omega) (by omega) hij
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hmat : weylCoxeterMat n ζ (rhoWeight n) =
        Matrix.vandermonde (fun i : Fin n => ζ ^ (n - 1 - i.val)) := by
      ext i j
      simp only [weylCoxeterMat, rhoWeight, Matrix.vandermonde_apply]
      rw [mul_comm, pow_mul]
    rw [weylCoxeterDenom, hmat, Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  refine ⟨hdenom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1b: Kostant sign formula
    intro n K _ ζ μ hn hζ
    have hζn : ζ ^ n = 1 := hζ.1
    have hred : ∀ i j : Fin n, ζ ^ (j.val * μ i) = ζ ^ (j.val * (μ i % n)) := by
      intro i j
      have h1 : j.val * μ i = j.val * (μ i % n) + n * (j.val * (μ i / n)) := by
        conv_lhs => rw [← Nat.mod_add_div (μ i) n]
        ring
      rw [h1, pow_add, show ζ ^ (n * (j.val * (μ i / n))) = 1 by rw [pow_mul, hζn, one_pow],
        mul_one]
    have hni : ¬Function.Injective (fun i : Fin n => μ i % n) → weylCoxeterChar n ζ μ = 0 := by
      intro hninj
      simp only [Function.Injective, not_forall] at hninj
      obtain ⟨i₁, i₂, heq, hne⟩ := hninj
      have hrow : weylCoxeterMat n ζ μ i₁ = weylCoxeterMat n ζ μ i₂ := by
        ext j
        simp only [weylCoxeterMat]
        rw [hred, hred, heq]
      rw [weylCoxeterChar, Matrix.det_zero_of_row_eq hne hrow, zero_div]
    have hi : Function.Injective (fun i : Fin n => μ i % n) →
        ∃ π : Equiv.Perm (Fin n), (∀ i, rhoWeight n (π i) = μ i % n) ∧
          weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K) := by
      intro hinj
      let f : Fin n → Fin n := fun i => ⟨n - 1 - μ i % n, by omega⟩
      have hval : ∀ i, (f i).val = n - 1 - μ i % n := by intro i; rfl
      have hf_inj : Function.Injective f := by
        intro i j hij
        apply hinj
        change μ i % n = μ j % n
        have := congrArg Fin.val hij
        rw [hval, hval] at this
        have hi' : μ i % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt (μ i) hn)
        have hj' : μ j % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt (μ j) hn)
        omega
      let π : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f hf_inj.bijective_of_finite
      have hπ : ∀ i : Fin n, rhoWeight n (π i) = μ i % n := by
        intro i
        simp only [π, Equiv.ofBijective_apply, f, rhoWeight]
        have hle : μ i % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt (μ i) hn)
        omega
      have hmat : weylCoxeterMat n ζ μ =
          (weylCoxeterMat n ζ (rhoWeight n)).submatrix π id := by
        ext i j
        simp only [weylCoxeterMat, Matrix.submatrix_apply, id_eq]
        rw [hred, ← hπ]
      refine ⟨π, hπ, ?_⟩
      rw [weylCoxeterChar, hmat, Matrix.det_permute, div_eq_iff (hdenom n K ζ hn hζ)]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;>
        simp [weylCoxeterDenom]
    refine ⟨hni, hi, ?_⟩
    by_cases hinj : Function.Injective (fun i : Fin n => μ i % n)
    · obtain ⟨π, _, hc⟩ := hi hinj
      rw [hc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
    · exact Or.inl (hni hinj)
  · -- Part 1c: Fourier eigenvectors of the cyclic shift
    intro n R _ ζ k hn hζn
    ext i
    simp only [Matrix.mulVec, dotProduct, coxeterShiftMat, fourierVec, Pi.smul_apply]
    have hsum : ∑ j : Fin n, (if (i.val + 1) % n = j.val then (1 : R) else 0) *
        ζ ^ (j.val * k.val) = ζ ^ (((i.val + 1) % n) * k.val) := by
      refine (Finset.sum_eq_single ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ ?_ ?_).trans ?_
      · intro j _ hj
        have hjv : (i.val + 1) % n ≠ j.val := by
          intro h
          apply hj
          exact Fin.ext h.symm
        simp [hjv]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · simp
    rw [hsum]
    have hexp : ((i.val + 1) % n) * k.val + n * ((i.val + 1) / n * k.val) =
        (i.val + 1) * k.val := by
      calc ((i.val + 1) % n) * k.val + n * ((i.val + 1) / n * k.val)
          = (((i.val + 1) % n) + n * ((i.val + 1) / n)) * k.val := by ring
        _ = (i.val + 1) * k.val := by rw [Nat.mod_add_div]
    have h1 : ζ ^ (((i.val + 1) % n) * k.val) = ζ ^ ((i.val + 1) * k.val) := by
      rw [← hexp, pow_add,
        show ζ ^ (n * ((i.val + 1) / n * k.val)) = 1 by rw [pow_mul, hζn, one_pow], mul_one]
    rw [h1]
    have h2 : (i.val + 1) * k.val = k.val + i.val * k.val := by ring
    rw [h2]
    exact pow_add _ _ _
  · -- Part 2a: conjugation of unipotent matrices in GL₂
    intro F _ a ha
    refine ⟨!![a, 0; 0, 1], !![a⁻¹, 0; 0, 1], ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, unip2,
        mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
  · -- Part 2b: no SL₂(F₃) conjugation between unip2 1 and unip2 2
    decide
  · -- Part 3a: GL₂(F₂) ≅ S₃
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · decide
    · intro σ
      have hex : ∀ σ : Equiv.Perm (Fin 3),
          ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p, p1ActionF2 A p = σ p := by
        decide
      have huniq : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
          A.det ≠ 0 → B.det ≠ 0 → (∀ p, p1ActionF2 A p = p1ActionF2 B p) → A = B := by
        decide
      obtain ⟨A, hA⟩ := hex σ
      refine ⟨A, hA, ?_⟩
      intro B hB
      exact huniq B A hB.1 hA.1 (fun p => (hB.2 p).trans (hA.2 p).symm)
    · decide
    · decide
    · decide
  · -- Part 3b: PGL₂(F₃) ≅ S₄
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      set_option maxRecDepth 4000 in decide
  · -- Part 4a: type A₁ parity law
    intro K _ hneg d
    have h2 : (2 : K) ≠ 0 := by
      intro h
      apply hneg
      have := congrArg (fun x : K => x - 1) h
      ring_nf at this
      exact this.symm
    have hchar : weylCoxeterChar 2 (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) =
        (1 - (-1 : K) ^ (d + 1)) / 2 := by
      simp only [weylCoxeterChar, weylCoxeterMat, weylCoxeterDenom, rhoWeight,
        Matrix.det_fin_two]
      norm_num
    by_cases hd : d % 2 = 0
    · have hodd : Odd (d + 1) := by rw [Nat.odd_iff]; omega
      rw [hchar, hd]
      norm_num
      rw [hodd.neg_one_pow]
      have hnum : (1 : K) - -1 = 2 := by norm_num
      rw [hnum, div_self h2]
    · have hd' : d % 2 = 1 := by omega
      have heven : Even (d + 1) := by rw [Nat.even_iff]; omega
      rw [hchar, hd']
      norm_num
      rw [heven.neg_one_pow]
      norm_num
  · -- Part 4b: A₅ facts
    refine ⟨⟨by decide, by decide⟩,
      by set_option maxRecDepth 4000 in decide, ?_⟩
    rintro ⟨χ, hclass, hχ1, hnorm⟩
    have hinv : ∀ g : alt5, χ g⁻¹ = χ g := by
      have hconj : ∀ g : alt5, ∃ h : alt5, h * g * h⁻¹ = g⁻¹ := by
        set_option maxRecDepth 4000 in decide
      intro g
      obtain ⟨h, hh⟩ := hconj g
      have := hclass h g
      rwa [hh] at this
    have hnorm2 : ∑ g : alt5, χ g ^ 2 = 60 := by
      rw [← hnorm]
      simp only [charInner]
      apply Finset.sum_congr rfl
      intro g _
      rw [hinv g, pow_two]
    let r2 : alt5 :=
      ⟨Equiv.swap (0 : Fin 5) (1 : Fin 5) * Equiv.swap (2 : Fin 5) (3 : Fin 5),
        by set_option maxRecDepth 4000 in decide⟩
    let r3 : alt5 :=
      ⟨Equiv.swap (0 : Fin 5) (1 : Fin 5) * Equiv.swap (1 : Fin 5) (2 : Fin 5),
        by set_option maxRecDepth 4000 in decide⟩
    let r4 : alt5 := ⟨cycle5, by set_option maxRecDepth 4000 in decide⟩
    let r5 : alt5 := ⟨cycle5 * cycle5, by set_option maxRecDepth 4000 in decide⟩
    let S (r : alt5) : Finset alt5 :=
      Finset.univ.filter (fun g => ∃ h : alt5, h * g * h⁻¹ = r)
    have hcard2 : (S r2).card = 15 := by set_option maxRecDepth 4000 in decide
    have hcard3 : (S r3).card = 20 := by set_option maxRecDepth 4000 in decide
    have hcard4 : (S r4).card = 12 := by set_option maxRecDepth 4000 in decide
    have hcard5 : (S r5).card = 12 := by set_option maxRecDepth 4000 in decide
    have hpart : (Finset.univ : Finset alt5) = {1} ∪ (S r2 ∪ (S r3 ∪ (S r4 ∪ S r5))) := by
      set_option maxRecDepth 4000 in decide
    have hd1 : Disjoint ({1} : Finset alt5) (S r2 ∪ (S r3 ∪ (S r4 ∪ S r5))) := by
      set_option maxRecDepth 4000 in decide
    have hd2 : Disjoint (S r2) (S r3 ∪ (S r4 ∪ S r5)) := by
      set_option maxRecDepth 4000 in decide
    have hd3 : Disjoint (S r3) (S r4 ∪ S r5) := by set_option maxRecDepth 4000 in decide
    have hd4 : Disjoint (S r4) (S r5) := by set_option maxRecDepth 4000 in decide
    have hclass2 : ∀ g ∈ S r2, χ g = χ r2 := by
      intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨h, hh⟩ := hg
      have := hclass h g
      rw [hh] at this
      exact this.symm
    have hclass3 : ∀ g ∈ S r3, χ g = χ r3 := by
      intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨h, hh⟩ := hg
      have := hclass h g
      rw [hh] at this
      exact this.symm
    have hclass4 : ∀ g ∈ S r4, χ g = χ r4 := by
      intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨h, hh⟩ := hg
      have := hclass h g
      rw [hh] at this
      exact this.symm
    have hclass5 : ∀ g ∈ S r5, χ g = χ r5 := by
      intro g hg
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨h, hh⟩ := hg
      have := hclass h g
      rw [hh] at this
      exact this.symm
    have hsum2 : ∑ g ∈ S r2, χ g ^ 2 = 15 * χ r2 ^ 2 := by
      have : ∑ g ∈ S r2, χ g ^ 2 = ∑ g ∈ S r2, χ r2 ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hclass2 g hg])
      rw [this, Finset.sum_const, hcard2]
      exact nsmul_eq_mul _ _
    have hsum3 : ∑ g ∈ S r3, χ g ^ 2 = 20 * χ r3 ^ 2 := by
      have : ∑ g ∈ S r3, χ g ^ 2 = ∑ g ∈ S r3, χ r3 ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hclass3 g hg])
      rw [this, Finset.sum_const, hcard3]
      exact nsmul_eq_mul _ _
    have hsum4 : ∑ g ∈ S r4, χ g ^ 2 = 12 * χ r4 ^ 2 := by
      have : ∑ g ∈ S r4, χ g ^ 2 = ∑ g ∈ S r4, χ r4 ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hclass4 g hg])
      rw [this, Finset.sum_const, hcard4]
      exact nsmul_eq_mul _ _
    have hsum5 : ∑ g ∈ S r5, χ g ^ 2 = 12 * χ r5 ^ 2 := by
      have : ∑ g ∈ S r5, χ g ^ 2 = ∑ g ∈ S r5, χ r5 ^ 2 :=
        Finset.sum_congr rfl (fun g hg => by rw [hclass5 g hg])
      rw [this, Finset.sum_const, hcard5]
      exact nsmul_eq_mul _ _
    have hsum : ∑ g : alt5, χ g ^ 2 =
        χ 1 ^ 2 + 15 * χ r2 ^ 2 + 20 * χ r3 ^ 2 + 12 * χ r4 ^ 2 + 12 * χ r5 ^ 2 := by
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
        Finset.sum_union hd4, Finset.sum_singleton, hsum2, hsum3, hsum4, hsum5]
      abel
    rw [hχ1] at hsum
    have heq : 15 * (χ r2) ^ 2 + 20 * (χ r3) ^ 2 + 12 * (χ r4) ^ 2 + 12 * (χ r5) ^ 2 = 51 := by
      have := hnorm2
      rw [hsum] at this
      norm_num at this
      omega
    set a := χ r2
    set b := χ r3
    set c := χ r4
    set e := χ r5
    have h3 : (3 : ℤ) ∣ 20 * b ^ 2 := by
      use 17 - 5 * a ^ 2 - 4 * c ^ 2 - 4 * e ^ 2
      linarith
    have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h3b2 : (3 : ℤ) ∣ b ^ 2 := (hprime3.dvd_mul.mp h3).resolve_left (by norm_num)
    have h3b : (3 : ℤ) ∣ b := by
      have h3b' : (3 : ℤ) ∣ b * b := by rw [← pow_two]; exact h3b2
      set_option maxRecDepth 4000 in
      exact (hprime3.dvd_mul.mp h3b').elim id id
    obtain ⟨k, hk⟩ := h3b
    rw [hk] at heq
    ring_nf at heq
    have hk0 : k = 0 := by
      by_contra hk
      have hk2 : 1 ≤ k ^ 2 := by
        have := sq_pos_of_ne_zero hk
        omega
      nlinarith
    rw [hk0] at heq
    ring_nf at heq
    have h5 : 5 * a ^ 2 + 4 * (c ^ 2 + e ^ 2) = 17 := by omega
    have ha2 : a ^ 2 ≤ 3 := by nlinarith
    have hal : -1 ≤ a := by nlinarith [sq_nonneg (a + 2)]
    have har : a ≤ 1 := by nlinarith [sq_nonneg (a - 2)]
    interval_cases a
    · have hS : c ^ 2 + e ^ 2 = 3 := by omega
      have hmod : (c * c + e * e) % 4 = 3 := by
        rw [show c * c + e * e = c ^ 2 + e ^ 2 by ring, hS]
        norm_num
      have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
        have := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 4)
        have := Int.emod_nonneg c (by norm_num : (4 : ℤ) ≠ 0)
        omega
      have he : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by
        have := Int.emod_lt_of_pos e (by norm_num : (0 : ℤ) < 4)
        have := Int.emod_nonneg e (by norm_num : (4 : ℤ) ≠ 0)
        omega
      rcases hc with (h | h | h | h) <;> rcases he with (h' | h' | h' | h') <;>
        simp [h, h', Int.add_emod, Int.mul_emod] at hmod
    · omega
    · have hS : c ^ 2 + e ^ 2 = 3 := by omega
      have hmod : (c * c + e * e) % 4 = 3 := by
        rw [show c * c + e * e = c ^ 2 + e ^ 2 by ring, hS]
        norm_num
      have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by
        have := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 4)
        have := Int.emod_nonneg c (by norm_num : (4 : ℤ) ≠ 0)
        omega
      have he : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by
        have := Int.emod_lt_of_pos e (by norm_num : (0 : ℤ) < 4)
        have := Int.emod_nonneg e (by norm_num : (4 : ℤ) ≠ 0)
        omega
      rcases hc with (h | h | h | h) <;> rcases he with (h' | h' | h' | h') <;>
        simp [h, h', Int.add_emod, Int.mul_emod] at hmod
