import OMAStatements.S_mo_104397
import Mathlib

/-!
Use polynomial factorization for the Euler factors. Extend the invariant
character using a root at the chosen coset representative. A power of a
weighted cycle shifts each column and accumulates the traversed weights.
The last character identity is periodic with period six.
-/

open scoped Fin.NatCast in
open OMA.S_mo_104397 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_104397.main := by
  classical
  have fs {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
      finSum n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih => rw [finSum, ih, Finset.sum_range_succ]
  have conv {R : Type} [CommRing R] (p q : Polynomial R) :
      fpsMul p.coeff q.coeff = (p * q).coeff := by
    funext n
    rw [fpsMul, fs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have one {R : Type} [CommRing R] : fpsOne = (1 : Polynomial R).coeff := by
    funext n
    rw [coeff_one]
    cases n <;> rfl
  have eu {R : Type} [CommRing R] (a : R) (n : ℕ) (hn : 0 < n) :
      eulerPoly a n = (1 - C a * X ^ n).coeff := by
    funext k
    rw [eulerPoly, coeff_sub, coeff_one, coeff_C_mul_X_pow]
    by_cases h : k = 0
    · subst k
      simp [hn.ne]
    · split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ f g z a hz
    suffices fpsFinProd f (fun j => eulerPoly (a * z ^ j) 1) = eulerPoly (a ^ f) f by
      rw [this]
    rcases subsingleton_or_nontrivial R with h | h
    · exact Subsingleton.elim _ _
    let _ : IsDomain R := NoZeroDivisors.to_isDomain R
    obtain ⟨hf, hp, hn⟩ := hz
    have root : IsPrimitiveRoot z f := by
      refine ⟨hp, fun k hk => Nat.dvd_of_mod_eq_zero ?_⟩
      by_contra he
      apply hn (k % f) (Nat.pos_of_ne_zero he) (Nat.mod_lt k hf)
      conv_rhs => rw [← hk, ← Nat.mod_add_div k f, pow_add, pow_mul, hp, one_pow, mul_one]
    have prod (m : ℕ) :
        fpsFinProd m (fun j => eulerPoly (a * z ^ j) 1) =
          (∏ j ∈ Finset.range m, (1 - C (a * z ^ j) * X : Polynomial R)).coeff := by
      induction m with
      | zero => rw [fpsFinProd, one, Finset.range_zero, Finset.prod_empty]
      | succ m ih => rw [fpsFinProd, ih, eu _ 1 (by decide), pow_one, conv, Finset.prod_range_succ]
    rw [prod, eu _ _ hf]
    have eq := congrArg (eval (1 : Polynomial R))
      (X_pow_sub_C_eq_prod (root.map_of_injective C_injective) hf
        (rfl : (C a * X) ^ f = (C a * X) ^ f))
    simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod, mul_pow, ← map_pow] at eq
    apply congrArg Polynomial.coeff
    rw [eq]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul]
    ring
  · intro A B U D u hu
    let grp {M : Type} (d : AbGroupData M) : CommGroup M :=
      { mul := d.mul, one := d.one, inv := d.inv, mul_assoc := d.mul_assoc
        one_mul := d.one_mul, mul_one := fun x => (d.mul_comm _ _).trans (d.one_mul x)
        inv_mul_cancel := d.mul_left_inv, mul_comm := d.mul_comm }
    let _ := grp D.gA
    let _ := grp D.gB
    let _ := grp u
    have bp {M : Type} (d : AbGroupData M) (x : M) (k : ℕ) :
        let _ := grp d
        abPow d x k = x ^ k := by
      intro inst
      induction k with
      | zero => exact (pow_zero x).symm
      | succ k ih => exact (congrArg (fun y => d.mul y x) ih).trans (pow_succ x k).symm
    let N : A →* B := MonoidHom.mk' D.norm.toFun D.norm.map_mul
    constructor
    · intro χ hχ
      let F : A →* U := MonoidHom.mk' χ.toFun χ.map_mul
      have kernel (x : A) (hx : N x = 1) : F x = 1 := by
        obtain ⟨y, rfl⟩ := D.hTate x hx
        change F (y * (D.sigma y)⁻¹) = 1
        rw [map_mul, map_inv, show F (D.sigma y) = F y from hχ y, mul_inv_cancel]
      have same (x y : A) (e : N x = N y) : F x = F y := by
        have h := kernel (x / y) (by rw [_root_.map_div, e, div_self'])
        rwa [_root_.map_div, div_eq_one] at h
      obtain ⟨a, ha⟩ := D.hb0_pow
      obtain ⟨v, hv⟩ := hu (F a)
      rw [bp] at hv ha
      change N a = D.b0 ^ D.n at ha
      have repr (b : B) : ∃ r : ℕ, ∃ x : A, r < D.n ∧ b = D.b0 ^ r * N x := by
        obtain ⟨r, hr, x, hx⟩ := D.hcoset b
        rw [bp] at hx
        exact ⟨r, x, hr, hx⟩
      choose r x hr hx using repr
      let L := fun b => v ^ r b * F (x b)
      have uniq (i j : ℕ) (hi : i < D.n) (hji : j ≤ i) (s t : A)
          (e : D.b0 ^ i * N s = D.b0 ^ j * N t) : i = j := by
        have h := D.hcoset_inj (i - j) (by omega) ⟨t / s, by
          rw [bp]
          change D.b0 ^ (i - j) = N (t / s)
          rw [_root_.map_div, eq_div_iff_mul_eq']
          apply mul_left_cancel (a := D.b0 ^ j)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hji, e]⟩
        omega
      have val (i : ℕ) (s : A) (hi : i < D.n) : L (D.b0 ^ i * N s) = v ^ i * F s := by
        set b := D.b0 ^ i * N s
        have e : D.b0 ^ i * N s = D.b0 ^ r b * N (x b) := hx b
        have h : i = r b := by
          rcases le_total (r b) i with h | h
          · exact uniq _ _ hi h _ _ e
          · exact (uniq _ _ (hr b) h _ _ e.symm).symm
        rw [h] at e
        unfold L
        rw [same s (x b) (mul_left_cancel e), h]
      have add (b c : B) : L (b * c) = L b * L c := by
        have eq : b * c = D.b0 ^ (r b + r c) * N (x b * x c) := by
          conv_lhs => rw [hx b, hx c]
          rw [pow_add, map_mul]
          ac_rfl
        rw [eq]
        by_cases h : r b + r c < D.n
        · rw [val _ _ h, map_mul, pow_add]
          unfold L
          ac_rfl
        · let k := r b + r c - D.n
          have hk : k < D.n := by dsimp [k]; have := hr b; have := hr c; omega
          have he : r b + r c = k + D.n := by dsimp [k]; omega
          rw [he, pow_add, ← ha, mul_assoc, ← map_mul, val _ _ hk, map_mul, map_mul, ← hv]
          unfold L
          rw [mul_mul_mul_comm (v ^ r b) (F (x b)) (v ^ r c) (F (x c)), ← pow_add, he, pow_add,
            mul_assoc (v ^ k)]
      refine ⟨⟨L, add⟩, fun s => ?_⟩
      change L (N s) = F s
      simpa using val 0 s D.hn
    · intro f g
      exact forall_congr' fun x => (mul_inv_eq_one : f.toFun (N x) * (g.toFun (N x))⁻¹ = 1 ↔ _).symm
  · intro R _ f hf w
    let _ : NeZero f := ⟨hf.ne'⟩
    let W (j : Fin f) (k : ℕ) := ∏ d ∈ Finset.range k, w (j + (d : Fin f))
    have full (j : Fin f) : W j f = cycleProd w := by
      have fp (n : ℕ) (g : ℕ → R) : finProd n g = ∏ d ∈ Finset.range n, g d := by
        induction n with
        | zero => simp [finProd]
        | succ n ih => rw [finProd, ih, Finset.prod_range_succ]
      unfold W cycleProd
      rw [fp, ← Finset.prod_fin_eq_prod_range w, ← Fin.prod_univ_eq_prod_range]
      simpa using Equiv.prod_comp (Equiv.addLeft j) w
    have entry (k : ℕ) (i j : Fin f) : matPow (cycleMat w) k i j =
        if i = j + (k : Fin f) then W j k else 0 := by
      induction k generalizing j with
      | zero => simp [matPow, matOne, W]
      | succ k ih =>
        rw [matPow, matMul, fs, ← Finset.sum_fin_eq_sum_range
          (fun d => matPow (cycleMat w) k i d * cycleMat w d j)]
        have col (d : Fin f) : cycleMat w d j = if d = j + 1 then w j else 0 := by
          simp only [cycleMat, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        have step : W j (k + 1) = W (j + 1) k * w j := by
          unfold W
          rw [Finset.prod_range_succ']
          simp [add_comm, add_left_comm, mul_comm]
        simp [col, ih, step, ite_mul, add_comm, add_left_comm]
    have diag (k : ℕ) : (k : Fin f) = 0 ↔ f ∣ k := by
      exact Fin.natCast_eq_zero
    have cycles (j : Fin f) (m : ℕ) : W j (f * m) = cycleProd w ^ m := by
      induction m with
      | zero => simp [W]
      | succ m ih =>
        rw [Nat.mul_succ, pow_succ, ← ih, ← full j]
        unfold W
        rw [Finset.prod_range_add]
        simp [(diag (f * m)).mpr (dvd_mul_right f m)]
    have trace (k : ℕ) : matTrace (matPow (cycleMat w) k) =
        if f ∣ k then (f : R) * cycleProd w ^ (k / f) else 0 := by
      rw [matTrace, fs, ← Finset.sum_fin_eq_sum_range
        (fun i => matPow (cycleMat w) k i i)]
      by_cases h : f ∣ k
      · have val (i : Fin f) : W i k = cycleProd w ^ (k / f) :=
          (congrArg (W i) (Nat.mul_div_cancel' h).symm).trans (cycles i _)
        simp [entry, (diag k).mpr h, val, h]
      · simp [entry, h]
    refine ⟨fun i j => ?_, fun k _ => trace k, ?_⟩
    · rw [entry, (diag f).mpr (dvd_refl _), add_zero, full]
    funext k
    let s := traceSeries (cycleMat w)
    let c := cycleProd w
    have cut : fpsMul (eulerPoly c f) s k =
        s k - (if f ≤ k then c * s (k - f) else 0) := by
      have e (i : ℕ) : eulerPoly c f i * s (k - i) =
          (if i = 0 then s k else 0) - (if i = f then c * s (k - f) else 0) := by
        by_cases h : i = 0
        · subst i; simp [eulerPoly, hf.ne]
        · by_cases g : i = f
          · subst i; simp [eulerPoly, h]
          · simp [eulerPoly, h, g]
      rw [fpsMul, fs]
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range]
      simp
    rw [cut]
    rcases lt_trichotomy k f with h | h | h
    · have nd : k ≠ 0 → ¬ f ∣ k := fun hk hd => h.not_ge (Nat.le_of_dvd (by omega) hd)
      by_cases hk : k = 0
      · subst k; simp [s, traceSeries, negTDeriv]
      · simp [s, traceSeries, negTDeriv, eulerPoly, trace, hk, h.ne, nd hk, h.not_ge]
    · subst k
      simp [s, traceSeries, negTDeriv, eulerPoly, trace, hf.ne', Nat.div_self hf, c]
    · have hk : k ≠ 0 := by omega
      have sub : k - f ≠ 0 := by omega
      have div : k / f = (k - f) / f + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel h.le, Nat.add_div_right _ hf]
      simp only [s, traceSeries, negTDeriv, eulerPoly, trace, if_neg hk, if_neg sub,
        if_neg h.ne', if_pos h.le, Nat.dvd_sub_iff_left h.le (dvd_refl f), c]
      split
      · rw [div, pow_succ]; ring
      · ring
  · intro g
    constructor
    · have periodic {m : ℕ} (M : Fin m → Fin m → ℤ) (d : ℕ) (h : matPow M d = matOne)
          (k : ℕ) : matPow M (d + k) = matPow M k := by
        induction k with
        | zero => exact h
        | succ k ih => rw [← Nat.add_assoc, matPow, ih, matPow]
      have check (d : ℕ) (hd : 0 < d)
          (hi : matPow (s3IndMat g) d = matOne)
          (hs : matPow (s3StdMat g) d = matOne)
          (small : ∀ i : Fin d, matTrace (matPow (s3IndMat g) i.val) =
            1 + matTrace (matPow (s3StdMat g) i.val)) (k : ℕ) :
          matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k) := by
        induction k using Nat.strong_induction_on with
        | h k ih =>
          by_cases h : k < d
          · exact small ⟨k, h⟩
          · rw [show k = d + (k - d) by omega, periodic _ _ hi, periodic _ _ hs]
            exact ih _ (by omega)
      cases g with
      | id => exact check 1 (by decide) (by decide) (by decide) (by decide)
      | trans => exact check 2 (by decide) (by decide) (by decide) (by decide)
      | cycle3 => exact check 3 (by decide) (by decide) (by decide) (by decide)
    · cases g with
      | trans => rfl
      | id =>
        simp only [s3IndEuler, s3StdEuler, fpsPow, eu _ 1 (by decide), one, conv]
        apply congrArg Polynomial.coeff
        ring
      | cycle3 =>
        have e : s3StdEuler .cycle3 = (1 + X + X ^ 2 : Polynomial ℤ).coeff := by
          funext k
          simp only [s3StdEuler, coeff_add, coeff_one, coeff_X, coeff_X_pow]
          split_ifs <;> omega
        rw [s3IndEuler, e, eu _ 3 (by decide), eu _ 1 (by decide), conv]
        apply congrArg Polynomial.coeff
        rw [map_one]
        ring

