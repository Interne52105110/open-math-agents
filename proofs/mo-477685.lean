import OMAStatements.S_mo_477685
import Mathlib

/-!
Write `q n = p ^ n - 1`.  For units, `x ∈ Fq p n` iff `x ^ q n = 1`, and `q m ∣ q n` when
`m ∣ n`, so part 1 is `(q n / q m) * (q m / q l) = q n / q l`.
For part 2, `q n` is a positive integer prime to `p`, and every `d` prime to `p` divides
some `q (N d)` (Euler).  A compatible family `x` of the norm system gives the family
`d ↦ x (N d) ^ (q (N d) / d)`, which does not depend on the choice of `N d` (compare both
choices inside `n * n'`); a compatible family `y` of roots of unity gives `n ↦ y (q n)`.
These two maps are mutually inverse and the first one is multiplicative.
-/

open OMA.S_mo_477685 in
theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p hp
  have qpos : ∀ n : ℕ+, 0 < p ^ (n : ℕ) - 1 := by
    intro n
    have h1 := Nat.le_self_pow n.ne_zero p
    have h2 := hp.out.two_le
    omega
  have D : ∀ m n : ℕ, m ∣ n → (p ^ m - 1) ∣ (p ^ n - 1) :=
    fun m n h => Nat.pow_sub_one_dvd_pow_sub_one p h
  have hdiv : ∀ e a b : ℕ, e ∣ a → a ∣ b → 0 < a → 0 < e → (b / a) * (a / e) = b / e := by
    rintro e _ _ ⟨s, rfl⟩ ⟨t, rfl⟩ ha he
    rw [Nat.mul_div_cancel_left t ha, Nat.mul_div_cancel_left s he, mul_assoc,
      Nat.mul_div_cancel_left _ he, mul_comm]
  have hF : ∀ (n : ℕ+) (x : (AlgebraicClosure (ZMod p))ˣ),
      x ∈ Fq p n ↔ x ^ (p ^ (n : ℕ) - 1) = 1 := by
    intro n x
    obtain ⟨Q, hQ⟩ : ∃ Q, p ^ (n : ℕ) = Q + 1 := ⟨p ^ (n : ℕ) - 1, by have := qpos n; omega⟩
    have hQ' : p ^ (n : ℕ) - 1 = Q := by omega
    change x ^ (p ^ (n : ℕ)) = x ↔ _
    rw [hQ', hQ, pow_succ]
    constructor
    · intro h
      exact mul_right_cancel (h.trans (one_mul x).symm)
    · intro h
      rw [h, one_mul]
  have hcop : ∀ n : ℕ+, Nat.Coprime (p ^ (n : ℕ) - 1) p := by
    intro n
    have h0 := qpos n
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro h
    have h2 : p ∣ (p ^ (n : ℕ) - 1) + 1 := by
      rw [show p ^ (n : ℕ) - 1 + 1 = p ^ (n : ℕ) by omega]
      exact dvd_pow_self p n.ne_zero
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h2))
  have hidx : ∀ n : ℕ+, ∃ i : {d : ℕ // 0 < d ∧ Nat.Coprime d p},
      (i : ℕ) = p ^ (n : ℕ) - 1 := fun n => ⟨⟨_, qpos n, hcop n⟩, rfl⟩
  choose idx hidx using hidx
  have hN : ∀ d : {d : ℕ // 0 < d ∧ Nat.Coprime d p},
      ∃ N : ℕ+, (d : ℕ) ∣ p ^ (N : ℕ) - 1 := by
    rintro ⟨d, hd, hc⟩
    have h1 : p ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hc.symm
    refine ⟨⟨Nat.totient d, Nat.totient_pos.2 hd⟩, ?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 h1.symm
  choose N hNd using hN
  have hval1 : ∀ (x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ), x ∈ normLimit p →
      ∀ (n n'' : ℕ+) (e : ℕ), 0 < e → e ∣ p ^ (n : ℕ) - 1 → (n : ℕ) ∣ n'' →
      x n ^ ((p ^ (n : ℕ) - 1) / e) = x n'' ^ ((p ^ (n'' : ℕ) - 1) / e) := by
    intro x hx n n'' e he hen hnn
    have hx' : (∀ n : ℕ+, x n ∈ Fq p n) ∧
        ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (x n) = x m := hx
    have h := hx'.2 n n'' hnn
    rw [← h, normMap, ← pow_mul, hdiv e _ _ hen (D _ _ hnn) (qpos n) he]
  have hval : ∀ (x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ), x ∈ normLimit p →
      ∀ (n n' : ℕ+) (e : ℕ), 0 < e → e ∣ p ^ (n : ℕ) - 1 → e ∣ p ^ (n' : ℕ) - 1 →
      x n ^ ((p ^ (n : ℕ) - 1) / e) = x n' ^ ((p ^ (n' : ℕ) - 1) / e) := by
    intro x hx n n' e he h1 h2
    rw [hval1 x hx n (n * n') e he h1 (by simp), hval1 x hx n' (n * n') e he h2 (by simp)]
  have Fmem : ∀ y : ∀ _ : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (AlgebraicClosure (ZMod p))ˣ,
      y ∈ rootLimit p → (fun n : ℕ+ => y (idx n)) ∈ normLimit p := by
    intro y hy
    have hy' : (∀ d, y d ^ (d : ℕ) = 1) ∧
        ∀ d d' : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ d' →
          y d' ^ ((d' : ℕ) / d) = y d := hy
    refine ⟨fun n => ?_, fun m n hmn => ?_⟩
    · change y (idx n) ∈ Fq p n
      rw [hF, ← hidx n]
      exact hy'.1 (idx n)
    · have h := hy'.2 (idx m) (idx n) (by rw [hidx, hidx]; exact D _ _ hmn)
      rw [hidx, hidx] at h
      exact h
  have Gmem : ∀ (x : ∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ), x ∈ normLimit p →
      (fun d : {d : ℕ // 0 < d ∧ Nat.Coprime d p} =>
        x (N d) ^ ((p ^ (N d : ℕ) - 1) / (d : ℕ))) ∈ rootLimit p := by
    intro x hx
    have hx' : (∀ n : ℕ+, x n ∈ Fq p n) ∧
        ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (x n) = x m := hx
    refine ⟨fun d => ?_, fun d d' hdd => ?_⟩
    · change (x (N d) ^ ((p ^ (N d : ℕ) - 1) / (d : ℕ))) ^ (d : ℕ) = 1
      rw [← pow_mul, Nat.div_mul_cancel (hNd d)]
      exact (hF _ _).1 (hx'.1 (N d))
    · change (x (N d') ^ ((p ^ (N d' : ℕ) - 1) / (d' : ℕ))) ^ ((d' : ℕ) / (d : ℕ)) =
        x (N d) ^ ((p ^ (N d : ℕ) - 1) / (d : ℕ))
      rw [← pow_mul, hdiv d d' _ hdd (hNd d') d'.2.1 d.2.1]
      exact hval x hx (N d') (N d) d d.2.1 (hdd.trans (hNd d')) (hNd d)
  refine ⟨?_, ⟨?_⟩⟩
  · intro l m n hlm hmn x _
    change (x ^ ((p ^ (n : ℕ) - 1) / (p ^ (m : ℕ) - 1))) ^
        ((p ^ (m : ℕ) - 1) / (p ^ (l : ℕ) - 1)) = x ^ ((p ^ (n : ℕ) - 1) / (p ^ (l : ℕ) - 1))
    rw [← pow_mul, hdiv _ _ _ (D _ _ hlm) (D _ _ hmn) (qpos m) (qpos l)]
  · refine
      { toFun := fun x => ⟨fun d => x.1 (N d) ^ ((p ^ (N d : ℕ) - 1) / (d : ℕ)), Gmem x.1 x.2⟩
        invFun := fun y => ⟨fun n => y.1 (idx n), Fmem y.1 y.2⟩
        left_inv := ?_
        right_inv := ?_
        map_mul' := ?_ }
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      funext n
      change x (N (idx n)) ^ ((p ^ (N (idx n) : ℕ) - 1) / (idx n : ℕ)) = x n
      rw [hval x hx (N (idx n)) n (idx n) (idx n).2.1 (hNd _) (dvd_of_eq (hidx n)), hidx,
        Nat.div_self (qpos n), pow_one]
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      funext d
      change y (idx (N d)) ^ ((p ^ (N d : ℕ) - 1) / (d : ℕ)) = y d
      have hy' : (∀ d, y d ^ (d : ℕ) = 1) ∧
          ∀ d d' : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ d' →
            y d' ^ ((d' : ℕ) / d) = y d := hy
      have h := hy'.2 d (idx (N d)) (by rw [hidx]; exact hNd d)
      rw [hidx] at h
      exact h
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩
      apply Subtype.ext
      funext d
      exact mul_pow _ _ _
