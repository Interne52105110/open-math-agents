import OMAStatements.S_mo_247014
import Mathlib

/-!
Cancel the smaller power to prove uniqueness. Apply additivity on both
sides of the discriminant identity and supply explicit numerical records.
-/

open OMA.S_mo_247014 in
theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  have unique (p n i j : ℕ) (hp : IsPrimeNat p) (a : PadicVal p n i)
      (b : PadicVal p n j) : i = j := by
    have aux (k l : ℕ) (u : PadicVal p n k) (v : PadicVal p n l) : l ≤ k := by
      by_contra! h
      obtain ⟨x, hx, hn⟩ := u
      obtain ⟨y, hy, _⟩ := v
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ l by omega)
      apply hn
      refine ⟨p ^ m * y, Nat.eq_of_mul_eq_mul_left (pow_pos (show 0 < p from
        lt_of_lt_of_le (by decide : 0 < 2) hp.1) k) ?_⟩
      rw [← hx, hy, hm, pow_add, pow_succ]
      ring
    exact le_antisymm (aux j i b a) (aux i j a b)
  have prod (p a b i j : ℕ) (hp : IsPrimeNat p) (u : PadicVal p a i)
      (v : PadicVal p b j) : PadicVal p (a*b) (i+j) := by
    obtain ⟨x,rfl,hx⟩ := u
    obtain ⟨y,rfl,hy⟩ := v
    exact ⟨x*y, by rw [pow_add]; ring, fun h => (hp.2 x y h).elim hx hy⟩
  have formula (p : ℕ) (X : EllipticSSK3 p) :
      X.mwRank + listSum X.fiberRanks = 20 ∧
      X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
        listProd X.fiberDiscs * X.regNum := by
    constructor
    · have := X.shioda_tate_rank
      omega
    · rw [mul_assoc, X.orth_height_formula, ← mul_assoc, ← X.index_disc_formula]
  have calcVal (p : ℕ) (hp : IsPrimeNat p) (X : EllipticSSK3 p)
      (t r a b : ℕ) (ht : PadicVal p (listProd X.fiberDiscs) t)
      (hr : PadicVal p X.torsOrder r) (ha : PadicVal p X.regNum a)
      (hb : PadicVal p X.regDen b) :
      2 * X.sigma + 2 * r + b = t + a ∧ X.sigma = (t + a - b - 2*r)/2 := by
    have hv : PadicVal p (p ^ (2*X.sigma)) (2*X.sigma) :=
      ⟨1, (mul_one _).symm, fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega⟩
    have h := prod p _ _ _ _ hp (prod p _ _ _ _ hp (prod p _ _ _ _ hp hr hr) hv) hb
    rw [(formula p X).2] at h
    have := unique p _ _ _ hp h (prod p _ _ _ _ hp ht ha)
    omega
  refine ⟨unique, prod, formula, calcVal, ?_, ?_⟩
  · intro p hp X t r hn hd ht hr
    have one : PadicVal p 1 0 :=
      ⟨1, by simp, fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega⟩
    exact (calcVal p hp X t r 0 0 ht hr (hn.symm ▸ one) (hd.symm ▸ one)).1
  · exact ⟨⟨1, by decide, [16,4], [4,4], 0, 2, 4, 1, 1, rfl, rfl, rfl⟩,
      ⟨1, by decide, [6,6,6], [3,3,3], 2, 1, 27, 1, 3, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
