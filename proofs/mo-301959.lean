import OMAStatements.S_mo_301959
import Mathlib

/-!
Everything is elementary. List counts are turned into sums over `Finset.range`, and
`[0, p^2)` is split as `x0 + p * x1`. The Taylor congruence
`f(x0 + P x1) = f(x0) + P f'(x0) x1 + P^2 k` (and its two-variable analogue) is proved by
induction on the coefficient lists. Hence a point lifts mod `p^2` iff `p ∣ f(x0)` and a linear
congruence in the lifting coordinates holds. A linear congruence with a unit coefficient has
exactly one solution mod `p` (computed in `ZMod p`). For `x^2` one uses `p^n ∣ x^2` iff
`p^(n - n/2) ∣ x`, and `x^2 = p` has no solution mod `p^2`.
-/

open OMA.S_mo_301959 in
theorem OMA.solution : type_of% @OMA.S_mo_301959.main := by
  -- basic equations
  have hEU0 : ∀ x : ℤ, evalUni [] x = 0 := fun _ => rfl
  have hEU : ∀ (c : ℤ) (cs : UniPoly) (x : ℤ), evalUni (c :: cs) x = c + x * evalUni cs x :=
    fun _ _ _ => rfl
  have hDU : ∀ (k : ℕ) (c : ℤ) (cs : UniPoly),
      derivUniAux k (c :: cs) = Int.ofNat k * c :: derivUniAux (k + 1) cs := fun _ _ _ => rfl
  have hEB : ∀ (g : UniPoly) (G : BiPoly) (x y : ℤ),
      evalBi (g :: G) x y = evalUni g x + y * evalBi G x y := fun _ _ _ _ => rfl
  have hDY : ∀ (k : ℕ) (g : UniPoly) (G : BiPoly),
      derivBiYAux k (g :: G) = g.map (fun c => Int.ofNat k * c) :: derivBiYAux (k + 1) G :=
    fun _ _ _ => rfl
  -- derivative identities
  have L1 : ∀ (cs : UniPoly) (k : ℕ) (x : ℤ),
      evalUni (derivUniAux (k + 1) cs) x = evalUni (derivUniAux k cs) x + evalUni cs x := by
    intro cs
    induction cs with
    | nil => intro k x; simp [derivUniAux, evalUni]
    | cons c cs ih =>
      intro k x
      rw [hDU, hDU, hEU, hEU, hEU, ih (k + 1) x]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  have L2 : ∀ (c : ℤ) (g : UniPoly) (x : ℤ),
      evalUni (derivUni (c :: g)) x = evalUni g x + x * evalUni (derivUni g) x := by
    intro c g x
    cases g with
    | nil => simp [derivUni, derivUniAux, evalUni]
    | cons d h =>
      show evalUni (derivUniAux 1 (d :: h)) x = evalUni (d :: h) x + x * evalUni (derivUniAux 1 h) x
      rw [hDU, hEU, hEU, L1 h 1 x]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  have TaylorEx : ∀ (f : UniPoly) (P x0 x1 : ℤ), ∃ k : ℤ,
      evalUni f (x0 + P * x1) = evalUni f x0 + P * (evalUni (derivUni f) x0 * x1) + P * P * k := by
    intro f P x0 x1
    induction f with
    | nil => exact ⟨0, by simp [evalUni, derivUni]⟩
    | cons c g ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨x0 * k + x1 * x1 * evalUni (derivUni g) x0 + P * x1 * k, ?_⟩
      rw [hEU, hEU, L2, hk]
      ring
  have Lsc : ∀ (k : ℕ) (g : UniPoly) (x : ℤ),
      evalUni (g.map (fun c => Int.ofNat k * c)) x = Int.ofNat k * evalUni g x := by
    intro k g x
    induction g with
    | nil => simp [evalUni]
    | cons c g ih =>
      simp only [List.map_cons, hEU, ih]
      ring
  have LX : ∀ (g : UniPoly) (G : BiPoly) (x y : ℤ),
      evalBi (derivBiX (g :: G)) x y = evalUni (derivUni g) x + y * evalBi (derivBiX G) x y := by
    intro g G x y
    simp only [derivBiX, List.map_cons, evalBi]
  have LY1 : ∀ (G : BiPoly) (k : ℕ) (x y : ℤ),
      evalBi (derivBiYAux (k + 1) G) x y = evalBi (derivBiYAux k G) x y + evalBi G x y := by
    intro G
    induction G with
    | nil => intro k x y; simp [derivBiYAux, evalBi]
    | cons g G ih =>
      intro k x y
      rw [hDY, hDY, hEB, hEB, hEB, ih (k + 1) x y, Lsc, Lsc]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  have LY2 : ∀ (g : UniPoly) (G : BiPoly) (x y : ℤ),
      evalBi (derivBiY (g :: G)) x y = evalBi G x y + y * evalBi (derivBiY G) x y := by
    intro g G x y
    cases G with
    | nil => simp [derivBiY, derivBiYAux, evalBi]
    | cons h H =>
      show evalBi (derivBiYAux 1 (h :: H)) x y =
        evalBi (h :: H) x y + y * evalBi (derivBiYAux 1 H) x y
      rw [hDY, hEB, hEB, LY1 H 1 x y, Lsc]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      ring
  have BTay : ∀ (F : BiPoly) (P x0 x1 y0 y1 : ℤ), ∃ k : ℤ,
      evalBi F (x0 + P * x1) (y0 + P * y1) = evalBi F x0 y0 +
        P * (evalBi (derivBiX F) x0 y0 * x1 + evalBi (derivBiY F) x0 y0 * y1) + P * P * k := by
    intro F P x0 x1 y0 y1
    induction F with
    | nil => exact ⟨0, by simp [evalBi, derivBiX, derivBiY]⟩
    | cons g G ih =>
      obtain ⟨k2, hk2⟩ := ih
      obtain ⟨k1, hk1⟩ := TaylorEx g P x0 x1
      refine ⟨k1 + y0 * k2 + y1 * (evalBi (derivBiX G) x0 y0 * x1 +
        evalBi (derivBiY G) x0 y0 * y1) + P * y1 * k2, ?_⟩
      rw [LX, LY2, hEB, hEB, hk1, hk2]
      ring
  -- the lifting criterion
  have CORE : ∀ (P v t k : ℤ), P ≠ 0 →
      ((v + P * t + P * P * k) % (P * P) = 0 ↔ (v % P = 0 ∧ (v / P + t) % P = 0)) := by
    intro P v t k hP
    rw [Int.add_mul_emod_self_left]
    simp only [← Int.dvd_iff_emod_eq_zero]
    constructor
    · intro h
      have hv : P ∣ v :=
        (dvd_add_left (dvd_mul_right P t)).mp (dvd_trans (dvd_mul_right P P) h)
      refine ⟨hv, ?_⟩
      rw [← Int.mul_ediv_cancel' hv, ← mul_add] at h
      exact (mul_dvd_mul_iff_left hP).mp h
    · rintro ⟨hv, hw⟩
      rw [← Int.mul_ediv_cancel' hv, ← mul_add]
      exact mul_dvd_mul_left P hw
  have hP : ∀ p : ℕ, 1 ≤ p → Int.ofNat p ≠ 0 := by
    intro p hp
    rw [Int.ofNat_eq_natCast]
    exact_mod_cast (show p ≠ 0 by omega)
  have hp2 : ∀ p : ℕ, Int.ofNat (p ^ 2) = Int.ofNat p * Int.ofNat p := by
    intro p
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring
  have GR : ∀ (p : ℕ), 1 ≤ p → ∀ (f : UniPoly) (x0 x1 : ℕ),
      (evalUni f (Int.ofNat (x0 + p * x1)) % Int.ofNat (p ^ 2) = 0 ↔
        (evalUni f (Int.ofNat x0) % Int.ofNat p = 0 ∧
          (evalUni f (Int.ofNat x0) / Int.ofNat p +
            evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0)) := by
    intro p hp f x0 x1
    have hx : Int.ofNat (x0 + p * x1) = Int.ofNat x0 + Int.ofNat p * Int.ofNat x1 := rfl
    obtain ⟨k, hk⟩ := TaylorEx f (Int.ofNat p) (Int.ofNat x0) (Int.ofNat x1)
    rw [hx, hk, hp2 p]
    exact CORE _ _ _ _ (hP p hp)
  have BGR : ∀ (p : ℕ), 1 ≤ p → ∀ (F : BiPoly) (x0 x1 y0 y1 : ℕ),
      (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) % Int.ofNat (p ^ 2) = 0 ↔
        (evalBi F (Int.ofNat x0) (Int.ofNat y0) % Int.ofNat p = 0 ∧
          (evalBi F (Int.ofNat x0) (Int.ofNat y0) / Int.ofNat p +
            evalBi (derivBiX F) (Int.ofNat x0) (Int.ofNat y0) * Int.ofNat x1 +
            evalBi (derivBiY F) (Int.ofNat x0) (Int.ofNat y0) * Int.ofNat y1) % Int.ofNat p = 0)) := by
    intro p hp F x0 x1 y0 y1
    have hx : Int.ofNat (x0 + p * x1) = Int.ofNat x0 + Int.ofNat p * Int.ofNat x1 := rfl
    have hy : Int.ofNat (y0 + p * y1) = Int.ofNat y0 + Int.ofNat p * Int.ofNat y1 := rfl
    obtain ⟨k, hk⟩ :=
      BTay F (Int.ofNat p) (Int.ofNat x0) (Int.ofNat x1) (Int.ofNat y0) (Int.ofNat y1)
    rw [hx, hy, hk, hp2 p, CORE _ _ _ _ (hP p hp), add_assoc]
  -- linear congruences mod p
  have LIN : ∀ (p : ℕ), p.Prime → ∀ (a b : ℤ), ¬ (p : ℤ) ∣ b →
      ∑ x ∈ Finset.range p, (if (p : ℤ) ∣ a + b * x then (1 : ℕ) else 0) = 1 := by
    intro p hp a b hb
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hb' : (b : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hb
    rw [← Finset.card_filter, Finset.card_eq_one]
    refine ⟨(-(a : ZMod p) * (b : ZMod p)⁻¹).val, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, h⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
      have hyz : (y : ZMod p) = -(a : ZMod p) * (b : ZMod p)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hb']
        linear_combination h
      rw [← hyz, ZMod.val_cast_of_lt hy]
    · rintro rfl
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      linear_combination (-(a : ZMod p)) * (mul_inv_cancel₀ hb')
  have LIN2 : ∀ (p : ℕ), p.Prime → ∀ (A B C : ℤ), ¬ (p : ℤ) ∣ B →
      ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
        (if (p : ℤ) ∣ A + B * x + C * y then (1 : ℕ) else 0) = p := by
    intro p hp A B C hB
    calc ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
          (if (p : ℤ) ∣ A + B * x + C * y then (1 : ℕ) else 0)
        = ∑ y ∈ Finset.range p, ∑ x ∈ Finset.range p,
          (if (p : ℤ) ∣ (A + C * y) + B * x then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
          rw [add_right_comm]
      _ = ∑ y ∈ Finset.range p, (1 : ℕ) :=
          Finset.sum_congr rfl (fun y _ => LIN p hp (A + C * y) B hB)
      _ = p := by simp
  have LIN3 : ∀ (p : ℕ), p.Prime → ∀ (A B C : ℤ), ¬ (p : ℤ) ∣ C →
      ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
        (if (p : ℤ) ∣ A + B * x + C * y then (1 : ℕ) else 0) = p := by
    intro p hp A B C hC
    calc ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
          (if (p : ℤ) ∣ A + B * x + C * y then (1 : ℕ) else 0)
        = ∑ x ∈ Finset.range p, (1 : ℕ) :=
          Finset.sum_congr rfl (fun x _ => LIN p hp (A + B * x) C hC)
      _ = p := by simp
  -- counting lemmas
  have B1 : ∀ (q : ℕ → Bool) (m : ℕ),
      ((List.range m).filter q).length = ∑ x ∈ Finset.range m, (if q x = true then 1 else 0) := by
    intro q m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      cases h : q m <;> simp [h]
  have B2 : ∀ (g : ℕ → List ℕ) (m : ℕ),
      ((List.range m).flatMap g).length = ∑ x ∈ Finset.range m, (g x).length := by
    intro g m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
      simp
  have B3 : ∀ (q : ℕ → ℕ → Bool) (m : ℕ),
      ((List.range m).flatMap (fun x => (List.range m).filter (fun y => q x y))).length =
        ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, (if q x y = true then 1 else 0) := by
    intro q m
    rw [B2]
    exact Finset.sum_congr rfl (fun x _ => B1 _ _)
  have SDk : ∀ (g : ℕ → ℕ) (q k : ℕ), ∑ x ∈ Finset.range (q * k), g x =
      ∑ x1 ∈ Finset.range k, ∑ x0 ∈ Finset.range q, g (q * x1 + x0) := by
    intro g q k
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have SD : ∀ (g : ℕ → ℕ) (p : ℕ), ∑ x ∈ Finset.range (p ^ 2), g x =
      ∑ x0 ∈ Finset.range p, ∑ x1 ∈ Finset.range p, g (x0 + p * x1) := by
    intro g p
    rw [sq, SDk, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x1 _ => by
      rw [Nat.add_comm]))
  have hq1 : ∀ q : ℕ, 0 < q → ∑ x0 ∈ Finset.range q, (if q ∣ x0 then (1 : ℕ) else 0) = 1 := by
    intro q hq
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b hb hb0
      rw [Finset.mem_range] at hb
      rw [if_neg]
      intro hd
      exact hb0 (Nat.eq_zero_of_dvd_of_lt hd hb)
    · intro h
      exact absurd (Finset.mem_range.mpr hq) h
  have hcount : ∀ q k : ℕ, 0 < q →
      ∑ x ∈ Finset.range (q * k), (if q ∣ x then (1 : ℕ) else 0) = k := by
    intro q k hq
    rw [SDk]
    simp only [Nat.dvd_add_right (dvd_mul_right q _), hq1 q hq, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
  have hdvdsq : ∀ p : ℕ, p.Prime → ∀ n x : ℕ, (p ^ n ∣ x * x ↔ p ^ (n - n / 2) ∣ x) := by
    intro p hp n x
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos x with hx | hx
      · rw [hx]
        exact dvd_zero _
      · have hx0 : x ≠ 0 := by omega
        rw [hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hx0 hx0),
          Nat.factorization_mul hx0 hx0, Finsupp.add_apply] at h
        rw [hp.pow_dvd_iff_le_factorization hx0]
        omega
    · intro h
      have h2 : p ^ ((n - n / 2) + (n - n / 2)) ∣ x * x := by
        rw [pow_add]
        exact mul_dvd_mul h h
      exact (pow_dvd_pow p (by omega)).trans h2
  -- part 1
  have P1 : ∀ p n : ℕ, IsPrimeNat p → 2 ≤ n →
      sameSpecialFiber p polyX2 (polyX2SubP p) ∧
      uniPointCount polyX2 (p ^ n) = p ^ (n / 2) ∧
      uniPointCount (polyX2SubP p) (p ^ n) = 0 := by
    intro p n hp hn
    have hp' : p.Prime := Nat.prime_def.mpr hp
    refine ⟨?_, ?_, ?_⟩
    · show [0 % Int.ofNat p, 0 % Int.ofNat p, 1 % Int.ofNat p] =
        [(-Int.ofNat p) % Int.ofNat p, 0 % Int.ofNat p, 1 % Int.ofNat p]
      rw [Int.emod_eq_zero_of_dvd (dvd_neg.mpr (dvd_refl (Int.ofNat p))), Int.zero_emod]
    · unfold uniPointCount
      rw [B1]
      have e : ∀ x : ℕ,
          (evalUni polyX2 (Int.ofNat x) % Int.ofNat (p ^ n) = 0) ↔ p ^ (n - n / 2) ∣ x := by
        intro x
        have hev : evalUni polyX2 (Int.ofNat x) = (x : ℤ) * x := by
          simp only [polyX2, hEU, hEU0, Int.ofNat_eq_natCast]
          ring
        rw [← hdvdsq p hp' n x, ← Int.natCast_dvd_natCast, Int.dvd_iff_emod_eq_zero, hev,
          Int.ofNat_eq_natCast, Nat.cast_mul]
      simp only [decide_eq_true_eq, e]
      rw [show p ^ n = p ^ (n - n / 2) * p ^ (n / 2) by
        rw [← pow_add]
        congr 1
        omega]
      exact hcount _ _ (pow_pos hp'.pos _)
    · unfold uniPointCount
      rw [B1]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [if_neg]
      simp only [decide_eq_true_eq]
      intro h
      have hev : evalUni (polyX2SubP p) (Int.ofNat x) = (x : ℤ) * x - p := by
        simp only [polyX2SubP, hEU, hEU0, Int.ofNat_eq_natCast]
        ring
      rw [hev, Int.ofNat_eq_natCast, ← Int.dvd_iff_emod_eq_zero, Nat.cast_pow] at h
      have h2 : (p : ℤ) ^ 2 ∣ (x : ℤ) * x - p := (pow_dvd_pow (p : ℤ) hn).trans h
      have hpd : (p : ℤ) ∣ (x : ℤ) * x := by
        have e : (x : ℤ) * x = ((x : ℤ) * x - p) + p := by ring
        rw [e]
        exact dvd_add ((dvd_pow_self (p : ℤ) two_ne_zero).trans h2) (dvd_refl _)
      have hpd' : p ∣ x * x := by exact_mod_cast hpd
      obtain ⟨y, rfl⟩ := (hp'.dvd_mul.mp hpd').elim id id
      have h4 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * ((y : ℤ) * y) -
          (((p * y : ℕ) : ℤ) * ((p * y : ℕ) : ℤ) - p) :=
        dvd_sub (dvd_mul_right _ _) h2
      have e : (p : ℤ) ^ 2 * ((y : ℤ) * y) - (((p * y : ℕ) : ℤ) * ((p * y : ℕ) : ℤ) - p) = p := by
        push_cast
        ring
      rw [e] at h4
      have h5 : p ^ 2 ∣ p := by exact_mod_cast h4
      have h6 := Nat.le_of_dvd hp'.pos h5
      nlinarith [hp'.two_le]
  -- part 3
  have hTay : ∀ (p : ℕ) (f : UniPoly) (x0 x1 : ℤ),
      evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
        (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p) := by
    intro p f x0 x1
    obtain ⟨k, hk⟩ := TaylorEx f (Int.ofNat p) x0 x1
    rw [hk, show Int.ofNat (p * p) = Int.ofNat p * Int.ofNat p from rfl,
      Int.add_mul_emod_self_left]
  have P3count : ∀ (p : ℕ) (f : UniPoly), 1 ≤ p →
      uniPointCount f (p ^ 2) = greenberg2UniCount f p := by
    intro p f hp
    unfold uniPointCount greenberg2UniCount
    rw [B1, B3, SD]
    refine Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x1 _ => ?_))
    simp only [decide_eq_true_eq, GR p hp f]
  refine ⟨fun p n hp hn => P1 p n hp hn, fun p n hp hn L hL hall => ?_,
    fun p f hp => ⟨hTay p f, P3count p f hp⟩, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := P1 p n hp hn
    have h := hL _ _ h1
    rw [hall, hall, h2, h3] at h
    have hp' : p.Prime := Nat.prime_def.mpr hp
    have h0 : p ^ (n / 2) = 0 := Int.ofNat.inj h
    exact absurd h0 (pow_ne_zero _ hp'.ne_zero)
  · have hp' : p.Prime := Nat.prime_def.mpr hp
    have hp1 : 1 ≤ p := hp'.one_le
    refine ⟨fun f hf => ?_, fun F hF => ?_⟩
    · rw [P3count p f hp1]
      unfold greenberg2UniCount uniPointCount
      rw [B3, B1]
      refine Finset.sum_congr rfl (fun x0 hx0 => ?_)
      simp only [decide_eq_true_eq]
      by_cases hv : evalUni f (Int.ofNat x0) % Int.ofNat p = 0
      · simp only [hv, true_and, ↓reduceIte]
        have hdv := hf x0 (Finset.mem_range.mp hx0) hv
        simp only [ne_eq, ← Int.dvd_iff_emod_eq_zero, Int.ofNat_eq_natCast] at hdv ⊢
        exact LIN p hp' _ _ hdv
      · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
    · unfold biPointCount
      rw [B3, B3]
      simp_rw [SD]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x0 hx0 => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y0 hy0 => ?_)
      simp only [decide_eq_true_eq, BGR p hp1 F]
      by_cases hu : evalBi F (Int.ofNat x0) (Int.ofNat y0) % Int.ofNat p = 0
      · simp only [hu, true_and, ↓reduceIte, mul_one]
        simp only [← Int.dvd_iff_emod_eq_zero, Int.ofNat_eq_natCast]
        rcases hF x0 y0 (Finset.mem_range.mp hx0) (Finset.mem_range.mp hy0) hu with h | h
        · simp only [ne_eq, ← Int.dvd_iff_emod_eq_zero, Int.ofNat_eq_natCast] at h
          exact LIN2 p hp' _ _ _ h
        · simp only [ne_eq, ← Int.dvd_iff_emod_eq_zero, Int.ofNat_eq_natCast] at h
          exact LIN3 p hp' _ _ _ h
      · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
