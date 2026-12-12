import OMAStatements.S_mo_333668
import Mathlib

/-!
Elementary cocycle calculus. A primitive b restricted to ker u gives a test function (using
b(1) = 0, b(t h t⁻¹) = b h - v h and b(t^n) = n • b t + correction n). Conversely the formula
is a primitive: write x = h_x t^a, y = h_y t^b and compare L on x y t^(-c), where a + b = c or
a + b = c + p, with the Gauss sums ∑_{i<n} i. For the Kummer part every ratio is p-torsion,
hence lies in j(A) and is G-fixed; this gives ratio(xy, i) = ratio(y, i - u x) + ratio(x, i),
from which the moment is a primitive after the shift i ↦ i - u x.
-/

open OMA.S_mo_333668 in
theorem OMA.solution : type_of% @OMA.S_mo_333668.main := by
  intro G A _ _ _ p _ _ _ u v hu hv
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hu1 : u 1 = 0 := by
    have h := hu.2 1 1
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hv1 : v 1 = 0 := by
    have h := hv.2 1 1
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have huinv : ∀ g, u g⁻¹ = -u g := by
    intro g
    have h := hu.2 g g⁻¹
    rw [mul_inv_cancel, hu1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hvinv : ∀ g, v g⁻¹ = -v g := by
    intro g
    have h := hv.2 g g⁻¹
    rw [mul_inv_cancel, hv1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hupow : ∀ (g : G) (n : ℕ), u (g ^ n) = n * u g := by
    intro g n
    induction n with
    | zero => rw [pow_zero, hu1, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, hu.2, ih, Nat.cast_succ]
      ring
  have hvpow : ∀ (g : G) (n : ℕ), v (g ^ n) = n • v g := by
    intro g n
    induction n with
    | zero => rw [pow_zero, hv1, zero_smul]
    | succ n ih => rw [pow_succ, hv.2, ih, succ_nsmul]
  have hvconj : ∀ a h : G, v (a * h * a⁻¹) = v h := by
    intro a h
    rw [hv.2, hv.2, hvinv]
    abel
  have hu_conj : ∀ a h : G, u (a * h * a⁻¹) = u h := by
    intro a h
    rw [hu.2, hu.2, huinv]
    ring
  have hpA : ∀ a : A, p • a = 0 := fun a => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hcast : ∀ (n : ℕ) (a : A), (n : ZMod p) • a = n • a := Nat.cast_smul_eq_nsmul (ZMod p)
  -- a primitive gives a test function
  have P2T : ∀ t : G, u t = 1 → ∀ b : G → A, Primitive u v b →
      Test u v t (fun g => if u g = 0 then b g else 0) := by
    intro t ht b hb
    have hutval : ∀ n : ℕ, u (t ^ n) = n := fun n => by rw [hupow, ht, mul_one]
    have hmul : ∀ x y, b (x * y) = b x + b y - u x • v y := fun x y => by
      rw [← hb.2 x y]
      abel
    have hb1 : b 1 = 0 := by
      have h := hmul 1 1
      rw [mul_one, hu1, zero_smul, sub_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hbpow : ∀ n : ℕ, b (t ^ n) = n • b t + correction v t n := by
      intro n
      induction n with
      | zero => simp [correction, hb1]
      | succ n ih =>
        rw [pow_succ, hmul, ih, hutval, hcast, correction, correction, Finset.sum_range_succ,
          hvpow, succ_nsmul]
        abel
    obtain ⟨L, hL⟩ : ∃ L : G → A, ∀ g, L g = if u g = 0 then b g else 0 := ⟨_, fun _ => rfl⟩
    have hLeq : (fun g => if u g = 0 then b g else 0) = L := funext fun g => (hL g).symm
    rw [hLeq]
    refine ⟨?_, fun x hx => by rw [hL, if_neg hx], fun x y hx hy => ?_, fun h hh => ?_, ?_⟩
    · rw [← hLeq]
      exact hu.1.comp₂ hb.1 (fun c y => if c = 0 then y else 0)
    · have hxy : u (x * y) = 0 := by rw [hu.2, hx, hy, add_zero]
      rw [hL, hL, hL, if_pos hx, if_pos hy, if_pos hxy, hmul, hx, zero_smul, sub_zero]
    · have hc : u (t * h * t⁻¹) = 0 := by rw [hu_conj, hh]
      rw [hL, hL, if_pos hc, if_pos hh]
      have e1 := hmul (t * h) t⁻¹
      have e2 := hmul t h
      have e3 := hmul t t⁻¹
      rw [mul_inv_cancel, hb1, ht, one_smul] at e3
      rw [hu.2, ht, hh, add_zero, one_smul] at e1
      rw [ht, one_smul] at e2
      rw [e1, e2, show b t + b h - v h + b t⁻¹ - v t⁻¹ = (b t + b t⁻¹ - v t⁻¹) + (b h - v h) by
        abel, ← e3, zero_add]
    · have hc : u (t ^ p) = 0 := by rw [hutval, ZMod.natCast_self]
      rw [hL, if_pos hc, hbpow, hpA, zero_add]
  -- the formula is a primitive
  have T2P : ∀ t : G, u t = 1 → ∀ L : G → A, Test u v t L → Primitive u v (formula u v t L) := by
    intro t ht L hT
    obtain ⟨hLc, _, hLadd, hLconj, hLp⟩ := hT
    have hutval : ∀ n : ℕ, u (t ^ n) = n := fun n => by rw [hupow, ht, mul_one]
    refine ⟨?_, fun x y => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have h1 := (IsLocallyConstant.iff_eventually_eq u).1 hu.1 x
      have h2 := (IsLocallyConstant.iff_eventually_eq _).1
        (hLc.comp_continuous (continuous_mul_const ((t ^ (u x).val)⁻¹))) x
      filter_upwards [h1, h2] with y hy1 hy2
      have hy2' : L (y * (t ^ (u x).val)⁻¹) = L (x * (t ^ (u x).val)⁻¹) := hy2
      rw [formula, formula, hy1, hy2']
    · have hconjpow : ∀ (n : ℕ) (h : G), u h = 0 →
          L (t ^ n * h * (t ^ n)⁻¹) = L h - n • v h := by
        intro n h hh
        induction n with
        | zero => simp
        | succ n ih =>
          have e : t ^ (n + 1) * h * (t ^ (n + 1))⁻¹ = t * (t ^ n * h * (t ^ n)⁻¹) * t⁻¹ := by
            group
          rw [e, hLconj _ (by rw [hu_conj, hh]), ih, hvconj, succ_nsmul]
          abel
      have hcorr : ∀ n : ℕ, correction v t n = -((∑ i ∈ Finset.range n, i) • v t) := by
        intro n
        rw [correction, Finset.sum_smul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hvpow t i
      have hK : ∀ m n : ℕ, ∑ i ∈ Finset.range (m + n), i =
          ∑ i ∈ Finset.range m, i + ∑ i ∈ Finset.range n, i + m * n := by
        intro m n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
      obtain ⟨a, ha⟩ : ∃ a, (u x).val = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, (u y).val = b := ⟨_, rfl⟩
      obtain ⟨c, hc'⟩ : ∃ c, (u (x * y)).val = c := ⟨_, rfl⟩
      have hxa : u x = a := by rw [← ha, ZMod.natCast_zmod_val]
      have hyb : u y = b := by rw [← hb, ZMod.natCast_zmod_val]
      have hX : u (x * (t ^ a)⁻¹) = 0 := by rw [hu.2, huinv, hutval, hxa, add_neg_cancel]
      have hY : u (y * (t ^ b)⁻¹) = 0 := by rw [hu.2, huinv, hutval, hyb, add_neg_cancel]
      have hconjY : u (t ^ a * (y * (t ^ b)⁻¹) * (t ^ a)⁻¹) = 0 := by rw [hu_conj, hY]
      have hal : a < p := ha ▸ ZMod.val_lt _
      have hbl : b < p := hb ▸ ZMod.val_lt _
      have hc : c = (a + b) % p := by rw [← hc', hu.2, ZMod.val_add, ha, hb]
      have hvY : v (y * (t ^ b)⁻¹) = v y - b • v t := by rw [hv.2, hvinv, hvpow, sub_eq_add_neg]
      rw [formula, formula, formula, ha, hb, hc', hxa, hcast]
      rcases Nat.lt_or_ge (a + b) p with hlt | hge
      · have hcab : c = a + b := by rw [hc, Nat.mod_eq_of_lt hlt]
        subst hcab
        have hsplit : x * y * (t ^ (a + b))⁻¹ =
            (x * (t ^ a)⁻¹) * (t ^ a * (y * (t ^ b)⁻¹) * (t ^ a)⁻¹) := by
          rw [pow_add]
          group
        rw [hsplit, hLadd _ _ hX hconjY, hconjpow a _ hY, hvY]
        simp only [hcorr]
        rw [hK, smul_sub, add_nsmul, add_nsmul, mul_smul]
        abel
      · have hab : a + b = c + p := by
          have h1 : (a + b) % p = (a + b - p) % p := Nat.mod_eq_sub_mod hge
          have h2 : (a + b - p) % p = a + b - p := Nat.mod_eq_of_lt (by omega)
          omega
        have e : t ^ a * t ^ b = t ^ c * t ^ p := by rw [← pow_add, ← pow_add, hab]
        have hsplit : x * y * (t ^ c)⁻¹ =
            (x * (t ^ a)⁻¹) * (t ^ a * (y * (t ^ b)⁻¹) * (t ^ a)⁻¹) * t ^ p := by
          rw [show (x * (t ^ a)⁻¹) * (t ^ a * (y * (t ^ b)⁻¹) * (t ^ a)⁻¹) * t ^ p =
            x * y * (t ^ a * t ^ b)⁻¹ * t ^ p by group, e]
          group
        have htp : u (t ^ p) = 0 := by rw [hutval, ZMod.natCast_self]
        have hXc : u ((x * (t ^ a)⁻¹) * (t ^ a * (y * (t ^ b)⁻¹) * (t ^ a)⁻¹)) = 0 := by
          rw [hu.2, hX, hconjY, add_zero]
        rw [hsplit, hLadd _ _ hXc htp, hLadd _ _ hX hconjY, hconjpow a _ hY, hvY, hLp]
        have hnat : ∑ i ∈ Finset.range c, i + ∑ i ∈ Finset.range p, i + c * p =
            ∑ i ∈ Finset.range a, i + ∑ i ∈ Finset.range b, i + a * b := by
          rw [← hK, ← hK, hab]
        have hE := congrArg (fun n : ℕ => n • v t) hnat
        simp only [add_nsmul] at hE
        rw [mul_smul c p, hpA, smul_zero, add_zero, mul_smul] at hE
        simp only [hcorr]
        rw [eq_sub_of_add_eq hE, smul_sub]
        abel
  refine ⟨fun hu0 => ⟨IsLocallyConstant.const 0, fun x y => ?_⟩,
    fun hv0 => ⟨IsLocallyConstant.const 0, fun x y => ?_⟩, fun hne => ?_, fun t ht => ?_⟩
  · show (0 : A) - 0 + 0 = u x • v y
    rw [hu0 x, zero_smul, sub_self, add_zero]
  · show (0 : A) - 0 + 0 = u x • v y
    rw [hv0 y, smul_zero, sub_self, add_zero]
  · obtain ⟨g, hg⟩ := not_forall.1 hne
    exact ⟨g ^ (u g)⁻¹.val, by rw [hupow, ZMod.natCast_zmod_val, inv_mul_cancel₀ hg]⟩
  have hutval : ∀ n : ℕ, u (t ^ n) = n := fun n => by rw [hupow, ht, mul_one]
  refine ⟨⟨fun ⟨b, hb⟩ => ⟨_, P2T t ht b hb⟩, fun ⟨L, hL⟩ => ⟨_, T2P t ht L hL⟩⟩,
    T2P t ht, ?_⟩
  intro B _ _ j readRoot hjr hinj hfix hlcB hsurj eval heval r hr hev
  have hgn : ∀ (g : G) (n : ℕ) (x : B), g • (n • x) = n • (g • x) :=
    fun g n x => map_nsmul (DistribSMul.toAddMonoidHom B g) n x
  have hfixT : ∀ (g : G) (x : B), p • x = 0 → g • x = x := by
    intro g x hx
    rw [← hjr x hx, hfix]
  have hfixpr : ∀ g : G, g • (p • r) = p • r := by
    intro g
    rw [hgn, sub_eq_iff_eq_add'.1 (hr g).symm, nsmul_add, ← map_nsmul, hpA, map_zero, add_zero]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := (heval _ hfixpr).1 hev
    obtain ⟨s, hs⟩ := hsurj z
    exact ⟨z, s, hz, hs⟩
  intro z s hzN hs
  obtain ⟨hzfix, hzsum⟩ := hzN
  have hpt : ∀ g i, p • ratio u t s g i = 0 := by
    intro g i
    have hk : u ((t ^ i.val)⁻¹ * (g * t ^ (i - u g).val)) = 0 := by
      rw [hu.2, hu.2, huinv, hutval, hutval, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have e : g * t ^ (i - u g).val = t ^ i.val * ((t ^ i.val)⁻¹ * (g * t ^ (i - u g).val)) := by
      group
    rw [ratio, smul_sub, ← hgn, ← hgn, ← hgn, hs, ← mul_smul, e, mul_smul, hzfix _ hk, sub_self]
  have hR : ∀ g i, j (readRoot (ratio u t s g i)) = ratio u t s g i := fun g i => hjr _ (hpt g i)
  have hsum : ∀ g, ∑ i : ZMod p, readRoot (ratio u t s g i) = v g := by
    intro g
    apply hinj
    rw [map_sum, hr g]
    have h1 : ∑ i : ZMod p, j (readRoot (ratio u t s g i)) = ∑ i : ZMod p, ratio u t s g i :=
      Finset.sum_congr rfl fun i _ => hR g i
    rw [h1]
    simp only [ratio]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum,
      show (∑ i : ZMod p, t ^ (i - u g).val • s) = ∑ i : ZMod p, t ^ i.val • s from
        Equiv.sum_comp (Equiv.subRight (u g)) (fun k => t ^ k.val • s)]
    obtain ⟨W, hW⟩ : ∃ W, W = ∑ i : ZMod p, t ^ i.val • s := ⟨_, rfl⟩
    rw [← hW]
    have hpW : p • (W - r) = 0 := by
      rw [smul_sub, hW, Finset.smul_sum,
        Finset.sum_congr rfl fun i _ => by rw [← hgn, hs], hzsum, sub_self]
    have hfW := hfixT g _ hpW
    rw [smul_sub] at hfW
    rw [← sub_eq_zero, show g • W - W - (g • r - r) = (g • W - g • r) - (W - r) by abel, hfW,
      sub_self]
  have hadd : ∀ x y i, readRoot (ratio u t s (x * y) i) =
      readRoot (ratio u t s y (i - u x)) + readRoot (ratio u t s x i) := by
    intro x y i
    apply hinj
    rw [map_add, hR, hR, hR]
    have hf := hfixT x _ (hpt y (i - u x))
    simp only [ratio] at hf ⊢
    rw [smul_sub] at hf
    rw [hu.2, show i - (u x + u y) = i - u x - u y by ring, mul_smul, ← hf]
    abel
  have hprim : Primitive u v (moment u t readRoot s) := by
    refine ⟨?_, fun x y => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq u).1 hu.1 x,
        Filter.eventually_all.2 (fun i : ZMod p =>
          (IsLocallyConstant.iff_eventually_eq _).1 (hlcB (t ^ (i - u x).val • s)) x)]
        with y hy1 hy2
      simp only [moment, ratio, hy1, hy2]
    · have hre : ∑ i : ZMod p, i • readRoot (ratio u t s y (i - u x)) =
          ∑ k : ZMod p, (k + u x) • readRoot (ratio u t s y k) :=
        Fintype.sum_equiv (Equiv.subRight (u x)) _ _
          (fun i => by simp only [Equiv.subRight_apply, sub_add_cancel])
      simp only [moment, hadd, smul_add, Finset.sum_add_distrib]
      rw [hre]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← Finset.smul_sum, hsum y]
      abel
  exact ⟨hR, hsum, hprim, P2T t ht _ hprim⟩
