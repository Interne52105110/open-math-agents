import OMAStatements.S_mo_435127
import Mathlib

/-!
Compare powers of the uniformizer to identify the two valuations on the base.
For even valuation of the radicand, write an upstairs uniformizer as x + yr.
Compare it with 2x and use its norm when the constant term has smaller valuation.
-/

open OMA.S_mo_435127 in
theorem OMA.solution : type_of% @OMA.S_mo_435127.main := by
  intro K L _ _ _ v w π R hπ hv hR hu hm a ha
  have hp (n : ℕ) : v.val (π^n) = n ∧ R (π^n) = n := by
    induction n with
    | zero =>
      have h := v.mul 1 1 one_ne_zero one_ne_zero
      have g := hm 1 1 one_ne_zero one_ne_zero
      simp only [one_mul] at h g
      rw [pow_zero, Nat.cast_zero]
      omega
    | succ n ih =>
      rw [pow_succ, v.mul _ _ (pow_ne_zero _ hπ) hπ, hm _ _ (pow_ne_zero _ hπ) hπ,
        hv,hR,ih.1,ih.2,Nat.cast_succ]
      exact ⟨rfl,rfl⟩
  have heq : R a = v.val a := by
    let i := (v.val a).toNat
    let j := (-v.val a).toNat
    let u := a * π^j / π^i
    have hi := pow_ne_zero i hπ
    have hj := pow_ne_zero j hπ
    have hn : u ≠ 0 := div_ne_zero (mul_ne_zero ha hj) hi
    have he : u * π^i = a * π^j := div_mul_cancel₀ _ hi
    have h := congrArg v.val he
    rw [v.mul _ _ hn hi, v.mul _ _ ha hj, (hp i).1, (hp j).1] at h
    have hz : v.val u = 0 := by unfold i j at h; omega
    have g := congrArg R he
    rw [hm _ _ hn hi, hm _ _ ha hj, (hp i).2, (hp j).2, hu _ hn hz] at g
    omega
  refine ⟨heq, ?_⟩
  intro r e hr span h2 hw hpos hres
  let f := algebraMap K L
  have hr0 : r ≠ 0 := by
    intro he
    have hn : algebraMap K L a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
    rw [← hr,he] at hn
    simp at hn
  have hs := congrArg w.val hr
  rw [sq,w.mul _ _ hr0 hr0,hres _ ha,← heq] at hs
  constructor
  · rintro ⟨m,hm'⟩
    rw [hm'] at hs
    have hrv : w.val r = e*m := by nlinarith
    obtain ⟨b,hb,hb'⟩ := w.uniformizer
    obtain ⟨x,y,hxy⟩ := span b
    change b = f x + f y * r at hxy
    by_contra hne
    have hno : ¬ e ∣ 1 := fun hd => hne (by have := Int.le_of_dvd (by decide : (0:ℤ)<1) hd; omega)
    have hy : ∀ z, f z * r ≠ 0 → e ∣ w.val (f z * r) := by
      intro z hn
      have hz := left_ne_zero_of_mul hn
      have hz' : z ≠ 0 := by intro he; simp [he] at hz
      rw [w.mul _ _ hz hr0, hrv, show w.val (f z) = _ from hres z hz']
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hx : x ≠ 0 := by
      intro he
      rw [he,map_zero,zero_add] at hxy
      rw [← hb',hxy] at hno
      exact hno (hy _ (hxy ▸ hb))
    have hx' : f x ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hx
    have ht := mul_ne_zero h2 hx'
    have hvx : e ∣ w.val (2 * f x) := by
      rw [w.mul _ _ h2 hx',hw,zero_add,show w.val (f x) = _ from hres x hx]
      exact dvd_mul_right _ _
    have htb := mul_ne_zero h2 hb
    have hwb : w.val (2*b) = 1 := by rw [w.mul _ _ h2 hb,hw,hb',zero_add]
    rcases lt_trichotomy (w.val (2*f x)) 1 with hlt | he | hgt
    · obtain ⟨hc,hc'⟩ := w.sub _ _ ht hb (by omega)
      have hd : b * (2*f x-b) = f (x^2-y^2*a) := by
        rw [hxy,map_sub,map_mul,map_pow,map_pow,show f a = r^2 from hr.symm]
        ring
      have hn : x^2-y^2*a ≠ 0 := by
        intro he
        rw [he,map_zero] at hd
        exact mul_ne_zero hb hc hd
      have he := congrArg w.val hd
      rw [w.mul _ _ hb hc,hb',hc',show w.val (f _) = _ from hres _ hn] at he
      apply hno
      apply (dvd_add_left hvx).mp
      rw [he]
      exact dvd_mul_right _ _
    · exact hno (he ▸ hvx)
    · obtain ⟨hn,he⟩ := w.sub _ _ htb ht (by omega)
      have hd : 2*b-2*f x = f (2*y)*r := by rw [hxy,map_mul,map_ofNat]; ring
      rw [hd] at hn he
      exact hno (by rw [← hwb,← he]; exact hy _ hn)
  · rintro rfl
    exact ⟨w.val r,by linarith⟩
