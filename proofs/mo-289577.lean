import OMAStatements.S_mo_289577
import Mathlib

/-!
The integral coboundary is even. The real lift differs from half the integral lift by an integer cochain, giving the required correction.
-/

open OMA.S_mo_289577 in
theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c C r hc hC hr
  have even (i j k l : I) : (2 : ℤ) ∣ cech2 C i j k l := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simp only [cech2, Int.cast_sub, Int.cast_add, hC]
    exact hc i j k l
  choose β hβ using even
  have corr (i j k : I) : ∃ b : ℤ, r i j k = (C i j k : ℝ) / 2 + b := by
    obtain ⟨m, hm⟩ := hr i j k
    change r i j k - ((c i j k).val : ℝ) / 2 = (m : ℝ) at hm
    have e : (2 : ℤ) ∣ C i j k - (c i j k).val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, hC, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨t, ht⟩ := e
    have he := congrArg (fun z : ℤ => (z : ℝ)) ht
    push_cast at he
    refine ⟨m - t, ?_⟩
    rw [Int.cast_sub]
    linear_combination hm - he / 2
  choose b hb using corr
  have coc (i j k l m : I) : cech3 β i j k l m = 0 := by
    unfold cech3
    have a := hβ j k l m
    have d := hβ i k l m
    have e := hβ i j l m
    have f := hβ i j k m
    have g := hβ i j k l
    unfold cech2 at a d e f g
    omega
  refine ⟨β, fun i j k l => β i j k l + cech2 b i j k l,
    fun i j k l => (hβ i j k l).symm, coc, ?_, ?_, b, ?_⟩
  · intro i j k l
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hβ i j k l)
    dsimp [cech2] at h
    push_cast at h
    simp only [cech2, hb, Int.cast_add, Int.cast_sub]
    linarith
  · intro i j k l m
    have h := coc i j k l m
    unfold cech3 at h
    simp only [cech3, cech2]
    omega
  · intro i j k l
    exact add_sub_cancel_left _ _
