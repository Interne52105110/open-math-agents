import OMAStatements.S_mo_318966
import Mathlib

/-!
The error operator raises ideal powers. Iterate the correction and use
completeness and separation. Both image objects factor the same composite.
-/

open OMA.S_mo_318966 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  constructor
  · intro R _ I hc f hf
    have step (n : ℕ) (x : R) (hx : x ∈ I^n) : f x - x ∈ I^(n+1) := by
      induction n generalizing x with
      | zero => exact Ideal.pow_le_pow_right (by decide : 0+1 ≤ 2) (hf x)
      | succ n ih =>
        rw [pow_succ] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          have fb : f b ∈ I := by
            have m : f b - b ∈ I^1 := Ideal.pow_le_pow_right (by decide : 1 ≤ 2) (hf b)
            rw [pow_one] at m
            simpa using I.add_mem m hb
          rw [map_mul, show f a * f b - a*b = (f a-a)*f b + a*(f b-b) by ring]
          apply Ideal.add_mem
          · rw [pow_succ I (n+1)]
            exact Ideal.mul_mem_mul (ih a ha) fb
          · rw [show n+1+1 = n+2 by omega, pow_add]
            exact Ideal.mul_mem_mul ha (hf b)
        · intro a b ha hb
          rw [map_add, show f a + f b - (a+b) = (f a-a)+(f b-b) by ring]
          exact Ideal.add_mem _ ha hb
    constructor
    · intro a b h
      apply sub_eq_zero.mp
      apply hc.1
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e := step n _ ih
        rw [map_sub,h,sub_self,zero_sub] at e
        exact (I^(n+1)).neg_mem_iff.mp e
    · intro y
      let g := fun x => x + (y - f x)
      let u := fun n : ℕ => g^[n] 0
      have us (n : ℕ) : u (n+1) = u n + (y - f (u n)) :=
        Function.iterate_succ_apply' g n 0
      have err (n : ℕ) : y - f (u n) ∈ I^n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [us,map_add,show y - (f (u n) + f (y - f (u n))) =
            -(f (y - f (u n)) - (y - f (u n))) by ring]
          exact (I^(n+1)).neg_mem (step n _ ih)
      have cau (m n : ℕ) (h : m ≤ n) : u n - u m ∈ I^m := by
        induction h with
        | refl => simp
        | @step n h ih =>
          rw [us,add_sub_right_comm]
          exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right h (err n))
      obtain ⟨x,hx⟩ := hc.2 u cau
      refine ⟨x,sub_eq_zero.mp (hc.1 _ (fun n => ?_))⟩
      have a : f (x-u n) - (x-u n) ∈ I^n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) (step n _ (hx n))
      rw [map_sub] at a
      convert (I^n).sub_mem ((I^n).add_mem a (hx n)) (err n) using 1
      ring
  · intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M h
    have := strongEpi_of_epi (F.map (factorThruImage a))
    have := strongEpi_of_epi (L.hom ≫ G.map (factorThruImage b))
    let i := image.isoStrongEpiMono (f := F.map a ≫ M.hom) (F.map (factorThruImage a))
      (F.map (image.ι a) ≫ M.hom) (by rw [← Category.assoc, ← F.map_comp, image.fac])
    let j := image.isoStrongEpiMono (f := F.map a ≫ M.hom) (L.hom ≫ G.map (factorThruImage b))
      (G.map (image.ι b)) (by rw [Category.assoc, ← G.map_comp, image.fac,h])
    refine ⟨i ≪≫ j.symm, ?_⟩
    intro W _ stalk φ
    exact (φ.naturality (i ≪≫ j.symm).hom).symm
