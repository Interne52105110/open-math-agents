import OMAStatements.S_mo_491009
import Mathlib

/-!
Taking the kernel of summation and then dividing by the constant line
removes two dimensions. Pair vectors detect all coordinate differences.
Their pairing counts the intersection modulo two, giving both ratio formulas.
-/

open OMA.S_mo_491009 in
theorem OMA.solution : type_of% @OMA.S_mo_491009.main := by
  have alt (g : ℕ) (x : J2 g) : weilForm g x x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      change ∑ i, v.1 i * v.1 i = 0
      have h : ∀ a : ZMod 2, a * a = a := by decide
      simp_rw [h]
      exact v.2
  have nd (g : ℕ) (x : J2 g) (h : ∀ y, weilForm g x y = 0) : x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨v.1 0, Subtype.ext ?_⟩
      funext i
      change v.1 0 * 1 = v.1 i
      rw [mul_one]
      have he := h (ePair g 0 i)
      change ∑ j, v.1 j * ((Pi.single 0 (1 : ZMod 2) : Fin (2*g+2) → ZMod 2) j +
        ((Pi.single i (1 : ZMod 2) : Fin (2*g+2) → ZMod 2)) j) = 0 at he
      simp [mul_add, Finset.sum_add_distrib, Pi.single_apply] at he
      exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ he
  have pairs (g : ℕ) (i j k l : Fin (2*g+2)) (hij : i ≠ j) (hkl : k ≠ l) :
      weilForm g (ePair g i j) (ePair g k l) =
        ((({i,j} : Finset _) ∩ {k,l}).card : ZMod 2) := by
    let s : Finset (Fin (2*g+2)) := {i,j} ∩ ({k,l} : Finset _)
    change ∑ t : Fin (2*g+2),
      ((Pi.single i (1 : ZMod 2) : Fin (2*g+2) → ZMod 2) t + (Pi.single j (1 : ZMod 2) : Fin (2*g+2) → ZMod 2) t) *
      ((Pi.single k (1 : ZMod 2) : Fin (2*g+2) → ZMod 2) t + (Pi.single l (1 : ZMod 2) : Fin (2*g+2) → ZMod 2) t) = (s.card : ZMod 2)
    have hc : (s.card : ZMod 2) = ∑ t : Fin (2*g+2), if t ∈ s then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hc]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.single_apply, s, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    grind
  refine ⟨?_, fun g => ⟨alt g, nd g, pairs g⟩, ?_, ?_⟩
  · intro g
    let f : (Fin (2*g+2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ i, v i
        map_add' := by intro x y; simp [Finset.sum_add_distrib]
        map_smul' := by intro a x; simp [Finset.mul_sum] }
    have hf : LinearMap.range f = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro a
      exact ⟨Pi.single 0 a, by change ∑ i : Fin (2*g+2), (Pi.single 0 a : Fin (2*g+2) → ZMod 2) i = a; simp [Pi.single_apply]⟩
    have hk : LinearMap.ker f = evenSubmodule g := by ext v; rfl
    have hr := f.finrank_range_add_finrank_ker
    rw [hf, hk, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hr
    have hn : allOnesVec g ≠ 0 := by
      intro he
      have : (1 : ZMod 2) = 0 := congrArg (fun v : evenSubmodule g => v.1 0) he
      exact one_ne_zero this
    have hq := (Submodule.span (ZMod 2) {allOnesVec g}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hn] at hq
    unfold J2
    omega
  · intro K _ hK g
    let sign (a : ZMod 2) : K := if a = 0 then 1 else -1
    have add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
      have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
        simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]
    have cast (n : ℕ) : sign n = (-1 : K) ^ n := by
      induction n with
      | zero => simp [sign]
      | succ n ih => rw [Nat.cast_succ, add, ih, pow_succ]; simp [sign]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      change sign (weilForm g (x+y) z) = _
      rw [map_add, LinearMap.add_apply, add]
      rfl
    · intro x y z
      change sign (weilForm g x (y+z)) = _
      rw [map_add, add]
      rfl
    · intro x
      simp [weilPairingK, alt]
    · intro x h
      apply nd g x
      intro y
      by_contra hn
      have he : (-1 : K) = 1 := by simpa [weilPairingK, hn] using h y
      apply hK
      linear_combination -he
    · intro i j k l hij hkl
      change sign (weilForm g _ _) = _
      rw [pairs g i j k l hij hkl, cast]
  · intro K _ g c hc
    constructor
    · intro i j k l hij hkl hd
      have hsep : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
        simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton] at hd
        grind
      obtain ⟨hik,hil,hjk,hjl⟩ := hsep
      have a := sub_ne_zero.mpr (hc.ne hik)
      have b := sub_ne_zero.mpr (hc.ne hil)
      have d := sub_ne_zero.mpr (hc.ne hjk)
      have e := sub_ne_zero.mpr (hc.ne hjl)
      rw [weilPairingK, pairs g i j k l hij hkl, Finset.disjoint_iff_inter_eq_empty.mp hd]
      simp only [Finset.card_empty, Nat.cast_zero, if_true, weierstrassRat]
      rw [← neg_sub (c i) (c k), ← neg_sub (c j) (c k),
        ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
    · intro i j l hij hil hjl
      have hi : ({i,j} : Finset _) ∩ {i,l} = {i} := by
        ext t
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
      have a := sub_ne_zero.mpr (hc.ne hij)
      have b := sub_ne_zero.mpr (hc.ne hil)
      have d := sub_ne_zero.mpr (hc.ne hjl)
      rw [weilPairingK, pairs g i j i l hij hil, hi]
      simp only [Finset.card_singleton, Nat.cast_one, one_ne_zero, if_false, weierstrassRat]
      rw [← neg_sub (c i) (c j), ← neg_sub (c i) (c l), ← neg_sub (c j) (c l)]
      field_simp
