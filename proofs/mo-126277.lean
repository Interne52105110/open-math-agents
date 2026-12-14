import OMAStatements.S_mo_126277
import Mathlib

/-!
Translate the recursive sum into a finite sum. Subtract a multiple of
the original relation from its translate to eliminate one character,
then use pairwise separation and induction on the index set.
-/

open OMA.S_mo_126277 in
theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  have indep (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field)
      (n : ℕ) (c : Fin n → F.K) (χ : Fin n → Character M F)
      (hd : PairwiseDistinct χ) (hz : ∀ a, charSum M F n c χ a = F.zero) :
      ∀ i, c i = F.zero := by
    classical
    let _ : Add F.K := ⟨F.add⟩
    let _ : Mul F.K := ⟨F.mul⟩
    let _ : Neg F.K := ⟨F.neg⟩
    let _ : Zero F.K := ⟨F.zero⟩
    let _ : One F.K := ⟨F.one⟩
    let _ : Inv F.K := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
    let _ : _root_.Field F.K := Field.ofMinimalAxioms F.K F.add_assoc F.zero_add F.neg_add
      F.mul_assoc F.mul_comm F.one_mul (by
        intro a ha
        change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
        rw [if_neg (show a ≠ F.zero from ha), F.mul_comm, F.inv_mul a ha]) (if_pos rfl)
      F.left_distrib ⟨_, _, F.zero_ne_one⟩
    have expand (k : ℕ) (b : Fin k → F.K) (ψ : Fin k → Character M F) (a : M.M) :
        charSum M F k b ψ a = ∑ i, b i * (ψ i).toFun a := by
      induction k with
      | zero => exact (Finset.sum_of_isEmpty _).symm
      | succ k ih =>
        rw [charSum, Fin.sum_univ_castSucc, ih]
        rfl
    simp only [expand] at hz
    change ∀ a, ∑ i, c i * (χ i).toFun a = 0 at hz
    have aux (s : Finset (Fin n)) (b : Fin n → F.K)
        (h : ∀ a, ∑ i ∈ s, b i * (χ i).toFun a = 0) : ∀ i ∈ s, b i = 0 := by
      induction s using Finset.induction_on generalizing b with
      | empty => simp
      | @insert j s hj ih =>
        have vanish (i) (hi : i ∈ s) : b i = 0 := by
          obtain ⟨x, hx⟩ := hd i j (by rintro rfl; contradiction)
          have rel (y : M.M) :
              ∑ k ∈ s, (b k * (χ k).toFun x - b k * (χ j).toFun x) *
                (χ k).toFun y = 0 := by
            have hh := h (M.mul x y)
            simp only [Character.map_mul] at hh
            change ∑ k ∈ insert j s, b k * ((χ k).toFun x * (χ k).toFun y) = 0 at hh
            have hy := h y
            rw [Finset.sum_insert hj] at hh hy
            simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
            have eq : ∑ k ∈ s, b k * ((χ j).toFun x * (χ k).toFun y) =
                (χ j).toFun x * ∑ k ∈ s, b k * (χ k).toFun y := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
            rw [eq]
            linear_combination hh - (χ j).toFun x * hy
          have hh := ih _ rel i hi
          rw [← mul_sub] at hh
          exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hx)
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · have hh := h M.one
          rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun k hk => by
            rw [vanish k hk, zero_mul]), add_zero, Character.map_one] at hh
          exact (mul_one (b i)).symm.trans hh
        · exact vanish i hi
    exact fun i => aux Finset.univ c hz i (Finset.mem_univ _)
  refine ⟨?_, indep, ?_⟩
  · intro f hf hp
    constructor
    · intro N hN
      induction N with
      | zero => omega
      | succ N ih =>
        rw [partialSumNat]
        by_cases hn : N = 0
        · subst N
          simp [partialSumNat]
        · have := ih (by omega)
          have := hf N
          omega
    · intro L h
      have hh := h 1 le_rfl
      simp [partialSumNat] at hh
      omega
  · intro M F m E
    by_contra! h
    exact E.leading_ne_zero (indep M F _ _ _ E.distinct h 0)
