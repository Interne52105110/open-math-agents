import OMAStatements.S_mo_339809
import Mathlib

/-!
Product supports are covered by finite unions of rows or columns.
The triangle inequality controls propagation and star commutes with the sum.
-/

open OMA.S_mo_339809 in
theorem OMA.solution : type_of% @OMA.S_mo_339809.main := by
  intro X _ A B r s ha hb fa fb
  have supp (F G : X → X → ℂ) (f : HasFinSupport F) (g : HasFinSupport G) (x : X) :
      {z | kMul F G x z ≠ 0}.Finite := by
    refine ((f.1 x).biUnion (fun y _ => g.1 y)).subset ?_
    intro z hz
    by_contra hn
    apply hz
    unfold kMul
    refine Eq.trans (b := ∑' _ : X, (0 : ℂ)) (tsum_congr ?_) (by simp)
    intro y
    by_cases h : F x y = 0
    · rw [h, zero_mul]
    have h' : G y z = 0 := by
      by_contra h'
      exact hn (Set.mem_iUnion₂.mpr ⟨y, h, h'⟩)
    rw [h', mul_zero]
  have add (f g : X → ℂ) (hf : {z | f z ≠ 0}.Finite) (hg : {z | g z ≠ 0}.Finite) :
      {z | f z + g z ≠ 0}.Finite := by
    refine (hf.union hg).subset ?_
    intro z hz
    change f z + g z ≠ 0 at hz
    change f z ≠ 0 ∨ g z ≠ 0
    by_contra! h
    exact hz (by rw [h.1, h.2, add_zero])
  refine ⟨?_, ⟨fun x => add (A x) (B x) (fa.1 x) (fb.1 x),
    fun y => add (fun x => A x y) (fun x => B x y) (fa.2 y) (fb.2 y)⟩, ?_, ⟨supp A B fa fb, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y h
    change A x y + B x y = 0
    rw [ha x y (lt_of_le_of_lt (le_max_left _ _) h),
      hb x y (lt_of_le_of_lt (le_max_right _ _) h), add_zero]
  · intro x z h
    unfold kMul
    refine Eq.trans (b := ∑' _ : X, (0 : ℂ)) (tsum_congr ?_) (by simp)
    intro y
    by_cases hy : r < dist x y
    · rw [ha x y hy, zero_mul]
    rw [hb y z (by linarith [dist_triangle x y z]), mul_zero]
  · intro z
    have h := supp (fun i j => B j i) (fun i j => A j i)
      ⟨fb.2, fb.1⟩ ⟨fa.2, fa.1⟩ z
    refine h.subset ?_
    intro x hx he
    apply hx
    unfold kMul at *
    exact (tsum_congr fun i => mul_comm (A x i) (B i z)).trans he
  · intro x y h
    unfold kAdj
    rw [ha y x (by rwa [dist_comm]), star_zero]
  · simpa only [HasFinSupport, kAdj, ne_eq, star_eq_zero] using
      And.intro fa.2 fa.1
  · funext x y
    simp only [kAdj, kMul, tsum_star, star_mul]
  · funext x y
    exact star_star _
