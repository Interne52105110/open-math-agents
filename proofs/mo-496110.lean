import OMAStatements.S_mo_496110
import Mathlib

/-!
Split the product along the disjoint inversion sets and move the multiplier across the operator. Induct on length for uniqueness.
-/

open OMA.S_mo_496110 in
theorem OMA.solution : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T hz hs hd hn hu hc ht hm hp
  have prod (u v : W) (h : l (u * v) = l u + l v) (f : X → K) :
      normOp N c T (u * v) f = normOp N c T u (normOp N c T v f) := by
    obtain ⟨dis, eq⟩ := hu u v h
    unfold normOp
    rw [hm u v h]
    apply congrArg (T u)
    let m := fun x => ∏ a ∈ N u, c a x
    let g := fun x => (∏ a ∈ N v, c a x) * f x
    funext x
    rw [hp v m g x]
    have e : (fun y => (∏ a ∈ N (u * v), c a y) * f y) =
        (fun y => m (v • y) * g y) := by
      funext y
      rw [eq, Finset.prod_union dis, Finset.prod_image]
      · have hh (a : Φ) : c (v⁻¹ • a) y = c a (v • y) := by
          simpa using hc v⁻¹ a (v • y)
        simp only [hh, m, g]
        ac_rfl
      · intro a _ b _ hab
        simpa using congrArg (fun t : Φ => v • t) hab
    rw [e]
  refine ⟨prod, ?_⟩
  intro F h1 hmul hgen w
  induction w using WellFounded.induction (measure l).wf with
  | h w ih =>
    intro f
    by_cases h : l w = 0
    · rw [hz w h, h1, normOp, hn, ht]
      simp
    obtain ⟨s, hS, v, rfl, hv⟩ := hd w (Nat.pos_of_ne_zero h)
    have he : l (s * v) = l s + l v := by rw [hs s hS, hv]
    rw [hmul s v he, prod s v he, hgen s hS, ih v (show l v < l (s * v) by omega)]
