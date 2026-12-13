import OMAStatements.S_mo_229645
import Mathlib

/-!
Moving both operators across the pairing reverses their order.
Anticommutation then cancels the two correction terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E h hs
  have he (x : S) : E (H x) = -H (E x) := by
    have hx : H (E x) = -E (H x) := LinearMap.congr_fun h x
    rw [hx, neg_neg]
  have hc (x y : S) : B (H (E x)) y + B x (H (E y)) = 0 := by
    rcases hs with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a, b, he] <;> simp
  refine ⟨hc, ?_⟩
  intro D Dbar d hd hd' x y
  rw [hd', hd, hd, map_sub, map_smulₛₗ, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul]
  simp only [smul_eq_mul, map_div₀, map_one, map_ofNat]
  linear_combination -(1 / 2 : ℂ) * hc x y
