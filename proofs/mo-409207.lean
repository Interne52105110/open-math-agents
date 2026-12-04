import OMAStatements.S_mo_409207
import Mathlib

/-!
If `p • y = f x`, then `d • x = g (f x) = p • g y`. Writing `u * d + v * p = 1`, we get
`x = u • (d • x) + v • (p • x) = p • (u • g y + v • x)`, so `x` is divisible by `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409207.main := by
  intro A B _ _ f g p d _ hcop hgf x hx hy
  obtain ⟨y, hy⟩ := hy
  obtain ⟨u, v, huv⟩ := hcop
  apply hx
  refine ⟨u • g y + v • x, ?_⟩
  have h1 : d • x = (p : ℤ) • g y := by
    rw [← hgf, ← hy, map_zsmul]
  calc (p : ℤ) • (u • g y + v • x) = u • ((p : ℤ) • g y) + (v * p) • x := by module
    _ = u • (d • x) + (v * p) • x := by rw [h1]
    _ = (u * d + v * p) • x := by module
    _ = x := by rw [huv, one_smul]
