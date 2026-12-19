import OMAStatements.S_mo_271688
import Mathlib

/-!
Take the lattice `block 2 1 2` with the embedding `l3Embed` and retraction `l3Retract`.
The first hypothesis gives a marked surface `A`; the second gives curves `C₁, C₂` with
Jacobian `A` carrying the theta classes `polV1` and `polV2` (both irreducible: for `polV2`
a mod 3 argument). If `C₁ = C₂`, the third hypothesis gives an isometry sending `polV1`
to `polV2`, impossible since `polV1` pairs evenly with everything while `polV2` pairs
to `1` with `(1,1,0)`.
-/

open OMA.S_mo_271688 in
theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta h1 h2 h3
  have hf : ∀ u v, l3Embed (addL u v) = addU (l3Embed u) (l3Embed v) := by
    intro u v
    cases u
    cases v
    simp only [l3Embed, addL, addU]
    congr 1 <;> ring
  have hpair : ∀ u v, u3Lattice.pair (l3Embed u) (l3Embed v) = (block 2 1 2).pair u v := by
    intro u v
    simp only [u3Lattice, l3Embed, block]
    ring
  obtain ⟨m, A, hm⟩ := h1 (block 2 1 2) 2 1 2 (by norm_num) (by norm_num) (fun _ _ => rfl)
    l3Embed l3Retract hf (fun _ _ => rfl) (fun _ => rfl) hpair
  obtain ⟨C1, hj1, ht1⟩ := h2 m A (block 2 1 2) hm polV1 (by decide) (by decide) (by
    intro e _ h
    simp only [block, polV1] at h
    omega)
  obtain ⟨C2, hj2, ht2⟩ := h2 m A (block 2 1 2) hm polV2 (by decide) (by decide) (by
    intro e he h
    simp only [block, polV2] at he h
    have h' : 4 * e.x - 3 * e.y - 3 * e.z = 1 := by linear_combination h
    have he' : 2 * e.x * e.x - 4 * e.y * e.y + e.y * e.z + e.z * e.y - 4 * e.z * e.z = 0 := by
      linear_combination he
    have key : ∀ a b c : ZMod 3, 4 * a - 3 * b - 3 * c = 1 →
        2 * a * a - 4 * b * b + b * c + c * b - 4 * c * c = 0 → False := by decide
    have h3' : 4 * (e.x : ZMod 3) - 3 * e.y - 3 * e.z = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h'
    have he3 : 2 * (e.x : ZMod 3) * e.x - 4 * e.y * e.y + e.y * e.z + e.z * e.y
        - 4 * e.z * e.z = 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) he'
    exact key _ _ _ h3' he3)
  have hne : C1 ≠ C2 := by
    intro hC
    subst hC
    obtain ⟨g, hg⟩ := h3 m A (block 2 1 2) hm C1 polV1 polV2 ht1 ht2
    have := g.map_pair polV1 (g.invFun ⟨1, 1, 0⟩)
    rw [hg, g.right_inv] at this
    simp only [block, polV1, polV2] at this
    omega
  exact ⟨C1, C2, hne, hj1.trans hj2.symm, by rw [hj1, hj2]⟩
