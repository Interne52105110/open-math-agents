import OMAStatements.S_mo_456080
import Mathlib

/-!
Every claim is an identity between explicit triples of rationals. We split each
equality of triples into its three components, unfold the definitions and close
with `ring`. The shuffle identities are checked by cases on the degrees of the
homogeneous inputs, and the two inequalities by comparing the last component.
-/

open OMA.S_mo_456080 in
theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  have hne : cup e0 e01 ≠ cup e01 e0 := by
    intro h
    have h' := congrArg (fun p : Cochain => p.2.2) h
    norm_num [cup, e0, e01] at h'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hne⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact Prod.ext rfl (Prod.ext rfl (sub_self _))
  · intro x y z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [cup] <;> ring
  · intro x
    refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [cup, cOne] <;> ring
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [diff, cup, cAdd, cSgn] <;> ring
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [cSub, cup, cAdd, diff, cup1, cSgn] <;> ring
  · intro x y z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [cup1, cup, cAdd] <;> ring
  · intro h
    apply hne
    have h1 := h e0 e01 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    rw [h1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [cSmul, koszulSign, reduceIte, cup, e0, e01] <;> ring
  · intro x y dx dy hx hy
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    rcases hx with ⟨rfl, (rfl : c = 0)⟩ | ⟨rfl, (rfl : a = 0), (rfl : b = 0)⟩ <;>
    rcases hy with ⟨rfl, (rfl : c' = 0)⟩ | ⟨rfl, (rfl : a' = 0), (rfl : b' = 0)⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [symCup, cSmul, cAdd, cup, koszulSign, reduceIte] <;> ring
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [diff, symCup, cSmul, cAdd, cup, cSgn] <;> ring
  · intro x y
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [cSub, cup, symCup, cSmul, cAdd, diff, cup1, cSgn] <;> ring
  · intro h
    have h' := congrArg (fun p : Cochain => p.2.2) h
    norm_num [symCup, cSmul, cAdd, cup, e0, e01] at h'
  · intro x y z
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [cAdd, diff, m3, cSgn, cSub, symCup, cSmul, cup] <;> ring
  · intro x y z dx dy dz hx hy hz
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    obtain ⟨a'', b'', c''⟩ := z
    rcases hx with ⟨rfl, (rfl : c = 0)⟩ | ⟨rfl, (rfl : a = 0), (rfl : b = 0)⟩ <;>
    rcases hy with ⟨rfl, (rfl : c' = 0)⟩ | ⟨rfl, (rfl : a' = 0), (rfl : b' = 0)⟩ <;>
    rcases hz with ⟨rfl, (rfl : c'' = 0)⟩ | ⟨rfl, (rfl : a'' = 0), (rfl : b'' = 0)⟩ <;>
    refine ⟨?_, ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [m3, cAdd, cSmul, cZero] <;> norm_num [koszulSign] <;> ring
  · intro q
    exact Prod.ext rfl (Prod.ext rfl (sub_self _))
  · rfl
  · intro q₁ q₂
    refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [sdrI, cup, symCup, cSmul, cAdd] <;> ring
  · intro x
    simp only [sdrP, diff]
    ring
  · intro q
    simp only [sdrP, sdrI]
    ring
  · intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [cAdd, diff, sdrH, cSub, sdrI, sdrP] <;> ring
