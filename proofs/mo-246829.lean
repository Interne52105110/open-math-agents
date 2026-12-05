import OMAStatements.S_mo_246829
import Mathlib

/-!
Part 1: if every vertex class is everything, each cone angle is the full sum 2π. Conversely, if two
indices are not related, their classes are disjoint, so the two cone angles (each 2π) add up to at
most the total sum 2π, which is absurd since π > 0.
Part 2: take p i = i + 2g with r = true. Then k is related to k + (2g+1), and 2g+1 is a unit of
ZMod (4g) (its square is 1), so all indices are related and every cone angle is the full sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g _ θ hθ hsum
  classical
  have key : ∀ (p : ZMod (4*g) → ZMod (4*g)) (r : ZMod (4*g) → Bool),
      ((∀ i, OMA.S_mo_246829.ConeAngle p r θ i = 2 * Real.pi) ↔
        ∀ i j, OMA.S_mo_246829.Vertex p r i j) := by
    intro p r
    constructor
    · intro h i j
      by_contra hij
      have hdisj : Disjoint (Finset.univ.filter (OMA.S_mo_246829.Vertex p r i))
          (Finset.univ.filter (OMA.S_mo_246829.Vertex p r j)) := by
        rw [Finset.disjoint_filter]
        intro k _ hik hjk
        exact hij (Relation.EqvGen.trans _ _ _ hik (Relation.EqvGen.symm _ _ hjk))
      have h1 := h i
      have h2 := h j
      unfold OMA.S_mo_246829.ConeAngle at h1 h2
      have hle : ∑ k ∈ Finset.univ.filter (OMA.S_mo_246829.Vertex p r i) ∪
          Finset.univ.filter (OMA.S_mo_246829.Vertex p r j), θ k ≤ ∑ k, θ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hθ k).le)
      rw [Finset.sum_union hdisj] at hle
      linarith [Real.pi_pos]
    · intro h i
      unfold OMA.S_mo_246829.ConeAngle
      rw [Finset.filter_true_of_mem (fun j _ => h i j)]
      exact hsum
  refine ⟨fun p r _ _ _ => key p r, ?_⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  obtain ⟨c, hc⟩ : ∃ c : ZMod (4*g), c = ((2*g : ℕ) : ZMod (4*g)) := ⟨_, rfl⟩
  have hcval : c.val = 2*g := by
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hcc : c + c = 0 := by
    rw [hc, ← Nat.cast_add, show 2*g + 2*g = 4*g by ring]
    exact ZMod.natCast_self _
  have hcm : c * c = 0 := by
    rw [hc, ← Nat.cast_mul, show 2*g * (2*g) = 4*g * g by ring, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have hunit : (c + 1) * (c + 1) = 1 := by
    linear_combination hcm + hcc
  refine ⟨fun i => i + c, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only
    rw [add_assoc, hcc, add_zero]
  · intro i h
    have h0 : c = 0 := by linear_combination h
    rw [h0, ZMod.val_zero] at hcval
    omega
  · intro i
    simp only [add_sub_cancel_left]
    exact hcval
  · have step : ∀ x, OMA.S_mo_246829.Vertex (fun i => i + c) (fun _ => true) x (x + (c + 1)) := by
      intro x
      refine Relation.EqvGen.rel _ _ ⟨x, Or.inl ⟨rfl, ?_⟩⟩
      show x + (c + 1) = x + c + 1
      ring
    have hiter : ∀ m : ℕ, ∀ x, OMA.S_mo_246829.Vertex (fun i => i + c) (fun _ => true) x
        (x + (m : ZMod (4*g)) * (c + 1)) := by
      intro m
      induction m with
      | zero =>
        intro x
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact Relation.EqvGen.refl _
      | succ m ih =>
        intro x
        have := Relation.EqvGen.trans _ _ _ (ih x) (step (x + (m : ZMod (4*g)) * (c + 1)))
        have e : x + ((m : ZMod (4*g)) + 1) * (c + 1) = x + (m : ZMod (4*g)) * (c + 1) + (c + 1) := by
          ring
        rw [Nat.cast_succ, e]
        exact this
    have hall : ∀ i j, OMA.S_mo_246829.Vertex (fun i => i + c) (fun _ => true) i j := by
      intro i j
      have := hiter ((j - i) * (c + 1)).val i
      rw [ZMod.natCast_zmod_val] at this
      convert this using 1
      linear_combination (i - j) * hunit
    exact (key _ _).mpr hall
