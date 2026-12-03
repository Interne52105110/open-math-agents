import OMAStatements.S_mo_253831
import Mathlib

/-!
Split each coordinate of `A *ᵥ x` over the vertices `inl true`, `inl false` and `inr j`; the leaf
hypothesis kills the entries involving `inl false` except the edge to `inl true`. For the star
centred at `inl true`, the kernel is `{x | x (inl true) = 0, x (inl false) = -∑ x (inr j)}`, which
is linearly equivalent to `Fin n → ℚ` by restriction to the `inr` coordinates.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  have P1 : ∀ (V : Type) [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj],
      (∀ i, G.Adj (.inl false) i ↔ i = .inl true) →
      ∀ x : Bool ⊕ V → ℚ, G.adjMatrix ℚ *ᵥ x = 0 ↔
        x (.inl true) = 0 ∧
        x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
        ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
    intro V _ G _ h x
    have hrow : ∀ v, (G.adjMatrix ℚ *ᵥ x) v =
        (G.adjMatrix ℚ v (.inl true) * x (.inl true) +
          G.adjMatrix ℚ v (.inl false) * x (.inl false)) +
        ∑ j, G.adjMatrix ℚ v (.inr j) * x (.inr j) := by
      intro v
      change ∑ w, G.adjMatrix ℚ v w * x w = _
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have a1 : G.adjMatrix ℚ (.inl false) (.inl true) = 1 := by
      rw [SimpleGraph.adjMatrix_apply, if_pos ((h _).2 rfl)]
    have a2 : G.adjMatrix ℚ (.inl false) (.inl false) = 0 := by
      rw [SimpleGraph.adjMatrix_apply, if_neg G.irrefl]
    have a3 : ∀ j, G.adjMatrix ℚ (.inl false) (.inr j) = 0 := fun j => by
      rw [SimpleGraph.adjMatrix_apply, if_neg (fun hj => Sum.inr_ne_inl ((h _).1 hj))]
    have a4 : G.adjMatrix ℚ (.inl true) (.inl true) = 0 := by
      rw [SimpleGraph.adjMatrix_apply, if_neg G.irrefl]
    have a5 : G.adjMatrix ℚ (.inl true) (.inl false) = 1 := by
      rw [SimpleGraph.adjMatrix_apply, if_pos ((h _).2 rfl).symm]
    have a6 : ∀ i, G.adjMatrix ℚ (.inr i) (.inl false) = 0 := fun i => by
      rw [SimpleGraph.adjMatrix_apply, if_neg (fun hj => Sum.inr_ne_inl ((h _).1 hj.symm))]
    have r1 : (G.adjMatrix ℚ *ᵥ x) (.inl false) = x (.inl true) := by
      rw [hrow]
      simp only [a1, a2, a3, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    have r2 : (G.adjMatrix ℚ *ᵥ x) (.inl true) = x (.inl false) +
        ∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j) := by
      rw [hrow, a4, a5, zero_mul, one_mul, zero_add]
    have r3 : ∀ i, (G.adjMatrix ℚ *ᵥ x) (.inr i) =
        G.adjMatrix ℚ (.inr i) (.inl true) * x (.inl true) +
        ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) := by
      intro i
      rw [hrow, a6, zero_mul, add_zero]
    constructor
    · intro hx
      have e : ∀ v, (G.adjMatrix ℚ *ᵥ x) v = 0 := fun v => congrFun hx v
      have h1 : x (.inl true) = 0 := by rw [← r1]; exact e _
      refine ⟨h1, ?_, fun i => ?_⟩
      · have := e (.inl true)
        rw [r2] at this
        linarith
      · have := e (.inr i)
        rw [r3, h1, mul_zero, zero_add] at this
        exact this
    · rintro ⟨h1, h2, h3⟩
      funext v
      rcases v with (_ | _) | i
      · rw [Pi.zero_apply, r1, h1]
      · rw [Pi.zero_apply, r2, h2, neg_add_cancel]
      · rw [Pi.zero_apply, r3, h1, mul_zero, zero_add, h3]
  refine ⟨P1, fun n => ⟨SimpleGraph.isTree_starGraph _, ?_⟩⟩
  have hleaf : ∀ i, (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).Adj (.inl false) i ↔
      i = .inl true := by
    intro i
    rw [SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact absurd (Sum.inl_injective h) Bool.false_ne_true
      · exact h
    · rintro rfl
      exact ⟨fun h => Bool.false_ne_true (Sum.inl_injective h), Or.inr rfl⟩
  have s1 : ∀ j : Fin n,
      (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ (.inl true) (.inr j) = 1 :=
    fun j => by
      rw [SimpleGraph.adjMatrix_apply, if_pos (SimpleGraph.starGraph_center_adj Sum.inl_ne_inr)]
  have s2' : ∀ i j : Fin n,
      ¬ (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).Adj (.inr i) (.inr j) := by
    intro i j
    rw [SimpleGraph.starGraph_adj]
    rintro ⟨_, h | h⟩ <;> exact Sum.inr_ne_inl h
  have s2 : ∀ i j : Fin n,
      (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ (.inr i) (.inr j) = 0 :=
    fun i j => by rw [SimpleGraph.adjMatrix_apply, if_neg (s2' i j)]
  have hker : ∀ x : Bool ⊕ Fin n → ℚ,
      x ∈ LinearMap.ker
        ((SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ).mulVecLin ↔
      x (.inl true) = 0 ∧ x (.inl false) = -∑ j, x (.inr j) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, P1 _ _ hleaf]
    have e1 : ∑ j, (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ
        (.inl true) (.inr j) * x (.inr j) = ∑ j, x (.inr j) :=
      Finset.sum_congr rfl (fun j _ => by rw [s1, one_mul])
    have e2 : ∀ i : Fin n, ∑ j, (SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ
        (.inr i) (.inr j) * x (.inr j) = 0 :=
      fun i => Finset.sum_eq_zero (fun j _ => by rw [s2, zero_mul])
    rw [e1]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, e2⟩⟩
  let e : LinearMap.ker
      ((SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)).adjMatrix ℚ).mulVecLin ≃ₗ[ℚ]
      (Fin n → ℚ) :=
    { toFun := fun x j => (x : Bool ⊕ Fin n → ℚ) (Sum.inr j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨Sum.elim (fun b => if b then 0 else -∑ j, v j) v,
        (hker _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun x => by
        obtain ⟨h1, h2⟩ := (hker x).1 x.2
        apply Subtype.ext
        funext s
        rcases s with (_ | _) | j
        · exact h2.symm
        · exact h1.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun ℚ]
