import OMAStatements.S_mo_234054
import Mathlib

/-!
For the conic embedding a degree two stable map has total intrinsic degree one.
The degree sum of the tree and stability force a single vertex. Its map
identifies it with the identity representative, and is injective because
its two linear forms have nonzero determinant.
-/

open OMA.S_mo_234054 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234054.main := by
  classical
  have shape (A : StableMap 2 2) : A.n = 1 ∧ ∀ i, HasDegree (A.f i) 1 := by
    have ht := A.total
    have he := A.tree.card_edgeFinset
    rw [Fintype.card_fin] at he
    have h : ∑ _i : Fin A.n, 3 ≤ ∑ i, (A.G.degree i + 3 * A.deg i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : A.deg i = 0
      · have hs := A.stable i hi
        rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree] at hs
        omega
      · omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, A.G.sum_degrees_eq_twice_card_edges, ← Finset.mul_sum] at h
    have hn : A.n = 1 := by omega
    refine ⟨hn, fun i => ?_⟩
    have hu : (Finset.univ : Finset (Fin A.n)) = {i} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [hu, Finset.sum_singleton] at ht
    rw [← show A.deg i = 1 by omega]
    exact A.morphism i
  have hid : HasDegree id 1 := by
    refine ⟨X 0, X 1, isHomogeneous_X _ _, isHomogeneous_X _ _, ?_⟩
    intro x y h
    simpa using h
  let B : StableMap 2 2 := {
    n := 1
    G := ⊥
    tree := ⟨SimpleGraph.Connected.of_subsingleton, SimpleGraph.isAcyclic_bot⟩
    node := fun _ _ => none
    distinct := fun _ _ _ _ _ _ => Subsingleton.elim _ _
    f := fun _ => id
    deg := fun _ => 1
    morphism := fun _ => hid
    glue := fun _ _ h => False.elim h
    stable := fun _ h => by contradiction
    total := by simp }
  let b : Moduli 2 2 := Quot.mk Isomorphic B
  have uniq (z : Moduli 2 2) : z = b := by
    refine Quot.inductionOn z fun A => Quot.sound ?_
    have hn := (shape A).1
    have hs (i j : Fin A.n) : i = j := Fin.ext (by omega)
    let e : Fin A.n ≃ Fin 1 := finCongr hn
    have noedge (i j : Fin A.n) : ¬ A.G.Adj i j := fun h => h.ne (hs i j)
    refine ⟨⟨e, ?_⟩, A.f, (shape A).2, fun i j h => (noedge i j h).elim, fun _ _ => rfl⟩
    exact ⟨fun h => False.elim h, fun h => (noedge _ _ h).elim⟩
  refine ⟨2, 2, by decide, by decide, ⟨b⟩, ⟨fun x y => (uniq x).trans (uniq y).symm⟩, ?_⟩
  intro τ
  refine ⟨irreducibleComponent b, irreducibleComponent_mem_irreducibleComponents b,
    fun A _ => (shape A).1, Set.univ, isOpen_univ, ?_, ?_⟩
  · rw [Set.inter_univ]
    exact subset_closure
  intro A _ i
  refine ⟨∅, Set.finite_empty, ?_⟩
  have lin (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous 1) :
      ∃ a b : ℂ, ∀ x y : ℂ, eval ![x,y] p = a*x + b*y := by
    rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X] at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      fin_cases j
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add p q _ _ h k =>
      obtain ⟨a, b, h⟩ := h
      obtain ⟨c, d, k⟩ := k
      exact ⟨a+c, b+d, fun x y => by rw [map_add, h, k]; ring⟩
    | smul r p _ h =>
      obtain ⟨a, b, h⟩ := h
      exact ⟨r*a, r*b, fun x y => by rw [smul_eq_C_mul, map_mul, eval_C, h]; ring⟩
  obtain ⟨p,q,hp,hq,hf⟩ := (shape A).2 i
  obtain ⟨a,b₁,hp'⟩ := lin p hp
  obtain ⟨c,d,hq'⟩ := lin q hq
  simp only [hp', hq'] at hf
  have det : a*d - b₁*c ≠ 0 := by
    intro hd
    by_cases h : d ≠ 0 ∨ -c ≠ 0
    · rcases (hf d (-c) h).1 with h' | h'
      · exact h' (by linear_combination hd)
      · exact h' (by ring)
    push Not at h
    simp only [neg_eq_zero] at h
    by_cases k : b₁ ≠ 0 ∨ -a ≠ 0
    · rcases (hf b₁ (-a) k).1 with h' | h'
      · exact h' (by ring)
      · exact h' (by simp [h.1, h.2])
    push Not at k
    simp only [neg_eq_zero] at k
    have bad := (hf 1 0 (Or.inl one_ne_zero)).1
    simp [h.2, k.2] at bad
  have cross (x y u v : ℂ) (h : x ≠ 0 ∨ y ≠ 0) (k : u ≠ 0 ∨ v ≠ 0) :
      proj x y = proj u v ↔ x*v = u*y := by
    by_cases hy : y = 0
    · subst y
      simp at h
      simp [proj, h]
    by_cases hv : v = 0
    · subst v
      simp at k
      simp [proj, hy, k]
    simp [proj, hy, hv, div_eq_div_iff hy hv]
  have rep (z : Line) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ z = proj x y := by
    cases z with
    | none => exact ⟨1,0,Or.inl one_ne_zero, by simp [proj]⟩
    | some z => exact ⟨z,1,Or.inr one_ne_zero, by simp [proj]⟩
  intro z _ w _ he
  obtain ⟨x,y,h,rfl⟩ := rep z
  obtain ⟨u,v,k,rfl⟩ := rep w
  rw [(hf x y h).2, (hf u v k).2, cross _ _ _ _ (hf x y h).1 (hf u v k).1] at he
  apply (cross x y u v h k).mpr
  apply mul_left_cancel₀ det
  linear_combination he
