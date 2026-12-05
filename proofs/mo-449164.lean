import OMAStatements.S_mo_449164
import Mathlib

/-!
Minor models are monotone in the host graph and are transported by relabelings, so
obstruction is monotone and relabeling invariant. Hence admissibility (no labeled copy of a
minimal obstruction) is the same as being unobstructed: a minimal obstruction inside an
obstructed set exists by taking one of least size. The labeled count is inclusion-exclusion
over the forbidden sets (the sets containing a union U form an interval of size 2^(N-|U|)).
For the unlabeled count, the relabeling group acts on admissible sets; Burnside's lemma
reduces to counting fixed sets, which are exactly the unions of edge orbits, and are in
bijection with sets of orbits avoiding every projected forbidden set; inclusion-exclusion
over the orbits finishes.
-/

set_option maxHeartbeats 1000000 in
open Classical OMA.S_mo_449164 in
theorem OMA.solution : type_of% @OMA.S_mo_449164.main := by
  have mono : ∀ (U V : Type) (pattern : U → U → Prop) (h1 h2 : V → V → Prop),
      (∀ v w, h1 v w → h2 v w) → minorModel pattern h1 → minorModel pattern h2 := by
    rintro U V pattern h1 h2 hh ⟨b, hb1, hb2, hb3, hb4⟩
    refine ⟨b, hb1, hb2, fun i x hx y hy => Relation.ReflTransGen.mono ?_ _ _ (hb3 i x hx y hy),
      fun i j hij => ?_⟩
    · intro v w hvw
      exact ⟨hvw.1, hvw.2.1, hh v w hvw.2.2⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hb4 i j hij
      exact ⟨x, hx, y, hy, hh x y hxy⟩
  have transp : ∀ (U V : Type) (pattern : U → U → Prop) (h1 h2 : V → V → Prop) (σ : V ≃ V),
      (∀ v w, h1 v w → h2 (σ v) (σ w)) → minorModel pattern h1 → minorModel pattern h2 := by
    rintro U V pattern h1 h2 σ hh ⟨b, hb1, hb2, hb3, hb4⟩
    refine ⟨fun i => σ '' b i, fun i => (hb1 i).image σ, fun i j hij => ?_, ?_, ?_⟩
    · exact (Set.disjoint_image_iff σ.injective).2 (hb2 i j hij)
    · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact Relation.ReflTransGen.lift σ (fun v w hvw =>
        show σ v ∈ σ '' b i ∧ σ w ∈ σ '' b i ∧ h2 (σ v) (σ w) from
          ⟨Set.mem_image_of_mem σ hvw.1, Set.mem_image_of_mem σ hvw.2.1, hh v w hvw.2.2⟩)
        _ _ (hb3 i x hx y hy)
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hb4 i j hij
      exact ⟨σ x, Set.mem_image_of_mem σ hx, σ y, Set.mem_image_of_mem σ hy, hh x y hxy⟩
  have obsMono : ∀ m n (A B : Finset (Edge m n)), A ⊆ B → obstructed A → obstructed B := by
    intro m n A B hAB hA
    have hh : ∀ v w, adj A v w → adj B v w := by
      rintro (i | j) (i' | j') h
      · exact False.elim h
      · exact hAB (show (i, j') ∈ A from h)
      · exact hAB (show (i', j) ∈ A from h)
      · exact False.elim h
    unfold obstructed at hA ⊢
    exact Or.imp (mono _ _ _ _ _ hh) (mono _ _ _ _ _ hh) hA
  have obsMap : ∀ m n (g : Relabel m n) (A : Finset (Edge m n)), obstructed A →
      obstructed (A.map (rename m n g).toEmbedding) := by
    intro m n g A hA
    have hh : ∀ v w, adj A v w → adj (A.map (rename m n g).toEmbedding)
        (Equiv.sumCongr g.1 g.2 v) (Equiv.sumCongr g.1 g.2 w) := by
      rintro (i | j) (i' | j') h
      · exact False.elim h
      · exact Finset.mem_map_of_mem (rename m n g).toEmbedding (show (i, j') ∈ A from h)
      · exact Finset.mem_map_of_mem (rename m n g).toEmbedding (show (i', j) ∈ A from h)
      · exact False.elim h
    unfold obstructed at hA ⊢
    exact Or.imp (transp _ _ _ _ _ _ hh) (transp _ _ _ _ _ _ hh) hA
  have IE : ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
      ((Finset.univ.filter fun B : Finset α => ∀ A ∈ F, ¬ A ⊆ B).card : ℤ) = countSum F := by
    intro α _ _ F
    have h1 : (Finset.univ.filter fun B : Finset α => ∀ A ∈ F, ¬ A ⊆ B) =
        F.inf (fun A => (Finset.univ.filter fun B : Finset α => A ⊆ B)ᶜ) := by
      ext B
      simp [Finset.mem_inf]
    rw [h1, Finset.inclusion_exclusion_card_inf_compl]
    unfold countSum
    refine Finset.sum_congr rfl fun T _ => ?_
    have h2 : T.inf (fun A => Finset.univ.filter fun B : Finset α => A ⊆ B) =
        Finset.Icc (T.biUnion id) Finset.univ := by
      ext B
      simp [Finset.mem_inf]
    rw [h2, Finset.card_Icc_finset (Finset.subset_univ _), Finset.card_univ]
    push_cast
    congr
    exact Subsingleton.elim _ _
  intro m n
  have hone : ∀ C : Finset (Edge m n), C.map (rename m n 1).toEmbedding = C := by
    intro C
    rw [map_one]
    exact Finset.map_refl
  have hmul : ∀ (g h : Relabel m n) (C : Finset (Edge m n)),
      (C.map (rename m n g).toEmbedding).map (rename m n h).toEmbedding =
        C.map (rename m n (h * g)).toEmbedding := by
    intro g h C
    rw [Finset.map_map, map_mul]
    rfl
  have part1 : ∀ B : Finset (Edge m n), admissible B ↔ ¬ obstructed B := by
    intro B
    constructor
    · intro hB hob
      obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (B.powerset.filter fun A => obstructed A)
        Finset.card ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset_self B, hob⟩⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      refine hB A (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, A,
        And.intro hA.2 (fun C hC hCob => ?_), (hone A).symm⟩) hA.1
      have := hmin C (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hC.subset.trans hA.1), hCob⟩)
      exact absurd this (not_le.2 (Finset.card_lt_card hC))
    · intro hB A hA hAB
      obtain ⟨g, A0, ⟨hA0, -⟩, rfl⟩ := (Finset.mem_filter.1 hA).2
      exact hB (obsMono m n _ _ hAB (obsMap m n g A0 hA0))
  have part2 : ((Finset.univ.filter fun B : Finset (Edge m n) => ¬ obstructed B).card : ℤ) =
      countSum (forbidden m n) := by
    rw [← IE (Edge m n) (forbidden m n), Nat.cast_inj]
    refine Finset.card_equiv (Equiv.refl _) fun B => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply]
    exact (part1 B).symm
  have hadm : ∀ (g : Relabel m n) (C : Finset (Edge m n)), admissible C →
      admissible (C.map (rename m n g).toEmbedding) := by
    intro g C hC
    rw [part1] at hC
    rw [part1]
    intro hob
    apply hC
    have := obsMap m n g⁻¹ _ hob
    rwa [hmul, inv_mul_cancel, hone] at this
  let _ : MulAction (Relabel m n) {B : Finset (Edge m n) // admissible B} :=
    { smul := fun g B => ⟨B.1.map (rename m n g).toEmbedding, hadm g B.1 B.2⟩
      one_smul := fun B => Subtype.ext (hone B.1)
      mul_smul := fun g h B => Subtype.ext (hmul h g B.1).symm }
  refine ⟨part1, part2, MulAction.orbitRel (Relabel m n) {B : Finset (Edge m n) // admissible B},
    fun B C => exists_congr fun g => Subtype.ext_iff, ?_⟩
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Relabel m n)
    {B : Finset (Edge m n) // admissible B}
  have hG : Fintype.card (Relabel m n) = Nat.factorial m * Nat.factorial n := by
    simp [Fintype.card_prod, Fintype.card_perm]
  rw [Nat.card_eq_fintype_card, ← hG, ← Nat.cast_mul, ← hB]
  push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  let f := rename m n g
  let q : Edge m n → EdgeOrbit g := Quotient.mk _
  have hq : ∀ e, q (f e) = q e := by
    intro e
    have h : Equiv.Perm.SameCycle f (f e) e :=
      Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl f e)
    exact Quotient.sound h
  have hpre : ∀ (U : Finset (EdgeOrbit g)) (A : Finset (Edge m n)),
      A ⊆ Finset.univ.filter (fun e => q e ∈ U) ↔ ∀ x ∈ A, q x ∈ U := by
    intro U A
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hadmpre : ∀ U : Finset (EdgeOrbit g), (∀ P ∈ projected g, ¬ P ⊆ U) →
      admissible (Finset.univ.filter (fun e => q e ∈ U)) := by
    intro U hU A hA hsub
    refine hU _ (Finset.mem_image_of_mem _ hA) ?_
    rw [Finset.image_subset_iff]
    exact (hpre U A).1 hsub
  have hfixpre : ∀ U : Finset (EdgeOrbit g),
      (Finset.univ.filter (fun e => q e ∈ U)).map f.toEmbedding =
        Finset.univ.filter (fun e => q e ∈ U) := by
    intro U
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Equiv.coe_toEmbedding, hq]
      exact ha
    · exact (Finset.card_map _).ge
  have hinv : ∀ B : Finset (Edge m n), B.map f.toEmbedding = B →
      Finset.univ.filter (fun e => q e ∈ B.image q) = B := by
    intro B hB
    have hfw : ∀ x ∈ B, f x ∈ B := by
      intro x hx
      rw [← hB]
      exact Finset.mem_map_of_mem f.toEmbedding hx
    have hpow : ∀ (k : ℕ) x, x ∈ B → (f ^ k) x ∈ B := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hfw _ (ih x hx)
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨e', he', hqe⟩
      obtain ⟨k, hk⟩ := (Quotient.exact hqe : Equiv.Perm.SameCycle f e' e).exists_nat_pow_eq
      rw [← hk]
      exact hpow k e' he'
    · intro he
      exact ⟨e, he, rfl⟩
  have hfixB : ∀ B : {B : Finset (Edge m n) // admissible B},
      B ∈ (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g).toFinset →
        B.1.map f.toEmbedding = B.1 := by
    intro B hB
    rw [Set.mem_toFinset, MulAction.mem_fixedBy] at hB
    exact congrArg Subtype.val hB
  rw [← Set.toFinset_card, ← IE (EdgeOrbit g) (projected g), Nat.cast_inj]
  refine Finset.card_bij' (fun B _ => B.1.image q)
    (fun U hU => (⟨Finset.univ.filter (fun e => q e ∈ U), hadmpre U (Finset.mem_filter.1 hU).2⟩ :
      {B : Finset (Edge m n) // admissible B})) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun P hP hsub => ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hP
    apply B.2 A hA
    rw [← hinv B.1 (hfixB B hB), hpre]
    exact Finset.image_subset_iff.1 hsub
  · intro U _
    rw [Set.mem_toFinset, MulAction.mem_fixedBy]
    exact Subtype.ext (hfixpre U)
  · intro B hB
    exact Subtype.ext (hinv B.1 (hfixB B hB))
  · intro U _
    ext o
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro ho
      obtain ⟨e, rfl⟩ := Quotient.exists_rep o
      exact ⟨e, ho, rfl⟩
