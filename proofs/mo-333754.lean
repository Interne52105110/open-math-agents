import OMAStatements.S_mo_333754
import Mathlib

/-!
Disproof. Take X the nerve of the poset Fin 3 (a quasi-category), x its vertex 0, and the edge
given by the 2-simplex σ = id with flag {0,⊤} ⊆ {0,1,2,⊤}. Every path carries the pair of images
(low set, high set) of its flags in Option (Vertex X), with union for composites; this pair is
invariant under all the relations. A marked edge g ∘ coneEdge f has a low set containing the
source of f, which forces vertex f 0 to have rank 0; then g is a path from rank 0 to rank 0,
whose high set only has rank 0 vertices, so the vertices 1 and 2 of σ would both be vertex f 1.
-/

open CategoryTheory Opposite OMA.S_mo_333754 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333754.main) := by
  intro hmain
  obtain ⟨inv, hid, hcell, hcomp⟩ : ∃ inv : ∀ a b : Option (Vertex (nerve (Fin 3))),
      OMA.S_mo_333754.Path (nerve (Fin 3)) a b →
        Set (Option (Vertex (nerve (Fin 3)))) × Set (Option (Vertex (nerve (Fin 3)))),
      (∀ a, inv a a (OMA.S_mo_333754.Path.id a) = ({a}, {a})) ∧
      (∀ (n : ℕ) (s : Simplex (nerve (Fin 3)) n) (i j : ConeIndex n)
        (F : OMA.S_mo_333754.Flag (ConeIndex n)) (h : F.Between i j)
        (a b : Option (Vertex (nerve (Fin 3)))) (ha : label s i = a) (hb : label s j = b),
        inv a b (OMA.S_mo_333754.Path.cell s i j F h ha hb) =
          (label s '' F.low, label s '' F.high)) ∧
      (∀ (a b c : Option (Vertex (nerve (Fin 3))))
        (p : OMA.S_mo_333754.Path (nerve (Fin 3)) a b)
        (q : OMA.S_mo_333754.Path (nerve (Fin 3)) b c),
        inv a c (OMA.S_mo_333754.Path.comp p q) =
          ((inv a b p).1 ∪ (inv b c q).1, (inv a b p).2 ∪ (inv b c q).2)) :=
    ⟨fun _ _ p => by
      induction p with
      | id a => exact ({a}, {a})
      | @cell _ s _ _ F _ _ _ _ _ => exact (label s '' F.low, label s '' F.high)
      | @comp _ _ _ _ _ r1 r2 => exact (r1.1 ∪ r2.1, r1.2 ∪ r2.2),
     fun _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hend : ∀ (a b : Option (Vertex (nerve (Fin 3))))
      (p : OMA.S_mo_333754.Path (nerve (Fin 3)) a b),
      a ∈ (inv a b p).1 ∧ b ∈ (inv a b p).1 ∧ (inv a b p).1 ⊆ (inv a b p).2 := by
    intro a b p
    induction p with
    | id a => rw [hid]; exact ⟨Set.mem_singleton a, Set.mem_singleton a, subset_rfl⟩
    | @cell _ s i j _ h _ _ ha hb =>
      rw [hcell]; exact ⟨⟨i, h.1, ha⟩, ⟨j, h.2.1, hb⟩, Set.image_mono h.2.2.1⟩
    | @comp _ _ _ _ _ ihp ihq =>
      rw [hcomp]
      exact ⟨Or.inl ihp.1, Or.inr ihq.2.1, Set.union_subset_union ihp.2.2 ihq.2.2⟩
  have hlab : ∀ (m n : ℕ) (s : Simplex (nerve (Fin 3)) n)
      (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (c : ConeIndex m),
      label ((nerve (Fin 3)).map θ.op s) c = label s (extend θ c) := by
    intro m n s θ c
    induction c using WithTop.recTopCoe with
    | top => rfl
    | coe k =>
      have hv : vertex ((nerve (Fin 3)).map θ.op s) k = vertex s (θ.toOrderHom k) := by
        unfold vertex
        exact ((nerve (Fin 3)).map_comp_apply θ.op _ s).symm
      exact congrArg some hv
  have hinv : ∀ (a b : Option (Vertex (nerve (Fin 3))))
      (p q : OMA.S_mo_333754.Path (nerve (Fin 3)) a b),
      OMA.S_mo_333754.PathRel (nerve (Fin 3)) p q → inv a b p = inv a b q := by
    intro a b p q h
    induction h with
    | refl => rfl
    | @comp _ _ _ _ _ _ _ _ _ ih1 ih2 => rw [hcomp, hcomp, ih1, ih2]
    | @id_comp _ _ p =>
      obtain ⟨h1, -, h3⟩ := hend _ _ p
      rw [hcomp, hid]
      exact Prod.ext (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h1))
        (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (h3 h1)))
    | @comp_id _ _ p =>
      obtain ⟨-, h2, h3⟩ := hend _ _ p
      rw [hcomp, hid]
      exact Prod.ext (Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h2))
        (Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h3 h2)))
    | assoc =>
      rw [hcomp, hcomp, hcomp, hcomp]
      exact Prod.ext (Set.union_assoc _ _ _) (Set.union_assoc _ _ _)
    | cell_id =>
      rw [hcell, hid]
      exact Prod.ext Set.image_singleton Set.image_singleton
    | cell_comp =>
      rw [hcomp, hcell, hcell, hcell]
      exact Prod.ext (Set.image_union _ _ _).symm (Set.image_union _ _ _).symm
    | @restrict _ _ s θ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hcell, hcell]
      have hfun : label ((nerve (Fin 3)).map θ.op s) = label s ∘ extend θ :=
        funext (hlab _ _ s θ)
      rw [hfun]
      exact Prod.ext (Set.image_comp _ _ _) (Set.image_comp _ _ _)
  obtain ⟨rk, hrk_none, hrk_some⟩ : ∃ rk : Option (Vertex (nerve (Fin 3))) → ℕ,
      rk none = 3 ∧ ∀ v, rk (some v) = (nerveEquiv (C := Fin 3) v).val :=
    ⟨fun o => Option.elim o 3 (fun v => (nerveEquiv (C := Fin 3) v).val), rfl, fun _ => rfl⟩
  have hle3 : ∀ o, rk o ≤ 3 := by
    intro o
    cases o with
    | none => exact hrk_none.le
    | some v => rw [hrk_some]; exact (nerveEquiv (C := Fin 3) v).isLt.le
  have hmono : ∀ (n : ℕ) (s : Simplex (nerve (Fin 3)) n) (c c' : ConeIndex n), c ≤ c' →
      rk (label s c) ≤ rk (label s c') := by
    intro n s c c' hcc
    induction c' using WithTop.recTopCoe with
    | top =>
      show rk (label s c) ≤ rk none
      rw [hrk_none]
      exact hle3 _
    | coe k' =>
      induction c using WithTop.recTopCoe with
      | top => exact absurd hcc (WithTop.not_top_le_coe k')
      | coe k =>
        show rk (some (vertex s k)) ≤ rk (some (vertex s k'))
        rw [hrk_some, hrk_some]
        exact leOfHom ((s : ComposableArrows (Fin 3) n).map (homOfLE (WithTop.coe_le_coe.mp hcc)))
  have hP : ∀ (a b : Option (Vertex (nerve (Fin 3))))
      (p : OMA.S_mo_333754.Path (nerve (Fin 3)) a b),
      rk a ≤ rk b ∧ ∀ z ∈ (inv a b p).2, rk a ≤ rk z ∧ rk z ≤ rk b := by
    intro a b p
    induction p with
    | id a =>
      rw [hid]
      refine ⟨le_rfl, fun z hz => ?_⟩
      obtain rfl : z = a := hz
      exact ⟨le_rfl, le_rfl⟩
    | @cell n s i j _ h _ _ ha hb =>
      rw [hcell]
      subst ha hb
      refine ⟨hmono n s i j (h.2.2.2 (h.2.2.1 h.2.1)).1, ?_⟩
      rintro z ⟨c, hc, rfl⟩
      exact ⟨hmono n s i c (h.2.2.2 hc).1, hmono n s c j (h.2.2.2 hc).2⟩
    | @comp _ _ _ _ _ ihp ihq =>
      rw [hcomp]
      refine ⟨ihp.1.trans ihq.1, ?_⟩
      rintro z (hz | hz)
      · exact ⟨(ihp.2 z hz).1, (ihp.2 z hz).2.trans ihq.1⟩
      · exact ⟨ihp.1.trans (ihq.2 z hz).1, (ihq.2 z hz).2⟩
  let σ : Simplex (nerve (Fin 3)) 2 := (𝟭 (Fin 3) : Fin (2 + 1) ⥤ Fin 3)
  have hσ : ∀ k : Fin (2 + 1), rk (label σ (k : ConeIndex 2)) = k.val := fun k =>
    (hrk_some (vertex σ k)).trans (rfl : (nerveEquiv (C := Fin 3) (vertex σ k)).val = k.val)
  have hF0 : (⟨{((0 : Fin (2 + 1)) : ConeIndex 2), ⊤},
      {((0 : Fin (2 + 1)) : ConeIndex 2), ((1 : Fin (2 + 1)) : ConeIndex 2),
        ((2 : Fin (2 + 1)) : ConeIndex 2), ⊤}⟩ :
        OMA.S_mo_333754.Flag (ConeIndex 2)).Between ((0 : Fin (2 + 1)) : ConeIndex 2) ⊤ := by
    refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩
    · rintro z (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, le_top⟩
      · exact ⟨WithTop.coe_le_coe.mpr (by decide), le_top⟩
      · exact ⟨WithTop.coe_le_coe.mpr (by decide), le_top⟩
      · exact ⟨le_top, le_rfl⟩
  obtain ⟨f, g, hfg⟩ := hmain (nerve (Fin 3)) inferInstance (vertex σ 0)
    (Quot.mk _ (OMA.S_mo_333754.Path.cell σ ((0 : Fin (2 + 1)) : ConeIndex 2) ⊤ _ hF0 rfl rfl))
  have h2 : inv (some (vertex σ 0)) none
      (OMA.S_mo_333754.Path.cell σ ((0 : Fin (2 + 1)) : ConeIndex 2) ⊤ _ hF0 rfl rfl) =
      inv (some (vertex σ 0)) none (OMA.S_mo_333754.Path.comp g (coneEdge f)) :=
    congrArg (Quot.lift (inv _ _) (hinv _ _)) hfg
  have hce : inv _ _ (coneEdge f) = (label f '' coneEdgeFlag.low, label f '' coneEdgeFlag.high) :=
    hcell _ _ _ _ _ _ _ _ _ _
  rw [hcomp, hce] at h2
  obtain ⟨hL, hH⟩ := Prod.mk.inj ((hcell _ _ _ _ _ _ _ _ _ _).symm.trans h2)
  have hg := hP _ _ g
  have hmem := (Set.ext_iff.mp hL (some (vertex f 0))).mpr
    (Or.inr ⟨((0 : Fin (1 + 1)) : ConeIndex 1), Or.inl rfl, rfl⟩)
  obtain ⟨c, hc, hceq⟩ := hmem
  rcases hc with rfl | rfl
  · have hr0 : rk (some (vertex f 0)) = 0 := by
      rw [← hceq]
      exact hσ 0
    have hk : ∀ k : Fin (2 + 1), 1 ≤ k.val →
        label σ (k : ConeIndex 2) ∈ (inv _ _ g).2 ∪ label f '' coneEdgeFlag.high →
        label σ (k : ConeIndex 2) = label f ((1 : Fin (1 + 1)) : ConeIndex 1) := by
      intro k hk1 hm
      rcases hm with hz | ⟨c, hc, hceq'⟩
      · have hle := (hg.2 _ hz).2
        rw [hr0, hσ] at hle
        omega
      · rcases hc with rfl | rfl | rfl
        · have h0 : rk (label σ (k : ConeIndex 2)) = 0 := by
            rw [← hceq']
            exact hr0
          rw [hσ] at h0
          omega
        · exact hceq'.symm
        · exact absurd hceq'.symm (Option.some_ne_none _)
    have e1 := hk 1 (by decide) ((Set.ext_iff.mp hH _).mp
      ⟨((1 : Fin (2 + 1)) : ConeIndex 2), Or.inr (Or.inl rfl), rfl⟩)
    have e2 := hk 2 (by decide) ((Set.ext_iff.mp hH _).mp
      ⟨((2 : Fin (2 + 1)) : ConeIndex 2), Or.inr (Or.inr (Or.inl rfl)), rfl⟩)
    have h12 : rk (label σ ((1 : Fin (2 + 1)) : ConeIndex 2)) =
        rk (label σ ((2 : Fin (2 + 1)) : ConeIndex 2)) := by
      rw [e1, e2]
    rw [hσ, hσ] at h12
    exact absurd h12 (by decide)
  · exact Option.some_ne_none _ hceq.symm
