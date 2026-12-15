import OMAStatements.S_mo_467747
import Mathlib

/-!
A finite list of proposed lifts can be avoided by diagonalization.
Binary subset covers decide membership, and pullbacks give intersections.
A proper pushforward to an ultrafilter is already the whole ultrafilter.
-/

open OMA.S_mo_467747 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_467747.main := by
  classical
  have emptyPoint (obj : ∀ {I : Type}, Filter I → Type)
      (map : ∀ {I J : Type} {F : Filter I} {G : Filter J}, BlassHom F G → obj F → obj G)
      (hp : IsBlassPoint obj map) {I : Type} (F : Filter I) (h : ∅ ∈ F) (x : obj F) :
      False := by
    let fs : ∀ _ : Fin 0, BlassHom F F := fun _ => blassId F
    obtain ⟨k, _⟩ := hp.2.2.2 (I := fun _ => I) (F := fun _ => F) fs
      ((empty_mem_iff_bot.mp h).le.trans bot_le) x
    exact Fin.elim0 k
  constructor
  · intro U F hp
    have ne : ∅ ∉ F := by
      intro h
      exact emptyPoint _ _ hp F h (blassId F)
    let X := Set (ℕ × U)
    let d (s : Finset (U → X)) : X :=
      {p | ∃ f : s, (s.equivFin f).val = p.1 ∧ p ∉ f.val p.2}
    let G := Filter.map d atTop
    let g : BlassHom G (⊤ : Filter PUnit) :=
      Quotient.mk _ ⟨fun _ => PUnit.unit, tendsto_top⟩
    have hc : IsBlassCover (⊤ : Filter PUnit) (fun _ : Fin 1 => g) := by
      apply le_trans _ (le_iSup (fun _ : Fin 1 => blassMapFilter g) 0)
      intro a ha
      change {i : X | PUnit.unit ∈ a} ∈ G at ha
      obtain ⟨_, hx⟩ := Filter.nonempty_of_mem ha
      exact mem_top.mpr (Set.eq_univ_of_forall fun z => by cases z; exact hx)
    obtain ⟨_, y, _⟩ := hp.2.2.2 (fun _ : Fin 1 => g) hc
      (Quotient.mk _ ⟨fun _ => PUnit.unit, tendsto_top⟩)
    obtain ⟨⟨f, hf⟩, _⟩ := Quotient.exists_rep y
    have hm : (Set.range f)ᶜ ∈ G := by
      apply mem_map.mpr
      refine mem_atTop_sets.mpr ⟨{f}, fun s hs => ?_⟩
      change d s ∉ Set.range f
      rintro ⟨u, hu⟩
      let a : s := ⟨f, hs (Finset.mem_singleton_self f)⟩
      let p := ((s.equivFin a).val, u)
      have e : p ∈ d s ↔ p ∉ f u := by
        constructor
        · rintro ⟨b, hb, h⟩
          have : b = a := s.equivFin.injective (Fin.ext hb)
          subst b
          exact h
        · exact fun h => ⟨a, rfl, h⟩
      rw [hu] at e
      exact not_iff_self e.symm
    exact ne (mem_of_superset (hf hm) fun u h => (h ⟨u, rfl⟩).elim)
  constructor
  · intro U F
    constructor
    · rintro ⟨he, h⟩
      have ne : ∅ ∉ F := by
        intro hh
        exact he.false (Quotient.mk _ ⟨fun _ => PUnit.unit, by
          rw [empty_mem_iff_bot.mp hh]; simp⟩)
      have aux (A : Set U) (l : BlassHom F (F.comap (Subtype.val : A → U)))
          (hl : blassComp (blassIncl F A) l = blassId F) : A ∈ F := by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep l
        have eq : (fun i => (a.val i).val) =ᶠ[F] id := Quotient.exact hl
        exact mem_of_superset eq fun i hi => (show (a.val i).val = i from hi) ▸ (a.val i).property
      refine ⟨Ultrafilter.ofComplNotMemIff F (fun A => ⟨fun hn => ?_, fun ha hb => ?_⟩), rfl⟩
      · rcases h U F A (blassId F) with ⟨l, hl⟩ | ⟨l, hl⟩
        · exact aux A l hl
        · exact (hn (aux _ l hl)).elim
      · exact ne (by simpa using inter_mem ha hb)
    · rintro ⟨u, rfl⟩
      constructor
      · constructor
        intro y
        obtain ⟨a, _⟩ := Quotient.exists_rep y
        exact u.empty_notMem (a.property (show (∅ : Set PUnit) ∈ (⊥ : Filter PUnit) by simp))
      intro I G A y
      obtain ⟨a, rfl⟩ := Quotient.exists_rep y
      have lift (B : Set I) (hb : a.val ⁻¹' B ∈ u) :
          ∃ l : BlassHom (u : Filter U) (G.comap (Subtype.val : B → I)),
            blassComp (blassIncl G B) l = Quotient.mk (BlassSetoid _ _) a := by
        obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hb
        let f (j : U) : B := if hj : a.val j ∈ B then ⟨_, hj⟩ else ⟨a.val i, hi⟩
        have eq : (Subtype.val ∘ f) =ᶠ[(u : Filter U)] a.val := by
          exact mem_of_superset (show a.val ⁻¹' B ∈ (u : Filter U) from hb)
            fun j hj => by change (f j).val = _; simp [f, show a.val j ∈ B from hj]
        refine ⟨Quotient.mk _ ⟨f, ?_⟩, Quotient.sound eq⟩
        rintro s ⟨t, ht, hts⟩
        exact mem_of_superset ((a.property.congr' eq.symm) ht) fun j hj => hts hj
      exact (u.mem_or_compl_mem (a.val ⁻¹' A)).imp (lift A) (lift Aᶜ)
  constructor
  · intro J u
    have single (I : Type) (F : Filter I) (hne : F.NeBot) (g : BlassHom F (u : Filter J)) :
        IsBlassCover (u : Filter J) (fun _ : Fin 1 => g) := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep g
      apply le_trans _ (le_iSup (fun _ : Fin 1 => Filter.map a.val F) 0)
      exact le_of_eq (u.unique a.property).symm
    refine ⟨single, ?_⟩
    intro m I F fs hc
    suffices ∃ k, (F k).NeBot by
      obtain ⟨k, hk⟩ := this
      exact ⟨k, hk, single _ _ hk _⟩
    by_contra! h
    apply u.empty_notMem
    apply hc
    apply mem_iSup.mpr
    intro k
    obtain ⟨a, ha⟩ := Quotient.exists_rep (fs k)
    rw [← ha]
    change a.val ⁻¹' ∅ ∈ F k
    exact mem_of_superset (empty_mem_iff_bot.mpr (h k)) (Set.empty_subset _)
  intro obj map hp I F x
  let P (A : Set I) := ∃ y, map (blassIncl F A) y = x
  have large (A : Set I) (ha : A ∈ F) : P A := by
    have hc : IsBlassCover F (fun _ : Fin 1 => blassIncl F A) := by
      apply le_trans _ (le_iSup (fun _ : Fin 1 => blassMapFilter (blassIncl F A)) 0)
      exact (map_comap_of_mem (m := (Subtype.val : A → I)) (f := F) (by simpa using ha)).ge
    obtain ⟨_, y, hy⟩ := hp.2.2.2 _ hc x
    exact ⟨y, hy⟩
  have both (A B : Set I) : P A → P B → P (A ∩ B) := hp.2.2.1 A B x
  have no : ¬ P ∅ := by
    rintro ⟨y, _⟩
    exact emptyPoint obj map hp _ (by simp; exact ⟨_, univ_mem⟩) y
  have em (A : Set I) : P A ∨ P Aᶜ := by
    let B : Fin 2 → Set I := ![A, Aᶜ]
    let fs := fun k => blassIncl F (B k)
    have hc : IsBlassCover F fs := by
      intro s hs
      have hx (k : Fin 2) : ∃ t ∈ F, ∀ i ∈ t, i ∈ B k → i ∈ s := by
        obtain ⟨t, ht, h⟩ := mem_comap.mp (mem_map.mp (mem_iSup.mp hs k :
          s ∈ Filter.map (Subtype.val : B k → I) (F.comap Subtype.val)))
        exact ⟨t, ht, fun i hi hb => h (show (⟨i,hb⟩ : B k) ∈ Subtype.val ⁻¹' t from hi)⟩
      obtain ⟨t, ht, h⟩ := hx 0
      obtain ⟨v, hv, g⟩ := hx 1
      exact mem_of_superset (inter_mem ht hv) fun i hi =>
        (Classical.em (i ∈ A)).elim (h i hi.1) (g i hi.2)
    obtain ⟨k, y, hy⟩ := hp.2.2.2 fs hc x
    fin_cases k
    · exact .inl ⟨y, hy⟩
    · exact .inr ⟨y, hy⟩
  have iffP (A : Set I) : ¬ P Aᶜ ↔ P A :=
    ⟨(em A).resolve_right, fun h g => no (by simpa using both A Aᶜ h g)⟩
  let G : Filter I :=
    { sets := {A | P A}
      univ_sets := large _ univ_mem
      sets_of_superset := fun {A B} h hab => (iffP B).mp fun g =>
        no (by
          have e : A ∩ Bᶜ = ∅ := Set.eq_empty_of_forall_notMem fun _ hi => hi.2 (hab hi.1)
          rw [← e]
          exact both A Bᶜ h g)
      inter_sets := fun {A B} => both A B }
  exact ⟨Ultrafilter.ofComplNotMemIff G iffP, fun {A} => large A, fun _ => Iff.rfl⟩
