import OMAStatements.S_mo_435707
import Mathlib

/-!
If a closed path `p` of positive length exists, the iterates `p, p ∘ p, ...` are infinitely many
distinct paths, so the basis of the path space is infinite.  If no such path exists, the vertex
list of every path has no repeated vertex (a repetition splits off a closed path of positive
length), and since arrows are unique between two vertices a path is determined by its vertex
list; the vertex lists have length at most `|V|`, so there are finitely many paths.
The two orientations of the square are then handled by this criterion (the general argument is
repeated once for quivers in `Type`), and the undirected comparison is a finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435707.main := by
  have gen0 : ∀ (V : Type) [Finite V] [Quiver.{0} V] [∀ a b : V, Subsingleton (a ⟶ b)],
      FiniteDimensional ℂ (OMA.S_mo_435707.PathSpace V) ↔
        ∀ (a : V) (p : Quiver.Path a a), p.length = 0 := by
    intro V _ _ _
    constructor
    · intro hfd a p
      by_contra hp
      have hfin : Finite (Σ a b : V, Quiver.Path a b) :=
        Module.Finite.finite_basis
          (Finsupp.basisSingleOne (R := ℂ) (ι := Σ a b : V, Quiver.Path a b))
      obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → Quiver.Path a a, f 0 = Quiver.Path.nil ∧
          ∀ k, f (k + 1) = (f k).comp p :=
        ⟨fun k => Nat.rec (motive := fun _ => Quiver.Path a a) Quiver.Path.nil
          (fun _ q => q.comp p) k, rfl, fun _ => rfl⟩
      have hlen : ∀ k, (f k).length = k * p.length := by
        intro k
        induction k with
        | zero => rw [hf0, Quiver.Path.length_nil, zero_mul]
        | succ k ih => rw [hfs, Quiver.Path.length_comp, ih, add_mul, one_mul]
      have hinj : Function.Injective
          (fun k : ℕ => (⟨a, a, f k⟩ : Σ a b : V, Quiver.Path a b)) := by
        intro k l h
        have h2 := congrArg (fun s : (Σ a b : V, Quiver.Path a b) => s.2.2.length) h
        simp only [hlen] at h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) h2
      exact not_finite_iff_infinite.2 (Infinite.of_injective _ hinj) hfin
    · intro hcyc
      have hnodup : ∀ (a b : V) (p : Quiver.Path a b), p.vertices.Nodup := by
        intro a b p
        induction p with
        | nil => exact List.nodup_singleton a
        | @cons b c p' e ih =>
          rw [Quiver.Path.vertices_cons]
          refine List.Nodup.concat ?_ ih
          intro hc
          obtain ⟨_, p2, _⟩ := p'.exists_eq_comp_of_mem_vertices hc
          have h := hcyc c (p2.cons e)
          rw [Quiver.Path.length_cons] at h
          exact Nat.succ_ne_zero _ h
      have hinj : ∀ (a b : V) (p : Quiver.Path a b) (a' b' : V) (q : Quiver.Path a' b'),
          p.vertices = q.vertices →
            (⟨a, b, p⟩ : Σ a b : V, Quiver.Path a b) = ⟨a', b', q⟩ := by
        intro a b p
        induction p with
        | nil =>
          intro a' b' q h
          cases q with
          | nil =>
            rw [Quiver.Path.vertices_nil, Quiver.Path.vertices_nil] at h
            obtain rfl := (List.cons.inj h).1
            rfl
          | cons q' e' =>
            have h2 := congrArg List.length h
            rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length, Quiver.Path.length_nil,
              Quiver.Path.length_cons] at h2
            omega
        | @cons b c p' e ih =>
          intro a' b' q h
          cases q with
          | nil =>
            have h2 := congrArg List.length h
            rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length, Quiver.Path.length_nil,
              Quiver.Path.length_cons] at h2
            omega
          | @cons b'' c' q' e' =>
            rw [Quiver.Path.vertices_cons, Quiver.Path.vertices_cons, List.concat_eq_append,
              List.concat_eq_append] at h
            obtain ⟨h1, h2⟩ := List.append_inj' h rfl
            obtain rfl := (List.cons.inj h2).1
            obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (ih a' b'' q' h1)
            obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h3)
            obtain rfl := eq_of_heq h4
            rw [Subsingleton.elim e e']
      have hfin : Finite (Σ a b : V, Quiver.Path a b) := by
        have : Finite {l : List V | l.length ≤ Nat.card V} :=
          (List.finite_length_le V (Nat.card V)).to_subtype
        exact Finite.of_injective
          (fun s : (Σ a b : V, Quiver.Path a b) =>
            (⟨s.2.2.vertices, (hnodup _ _ s.2.2).length_le_natCard⟩ :
              {l : List V | l.length ≤ Nat.card V}))
          (fun s t h => by
            obtain ⟨a, b, p⟩ := s
            obtain ⟨a', b', q⟩ := t
            exact hinj a b p a' b' q (congrArg Subtype.val h))
      exact inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ _
    constructor
    · intro hfd a p
      by_contra hp
      have hfin : Finite (Σ a b : V, Quiver.Path a b) :=
        Module.Finite.finite_basis
          (Finsupp.basisSingleOne (R := ℂ) (ι := Σ a b : V, Quiver.Path a b))
      obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → Quiver.Path a a, f 0 = Quiver.Path.nil ∧
          ∀ k, f (k + 1) = (f k).comp p :=
        ⟨fun k => Nat.rec (motive := fun _ => Quiver.Path a a) Quiver.Path.nil
          (fun _ q => q.comp p) k, rfl, fun _ => rfl⟩
      have hlen : ∀ k, (f k).length = k * p.length := by
        intro k
        induction k with
        | zero => rw [hf0, Quiver.Path.length_nil, zero_mul]
        | succ k ih => rw [hfs, Quiver.Path.length_comp, ih, add_mul, one_mul]
      have hinj : Function.Injective
          (fun k : ℕ => (⟨a, a, f k⟩ : Σ a b : V, Quiver.Path a b)) := by
        intro k l h
        have h2 := congrArg (fun s : (Σ a b : V, Quiver.Path a b) => s.2.2.length) h
        simp only [hlen] at h2
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) h2
      exact not_finite_iff_infinite.2 (Infinite.of_injective _ hinj) hfin
    · intro hcyc
      have hnodup : ∀ (a b : V) (p : Quiver.Path a b), p.vertices.Nodup := by
        intro a b p
        induction p with
        | nil => exact List.nodup_singleton a
        | @cons b c p' e ih =>
          rw [Quiver.Path.vertices_cons]
          refine List.Nodup.concat ?_ ih
          intro hc
          obtain ⟨_, p2, _⟩ := p'.exists_eq_comp_of_mem_vertices hc
          have h := hcyc c (p2.cons e)
          rw [Quiver.Path.length_cons] at h
          exact Nat.succ_ne_zero _ h
      have hinj : ∀ (a b : V) (p : Quiver.Path a b) (a' b' : V) (q : Quiver.Path a' b'),
          p.vertices = q.vertices →
            (⟨a, b, p⟩ : Σ a b : V, Quiver.Path a b) = ⟨a', b', q⟩ := by
        intro a b p
        induction p with
        | nil =>
          intro a' b' q h
          cases q with
          | nil =>
            rw [Quiver.Path.vertices_nil, Quiver.Path.vertices_nil] at h
            obtain rfl := (List.cons.inj h).1
            rfl
          | cons q' e' =>
            have h2 := congrArg List.length h
            rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length, Quiver.Path.length_nil,
              Quiver.Path.length_cons] at h2
            omega
        | @cons b c p' e ih =>
          intro a' b' q h
          cases q with
          | nil =>
            have h2 := congrArg List.length h
            rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length, Quiver.Path.length_nil,
              Quiver.Path.length_cons] at h2
            omega
          | @cons b'' c' q' e' =>
            rw [Quiver.Path.vertices_cons, Quiver.Path.vertices_cons, List.concat_eq_append,
              List.concat_eq_append] at h
            obtain ⟨h1, h2⟩ := List.append_inj' h rfl
            obtain rfl := (List.cons.inj h2).1
            obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (ih a' b'' q' h1)
            obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h3)
            obtain rfl := eq_of_heq h4
            rw [Subsingleton.elim e e']
      have hfin : Finite (Σ a b : V, Quiver.Path a b) := by
        have : Finite {l : List V | l.length ≤ Nat.card V} :=
          (List.finite_length_le V (Nat.card V)).to_subtype
        exact Finite.of_injective
          (fun s : (Σ a b : V, Quiver.Path a b) =>
            (⟨s.2.2.vertices, (hnodup _ _ s.2.2).length_le_natCard⟩ :
              {l : List V | l.length ≤ Nat.card V}))
          (fun s t h => by
            obtain ⟨a, b, p⟩ := s
            obtain ⟨a', b', q⟩ := t
            exact hinj a b p a' b' q (congrArg Subtype.val h))
      exact inferInstance
  · have key : ∀ P : Prop, Nonempty (PLift P) ↔ P :=
      fun _ => ⟨fun ⟨⟨h⟩⟩ => h, fun h => ⟨⟨h⟩⟩⟩
    intro x y
    show (Nonempty (PLift (x + 1 = y)) ∨ Nonempty (PLift (y + 1 = x))) ↔
      (Nonempty (PLift (x < y ∧ (x + 1 = y ∨ y + 1 = x))) ∨
        Nonempty (PLift (y < x ∧ (y + 1 = x ∨ x + 1 = y))))
    rw [key, key, key, key]
    revert x y
    decide
  · intro hfd
    have hsub : ∀ a b : Fin 4,
        Subsingleton (@Quiver.Hom (Fin 4) OMA.S_mo_435707.cyclicSquare a b) :=
      fun _ _ => Subsingleton.intro fun ⟨_⟩ ⟨_⟩ => rfl
    have h0 := (@gen0 (Fin 4) _ OMA.S_mo_435707.cyclicSquare hsub).1 hfd
    have hc : ∃ p : @Quiver.Path (Fin 4) OMA.S_mo_435707.cyclicSquare 0 0,
        @Quiver.Path.length (Fin 4) OMA.S_mo_435707.cyclicSquare 0 0 p = 4 :=
      ⟨@Quiver.Path.cons (Fin 4) OMA.S_mo_435707.cyclicSquare 0 3 0
        (@Quiver.Path.cons (Fin 4) OMA.S_mo_435707.cyclicSquare 0 2 3
          (@Quiver.Path.cons (Fin 4) OMA.S_mo_435707.cyclicSquare 0 1 2
            (@Quiver.Path.cons (Fin 4) OMA.S_mo_435707.cyclicSquare 0 0 1
              (@Quiver.Path.nil (Fin 4) OMA.S_mo_435707.cyclicSquare 0) (PLift.up (by decide)))
            (PLift.up (by decide)))
          (PLift.up (by decide)))
        (PLift.up (by decide)), rfl⟩
    obtain ⟨p, hp⟩ := hc
    rw [h0 0 p] at hp
    omega
  · have hsub : ∀ a b : Fin 4,
        Subsingleton (@Quiver.Hom (Fin 4) OMA.S_mo_435707.orderedSquare a b) :=
      fun _ _ => Subsingleton.intro fun ⟨_⟩ ⟨_⟩ => rfl
    refine (@gen0 (Fin 4) _ OMA.S_mo_435707.orderedSquare hsub).2 ?_
    have hord : ∀ (a b : Fin 4) (p : @Quiver.Path (Fin 4) OMA.S_mo_435707.orderedSquare a b),
        a ≤ b ∧ (@Quiver.Path.length (Fin 4) OMA.S_mo_435707.orderedSquare a b p = 0 ∨ a < b) := by
      intro a b p
      induction p with
      | nil => exact ⟨le_refl _, Or.inl rfl⟩
      | cons _ e ih =>
        exact ⟨le_of_lt (lt_of_le_of_lt ih.1 (PLift.down e).1),
          Or.inr (lt_of_le_of_lt ih.1 (PLift.down e).1)⟩
    intro a p
    exact (hord a a p).2.resolve_right (lt_irrefl a)
