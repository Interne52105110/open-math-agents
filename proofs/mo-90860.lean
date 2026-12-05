import OMAStatements.S_mo_90860
import Mathlib

/-!
Write `z` for the constant and `op` for the binary operation of a structure. Each sentence
`close s t` says `s = t` for every value of the variable, so identity, the exponents and
triviality become equations in `z` and `op`. In a model of `A₁`, `x = z ⊕ x = (x ⊕ x) ⊕ x = z`
when `x ⊕ x = z`. The structure `Bool` with `false` and `xor` is a model of `A₂` where the
exponent 2 holds but triviality fails, and it is not a model of `A₁`; the one-point structure
`Unit` is a model of `A₁ ∪ A₂`.
-/

open FirstOrder FirstOrder.Language OMA.S_mo_90860 in
theorem OMA.solution : type_of% @OMA.S_mo_90860.main := by
  let z : ∀ (M : Type), L.Structure M → M := fun M SM =>
    @Structure.funMap L M SM 0 (Sum.inl ⟨rfl⟩) (fun i => Fin.elim0 i)
  let op : ∀ (M : Type), L.Structure M → M → M → M := fun M SM a b =>
    @Structure.funMap L M SM 2 (Sum.inr ⟨rfl⟩) ![a, b]
  have hz : ∀ (M : Type) (SM : L.Structure M) (v : Empty ⊕ Fin 1 → M),
      (OMA.S_mo_90860.zero : L.Term (Empty ⊕ Fin 1)).realize v = z M SM := by
    intro M SM v
    exact congrArg (@Structure.funMap L M SM 0 (Sum.inl ⟨rfl⟩)) (funext fun i => Fin.elim0 i)
  have hadd : ∀ (M : Type) (SM : L.Structure M) (v : Empty ⊕ Fin 1 → M)
      (s t : L.Term (Empty ⊕ Fin 1)),
      (OMA.S_mo_90860.add s t).realize v = op M SM (s.realize v) (t.realize v) := by
    intro M SM v s t
    exact congrArg (@Structure.funMap L M SM 2 (Sum.inr ⟨rfl⟩))
      (funext fun i => by fin_cases i <;> rfl)
  have hcl : ∀ (M : Type) (SM : L.Structure M) (s t : L.Term (Empty ⊕ Fin 1)),
      M ⊨ close s t ↔ ∀ x : M, s.realize (Sum.elim (default : Empty → M) fun _ => x) =
        t.realize (Sum.elim (default : Empty → M) fun _ => x) := by
    intro M SM s t
    have hs : ∀ x : M, (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x) = fun _ => x :=
      fun x => funext fun i => by fin_cases i; rfl
    show (∀ x : M, s.realize (Sum.elim default (Fin.snoc (α := fun _ => M) default x)) =
      t.realize (Sum.elim default (Fin.snoc (α := fun _ => M) default x))) ↔ _
    simp only [hs]
  have hid : ∀ (M : Type) (SM : L.Structure M),
      M ⊨ identity ↔ ∀ x : M, op M SM (z M SM) x = x := by
    intro M SM
    rw [identity, hcl M SM]
    simp only [hadd, hz, Term.realize_var, Sum.elim_inr]
  have htr : ∀ (M : Type) (SM : L.Structure M), M ⊨ triviality ↔ ∀ x : M, x = z M SM := by
    intro M SM
    rw [triviality, hcl M SM]
    simp only [hz, Term.realize_var, Sum.elim_inr]
  have he2 : ∀ (M : Type) (SM : L.Structure M),
      M ⊨ exponent 2 ↔ ∀ x : M, op M SM (op M SM (z M SM) x) x = z M SM := by
    intro M SM
    rw [exponent, hcl M SM]
    simp only [multiple, hadd, hz, Term.realize_var, Sum.elim_inr]
  have he3 : ∀ (M : Type) (SM : L.Structure M),
      M ⊨ exponent 3 ↔ ∀ x : M, op M SM (op M SM (op M SM (z M SM) x) x) x = z M SM := by
    intro M SM
    rw [exponent, hcl M SM]
    simp only [multiple, hadd, hz, Term.realize_var, Sum.elim_inr]
  have he6 : ∀ (M : Type) (SM : L.Structure M),
      M ⊨ exponent 6 ↔ ∀ x : M, op M SM (op M SM (op M SM (op M SM (op M SM
        (op M SM (z M SM) x) x) x) x) x) x = z M SM := by
    intro M SM
    rw [exponent, hcl M SM]
    simp only [multiple, hadd, hz, Term.realize_var, Sum.elim_inr]
  let SB : L.Structure Bool :=
    { funMap := fun {n} f xs => match f with
        | Sum.inl _ => false
        | Sum.inr h => Bool.xor (xs ⟨0, by have := h.down; omega⟩) (xs ⟨1, by have := h.down; omega⟩)
      RelMap := fun r _ => Empty.elim r }
  let SU : L.Structure Unit := { funMap := fun _ _ => (), RelMap := fun r _ => Empty.elim r }
  have hmB : @Theory.Model L Bool SB A₂ := ⟨fun φ hφ => by
    simp only [A₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl
    · exact (hid Bool SB).2 (by show ∀ x : Bool, Bool.xor false x = x; decide)
    · exact (he6 Bool SB).2 (by
        show ∀ x : Bool, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor
          (Bool.xor false x) x) x) x) x) x = false
        decide)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hm1 : @Theory.Model L Bool SB A₁ := heq ▸ hmB
    have h3 := (he3 Bool SB).1
      (hm1.realize_of_mem (exponent 3) (Set.mem_insert_of_mem _ (Set.mem_singleton _))) true
    have h3' : Bool.xor (Bool.xor (Bool.xor false true) true) true = false := h3
    exact absurd h3' (by decide)
  · have hmU : @Theory.Model L Unit SU (A₁ ∪ A₂) := ⟨fun φ hφ => by
      simp only [A₁, A₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with (rfl | rfl) | (rfl | rfl) <;>
        exact (hcl Unit SU _ _).2 fun _ => Subsingleton.elim _ _⟩
    exact @Theory.Model.isSatisfiable L (A₁ ∪ A₂) Unit _ SU hmU
  · intro M SM _ hM
    rw [Sentence.realize_iff, htr M SM, he2 M SM]
    have hi := (hid M SM).1 (hM.realize_of_mem identity (Set.mem_insert _ _))
    have h3 := (he3 M SM).1
      (hM.realize_of_mem (exponent 3) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine ⟨fun h x => h _, fun h2 x => ?_⟩
    have hx := h3 x
    rw [h2 x, hi x] at hx
    exact hx
  · intro M SM _ _
    rw [Sentence.realize_imp, htr M SM, he2 M SM]
    exact fun h x => h _
  · intro H
    have hB := @H Bool SB ⟨true⟩ hmB
    have h2 := (he2 Bool SB).2 (by show ∀ x : Bool, Bool.xor (Bool.xor false x) x = false; decide)
    have ht : true = false := (htr Bool SB).1 (hB h2) true
    exact absurd ht (by decide)
