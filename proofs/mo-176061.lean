import OMAStatements.S_mo_176061
import Mathlib

/-!
An adjacent ascent swap adds exactly one inversion, so a chain of such swaps strictly grows the
inversion set. Conversely, if `inv p ⊂ inv q`, some adjacent ascent `(p i, p (i+1))` of `p` is an
inversion of `q`: otherwise `q⁻¹ ∘ p` would be strictly monotone, hence the identity, so `p = q`.
Swapping it gives `q'` with `inv p ⊂ inv q' ⊆ inv q`, and induction on the size difference finishes.
The count then follows by rewriting the predicate.
-/

open OMA.S_mo_176061 in
theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  have hmono : ∀ f : Fin n → Fin n, (∀ i j : Fin n, j.val = i.val + 1 → f i < f j) →
      StrictMono f := by
    intro f hf
    cases n with
    | zero => intro a; exact a.elim0
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact hf _ _ (by simp)
  have mem_inv : ∀ (p : Equiv.Perm (Fin n)) (a b : Fin n),
      (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
    intro p a b
    simp [inversions]
  have hinj : ∀ p q : Equiv.Perm (Fin n), inversions p ⊆ inversions q →
      (∀ i j : Fin n, j.val = i.val + 1 → p i < p j → (p i, p j) ∉ inversions q) → p = q := by
    intro p q hsub hasc
    have hf : StrictMono (p.trans q.symm) := by
      refine hmono _ (fun i j hij => ?_)
      show q.symm (p i) < q.symm (p j)
      rcases lt_trichotomy (p i) (p j) with h | h | h
      · have h1 := hasc i j hij h
        rw [mem_inv] at h1
        have hne : q.symm (p i) ≠ q.symm (p j) := fun e => (ne_of_lt h) (q.symm.injective e)
        exact lt_of_le_of_ne (not_lt.mp fun h' => h1 ⟨h, h'⟩) hne
      · have e := p.injective h
        subst e
        omega
      · have hmem : (p j, p i) ∈ inversions p := by
          rw [mem_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact ⟨h, by rw [Fin.lt_def]; omega⟩
        exact ((mem_inv q _ _).mp (hsub hmem)).2
    have hid := (hf.range_inj strictMono_id).mp
      (by rw [Set.range_id]; exact (p.trans q.symm).surjective.range_eq)
    refine Equiv.ext fun x => ?_
    have hx := congrFun hid x
    exact (Equiv.symm_apply_eq q).mp hx
  have hnot : ∀ (p : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 →
      (p i, p j) ∉ inversions p := by
    intro p i j hij
    rw [mem_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rintro ⟨_, h⟩
    rw [Fin.lt_def] at h
    omega
  have hstep : ∀ (p : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 → p i < p j →
      inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
    intro p i j hij hlt
    ext ⟨a, b⟩
    obtain ⟨x, rfl⟩ := p.surjective a
    obtain ⟨y, rfl⟩ := p.surjective b
    rw [Finset.mem_insert, mem_inv, mem_inv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_swap, Prod.mk.injEq,
      p.injective.eq_iff, p.injective.eq_iff]
    by_cases hxy : x = i ∧ y = j
    · obtain ⟨rfl, rfl⟩ := hxy
      exact iff_of_true ⟨hlt, by rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def]; omega⟩
        (Or.inl ⟨rfl, rfl⟩)
    by_cases hyx : x = j ∧ y = i
    · obtain ⟨rfl, rfl⟩ := hyx
      refine iff_of_false (fun h => lt_asymm hlt h.1) ?_
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · rw [Fin.ext_iff] at h
        omega
      · exact lt_asymm hlt h
    have key : Equiv.swap i j y < Equiv.swap i j x ↔ y < x := by
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
    rw [key]
    constructor
    · exact Or.inr
    · rintro (⟨h1, h2⟩ | h)
      · exact absurd ⟨h1, h2⟩ hxy
      · exact h
  have hds : ∀ p q : Equiv.Perm (Fin n), descends p q → inversions p ⊂ inversions q := by
    rintro p q ⟨i, j, hij, hlt, rfl⟩
    rw [hstep p i j hij hlt]
    exact Finset.ssubset_insert (hnot p i j hij)
  have hex : ∀ p q : Equiv.Perm (Fin n), inversions p ⊂ inversions q →
      ∃ i j : Fin n, j.val = i.val + 1 ∧ p i < p j ∧ (p i, p j) ∈ inversions q := by
    intro p q h
    by_contra hc
    have e := hinj p q h.subset (fun i j hij hlt hm => hc ⟨i, j, hij, hlt, hm⟩)
    subst e
    exact ssubset_irrefl _ h
  have hmain : ∀ m, ∀ p q : Equiv.Perm (Fin n),
      (inversions q).card - (inversions p).card = m → inversions p ⊂ inversions q →
      Relation.TransGen descends p q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p q hm hpq
      obtain ⟨i, j, hij, hlt, hmem⟩ := hex p q hpq
      have hd : descends p ((Equiv.swap i j).trans p) := ⟨i, j, hij, hlt, rfl⟩
      have hsub : inversions ((Equiv.swap i j).trans p) ⊆ inversions q := by
        rw [hstep p i j hij hlt]
        exact Finset.insert_subset hmem hpq.subset
      by_cases heq : inversions ((Equiv.swap i j).trans p) = inversions q
      · have e := hinj _ _ heq.subset (fun i' j' hij' _ hm' => by
          rw [← heq, mem_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hm'
          have h2 := hm'.2
          rw [Fin.lt_def] at h2
          omega)
        rw [← e]
        exact Relation.TransGen.single hd
      · have hss : inversions ((Equiv.swap i j).trans p) ⊂ inversions q :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
        have hcard : (inversions ((Equiv.swap i j).trans p)).card =
            (inversions p).card + 1 := by
          rw [hstep p i j hij hlt]
          exact Finset.card_insert_of_notMem (hnot p i j hij)
        have hle := Finset.card_lt_card hss
        exact Relation.TransGen.head hd (ih _ (by omega) _ _ rfl hss)
  have hiff : ∀ p q : Equiv.Perm (Fin n), Relation.TransGen descends p q ↔
      inversions p ⊂ inversions q := by
    intro p q
    constructor
    · intro h
      induction h with
      | single h => exact hds _ _ h
      | tail _ h ih => exact ih.trans (hds _ _ h)
    · exact hmain _ p q rfl
  refine ⟨hiff, ?_⟩
  simp only [hiff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl
