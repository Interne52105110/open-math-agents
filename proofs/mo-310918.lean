import OMAStatements.S_mo_310918
import Mathlib

/-!
Density: any condition extends by a triple on a fresh row (beyond every row it mentions).
For a generic array, each bit value appears infinitely often in column 0, so taking the
(j/2)-th row whose first bit is altBit j defines a bijection pi. Genericity against the
test differs pi (if pi were in P) or differs id (for the reindexed array) yields a row
whose first bit is both altBit j and its negation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310918.main := by
  have ext : ∀ (p : OMA.S_mo_310918.Condition) (a : ℕ) (b : Bool), (∀ t ∈ p.val, t.1 ≠ a) →
      ∃ q : OMA.S_mo_310918.Condition, p.val ⊆ q.val ∧ (a, 0, b) ∈ q.val := by
    intro p a b hp
    obtain ⟨x₀, hx₀⟩ := p.property
    refine ⟨⟨insert (a, 0, b) p.val, ⟨fun i k => if i = a then b else x₀ i k, ?_⟩⟩,
      Finset.subset_insert _ _, Finset.mem_insert_self _ _⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · subst h
      exact if_pos rfl
    · show (if t.1 = a then b else x₀ t.1 t.2.1) = t.2.2
      rw [if_neg (hp t h)]
      exact hx₀ t h
  have fr : ∀ (s : Finset OMA.S_mo_310918.Assignment) (a : ℕ),
      s.sup (fun t => t.1) < a → ∀ t ∈ s, t.1 ≠ a := by
    intro s a hs t ht hta
    have h : t.1 ≤ s.sup (fun t => t.1) :=
      Finset.le_sup (f := fun t : OMA.S_mo_310918.Assignment => t.1) ht
    omega
  have part1 : ∀ b N, OMA.S_mo_310918.DenseTest (OMA.S_mo_310918.fresh b N) := by
    intro b N p
    have h1 := le_max_left N (p.val.sup (fun t => t.1))
    have h2 := le_max_right N (p.val.sup (fun t => t.1))
    obtain ⟨q, hpq, hq⟩ := ext p (max N (p.val.sup (fun t => t.1)) + 1) b
      (fr p.val _ (by omega))
    refine ⟨q, ?_, hpq⟩
    exact ⟨max N (p.val.sup (fun t => t.1)) + 1, by omega, hq⟩
  have part2 : ∀ σ, OMA.S_mo_310918.DenseTest (OMA.S_mo_310918.differs σ) := by
    intro σ p
    obtain ⟨q, hpq, hq⟩ := ext p (p.val.sup (fun t => t.1) + 1)
      (!(OMA.S_mo_310918.altBit (σ.symm (p.val.sup (fun t => t.1) + 1))))
      (fr p.val _ (by omega))
    refine ⟨q, ⟨σ.symm (p.val.sup (fun t => t.1) + 1), ?_⟩, hpq⟩
    rw [Equiv.apply_symm_apply]
    exact hq
  refine ⟨part1, part2, ?_⟩
  intro M P hid hfresh hdiff x hgen
  have hex : ∀ (b : Bool) (N : ℕ), ∃ j, N < j ∧ x j 0 = b := by
    intro b N
    obtain ⟨p, ⟨j, hNj, hj⟩, hcomp⟩ := hgen _ (hfresh b N) (part1 b N)
    exact ⟨j, hNj, hcomp _ hj⟩
  have hinf : ∀ b : Bool, {i | x i 0 = b}.Infinite := by
    intro b
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨j, h1, h2⟩ := hex b a
    exact ⟨j, h2, h1⟩
  let f : ℕ → ℕ := fun j => Nat.nth (fun i => x i 0 = OMA.S_mo_310918.altBit j) (j / 2)
  have hmem : ∀ j, x (f j) 0 = OMA.S_mo_310918.altBit j := fun j =>
    Nat.nth_mem_of_infinite (hinf (OMA.S_mo_310918.altBit j)) (j / 2)
  have hinj : Function.Injective f := by
    intro j j' h
    have hb : OMA.S_mo_310918.altBit j = OMA.S_mo_310918.altBit j' := by
      rw [← hmem j, ← hmem j', h]
    have h2 : j / 2 = j' / 2 := by
      apply Nat.nth_injective (hinf (OMA.S_mo_310918.altBit j))
      have h' : Nat.nth (fun i => x i 0 = OMA.S_mo_310918.altBit j) (j / 2) =
          Nat.nth (fun i => x i 0 = OMA.S_mo_310918.altBit j') (j' / 2) := h
      rw [← hb] at h'
      exact h'
    have hb' : decide (j % 2 = 1) = decide (j' % 2 = 1) := hb
    have key : (j % 2 = 1 ↔ j' % 2 = 1) := decide_eq_decide.mp hb'
    omega
  have hsurj : Function.Surjective f := by
    intro i
    have hi : i ∈ {k | x k 0 = x i 0} := (show x i 0 = x i 0 from rfl)
    rw [← Nat.range_nth_of_infinite (hinf (x i 0))] at hi
    obtain ⟨t, ht⟩ := hi
    refine ⟨2 * t + (if x i 0 then 1 else 0), ?_⟩
    have hbit : OMA.S_mo_310918.altBit (2 * t + (if x i 0 then 1 else 0)) = x i 0 := by
      cases x i 0
      · show decide ((2 * t + 0) % 2 = 1) = false
        exact decide_eq_false (by omega)
      · show decide ((2 * t + 1) % 2 = 1) = true
        exact decide_eq_true (by omega)
    have hdiv : (2 * t + (if x i 0 then 1 else 0)) / 2 = t := by
      cases x i 0
      · show (2 * t + 0) / 2 = t
        omega
      · show (2 * t + 1) / 2 = t
        omega
    show Nat.nth (fun k => x k 0 = OMA.S_mo_310918.altBit (2 * t + (if x i 0 then 1 else 0)))
      ((2 * t + (if x i 0 then 1 else 0)) / 2) = i
    rw [hbit, hdiv]
    exact ht
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j => rfl, hmem, ?_, ?_⟩
  · intro hπ
    obtain ⟨p, ⟨j, hj⟩, hcomp⟩ := hgen _ (hdiff _ hπ) (part2 _)
    have h1 := hcomp _ hj
    change x (f j) 0 = !(OMA.S_mo_310918.altBit j) at h1
    rw [hmem j] at h1
    revert h1
    cases OMA.S_mo_310918.altBit j <;> decide
  · intro hg
    obtain ⟨p, ⟨j, hj⟩, hcomp⟩ := hg _ (hdiff _ hid) (part2 _)
    have h1 := hcomp _ hj
    change x (f j) 0 = !(OMA.S_mo_310918.altBit j) at h1
    rw [hmem j] at h1
    revert h1
    cases OMA.S_mo_310918.altBit j <;> decide
