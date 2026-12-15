import OMAStatements.S_mo_373884
import Mathlib

/-!
Convert the prefix recursion to a finite sum. Below the available total,
one can add a unit at a coordinate where the bound is still strict.
-/

open OMA.S_mo_373884 in
theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  have sums {c : ℕ} (f : Fin c → ℕ) : finSum f = ∑ i, f i := by
    have aux (k : ℕ) (h : k ≤ c) :
        finSumPrefix f k h = ∑ i : Fin k, f (Fin.castLE h i) := by
      induction k with
      | zero => simp [finSumPrefix]
      | succ k ih =>
        rw [finSumPrefix, ih, Fin.sum_univ_castSucc]
        rfl
    exact aux c le_rfl
  have fill {c : ℕ} (f : Fin c → ℕ) (n : ℕ) (h : n ≤ ∑ i, f i) :
      ∃ g : Fin c → ℕ, (∑ i, g i) = n ∧ ∀ i, g i ≤ f i := by
    induction n with
    | zero => exact ⟨fun _ => 0, by simp, fun _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨g, hg, le⟩ := ih (by omega)
      have ex : ∃ i, g i < f i := by
        by_contra! hh
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
        omega
      obtain ⟨i, hi⟩ := ex
      refine ⟨fun j => g j + normalGen i j, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, hg, normalGen]
      · intro j
        by_cases e : j = i
        · subst j
          simp only [normalGen, ↓reduceIte]
          exact hi
        · simp [normalGen, e]
          exact le j
  have extm {c n : ℕ} (a b : SymMonomial c n) (h : a.deg = b.deg) : a = b := by
    cases a
    cases b
    simp only [SymMonomial.mk.injEq]
    exact h
  have zero {c : ℕ} (a : SymMonomial c 0) (i : Fin c) : a.deg i = 0 := by
    have h := a.total
    rw [sums] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i
      (Finset.mem_univ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n e
    unfold excessDeg
    rw [sums]
    constructor
    · intro h
      by_contra! le
      obtain ⟨g, hg, bound⟩ := fill _ _ le
      have act := h g ((sums g).trans hg)
      have lt : ∀ i, g i < e.exp i := fun i => by
        have := bound i
        have := e.pos i
        omega
      simp [monomialAct, lt] at act
    · intro h g hg
      rw [sums] at hg
      unfold monomialAct
      split
      · rename_i lt
        have := Finset.sum_le_sum (s := Finset.univ)
            (f := g) (g := fun i => e.exp i - 1) (fun i _ => Nat.le_sub_one_of_lt (lt i))
        omega
      · rfl
  · rintro c n ⟨⟨f, hf⟩, h⟩
    apply Subtype.ext
    have e : (fun i => f i - 1 + 1) = f := funext fun i => Nat.sub_add_cancel (hf i)
    dsimp only [ofSym, toSym]
    rw [LocalBasis.mk.injEq]
    exact e
  · intro c n a
    exact extm _ _ rfl
  · intro c a b
    exact extm _ _ (funext fun i => (zero a i).trans (zero b i).symm)
  · intro c a
    have h := a.total
    rw [sums] at h
    obtain ⟨i, hi⟩ : ∃ i, 0 < a.deg i := by
      by_contra! he
      have e : ∀ i, a.deg i = 0 := fun i => Nat.eq_zero_of_le_zero (he i)
      simp [e] at h
    refine ⟨i, ?_⟩
    have le : ∀ j, normalGen i j ≤ a.deg j := by
      intro j
      unfold normalGen
      split
      · subst j
        exact hi
      · exact Nat.zero_le _
    exact funext fun j => ((Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ) (fun k _ => le k)).mp (by simp [normalGen, h]) j
      (Finset.mem_univ _)).symm
  · intro c i j h
    by_contra ne
    have := congrFun h i
    simp [normalGen, ne] at this
  · intro c hc
    refine ⟨fun n => ⟨fun _ => n + 1, fun _ => by omega⟩, ?_⟩
    intro m n e
    exact Nat.succ.inj (congrArg (fun a : LocalBasis c => a.exp ⟨0, hc⟩) e)
