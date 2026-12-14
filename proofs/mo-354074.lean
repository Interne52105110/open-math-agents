import OMAStatements.S_mo_354074
import Mathlib

/-!
Scale cone contributions by 420. A union of intervals closed under adding
one cone leaves gaps immediately above 420 and 840. These give the two
bounds. For punctures, sum the orbit sizes using divisibility.
-/

open OMA.S_mo_354074 in
theorem OMA.solution : type_of% @OMA.S_mo_354074.main := by
  let L : Fin 13 → ℕ := ![0,210,280,315,336,350,360,490,525,546,570,640,850]
  let H : Fin 13 → ℕ := ![0,210,280,315,336,350,420,490,525,560,630,840,850]
  let good (x : ℚ) := ∃ i, (L i : ℚ) ≤ x ∧ (x ≤ H i ∨ i = 12)
  let small (x : ℚ) := ∃ i : Fin 6, (L ⟨i.val + 1, by omega⟩ : ℚ) ≤ x ∧ x ≤ H ⟨i.val + 1, by omega⟩
  have step (x y : ℚ) (hx : small x) (hy : good y) : good (x+y) := by
    have tab : ∀ i : Fin 6, ∀ j : Fin 13, ∃ k : Fin 13,
        L k ≤ L ⟨i.val + 1, by omega⟩ + L j ∧ ((H ⟨i.val + 1, by omega⟩ + H j ≤ H k ∧ j ≠ 12) ∨ k = 12) := by
      unfold L H
      decide +kernel
    obtain ⟨i, il, ih⟩ := hx
    obtain ⟨j, jl, jh⟩ := hy
    obtain ⟨k, kl, kh⟩ := tab i j
    refine ⟨k, le_trans ?_ (add_le_add il jl), ?_⟩
    · exact_mod_cast kl
    rcases kh with ⟨e, ne⟩ | e
    · exact Or.inl (le_trans (add_le_add ih (jh.resolve_right ne)) (by exact_mod_cast e))
    · exact Or.inr e
  have cone (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) : good (420 * coneContrib ms) := by
    induction ms with
    | nil => exact ⟨0, by simp [coneContrib,L], Or.inl (by simp [coneContrib,H])⟩
    | cons m ms ih =>
      have h := hm m (by simp)
      have hs : small (420 * (1 - (m : ℚ)⁻¹)) := by
        by_cases e : m ≤ 6
        · interval_cases m
          · exact ⟨0, by change (↑(210 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(210 : ℕ) : ℚ); norm_num⟩
          · exact ⟨1, by change (↑(280 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(280 : ℕ) : ℚ); norm_num⟩
          · exact ⟨2, by change (↑(315 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(315 : ℕ) : ℚ); norm_num⟩
          · exact ⟨3, by change (↑(336 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(336 : ℕ) : ℚ); norm_num⟩
          · exact ⟨4, by change (↑(350 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(350 : ℕ) : ℚ); norm_num⟩
        have hl : (7 : ℚ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
        have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 7) hl
        rw [one_div, one_div] at hi
        have hn : 0 ≤ (m : ℚ)⁻¹ := by positivity
        refine ⟨5, ?_⟩
        change (↑(360 : ℕ) : ℚ) ≤ 420 * (1 - (_ : ℚ)⁻¹) ∧ 420 * (1 - (_ : ℚ)⁻¹) ≤ (↑(420 : ℕ) : ℚ)
        constructor <;> push_cast <;> linarith
      change good (420 * ((1 - (m : ℚ)⁻¹) + coneContrib ms))
      rw [mul_add]
      exact step _ _ hs (ih fun a ha => hm a (List.mem_cons_of_mem _ ha))
  have gap (x t : ℚ) (hx : good x) (ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t)
      (hp : 840 < 420*t + x) :
      850 ≤ 420*t + x ∧ (1 ≤ t → 910 ≤ 420*t + x) := by
    have tab : ∀ i, L i = 0 ∧ H i = 0 ∧ i ≠ (12 : Fin 13) ∨
        210 ≤ L i ∧ H i ≤ 420 ∧ i ≠ 12 ∨
        490 ≤ L i ∧ H i ≤ 840 ∧ i ≠ 12 ∨ 850 ≤ L i := by
      unfold L H
      decide +kernel
    obtain ⟨i, il, ih⟩ := hx
    have e : x = 0 ∨ (210 ≤ x ∧ x ≤ 420) ∨ (490 ≤ x ∧ x ≤ 840) ∨ 850 ≤ x := by
      rcases tab i with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | a
      · have u := ih.resolve_right c
        rw [a] at il
        rw [b] at u
        exact Or.inl (by simpa using le_antisymm u il)
      · exact Or.inr (Or.inl ⟨le_trans (by exact_mod_cast a) il,
          le_trans (ih.resolve_right c) (by exact_mod_cast b)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨le_trans (by exact_mod_cast a) il,
          le_trans (ih.resolve_right c) (by exact_mod_cast b)⟩))
      · exact Or.inr (Or.inr (Or.inr (le_trans (by exact_mod_cast a) il)))
    clear il ih
    grind
  have bounds (g n N a b : ℕ) (ms : List ℕ) (h : 2 < 2*g+n)
      (hm : ∀ m ∈ ms, 2 ≤ m) (hr : SatisfiesRH g n N a b ms) :
      (1/42 ≤ negOrbEuler a b ms ∧ N ≤ 42 * negEuler g n) ∧
      (1 ≤ b → 1/6 ≤ negOrbEuler a b ms ∧ N ≤ 6 * negEuler g n) := by
    have hc : (2 : ℚ) < 2*g+n := by exact_mod_cast h
    unfold SatisfiesRH at hr
    have hn : (0 : ℚ) ≤ N := by positivity
    have hp : 0 < negOrbEuler a b ms := by
      by_contra! hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hn hle]
    have ht : (2 : ℚ)*a+b = 0 ∨ (2 : ℚ)*a+b = 1 ∨ (2 : ℚ)*a+b = 2 ∨
        (3 : ℚ) ≤ 2*a+b := by
      exact_mod_cast (show 2*a+b = 0 ∨ 2*a+b = 1 ∨ 2*a+b = 2 ∨ 3 ≤ 2*a+b by omega)
    have hg := gap _ _ (cone ms hm) ht (by unfold negOrbEuler at hp; linarith)
    have he : (negEuler g n : ℚ) = N * negOrbEuler a b ms := by
      unfold negEuler
      rw [Nat.cast_sub h.le]
      push_cast
      exact hr
    constructor
    · have lo : 1/42 ≤ negOrbEuler a b ms := by unfold negOrbEuler; linarith [hg.1]
      refine ⟨lo, ?_⟩
      have hh : (N : ℚ) ≤ 42 * negEuler g n := by
        rw [he]
        linarith [mul_le_mul_of_nonneg_left lo hn]
      exact_mod_cast hh
    · intro hb
      have hb' : (1 : ℚ) ≤ 2*a+b := by exact_mod_cast (show 1 ≤ 2*a+b by omega)
      have lo : 1/6 ≤ negOrbEuler a b ms := by unfold negOrbEuler; linarith [hg.2 hb']
      refine ⟨lo, ?_⟩
      have hh : (N : ℚ) ≤ 6 * negEuler g n := by
        rw [he]
        linarith [mul_le_mul_of_nonneg_left lo hn]
      exact_mod_cast hh
  refine ⟨fun g n N a b ms h hm hr => (bounds g n N a b ms h hm hr).1,
    fun g n N a b ms hb h hm hr => (bounds g n N a b ms h hm hr).2 hb,
    ⟨?_, ?_, ?_, by decide⟩, ?_⟩
  · norm_num [negOrbEuler, coneContrib, SatisfiesRH]
  · norm_num [negOrbEuler, coneContrib, SatisfiesRH]
  · intro g n N M a b ms h hm hr he
    have hh := (bounds g n N a b ms h hm hr).1.2
    omega
  · intro g N a ms ds hd
    have total : (((ds.map (fun d => N / d)).sum : ℕ) : ℚ) =
        N * ((ds.length : ℚ) - coneContrib ds) := by
      induction ds with
      | nil => simp [coneContrib]
      | cons d ds ih =>
        obtain ⟨hp, hv⟩ := hd d (by simp)
        specialize ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        have hn : (d : ℚ) ≠ 0 := by positivity
        have div : ((N / d : ℕ) : ℚ) = (N : ℚ) / d := by
          rw [eq_div_iff hn]
          exact_mod_cast Nat.div_mul_cancel hv
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons,
          Nat.cast_one, div, ih]
        change (N : ℚ) / d + N * ((ds.length : ℚ) - coneContrib ds) =
          N * (ds.length + 1 - (1 - (d : ℚ)⁻¹ + coneContrib ds))
        ring
    have app : coneContrib (ms ++ ds) = coneContrib ms + coneContrib ds := by
      simp [coneContrib]
    unfold SatisfiesRH negOrbEuler
    rw [app, total, Nat.cast_zero]
    constructor <;> intro h <;> linarith
