import OMAStatements.S_mo_281895
import Mathlib

/-!
Counterexample: C = WithTop ℕ, D = Bool, f = G ⊤ where G c x = decide (c ≤ x).
Each G k (k : ℕ) preserves directed suprema and lies above f, so a reflection r would satisfy
r ≤ G (k + 1), hence r k = false for every natural k, while r ⊤ = true. But ⊤ is the supremum of
the directed set of naturals, so r ⊤ ≤ false, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  obtain ⟨G, hG⟩ : ∃ G : WithTop ℕ → (WithTop ℕ →o Bool), ∀ c x, G c x = decide (c ≤ x) :=
    ⟨fun c => ⟨fun x => decide (c ≤ x), fun x y hxy => by
      simp only [Bool.le_iff_imp, decide_eq_true_eq]
      exact fun hc => hc.trans hxy⟩, fun _ _ => rfl⟩
  obtain ⟨r, hr, hfr, hmin⟩ := h (WithTop ℕ) Bool (G ⊤)
  have fact1 : ∀ k : ℕ, OMA.S_mo_281895.Pres (G (WithTop.some k)) := by
    intro k s hne _ a ha
    refine ⟨(G (WithTop.some k)).monotone.mem_upperBounds_image ha.1, fun b hb => ?_⟩
    by_cases hka : (WithTop.some k) ≤ a
    · by_cases hx : ∃ x ∈ s, (WithTop.some k) ≤ x
      · obtain ⟨x, hxs, hkx⟩ := hx
        have h1 := hb (Set.mem_image_of_mem _ hxs)
        rw [hG, decide_eq_true hkx] at h1
        rw [hG, decide_eq_true hka]
        exact h1
      · exfalso
        obtain ⟨y, hy⟩ := hne
        have hsub : ∀ x ∈ s, x ≤ (WithTop.some (k - 1)) := by
          intro x hxs
          have hnx : ¬ (WithTop.some k) ≤ x := fun hkx => hx ⟨x, hxs, hkx⟩
          cases x with
          | top => exact absurd le_top hnx
          | coe m =>
            rw [WithTop.coe_le_coe] at hnx ⊢
            omega
        have hk1 : 1 ≤ k := by
          have hny : ¬ (WithTop.some k) ≤ y := fun hky => hx ⟨y, hy, hky⟩
          cases y with
          | top => exact absurd le_top hny
          | coe m =>
            rw [WithTop.coe_le_coe] at hny
            omega
        have h2 := hka.trans (ha.2 hsub)
        rw [WithTop.coe_le_coe] at h2
        omega
    · rw [hG, decide_eq_false hka]
      exact Bool.le_iff_imp.2 nofun
  have fact2 : ∀ k : ℕ, G ⊤ ≤ G (WithTop.some k) := fun k => OrderHom.le_def.2 fun x => by
    rw [hG, hG]
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun hx => le_top.trans hx
  have hrk : ∀ k : ℕ, r ≤ G (WithTop.some k) := fun k => hmin _ (fact1 k) (fact2 k)
  have hrm : ∀ m : ℕ, r (WithTop.some m) = false := by
    intro m
    have h1 := OrderHom.le_def.1 (hrk (m + 1)) (WithTop.some m)
    rw [hG, decide_eq_false (by rw [WithTop.coe_le_coe]; omega)] at h1
    revert h1
    cases r (WithTop.some m) <;> decide
  have htop : r ⊤ = true := by
    have h1 := OrderHom.le_def.1 hfr ⊤
    rw [hG, decide_eq_true le_rfl] at h1
    revert h1
    cases r ⊤ <;> decide
  have hlub : IsLUB (Set.range (fun n : ℕ => WithTop.some n)) ⊤ := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    cases b with
    | top => exact le_rfl
    | coe m =>
      have h3 : WithTop.some (m + 1) ≤ WithTop.some m := hb (Set.mem_range_self (m + 1))
      rw [WithTop.coe_le_coe] at h3
      omega
  have hdir : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ => WithTop.some n)) :=
    directedOn_range.2 (Monotone.directed_le fun _ _ hab => WithTop.coe_le_coe.2 hab)
  have key : r ⊤ ≤ false := (hr _ ⟨_, Set.mem_range_self 0⟩ hdir ⊤ hlub).2
    (by
      rintro _ ⟨x, ⟨n, rfl⟩, rfl⟩
      exact (hrm n).le)
  rw [htop] at key
  exact absurd key (by decide)
