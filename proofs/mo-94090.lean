import OMAStatements.S_mo_94090
import Mathlib

/-!
Use the profile equation and check the seven membership bits below the conductor.
Evaluate the cubic at zero and at both signs of one to recover its coefficients.
-/

open OMA.S_mo_94090 in
theorem OMA.solution : type_of% @OMA.S_mo_94090.main := by
  refine ⟨?_, ⟨rfl, ?_, ?_⟩, ⟨?_, by decide, by decide, by decide⟩, ?_⟩
  · intro g _ P
    have := P.riemann_hurwitz
    unfold hurwitzDim branchCount
    omega
  · intro t ht
    refine ⟨⟨12 - 2*t, t, by omega⟩, rfl, ?_⟩
    change 12 - 2*t + t - 3 = _
    omega
  · intro P ht
    have := P.riemann_hurwitz
    unfold moduliDim hurwitzDim branchCount
    omega
  · intro S hg
    have test : ∀ a b c d e f g : Bool,
        [true,a,b,c,d,e,f,g].countP (fun x => !x) = 4 →
        (a → b) → (a → b → c) → (b → d) → (b → c → e) →
        (b → d → f) → (c → f) → (c → d → g) → (b → e → g) →
        ([true,a,b,c].countP id = 2 ↔
          (a, b, c, d, e, f, g) = (semigroup378.mem 1, semigroup378.mem 2, semigroup378.mem 3, semigroup378.mem 4, semigroup378.mem 5, semigroup378.mem 6, semigroup378.mem 7) ∨
          (a, b, c, d, e, f, g) = (semigroup35.mem 1, semigroup35.mem 2, semigroup35.mem 3, semigroup35.mem 4, semigroup35.mem 5, semigroup35.mem 6, semigroup35.mem 7) ∨
          (a, b, c, d, e, f, g) = (semigroup29.mem 1, semigroup29.mem 2, semigroup29.mem 3, semigroup29.mem 4, semigroup29.mem 5, semigroup29.mem 6, semigroup29.mem 7)) := by
      set_option synthInstance.maxSize 4096 in
        decide +kernel
    have add := S.add_mem
    have h0 := S.zero_mem
    unfold gapCount8 at hg
    rw [show (fun n => !S.mem n) = (fun x : Bool => !x) ∘ S.mem from rfl, ← List.countP_map] at hg
    change [S.mem 0,S.mem 1,S.mem 2,S.mem 3,S.mem 4,S.mem 5,S.mem 6,S.mem 7].countP (fun x => !x) = 4 at hg
    rw [h0] at hg
    unfold h0ThreeP
    rw [show (fun n => S.mem n) = id ∘ S.mem from rfl, ← List.countP_map]
    change [S.mem 0,S.mem 1,S.mem 2,S.mem 3].countP id = 2 ↔ _
    rw [h0, test (S.mem 1) (S.mem 2) (S.mem 3) (S.mem 4) (S.mem 5) (S.mem 6) (S.mem 7) hg
      (fun h => add 1 1 h h) (add 1 2) (fun h => add 2 2 h h)
      (add 2 3) (add 2 4) (fun h => add 3 3 h h) (add 3 4) (add 2 5)]
    have extS (T : NumSemigroup8) :
        (S.mem 1, S.mem 2, S.mem 3, S.mem 4, S.mem 5, S.mem 6, S.mem 7) =
        (T.mem 1, T.mem 2, T.mem 3, T.mem 4, T.mem 5, T.mem 6, T.mem 7) ↔ ∀ n, S.mem n = T.mem n := by
      constructor
      · intro h n
        simp only [Prod.mk.injEq] at h
        by_cases hn : 8 ≤ n
        · rw [S.conductor n hn, T.conductor n hn]
        have ht := T.zero_mem
        have hn' : n < 8 := by omega
        interval_cases n <;> grind
      · intro h
        simp only [h]
    rw [extS, extS, extS]
  · rintro R _ ⟨u, hu⟩ ⟨v, hv⟩ a b c
    have two (x : R) (h : 2 * x = 0) : x = 0 := by
      linear_combination u * h - x * hu
    constructor
    · rintro ⟨r, hr⟩
      have hc : c = -r ^ 3 := by linear_combination hr 0
      have ha : a = -3*r := by
        apply sub_eq_zero.mp
        apply two
        linear_combination hr 1 + hr (-1) - 2 * hc
      have hb : b = 3*r^2 := by linear_combination hr 1 - ha - hc
      rw [ha, hb, hc]
      constructor <;> ring
    · rintro ⟨h₁, h₂⟩
      refine ⟨-a*v, fun x => ?_⟩
      have hb : b = a^2*v := by linear_combination -v * h₁ - b * hv
      have hc : c = a^3*v^3 := by
        linear_combination -v^3 * h₂ - c * (9*v^2 + 3*v + 1) * hv
      rw [hb, hc]
      linear_combination -(a*x^2 + a^2*v*x) * hv
