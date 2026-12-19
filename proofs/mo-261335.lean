import OMAStatements.S_mo_261335
import Mathlib

/-!
A section is determined by its common coefficient function, which is supported on the
exponents allowed in every chart: 0 ≤ v₁, 0 ≤ v₂, 2v₁ + v₂ ≤ m, 0 ≤ v₃ ≤ m. These are counted
through a sigma finset, giving h m = (∑ a ≤ m, (m + 1 - 2a)) (m + 1), and the sum satisfies
the two-step recursion that yields the closed formula. If a polynomial P had bounded error,
P minus the even-index cubic would be bounded on even integers, hence constant, and the odd
indices would then give an unbounded error.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261335.main := by
  intro K _
  have hall : ∀ (m : ℕ) (v : OMA.S_mo_261335.Exponent),
      (∀ c, OMA.S_mo_261335.allowed m c v) ↔
      (0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 2 * v.1 + v.2.1 ≤ (m : ℤ) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ (m : ℤ)) := by
    intro m v
    constructor
    · intro hv
      have h1 := hv (false, false, false)
      have h2 := hv (true, true, true)
      simp [OMA.S_mo_261335.allowed] at h1 h2
      omega
    · rintro hv ⟨c1, c2, c3⟩
      unfold OMA.S_mo_261335.allowed
      refine ⟨?_, ?_, ?_⟩ <;> split <;> omega
  have hfin : ∀ m : ℕ, OMA.S_mo_261335.h K m =
      (∑ a ∈ Finset.range (m+1), (m + 1 - 2 * a)) * (m + 1) := by
    intro m
    let S0 : Finset ((Σ _ : ℕ, ℕ) × ℕ) :=
      ((Finset.range (m+1)).sigma (fun a => Finset.range (m + 1 - 2 * a))) ×ˢ Finset.range (m+1)
    let ι : (Σ _ : ℕ, ℕ) × ℕ → OMA.S_mo_261335.Exponent :=
      fun s => ((s.1.1 : ℤ), (s.1.2 : ℤ), (s.2 : ℤ))
    let S : Finset OMA.S_mo_261335.Exponent := S0.image ι
    have hι : Function.Injective ι := by
      rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ he
      simp only [ι, Prod.mk.injEq, Nat.cast_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rfl
    have hmemS : ∀ v, v ∈ S ↔ ∀ c, OMA.S_mo_261335.allowed m c v := by
      intro v
      rw [hall, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨a, b⟩, c⟩, hs, rfl⟩
        simp only [S0, Finset.mem_product, Finset.mem_sigma, Finset.mem_range] at hs
        simp only [ι]
        omega
      · rintro ⟨h1, h2, h3, h4, h5⟩
        have e1 := Int.toNat_of_nonneg h1
        have e2 := Int.toNat_of_nonneg h2
        have e4 := Int.toNat_of_nonneg h4
        refine ⟨(⟨v.1.toNat, v.2.1.toNat⟩, v.2.2.toNat), ?_, ?_⟩
        · simp only [S0, Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
          omega
        · exact Prod.ext e1 (Prod.ext e2 e4)
    let c0 : OMA.S_mo_261335.Chart := (false, false, false)
    let φ : OMA.S_mo_261335.sections K m →ₗ[K] (S → K) :=
      { toFun := fun f a => f.1 c0 a.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmem : ∀ f : OMA.S_mo_261335.sections K m,
        (∀ c v, ¬ OMA.S_mo_261335.allowed m c v → f.1 c v = 0) ∧
          ∀ c d v, f.1 c v = f.1 d v := fun f => f.2
    have hφ : Function.Bijective φ := by
      constructor
      · intro f f' hff
        apply Subtype.ext
        funext c v
        rw [(hmem f).2 c c0 v, (hmem f').2 c c0 v]
        by_cases hv : v ∈ S
        · exact congrFun hff ⟨v, hv⟩
        · obtain ⟨c', hc'⟩ := not_forall.1 (fun h => hv ((hmemS v).2 h))
          rw [(hmem f).2 c0 c' v, (hmem f').2 c0 c' v, (hmem f).1 c' v hc',
            (hmem f').1 c' v hc']
      · intro u
        have hF : (fun (_ : OMA.S_mo_261335.Chart) (v : OMA.S_mo_261335.Exponent) =>
            if hv : v ∈ S then u ⟨v, hv⟩ else 0) ∈ OMA.S_mo_261335.sections K m :=
          ⟨fun c v hc => dif_neg (fun hv => hc ((hmemS v).1 hv c)), fun _ _ _ => rfl⟩
        refine ⟨⟨_, hF⟩, ?_⟩
        funext a
        exact dif_pos a.2
    let e := LinearEquiv.ofBijective φ hφ
    rw [show OMA.S_mo_261335.h K m = Module.finrank K (OMA.S_mo_261335.sections K m) from rfl,
      e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      show S = S0.image ι from rfl, Finset.card_image_of_injective _ hι]
    simp only [S0, Finset.card_product, Finset.card_sigma, Finset.card_range]
  have hg2 : ∀ m : ℕ, ∑ a ∈ Finset.range (m+1+1+1), (m + 1 + 1 + 1 - 2 * a) =
      ∑ a ∈ Finset.range (m+1), (m + 1 - 2 * a) + (m + 3) := by
    intro m
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have e3 : ∑ a ∈ Finset.range (m+1), (m + 1 + 1 + 1 - 2 * (a + 1)) =
        ∑ a ∈ Finset.range (m+1), (m + 1 - 2 * a) :=
      Finset.sum_congr rfl (fun a _ => by omega)
    rw [e3]
    omega
  have hgf : ∀ m : ℕ, 4 * ∑ a ∈ Finset.range (m+1), (m + 1 - 2 * a) = (m + 2)^2 - m % 2 := by
    have key : ∀ m : ℕ, (4 * ∑ a ∈ Finset.range (m+1), (m + 1 - 2 * a) = (m + 2)^2 - m % 2) ∧
        (4 * ∑ a ∈ Finset.range (m+1+1), (m + 1 + 1 - 2 * a) = (m + 1 + 2)^2 - (m + 1) % 2) := by
      intro m
      induction m with
      | zero => exact ⟨by decide, by decide⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hg2 n]
        have h1 := ih.1
        have hsq : (n + 1 + 1 + 2)^2 = (n + 2)^2 + 4 * n + 12 := by ring
        have hpos : 1 ≤ (n + 2)^2 := Nat.one_le_pow _ _ (by omega)
        omega
    exact fun m => (key m).1
  have part1 : ∀ m : ℕ, 4 * OMA.S_mo_261335.h K m = ((m + 2)^2 - m % 2) * (m + 1) := by
    intro m
    rw [hfin m, ← mul_assoc, hgf m]
  refine ⟨part1, ?_⟩
  intro P B
  by_contra hcon
  have hb : ∀ m : ℕ, |(OMA.S_mo_261335.h K m : ℝ) - P.eval (m : ℝ)| ≤ B :=
    fun m => not_lt.1 (fun hlt => hcon ⟨m, hlt⟩)
  have hev : ∀ k : ℕ, (OMA.S_mo_261335.h K (2 * k) : ℝ) = (2 * (k : ℝ) + 2)^2 * (2 * k + 1) / 4 := by
    intro k
    have e := part1 (2 * k)
    rw [Nat.mul_mod_right, Nat.sub_zero] at e
    have e' : ((4 * OMA.S_mo_261335.h K (2 * k) : ℕ) : ℝ) =
        (((2 * k + 2)^2 * (2 * k + 1) : ℕ) : ℝ) := by
      rw [e]
    push_cast at e'
    linarith
  have hod : ∀ k : ℕ, (OMA.S_mo_261335.h K (2 * k + 1) : ℝ) =
      (4 * (k : ℝ)^2 + 12 * k + 8) * (2 * k + 2) / 4 := by
    intro k
    have e := part1 (2 * k + 1)
    have hm : (2 * k + 1) % 2 = 1 := by omega
    have hs : (2 * k + 1 + 2)^2 - 1 = 4 * k^2 + 12 * k + 8 := Nat.sub_eq_of_eq_add (by ring)
    rw [hm, hs] at e
    have e' : ((4 * OMA.S_mo_261335.h K (2 * k + 1) : ℕ) : ℝ) =
        (((4 * k^2 + 12 * k + 8) * (2 * k + 1 + 1) : ℕ) : ℝ) := by
      rw [e]
    push_cast at e'
    linarith
  let Q : Polynomial ℝ := Polynomial.C (1/4) * (Polynomial.X + Polynomial.C 2)^2 *
    (Polynomial.X + Polynomial.C 1)
  let W : Polynomial ℝ := P - Q
  have hW : ∀ x : ℝ, W.eval x = P.eval x - (x + 2)^2 * (x + 1) / 4 := by
    intro x
    simp only [W, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    ring
  have h1 : ∀ k : ℕ, |W.eval (2 * (k : ℝ))| ≤ B := by
    intro k
    have key : W.eval (2 * (k : ℝ)) =
        -((OMA.S_mo_261335.h K (2 * k) : ℝ) - P.eval ((2 * k : ℕ) : ℝ)) := by
      rw [hW, hev]
      push_cast
      ring
    rw [key, abs_neg]
    exact hb (2 * k)
  have h2 : ∀ k : ℕ, |W.eval (2 * (k : ℝ) + 1) + (2 * k + 2) / 4| ≤ B := by
    intro k
    have key : W.eval (2 * (k : ℝ) + 1) + (2 * k + 2) / 4 =
        -((OMA.S_mo_261335.h K (2 * k + 1) : ℝ) - P.eval ((2 * k + 1 : ℕ) : ℝ)) := by
      rw [hW, hod]
      push_cast
      ring
    rw [key, abs_neg]
    exact hb (2 * k + 1)
  have hdeg : W.degree ≤ 0 := by
    by_contra hd
    rw [not_le] at hd
    have ht := (W.abs_tendsto_atTop hd).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (two_pos : (0 : ℝ) < 2))
    obtain ⟨k, hk⟩ := (ht.eventually (Filter.eventually_gt_atTop B)).exists
    exact absurd (h1 k) (not_le.2 hk)
  have hc := Polynomial.eq_C_of_degree_le_zero hdeg
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * B)
  have a1 := h1 k
  have a2 := h2 k
  rw [hc, Polynomial.eval_C] at a1 a2
  rw [abs_le] at a1 a2
  linarith [a1.1, a1.2, a2.1, a2.2]
