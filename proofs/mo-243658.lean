import OMAStatements.S_mo_243658
import Mathlib

/-!
Take w to be the average of the orbit of v under the finite group G; it is G-fixed. If every
element of the union of the S_i moves v by at most delta, the Kazhdan property of H_i gives an
H_i-fixed vector within delta / epsilon of v, so every element of H_i moves v by at most
2 delta / epsilon, hence every g = h_1 ... h_n moves v by at most 2 n delta / epsilon, and so
does the average: |v - w| <= 2 n delta / epsilon.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  intro G _ _ n hn H S ε hε hK hG
  unfold OMA.S_mo_243658.IsKazhdan
  intro V _ _ π v
  let _ : Fintype G := Fintype.ofFinite G
  have hmul : ∀ (a b : G) (x : V), π (a * b) x = π a (π b x) := fun a b x => by
    rw [map_mul]
    rfl
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v, ?_, ?_⟩
  · intro k
    rw [map_smul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ (fun g => (hmul k g v).symm)
  · intro δ hδ
    have hi : ∀ (i : Fin n) (h : H i), ‖π (h : G) v - v‖ ≤ 2 * (δ / ε) := by
      intro i h
      obtain ⟨wi, hfix, hbd⟩ := hK i V (π.comp (H i).subtype) v
      have h1 : ε * ‖v - wi‖ ≤ δ :=
        hbd δ (fun s hs => hδ (s : G) (Set.mem_iUnion.2 ⟨i, s, hs, rfl⟩))
      have h2 : ‖v - wi‖ ≤ δ / ε := (le_div_iff₀' hε).2 h1
      have h3 : π (h : G) wi = wi := hfix h
      have e1 : π (h : G) v - v = π (h : G) (v - wi) + (wi - v) := by
        rw [map_sub, h3]
        abel
      rw [e1]
      calc ‖π (h : G) (v - wi) + (wi - v)‖ ≤ ‖π (h : G) (v - wi)‖ + ‖wi - v‖ := norm_add_le _ _
        _ = ‖v - wi‖ + ‖v - wi‖ := by rw [LinearIsometryEquiv.norm_map, norm_sub_rev wi v]
        _ ≤ 2 * (δ / ε) := by linarith
    have hlist : ∀ l : List G, (∀ g ∈ l, ‖π g v - v‖ ≤ 2 * (δ / ε)) →
        ‖π l.prod v - v‖ ≤ (l.length : ℝ) * (2 * (δ / ε)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hl
        have ha := hl a List.mem_cons_self
        have hl' := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
        have e1 : π a (π l.prod v) - v = π a (π l.prod v - v) + (π a v - v) := by
          rw [map_sub]
          abel
        rw [List.prod_cons, hmul, e1, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖π a (π l.prod v - v) + (π a v - v)‖
            ≤ ‖π a (π l.prod v - v)‖ + ‖π a v - v‖ := norm_add_le _ _
          _ = ‖π l.prod v - v‖ + ‖π a v - v‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ ((l.length : ℝ) + 1) * (2 * (δ / ε)) := by linarith
    have hg : ∀ g : G, ‖v - π g v‖ ≤ (n : ℝ) * (2 * (δ / ε)) := by
      intro g
      obtain ⟨h, rfl⟩ := hG g
      have h1 := hlist (List.ofFn fun i => (h i : G))
        (List.forall_mem_ofFn_iff.2 (fun j => hi j (h j)))
      rw [List.length_ofFn] at h1
      rw [norm_sub_rev]
      exact h1
    have e : v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v =
        (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (v - π g v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]
    have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    have hsum : ‖∑ g : G, (v - π g v)‖ ≤ (Fintype.card G : ℝ) * ((n : ℝ) * (2 * (δ / ε))) := by
      have h1 := norm_sum_le_of_le (Finset.univ : Finset G) (fun g _ => hg g)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      exact h1
    have hvw : ‖v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v‖ ≤ (n : ℝ) * (2 * (δ / ε)) := by
      rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard]
      exact hsum
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hd : ε * (δ / ε) = δ := mul_div_cancel₀ δ hε.ne'
    have h2 : ε / (2 * n) * ((n : ℝ) * (2 * (δ / ε))) = ε * (δ / ε) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_pos two_pos hn').ne']
      ring
    calc ε / (2 * n) * ‖v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, π g v‖
        ≤ ε / (2 * n) * ((n : ℝ) * (2 * (δ / ε))) :=
          mul_le_mul_of_nonneg_left hvw (div_nonneg hε.le (mul_pos two_pos hn').le)
      _ = δ := h2.trans hd
