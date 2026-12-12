import OMAStatements.S_mo_290014
import Mathlib

/-!
A padded word `b^{|x|^3} ++ x` determines `b` and `x` (compare lengths, then split).
So `milovanovF g` sends such a word to `[c, c] ++ x` with `c = b xor g x`, and any other word
`z` to `[false, true] ++ z`. Injectivity, honesty and the inversion property follow by cases.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  have F2 : ∀ (b c : Bool) (x y : List Bool), 1 ≤ x.length → 1 ≤ y.length →
      List.replicate (x.length ^ 3) b ++ x = List.replicate (y.length ^ 3) c ++ y →
      x = y ∧ b = c := by
    intro b c x y hx hy h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_replicate] at hl
    have hxy : x.length = y.length := by
      rcases lt_trichotomy x.length y.length with h1 | h1 | h1
      · have := Nat.pow_lt_pow_left h1 (by norm_num : (3 : ℕ) ≠ 0)
        linarith
      · exact h1
      · have := Nat.pow_lt_pow_left h1 (by norm_num : (3 : ℕ) ≠ 0)
        linarith
    obtain ⟨h1, h2⟩ := List.append_inj' h hxy
    refine ⟨h2, ?_⟩
    have hmem : b ∈ List.replicate (x.length ^ 3) b :=
      List.mem_replicate.mpr ⟨pow_ne_zero 3 (by omega), rfl⟩
    rw [h1] at hmem
    exact (List.mem_replicate.mp hmem).2
  have HA : ∀ (b : Bool) (x z : List Bool), 1 ≤ x.length →
      z = List.replicate (x.length ^ 3) b ++ x →
      OMA.S_mo_290014.milovanovF g z = [Bool.xor b (g x), Bool.xor b (g x)] ++ x := by
    intro b x z hx hz
    cases b with
    | false =>
      have h0 : OMA.S_mo_290014.IsCubicPad false z := ⟨x, hx, hz⟩
      have hs := Classical.choose_spec h0
      have hc : Classical.choose h0 = x :=
        (F2 false false _ x hs.1 hx (hs.2.symm.trans hz)).1
      rw [OMA.S_mo_290014.milovanovF, dif_pos h0]
      simp only [hc]
      cases g x <;> simp
    | true =>
      have hn : ¬ OMA.S_mo_290014.IsCubicPad false z := by
        rintro ⟨y, hy, hz'⟩
        have := (F2 false true y x hy hx (hz'.symm.trans hz)).2
        exact absurd this (by decide)
      have h1 : OMA.S_mo_290014.IsCubicPad true z := ⟨x, hx, hz⟩
      have hs := Classical.choose_spec h1
      have hc : Classical.choose h1 = x :=
        (F2 true true _ x hs.1 hx (hs.2.symm.trans hz)).1
      rw [OMA.S_mo_290014.milovanovF, dif_neg hn, dif_pos h1]
      simp only [hc]
      cases g x <;> simp
  have HC : ∀ z : List Bool, ¬ OMA.S_mo_290014.IsCubicPad false z →
      ¬ OMA.S_mo_290014.IsCubicPad true z →
      OMA.S_mo_290014.milovanovF g z = [false, true] ++ z := by
    intro z h0 h1
    rw [OMA.S_mo_290014.milovanovF, dif_neg h0, dif_neg h1]
  have cls : ∀ z : List Bool,
      (∃ (b : Bool) (x : List Bool), 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) b ++ x) ∨
      (¬ OMA.S_mo_290014.IsCubicPad false z ∧ ¬ OMA.S_mo_290014.IsCubicPad true z) := by
    intro z
    by_cases h0 : OMA.S_mo_290014.IsCubicPad false z
    · obtain ⟨x, hx, hz⟩ := h0
      exact Or.inl ⟨false, x, hx, hz⟩
    · by_cases h1 : OMA.S_mo_290014.IsCubicPad true z
      · obtain ⟨x, hx, hz⟩ := h1
        exact Or.inl ⟨true, x, hx, hz⟩
      · exact Or.inr ⟨h0, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z1 z2 h
    rcases cls z1 with ⟨b1, x1, hx1, hz1⟩ | ⟨h10, h11⟩ <;>
      rcases cls z2 with ⟨b2, x2, hx2, hz2⟩ | ⟨h20, h21⟩
    · rw [HA b1 x1 z1 hx1 hz1, HA b2 x2 z2 hx2 hz2] at h
      obtain ⟨hc, hx⟩ := List.append_inj h rfl
      have hc' := (List.cons.inj hc).1
      subst hx
      have hb : b1 = b2 := by
        revert hc'
        cases b1 <;> cases b2 <;> cases g x1 <;> decide
      rw [hz1, hz2, hb]
    · rw [HA b1 x1 z1 hx1 hz1, HC z2 h20 h21] at h
      obtain ⟨hc, -⟩ := List.append_inj h rfl
      have e1 := (List.cons.inj hc).1
      have e2 := (List.cons.inj (List.cons.inj hc).2).1
      rw [e1] at e2
      exact absurd e2 (by decide)
    · rw [HC z1 h10 h11, HA b2 x2 z2 hx2 hz2] at h
      obtain ⟨hc, -⟩ := List.append_inj h rfl
      have e1 := (List.cons.inj hc).1
      have e2 := (List.cons.inj (List.cons.inj hc).2).1
      rw [← e1] at e2
      exact absurd e2 (by decide)
    · rw [HC z1 h10 h11, HC z2 h20 h21] at h
      exact List.append_cancel_left h
  · intro z
    rcases cls z with ⟨b, x, hx, hz⟩ | ⟨h0, h1⟩
    · rw [HA b x z hx hz, hz]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      nlinarith [Nat.zero_le (x.length ^ 2)]
    · rw [HC z h0 h1]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · intro x hx
    refine ⟨List.replicate (x.length ^ 3) (!g x) ++ x, ⟨?_, ?_⟩, ?_⟩
    · rw [HA (!g x) x _ hx rfl]
      cases g x <;> rfl
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 3 (by omega : x.length ≠ 0))
      rw [hk]
      rfl
    · intro z' hz'
      rcases cls z' with ⟨b, y, hy, hzy⟩ | ⟨h0, h1⟩
      · rw [HA b y z' hy hzy] at hz'
        obtain ⟨hc, hyx⟩ := List.append_inj hz' rfl
        have hc' := (List.cons.inj hc).1
        subst hyx
        have hb : b = !g y := by
          revert hc'
          cases b <;> cases g y <;> decide
        rw [hzy, hb]
      · rw [HC z' h0 h1] at hz'
        obtain ⟨hc, -⟩ := List.append_inj hz' rfl
        exact absurd (List.cons.inj hc).1 (by decide)
