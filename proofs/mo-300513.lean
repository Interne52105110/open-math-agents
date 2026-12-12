import OMAStatements.S_mo_300513
import Mathlib

/-!
Part 1 is the usual diagram chase in a short exact sequence of complexes: a cocycle `b`
whose image is a coboundary `dC0 c` is corrected by `dB0 b0` with `r0 b0 = c`, and the
difference lies in the image of `i1` by exactness; injectivity of `i2` shows the preimage
is a cocycle. Part 2 is exactness at the middle term. Parts 3 and 4 are direct computations
with the explicit maps.
-/

open OMA.S_mo_300513 in
theorem OMA.solution : type_of% @OMA.S_mo_300513.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ dA1 dB0 dB1 dC0 _ _ i1 _ r0 r1
      _ _ hdB0 hdB1 _ _ _ _ _ _ hr1
      _ hB _ _ hc2 hc3 hk hs hex
    have r1sub : ∀ x y, r1 (x - y) = r1 x - r1 y := by
      intro x y
      have h := hr1.1 (x - y) y
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have dB1sub : ∀ x y, dB1 (x - y) = dB1 x - dB1 y := by
      intro x y
      have h := hdB1.1 (x - y) y
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    have main : ∀ b, dB1 b = 0 →
        (IsCoboundary dC0 (r1 b) ↔ ∃ a, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a)) := by
      intro b hb
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨b0, rfl⟩ := hs c
        have h0 : r1 (b - dB0 b0) = 0 := by rw [r1sub, hc3, hc, sub_self]
        obtain ⟨a, ha⟩ := hex.2 _ h0
        refine ⟨a, hk _ ?_, ?_⟩
        · rw [hc2, ha, dB1sub, hb, hB, sub_self]
        · exact Exists.intro b0 (by rw [ha, sub_sub_cancel])
      · rintro ⟨a, -, x, hx⟩
        exact Exists.intro (r0 x) (by rw [← hc3, ← hx, r1sub, hex.1, sub_zero])
    refine ⟨main, ?_⟩
    intro h b hb hcb
    obtain ⟨a, ha, x, hx⟩ := (main b hb).mp hcb
    obtain ⟨y, hy⟩ := h a ha
    exact Exists.intro (x + y) (by rw [hdB0.1, hy, ← hx, sub_add_cancel])
  · intro _ _ _ _ _ _ _ _ _ iStar _ hi _ hex
    have h0 : iStar 0 = 0 := by
      have h := hi.2 0 0
      rwa [zero_smul, zero_smul] at h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro hk a
      exact hk _ (hex.1 a)
    · intro h v hv
      obtain ⟨u, rfl⟩ := hex.2 v hv
      exact h u
    · intro h v hv
      obtain ⟨u, rfl⟩ := hex.2 v hv
      rw [h u]
      exact h0
    · intro d hd
      exact ⟨iStar d, hd, hex.1 d⟩
  · intro n p q
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, hpn⟩
      by_cases hp : p = 0
      · subst hp
        have e1 : ∀ x, cpGysinPush n 0 0 x = 0 :=
          fun x => if_neg (fun h => Nat.not_succ_le_zero 0 h.2.1)
        have e2 : ∀ x, cpRestrict 0 0 x = x := fun x => if_pos ⟨rfl, rfl⟩
        refine ⟨And.intro (fun u => by rw [e1, e2]) (fun v hv => ⟨0, ?_⟩), ?_⟩
        · rw [e2] at hv
          rw [e1, hv]
        · exact ⟨fun _ => rfl, fun _ v hv => by rwa [e2] at hv⟩
      · have e1 : ∀ x, cpGysinPush n p p x = x :=
          fun x => if_pos ⟨rfl, Nat.pos_of_ne_zero hp, hpn⟩
        have e2 : ∀ x, cpRestrict p p x = 0 := fun x => if_neg (fun h => hp h.1)
        refine ⟨And.intro (fun u => e2 _) (fun v _ => ⟨v, e1 v⟩), ?_⟩
        exact ⟨fun hk => absurd (hk 1 (e2 1)) one_ne_zero, fun h => absurd h hp⟩
    · intro x h
      exact ⟨if_pos h, if_neg (fun h2 => by omega)⟩
    · intro hq x
      exact if_neg (fun h => by omega)
  · intro a b hab
    refine ⟨And.intro ?_ ?_, And.intro ?_ ?_, And.intro ?_ ?_, ?_, ?_⟩
    · exact fun x y => Prod.ext (show (x + y) * a = x * a + y * a by ring)
        (show (x + y) * b = x * b + y * b by ring)
    · exact fun c x => Prod.ext
        (show c • x * a = c • (x * a) by simp only [smul_eq_mul]; ring)
        (show c • x * b = c • (x * b) by simp only [smul_eq_mul]; ring)
    · intro x y
      show b * (x + y).1 - a * (x + y).2 = (b * x.1 - a * x.2) + (b * y.1 - a * y.2)
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro c x
      show b * (c • x).1 - a * (c • x).2 = c • (b * x.1 - a * x.2)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · intro u
      show b * (u * a) - a * (u * b) = 0
      ring
    · intro v hv
      have hv' : b * v.1 - a * v.2 = 0 := hv
      rcases hab with ha | hb
      · refine ⟨v.1 / a, Prod.ext (show v.1 / a * a = v.1 from ?_)
          (show v.1 / a * b = v.2 from ?_)⟩
        · rw [div_mul_eq_mul_div, div_eq_iff ha]
        · rw [div_mul_eq_mul_div, div_eq_iff ha]
          linarith
      · refine ⟨v.2 / b, Prod.ext (show v.2 / b * a = v.1 from ?_)
          (show v.2 / b * b = v.2 from ?_)⟩
        · rw [div_mul_eq_mul_div, div_eq_iff hb]
          linarith
        · rw [div_mul_eq_mul_div, div_eq_iff hb]
    · intro hk
      have h : ((a, b) : ℝ × ℝ) = 0 := hk (a, b) (show b * a - a * b = 0 by ring)
      rcases hab with ha | hb
      · exact ha (congrArg Prod.fst h)
      · exact hb (congrArg Prod.snd h)
    · intro ha hb
      have e : quadricRestrict a b (a, -b) = 2 * a * b :=
        show b * a - a * (-b) = 2 * a * b by ring
      refine ⟨e, ?_⟩
      rw [e]
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
