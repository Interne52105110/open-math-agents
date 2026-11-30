import OMAStatements.S_mo_283066

/-!
# The largest product with two factor pairs

If `a b = c d` with `(a, b) ≠ (c, d), (d, c)`, write `a = y g`, `c = z g` with `y, z` coprime
(`g = gcd a c`). Then `y ∣ d`, say `d = y w`, and `b = z w`. The four factors are
`y g, z w, z g, y w`, with `y ≠ z` and `g ≠ w`. With `Y = max y z` and `G = max g w` we get
`Y G ≤ n` and `u = y z g w ≤ Y (Y - 1) G (G - 1)`, which is at most `score p (n / p)` for
`p = min Y G ≤ √n`. Conversely `p q · (p - 1)(q - 1) = p (q - 1) · (p - 1) q` realises every
value `score p (n / p)`.
-/

namespace MO283066

open OMA.S_mo_283066

theorem score_mono (p q q' : ℕ) (h : q ≤ q') : score p q ≤ score p q' := by
  unfold score
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem bound (n Y G : ℕ) (hY : 2 ≤ Y) (hG : 2 ≤ G) (hn : Y * G ≤ n) :
    Y * (Y - 1) * (G * (G - 1)) ≤ largest n := by
  have key : ∀ p q : ℕ, 2 ≤ p → p ≤ q → p * q ≤ n →
      p * (p - 1) * (q * (q - 1)) ≤ largest n := by
    intro p q hp hpq hpqn
    have h1 : p ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hpqn)
    have h2 : q ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hpqn)
    have h3 : score p (n / p) ≤ largest n :=
      Finset.le_sup (f := fun p => score p (n / p)) (Finset.mem_Icc.mpr ⟨hp, h1⟩)
    exact (score_mono p q (n / p) h2).trans h3
  rcases le_total Y G with h | h
  · exact key Y G hY h hn
  · have h1 := key G Y hG h (by rw [mul_comm]; exact hn)
    rw [mul_comm] at h1
    exact h1

theorem step (n Y Z G W : ℕ) (hZ : 0 < Z) (hZY : Z < Y) (hW : 0 < W) (hWG : W < G)
    (hn : Y * G ≤ n) : Y * Z * (G * W) ≤ largest n := by
  have h1 : Z ≤ Y - 1 := Nat.le_sub_one_of_lt hZY
  have h2 : W ≤ G - 1 := Nat.le_sub_one_of_lt hWG
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left Y h1) (Nat.mul_le_mul_left G h2)).trans
    (bound n Y G (by omega) (by omega) hn)

end MO283066

open OMA.S_mo_283066 in
theorem OMA.solution : type_of% @OMA.S_mo_283066.main := by
  intro n
  constructor
  · by_cases hne : (Finset.Icc 2 n.sqrt).Nonempty
    · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun p => score p (n / p))
      rw [Finset.mem_Icc] at hp
      right
      show HasTwoFactorPairs n (largest n)
      have hl : largest n = score p (n / p) := hsup
      rw [hl]
      have hpp : p * p ≤ n := Nat.le_sqrt.mp hp.2
      have hq : p ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).mpr hpp
      have hqn : p * (n / p) ≤ n := Nat.mul_div_le n p
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q', n / (p' + 2) = q' + 2 := ⟨n / (p' + 2) - 2, by omega⟩
      rw [hq'] at hqn ⊢
      have ep : p' + 2 - 1 = p' + 1 := by omega
      have eq : q' + 2 - 1 = q' + 1 := by omega
      have e1 : (p' + 2) * (q' + 2) * ((p' + 1) * (q' + 1)) = score (p' + 2) (q' + 2) := by
        unfold score
        rw [ep, eq]
        ring
      have e2 : (p' + 2) * (q' + 1) * ((p' + 1) * (q' + 2)) = score (p' + 2) (q' + 2) := by
        unfold score
        rw [ep, eq]
        ring
      refine ⟨(p' + 2) * (q' + 2), (p' + 1) * (q' + 1), (p' + 2) * (q' + 1),
        (p' + 1) * (q' + 2), by positivity, by positivity, by positivity, by positivity,
        hqn, by nlinarith, by nlinarith, by nlinarith, e1, e2, ?_, ?_⟩
      · intro h
        have h1 := (Prod.mk.inj h).1
        nlinarith
      · intro h
        have h1 := (Prod.mk.inj h).1
        nlinarith
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      show largest n = 0
      unfold largest
      rw [hne, Finset.sup_empty]
      rfl
  · rintro u (rfl | ⟨a, b, c, d, ha, hb, hc, hd, han, hbn, hcn, hdn, hab, hcd, h1, h2⟩)
    · exact Nat.zero_le _
    · have hac : a ≠ c := by
        rintro rfl
        have h3 : b = d := Nat.eq_of_mul_eq_mul_left ha (hab.trans hcd.symm)
        exact h1 (by rw [h3])
      have had : a ≠ d := by
        rintro rfl
        have h3 : a * b = a * c := by rw [hab, ← hcd, mul_comm]
        have h4 : b = c := Nat.eq_of_mul_eq_mul_left ha h3
        exact h2 (by rw [h4])
      obtain ⟨y, z, hcop, hay, hcz⟩ := Nat.exists_coprime a c
      set g := Nat.gcd a c with hg
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left c ha
      have hy : 0 < y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · rw [h, zero_mul] at hay
          omega
        · exact h
      have hz : 0 < z := by
        rcases Nat.eq_zero_or_pos z with h | h
        · rw [h, zero_mul] at hcz
          omega
        · exact h
      have hyb : y * b = z * d := by
        have h3 : g * (y * b) = g * (z * d) := by
          calc g * (y * b) = (y * g) * b := by ring
            _ = a * b := by rw [← hay]
            _ = c * d := hab.trans hcd.symm
            _ = (z * g) * d := by rw [← hcz]
            _ = g * (z * d) := by ring
        exact Nat.eq_of_mul_eq_mul_left hgpos h3
      have hyd : y ∣ d := hcop.dvd_of_dvd_mul_left (Dvd.intro b hyb)
      obtain ⟨w, rfl⟩ := hyd
      have hbzw : b = z * w := by
        have h3 : y * b = y * (z * w) := by rw [hyb]; ring
        exact Nat.eq_of_mul_eq_mul_left hy h3
      have hw : 0 < w := by
        rcases Nat.eq_zero_or_pos w with h | h
        · rw [h, mul_zero] at hd
          omega
        · exact h
      have hyz : y ≠ z := by
        intro h
        apply hac
        rw [hay, hcz, h]
      have hgw : g ≠ w := by
        intro h
        apply had
        rw [hay, h]
      have hu : u = y * g * (z * w) := by rw [← hab, hay, hbzw]
      rw [hay] at han
      rw [hbzw] at hbn
      rw [hcz] at hcn
      rcases lt_or_gt_of_ne hyz with hlt | hlt <;> rcases lt_or_gt_of_ne hgw with hlt' | hlt'
      · -- y < z, g < w
        have h3 := MO283066.step n z y w g hy hlt hgpos hlt' hbn
        calc u = z * y * (w * g) := by rw [hu]; ring
          _ ≤ largest n := h3
      · -- y < z, w < g
        have h3 := MO283066.step n z y g w hy hlt hw hlt' hcn
        calc u = z * y * (g * w) := by rw [hu]; ring
          _ ≤ largest n := h3
      · -- z < y, g < w
        have h3 := MO283066.step n y z w g hz hlt hgpos hlt' hdn
        calc u = y * z * (w * g) := by rw [hu]; ring
          _ ≤ largest n := h3
      · -- z < y, w < g
        have h3 := MO283066.step n y z g w hz hlt hw hlt' han
        calc u = y * z * (g * w) := by rw [hu]; ring
          _ ≤ largest n := h3
