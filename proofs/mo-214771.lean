import OMAStatements.S_mo_214771
import Mathlib

/-!
lcm a b = a * (b / gcd a b) with 1 ≤ b / gcd a b ≤ n, so every lcm is a product and the lcm
set is a subset of the product set. For n ≥ 2, n * n is a product but not an lcm: from
gcd * lcm = a * b ≤ n * n we get gcd a b = 1 and a * b = n * n, hence a = b = n and
gcd n n = n ≥ 2, a contradiction. So the inclusion is strict.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n pairs lcms products
  have hsub : lcms ⊆ products := by
    intro m hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.1 hb
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    refine Finset.mem_image.2 ⟨(a, b / Nat.gcd a b), Finset.mem_product.2 ⟨ha,
      Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgb) hg,
        le_trans (Nat.div_le_self _ _) hb2⟩⟩, ?_⟩
    show a * (b / Nat.gcd a b) = Nat.lcm a b
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ hgb]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  refine ⟨n * n, Finset.mem_image.2 ⟨(n, n), Finset.mem_product.2 ⟨hnI, hnI⟩, rfl⟩, ?_⟩
  intro hm
  obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 hm
  have he' : Nat.lcm a b = n * n := he
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.1 ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.1 hb
  have h1 := Nat.gcd_mul_lcm a b
  rw [he'] at h1
  have hab' : a * b ≤ n * n := Nat.mul_le_mul ha2 hb2
  have hnn : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  have h2 : Nat.gcd a b * (n * n) ≤ 1 * (n * n) := by
    rw [one_mul, h1]
    exact hab'
  have hg1 : Nat.gcd a b = 1 :=
    le_antisymm (Nat.le_of_mul_le_mul_right h2 hnn) (Nat.gcd_pos_of_pos_left _ (by omega))
  rw [hg1, one_mul] at h1
  have ha3 : a = n := by
    rcases Nat.lt_or_ge a n with hlt | hge
    · have h4 : a * b < n * n := Nat.mul_lt_mul_of_lt_of_le hlt hb2 (by omega)
      rw [← h1] at h4
      exact absurd h4 (lt_irrefl _)
    · omega
  rw [ha3] at h1
  have hb3 : b = n := (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm
  rw [ha3, hb3, Nat.gcd_self] at hg1
  omega
