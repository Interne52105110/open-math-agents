import OMAStatements.S_mo_413429
import Mathlib

/-!
Classical 5/8 bound. If G is not abelian, the center has index at least 4 (index 1 means abelian,
index 2 or 3 makes G/Z cyclic, hence G abelian). Commuting pairs are counted as the sum of the
centralizer sizes; a non-central element has a proper centralizer, of size at most |G|/2.
Hence 2K <= N^2 + N |Z| and 8K <= 5 N^2, contradicting commProb > 5/8.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413429.main := by
  intro G _ _ h a b
  classical
  by_contra hab
  have _ : Fintype G := Fintype.ofFinite G
  have hZ : 4 * Nat.card (Subgroup.center G) ≤ Nat.card G := by
    have hmul := (Subgroup.center G).card_mul_index
    have hne0 : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hne1 : (Subgroup.center G).index ≠ 1 := by
      intro h1
      rw [Subgroup.index_eq_one] at h1
      apply hab
      have ha : a ∈ Subgroup.center G := h1 ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.1 ha b).symm
    have hp : ∀ p : ℕ, p.Prime → (Subgroup.center G).index ≠ p := by
      intro p hp hi
      have _ : Fact p.Prime := ⟨hp⟩
      have _ : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hi
      apply hab
      exact ((QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk'])).is_comm.comm a b
    have h2 := hp 2 Nat.prime_two
    have h3 := hp 3 Nat.prime_three
    have h4 : 4 ≤ (Subgroup.center G).index := by omega
    calc 4 * Nat.card (Subgroup.center G)
        ≤ (Subgroup.center G).index * Nat.card (Subgroup.center G) := Nat.mul_le_mul_right _ h4
      _ = Nat.card G := by rw [mul_comm]; exact hmul
  have hK : Nat.card {p : G × G // Commute p.1 p.2} =
      ∑ g : G, Nat.card (Subgroup.centralizer {g}) := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y : G => Commute x y)),
      Nat.card_sigma]
    refine Finset.sum_congr rfl (fun g _ => Nat.card_congr (Equiv.subtypeEquivRight (fun y => ?_)))
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun hy => hy.eq.symm, fun hy => hy.symm⟩
  have hc : ∀ g : G, 2 * Nat.card (Subgroup.centralizer {g}) ≤
      Nat.card G + (if g ∈ Subgroup.center G then Nat.card G else 0) := by
    intro g
    split_ifs with hg
    · have := Subgroup.card_le_card_group (Subgroup.centralizer {g})
      omega
    · have hm := (Subgroup.centralizer {g}).card_mul_index
      have h0 : (Subgroup.centralizer {g}).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : (Subgroup.centralizer {g}).index ≠ 1 := by
        rw [Ne, Subgroup.index_eq_one]
        intro ht
        apply hg
        rw [Subgroup.mem_center_iff]
        intro k
        have hk : k ∈ Subgroup.centralizer {g} := ht ▸ Subgroup.mem_top k
        exact Subgroup.mem_centralizer_singleton_iff.1 hk
      have h2 : 2 ≤ (Subgroup.centralizer {g}).index := by omega
      have h3 : 2 * Nat.card (Subgroup.centralizer {g}) ≤ Nat.card G :=
        calc 2 * Nat.card (Subgroup.centralizer {g})
            ≤ (Subgroup.centralizer {g}).index * Nat.card (Subgroup.centralizer {g}) :=
              Nat.mul_le_mul_right _ h2
          _ = Nat.card G := by rw [mul_comm]; exact hm
      omega
  have hsum : 2 * Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card G * Nat.card G + Nat.card G * Nat.card (Subgroup.center G) := by
    rw [hK, Finset.mul_sum]
    calc ∑ g : G, 2 * Nat.card (Subgroup.centralizer {g})
        ≤ ∑ g : G, (Nat.card G + (if g ∈ Subgroup.center G then Nat.card G else 0)) :=
          Finset.sum_le_sum (fun g _ => hc g)
      _ = Nat.card G * Nat.card G + Nat.card G * Nat.card (Subgroup.center G) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          smul_eq_mul, add_zero, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        ring
  have hN : 0 < Nat.card G := Nat.card_pos
  have h8 : 8 * Nat.card {p : G × G // Commute p.1 p.2} ≤ 5 * (Nat.card G * Nat.card G) := by
    nlinarith
  rw [commProb_def, lt_div_iff₀ (by positivity)] at h
  have h8' : (8 * Nat.card {p : G × G // Commute p.1 p.2} : ℚ) ≤
      5 * ((Nat.card G : ℚ) * Nat.card G) := by exact_mod_cast h8
  nlinarith
