import OMAStatements.S_mo_262598
import Mathlib

/-!
Sylow counts divide the other prime and are one modulo their own prime. Both subgroups are therefore normal and commute. Multiply elements of the two prime orders.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262598.main := by
  have cyclic (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
      (nd : ¬ p ∣ q - 1) (G : Type) [Group G] (hg : Nat.card G = p * q) : IsCyclic G := by
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
    have unique (r s : ℕ) [Fact r.Prime] (hs : s.Prime) (h : Nat.card G = r * s)
        (hn : ¬ r ∣ s - 1) (R : Sylow r G) : R.Normal := by
      have hd := R.dvd_card_of_dvd_card (h.symm ▸ dvd_mul_right r s)
      have hd' : R.index ∣ s := by
        apply Nat.dvd_of_mul_dvd_mul_left (Fact.out : r.Prime).pos
        rw [← h, ← R.card_mul_index]
        exact mul_dvd_mul hd (dvd_refl _)
      have hc : Nat.card (Sylow r G) = 1 := by
        rcases (Nat.dvd_prime hs).mp (R.card_dvd_index.trans hd') with he | he
        · exact he
        · have hm := (card_sylow_modEq_one r G).symm
          rw [he] at hm
          exact (hn ((Nat.modEq_iff_dvd' hs.one_le).mp hm)).elim
      have := (Nat.card_eq_one_iff_unique.mp hc).1
      exact R.normal_of_subsingleton
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    let P : Sylow p G := Classical.arbitrary _
    let Q : Sylow q G := Classical.arbitrary _
    have np := unique p q hq hg nd P
    have nq := unique q p hp (hg.trans (mul_comm _ _))
      (fun h => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h; omega) Q
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p
      (P.dvd_card_of_dvd_card (hg.symm ▸ dvd_mul_right p q))
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q
      (Q.dvd_card_of_dvd_card (hg.symm ▸ dvd_mul_left q p))
    have hc := Subgroup.commute_of_normal_of_disjoint _ _ np nq
      (IsPGroup.disjoint_of_ne p q lt.ne _ _ P.isPGroup' Q.isPGroup') x y x.property y.property
    apply isCyclic_of_orderOf_eq_card ((x : G) * (y : G))
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime, Subgroup.orderOf_coe, Subgroup.orderOf_coe,
      hx, hy, hg]
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hx, hy]
    exact (Nat.coprime_primes hp hq).mpr lt.ne
  have iso (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
      (nd : ¬ p ∣ q - 1) (G H : Type) [Group G] [Group H]
      (hg : Nat.card G = p * q) (hh : Nat.card H = p * q) : Nonempty (G ≃* H) := by
    have := cyclic p q hp hq lt nd G hg
    have := cyclic p q hp hq lt nd H hh
    exact ⟨mulEquivOfCyclicCardEq (hg.trans hh.symm)⟩
  exact ⟨fun p q hp hq lt nd => ⟨cyclic p q hp hq lt nd, iso p q hp hq lt nd⟩,
    by decide, iso 3 5 (by decide) (by decide) (by decide) (by decide)⟩
