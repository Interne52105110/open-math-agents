import OMAStatements.S_mo_299073
import Mathlib

/-!
For `m > 1`, `m` is coprime to the primorial of `y` exactly when its least prime factor exceeds `y`.
So the surviving indices split by the least prime factor of `a n`, which lies in `(y, max a]`.
For the second part, take a prime `q > y` and let `a n = q` on `S` and `1` elsewhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  have key : ∀ m y : ℕ, 1 < m → (Nat.Coprime m (primorial y) ↔ y < m.minFac) := by
    intro m y hm
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    constructor
    · intro h
      have h2 : Nat.Coprime m.minFac (primorial y) := Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd m) h
      rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff] at h2
      omega
    · intro h
      apply Nat.coprime_of_dvd
      intro k hk hkm hky
      rw [hk.dvd_primorial_iff] at hky
      have := Nat.minFac_le_of_dvd hk.two_le hkm
      omega
  refine ⟨?_, ?_⟩
  · intro a x y
    have hmaps : ((OMA.S_mo_299073.surviving a x y : Finset ℕ) : Set ℕ).MapsTo
        (fun n => (a n).minFac) (Finset.Ioc y ((Finset.Icc 1 x).sup a)) := by
      intro n hn
      simp only [OMA.S_mo_299073.surviving, Finset.coe_filter, Set.mem_ofPred_eq] at hn
      obtain ⟨hI, h1, hc⟩ := hn
      rw [Finset.coe_Ioc, Set.mem_Ioc]
      refine ⟨(key _ _ h1).1 hc, ?_⟩
      exact (Nat.minFac_le (by omega)).trans (Finset.le_sup (f := a) hI)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_Ioc] at hp
    unfold OMA.S_mo_299073.surviving
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, (key _ _ h1).2 (h2 ▸ hp.1)⟩, h2⟩
  · intro x y S hS
    classical
    obtain ⟨q, hqy, hq⟩ := Nat.exists_infinite_primes (y + 1)
    refine ⟨fun n => if n ∈ S then q else 1, ?_, ?_, ?_⟩
    · intro n
      dsimp only
      split_ifs
      · exact hq.pos
      · exact Nat.one_pos
    · intro N
      refine ⟨max N (x + 1), le_max_left _ _, ?_⟩
      have : max N (x + 1) ∉ S := by
        intro h
        have := Finset.mem_Icc.1 (hS h)
        omega
      simp only [this, if_false]
    · ext n
      unfold OMA.S_mo_299073.surviving
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, _⟩
        by_contra hn
        simp only [hn, if_false, lt_irrefl] at h1
      · intro hn
        refine ⟨hS hn, ?_⟩
        simp only [hn, if_true]
        refine ⟨hq.one_lt, (key _ _ hq.one_lt).2 ?_⟩
        rw [hq.minFac_eq]
        omega
