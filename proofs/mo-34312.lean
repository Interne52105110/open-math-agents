import OMAStatements.S_mo_34312
import Mathlib

/-!
Write `I n = kseq n` and `q n : L → L ⧸ I n`.
* Each `I n` is solvable (so `I n ≤ radical`): by induction, using that the Killing radical of the
  quotient is solvable (Cartan's criterion, `killingCompl_top_le_radical`) and that an extension of
  a solvable ideal by a solvable ideal is solvable (derived series commute with the surjection `q`).
* The chain is increasing, hence stabilises (`L` is Noetherian) at some `N`.  Then the Killing
  radical of `L ⧸ I N` is zero, so `L ⧸ I N` has trivial radical; the image of `radical L` is a
  solvable ideal of the quotient, hence zero, i.e. `radical L ≤ I N`.
-/

open LieAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro k L _ _ _ _ _
  have hq_surj : ∀ I : LieIdeal k L, Function.Surjective (OMA.S_mo_34312.qhom k L I) :=
    fun I => LieSubmodule.Quotient.surjective_mk' I
  have hq_ker : ∀ (I : LieIdeal k L) (x : L), OMA.S_mo_34312.qhom k L I x = 0 ↔ x ∈ I :=
    fun I _ => LieSubmodule.Quotient.mk_eq_zero I
  have hE : ∀ (I : LieIdeal k L) (j : ℕ) (J : LieIdeal k L),
      derivedSeriesOfIdeal k (L ⧸ I) j (LieIdeal.map (OMA.S_mo_34312.qhom k L I) J) =
        LieIdeal.map (OMA.S_mo_34312.qhom k L I) (derivedSeriesOfIdeal k L j J) := by
    intro I j J
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, ih,
        LieIdeal.map_bracket_eq (OMA.S_mo_34312.qhom k L I) (hq_surj I)]
  have hker_of_map : ∀ (I J : LieIdeal k L),
      LieIdeal.map (OMA.S_mo_34312.qhom k L I) J = ⊥ → J ≤ I := by
    intro I J h x hx
    have hm : OMA.S_mo_34312.qhom k L I x ∈ LieIdeal.map (OMA.S_mo_34312.qhom k L I) J :=
      LieIdeal.mem_map hx
    rw [h, LieSubmodule.mem_bot] at hm
    exact (hq_ker I x).mp hm
  have hsolv : ∀ n : ℕ, OMA.S_mo_34312.kseq k L n ≤ radical k L := by
    intro n
    induction n with
    | zero =>
      show (⊥ : LieIdeal k L) ≤ radical k L
      exact bot_le
    | succ n ih =>
      show LieIdeal.comap (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L n))
        (LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L n) ⊤) ≤ radical k L
      have hK : LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L n) ⊤ ≤
          radical k (L ⧸ OMA.S_mo_34312.kseq k L n) :=
        killingCompl_top_le_radical k (L ⧸ OMA.S_mo_34312.kseq k L n)
      have hKs := (LieIdeal.solvable_iff_le_radical k _ _).mpr hK
      obtain ⟨a, ha⟩ := (isSolvable_iff k _).mp hKs
      rw [LieIdeal.derivedSeries_eq_bot_iff] at ha
      have hIs := (LieIdeal.solvable_iff_le_radical k _ _).mpr ih
      obtain ⟨b, hb⟩ := (isSolvable_iff k _).mp hIs
      rw [LieIdeal.derivedSeries_eq_bot_iff] at hb
      have h1 : LieIdeal.map (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L n))
          (derivedSeriesOfIdeal k L a
            (LieIdeal.comap (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L n))
              (LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L n) ⊤))) = ⊥ := by
        rw [← hE, eq_bot_iff, ← ha]
        exact derivedSeriesOfIdeal_mono LieIdeal.map_comap_le a
      have h2 := hker_of_map _ _ h1
      have h3 : derivedSeriesOfIdeal k L (b + a)
          (LieIdeal.comap (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L n))
            (LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L n) ⊤)) = ⊥ := by
        rw [derivedSeriesOfIdeal_add, eq_bot_iff, ← hb]
        exact derivedSeriesOfIdeal_mono h2 b
      exact (LieIdeal.solvable_iff_le_radical k _ _).mp
        (IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ (b + a)).mpr h3))
  have hmono : ∀ n : ℕ, OMA.S_mo_34312.kseq k L n ≤ OMA.S_mo_34312.kseq k L (n + 1) := by
    intro n x hx
    show x ∈ LieIdeal.comap (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L n))
      (LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L n) ⊤)
    rw [LieIdeal.mem_comap, (hq_ker _ x).mpr hx]
    exact zero_mem _
  have hwf := LieSubmodule.wellFoundedGT_of_noetherian k L L
  obtain ⟨N, hN0⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hwf)
    (⟨OMA.S_mo_34312.kseq k L, monotone_nat_of_le_succ hmono⟩ : ℕ →o LieIdeal k L)
  have hN : ∀ m : ℕ, N ≤ m → OMA.S_mo_34312.kseq k L N = OMA.S_mo_34312.kseq k L m := hN0
  have hKbot : LieIdeal.killingCompl k (L ⧸ OMA.S_mo_34312.kseq k L N) ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hq_surj (OMA.S_mo_34312.kseq k L N) y
    have hx : x ∈ OMA.S_mo_34312.kseq k L (N + 1) := hy
    rw [← hN (N + 1) (Nat.le_succ N)] at hx
    rw [LieSubmodule.mem_bot]
    exact (hq_ker _ x).mpr hx
  have hkil : IsKilling k (L ⧸ OMA.S_mo_34312.kseq k L N) := ⟨hKbot⟩
  have htr : radical k (L ⧸ OMA.S_mo_34312.kseq k L N) = ⊥ := HasTrivialRadical.radical_eq_bot
  have hRle : radical k L ≤ OMA.S_mo_34312.kseq k L N := by
    obtain ⟨c, hc⟩ := (isSolvable_iff k (radical k L)).mp inferInstance
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hc
    have h1 : derivedSeriesOfIdeal k (L ⧸ OMA.S_mo_34312.kseq k L N) c
        (LieIdeal.map (OMA.S_mo_34312.qhom k L (OMA.S_mo_34312.kseq k L N)) (radical k L)) = ⊥ := by
      rw [hE, hc]
      exact LieIdeal.map_eq_bot_iff.mpr bot_le
    have h2 := (LieIdeal.solvable_iff_le_radical k _ _).mp
      (IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ c).mpr h1))
    rw [htr, le_bot_iff] at h2
    exact hker_of_map _ _ h2
  refine ⟨N, fun n hn => le_antisymm (hsolv n) ?_⟩
  rw [← hN n hn]
  exact hRle
