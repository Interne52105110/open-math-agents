import OMAStatements.S_mo_176735
import Mathlib

/-!
The statement is false as formalised (for epsilon = 1/4).  Given delta, take k > 1/delta and the
graph made of a clique on m = 20 (k + 1) vertices, two extra vertices (hubs) both joined to the
clique vertex 0, and k pendant leaves on each hub.  The vector equal to 0 on the clique, to
theta and -theta on the hubs and to 1 and -1 on their leaves, with theta = -sqrt (k / (k + 1)),
satisfies A y = theta D y, so 1 - theta >= 2 - delta is an eigenvalue of the normalized
Laplacian.  On the other hand the boundary of any S has at most n^2 / 4 edges while the volume
is at least m (m - 1), which makes 2 |boundary| / vol < 3/4.
-/

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176735.main) := by
  classical
  intro h
  obtain ⟨δ, hδ, H⟩ := h (1 / 4) (by norm_num)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / δ)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = k0 + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hkδ : 1 / δ < (k : ℝ) := by
    rw [hk]
    push_cast
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 20 * (k + 1) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = m + 2 + 2 * k := ⟨_, rfl⟩
  obtain ⟨θ, hθ2, hθδ⟩ : ∃ θ : ℝ, θ * θ * ((k : ℝ) + 1) = k ∧ 2 - δ ≤ 1 - θ := by
    have hx0 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
    have hx1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hs0 := Real.sqrt_nonneg ((k : ℝ) / ((k : ℝ) + 1))
    have hss := Real.mul_self_sqrt hx0
    have hs1 : Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) ≤ 1 := by nlinarith
    have hxge : 1 - δ ≤ (k : ℝ) / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hδ).mp hkδ
      nlinarith
    refine ⟨-Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)), ?_, ?_⟩
    · rw [neg_mul_neg, hss, div_mul_cancel₀ _ (by positivity)]
    · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  obtain ⟨Y, hY0, hYm, hYm1, hY1, hY2⟩ : ∃ Y : ℕ → ℝ, (∀ j, j < m → Y j = 0) ∧ Y m = θ ∧
      Y (m + 1) = -θ ∧ (∀ j, m + 2 ≤ j → j < m + 2 + k → Y j = 1) ∧
      (∀ j, m + 2 + k ≤ j → Y j = -1) := by
    refine ⟨fun j => if j < m then 0 else if j = m then θ else if j = m + 1 then -θ
      else if j < m + 2 + k then 1 else -1, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      rw [if_pos hj]
    · dsimp only
      rw [if_neg (show ¬ m < m by omega), if_pos (show m = m from rfl)]
    · dsimp only
      rw [if_neg (show ¬ m + 1 < m by omega), if_neg (show ¬ m + 1 = m by omega),
        if_pos (show m + 1 = m + 1 from rfl)]
    · intro j h1 h2
      dsimp only
      rw [if_neg (show ¬ j < m by omega), if_neg (show ¬ j = m by omega),
        if_neg (show ¬ j = m + 1 by omega), if_pos h2]
    · intro j h1
      dsimp only
      rw [if_neg (show ¬ j < m by omega), if_neg (show ¬ j = m by omega),
        if_neg (show ¬ j = m + 1 by omega), if_neg (show ¬ j < m + 2 + k by omega)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → Prop, ∀ i j, R i j ↔ (i ≠ j ∧ ((i < m ∧ j < m) ∨
      (i = 0 ∧ (j = m ∨ j = m + 1)) ∨ (j = 0 ∧ (i = m ∨ i = m + 1)) ∨
      (i = m ∧ m + 2 ≤ j ∧ j < m + 2 + k) ∨ (j = m ∧ m + 2 ≤ i ∧ i < m + 2 + k) ∨
      (i = m + 1 ∧ m + 2 + k ≤ j) ∨ (j = m + 1 ∧ m + 2 + k ≤ i))) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), ∀ a b, G.Adj a b ↔ R a.val b.val :=
    ⟨{ Adj := fun a b => R a.val b.val
       symm := ⟨fun a b hab => by
         have h1 := (hR a.val b.val).mp hab
         exact (hR b.val a.val).mpr (by omega)⟩
       loopless := ⟨fun a ha => ((hR a.val a.val).mp ha).1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → Finset ℕ, ∀ i, N i = (Finset.range n).filter (R i) :=
    ⟨_, fun _ => rfl⟩
  have hN : ∀ i j, j ∈ N i ↔ (j < n ∧ R i j) := by
    intro i j
    rw [hNdef, Finset.mem_filter, Finset.mem_range]
  have hT : ∀ (v : Fin n) (f : ℕ → ℝ),
      ∑ u ∈ G.neighborFinset v, f u.val = ∑ j ∈ N v.val, f j := by
    intro v f
    rw [hNdef, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Finset.sum_filter,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => if_congr (hG v u) rfl rfl
  have hdeg : ∀ v : Fin n, (G.degree v : ℝ) = ((N v.val).card : ℝ) := by
    intro v
    have h1 := hT v (fun _ => (1 : ℝ))
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
    exact h1
  have hK : ∀ i, i < n → ∑ j ∈ N i, Y j = θ * ((N i).card : ℝ) * Y i := by
    intro i hi
    by_cases c1 : i < m
    · rw [hY0 i c1, mul_zero]
      by_cases c0 : i = 0
      · have hA : ∀ c ∈ N i, c ≠ m ∧ c ≠ m + 1 → Y c = 0 := by
          intro c hc hne
          have h1 := (hN i c).mp hc
          rw [hR] at h1
          exact hY0 c (by omega)
        have hB : m ∉ N i → Y m = 0 := by
          intro hmn
          exact absurd ((hN i m).mpr ⟨by omega, (hR i m).mpr (by omega)⟩) hmn
        have hC : m + 1 ∉ N i → Y (m + 1) = 0 := by
          intro hmn
          exact absurd ((hN i (m + 1)).mpr ⟨by omega, (hR i (m + 1)).mpr (by omega)⟩) hmn
        rw [Finset.sum_eq_add m (m + 1) (by omega) hA hB hC, hYm, hYm1]
        ring
      · refine Finset.sum_eq_zero fun c hc => ?_
        have h1 := (hN i c).mp hc
        rw [hR] at h1
        exact hY0 c (by omega)
    · by_cases c2 : i = m
      · rw [c2]
        have hNm : N m = insert 0 (Finset.Ico (m + 2) (m + 2 + k)) := by
          ext j
          rw [hN, hR, Finset.mem_insert, Finset.mem_Ico]
          omega
        have h0 : (0 : ℕ) ∉ Finset.Ico (m + 2) (m + 2 + k) := by
          rw [Finset.mem_Ico]
          omega
        have e1 : ∑ j ∈ Finset.Ico (m + 2) (m + 2 + k), Y j =
            ∑ _j ∈ Finset.Ico (m + 2) (m + 2 + k), (1 : ℝ) :=
          Finset.sum_congr rfl
            (fun j hj => hY1 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
        have e2 : (Finset.Ico (m + 2) (m + 2 + k)).card = k := by
          rw [Nat.card_Ico]
          omega
        rw [hNm, Finset.sum_insert h0, Finset.card_insert_of_notMem h0, e1, Finset.sum_const, e2,
          hY0 0 (by omega), hYm, nsmul_eq_mul]
        push_cast
        linear_combination -hθ2
      · by_cases c3 : i = m + 1
        · rw [c3]
          have hNm : N (m + 1) = insert 0 (Finset.Ico (m + 2 + k) n) := by
            ext j
            rw [hN, hR, Finset.mem_insert, Finset.mem_Ico]
            omega
          have h0 : (0 : ℕ) ∉ Finset.Ico (m + 2 + k) n := by
            rw [Finset.mem_Ico]
            omega
          have e1 : ∑ j ∈ Finset.Ico (m + 2 + k) n, Y j =
              ∑ _j ∈ Finset.Ico (m + 2 + k) n, (-1 : ℝ) :=
            Finset.sum_congr rfl (fun j hj => hY2 j (Finset.mem_Ico.mp hj).1)
          have e2 : (Finset.Ico (m + 2 + k) n).card = k := by
            rw [Nat.card_Ico]
            omega
          rw [hNm, Finset.sum_insert h0, Finset.card_insert_of_notMem h0, e1, Finset.sum_const,
            e2, hY0 0 (by omega), hYm1, nsmul_eq_mul]
          push_cast
          linear_combination hθ2
        · by_cases c4 : i < m + 2 + k
          · have hNl : N i = {m} := by
              ext j
              rw [hN, hR, Finset.mem_singleton]
              omega
            rw [hNl, Finset.sum_singleton, Finset.card_singleton, hYm, hY1 i (by omega) c4,
              Nat.cast_one, mul_one, mul_one]
          · have hNl : N i = {m + 1} := by
              ext j
              rw [hN, hR, Finset.mem_singleton]
              omega
            rw [hNl, Finset.sum_singleton, Finset.card_singleton, hYm1, hY2 i (by omega),
              Nat.cast_one, mul_one]
            ring
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, ∀ u, y u = Y u.val := ⟨_, fun _ => rfl⟩
  have hAy : G.adjMatrix ℝ *ᵥ y = fun i => θ * (G.degree i : ℝ) * y i := by
    funext i
    rw [SimpleGraph.adjMatrix_mulVec_apply, hdeg, hy, ← hK i.val i.isLt, ← hT i Y]
    exact Finset.sum_congr rfl fun u _ => hy u
  have hdpos : ∀ v : Fin n, 0 < G.degree v := by
    intro v
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    by_cases c0 : v.val = 0
    · exact ⟨⟨m, by omega⟩, (hG v ⟨m, by omega⟩).mpr ((hR v.val m).mpr (by omega))⟩
    · by_cases c1 : v.val ≤ m + 1
      · exact ⟨⟨0, by omega⟩, (hG v ⟨0, by omega⟩).mpr ((hR v.val 0).mpr (by omega))⟩
      · by_cases c2 : v.val < m + 2 + k
        · exact ⟨⟨m, by omega⟩, (hG v ⟨m, by omega⟩).mpr ((hR v.val m).mpr (by omega))⟩
        · exact ⟨⟨m + 1, by omega⟩,
            (hG v ⟨m + 1, by omega⟩).mpr ((hR v.val (m + 1)).mpr (by omega))⟩
  have hconn : G.Connected := by
    have hz : 0 < n := by omega
    have h0 : ∀ v : Fin n, G.Reachable ⟨0, hz⟩ v := by
      intro v
      by_cases c0 : v.val = 0
      · obtain rfl : v = ⟨0, hz⟩ := Fin.ext c0
        exact SimpleGraph.Reachable.refl _
      · by_cases c1 : v.val ≤ m + 1
        · exact ((hG ⟨0, hz⟩ v).mpr ((hR 0 v.val).mpr (by omega))).reachable
        · by_cases c2 : v.val < m + 2 + k
          · exact (((hG ⟨0, hz⟩ ⟨m, by omega⟩).mpr ((hR 0 m).mpr (by omega))).reachable).trans
              (((hG ⟨m, by omega⟩ v).mpr ((hR m v.val).mpr (by omega))).reachable)
          · exact (((hG ⟨0, hz⟩ ⟨m + 1, by omega⟩).mpr
              ((hR 0 (m + 1)).mpr (by omega))).reachable).trans
              (((hG ⟨m + 1, by omega⟩ v).mpr ((hR (m + 1) v.val).mpr (by omega))).reachable)
    exact { preconnected := fun u v => (h0 u).symm.trans (h0 v), nonempty := ⟨⟨0, hz⟩⟩ }
  have hsq : ∀ v : Fin n, Real.sqrt (G.degree v : ℝ) ≠ 0 := by
    intro v
    have hp : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hdpos v
    exact (Real.sqrt_pos.mpr hp).ne'
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, ∀ u, x u = Real.sqrt (G.degree u : ℝ) * y u :=
    ⟨_, fun _ => rfl⟩
  have hDx : Matrix.diagonal (fun i : Fin n => (Real.sqrt (G.degree i : ℝ))⁻¹) *ᵥ x = y := by
    funext i
    rw [Matrix.mulVec_diagonal, hx, ← mul_assoc, inv_mul_cancel₀ (hsq i), one_mul]
  have heig : OMA.S_mo_176735.normLap G *ᵥ x = (1 - θ) • x := by
    unfold OMA.S_mo_176735.normLap
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hDx, hAy]
    funext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hx]
    have hd : (G.degree i : ℝ) = Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree i : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have hinv := inv_mul_cancel₀ (hsq i)
    linear_combination (-((Real.sqrt (G.degree i : ℝ))⁻¹ * θ * y i)) * hd -
      (θ * Real.sqrt (G.degree i : ℝ) * y i) * hinv
  have hx0 : x ≠ 0 := by
    intro hx0
    have h1 : y = 0 := by rw [← hDx, hx0, Matrix.mulVec_zero]
    have h2 := congrFun h1 ⟨m + 2, by omega⟩
    rw [hy] at h2
    have h3 := hY1 (m + 2) le_rfl (by omega)
    exact one_ne_zero (h3.symm.trans h2)
  have hspec : (1 - θ) ∈ spectrum ℝ (OMA.S_mo_176735.normLap G) := by
    rw [spectrum.mem_iff]
    intro hu
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    apply hx0
    apply hinj
    rw [Matrix.mulVec_zero, Matrix.sub_mulVec, heig, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  obtain ⟨S, hS⟩ := H n G hconn hdpos ⟨1 - θ, hspec, hθδ⟩
  have hdegN : ∀ v : Fin n, G.degree v = (N v.val).card := by
    intro v
    exact_mod_cast hdeg v
  have hvol : m * (m - 1) ≤ OMA.S_mo_176735.vol G := by
    unfold OMA.S_mo_176735.vol
    rw [Finset.sum_congr rfl (fun v _ => hdegN v),
      Fin.sum_univ_eq_sum_range (fun i => (N i).card) n]
    have hstep : ∀ i ∈ Finset.range m, m - 1 ≤ (N i).card := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hsub : (Finset.range m).erase i ⊆ N i := by
        intro j hj
        rw [Finset.mem_erase, Finset.mem_range] at hj
        rw [hN, hR]
        omega
      calc m - 1 = ((Finset.range m).erase i).card := by
            rw [Finset.card_erase_of_mem hi, Finset.card_range]
        _ ≤ (N i).card := Finset.card_le_card hsub
    calc m * (m - 1) = ∑ _i ∈ Finset.range m, (m - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range m, (N i).card := Finset.sum_le_sum hstep
      _ ≤ ∑ i ∈ Finset.range n, (N i).card :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hbd : 4 * (OMA.S_mo_176735.boundary G S : ℝ) ≤ (n : ℝ) * n := by
    have h1 : OMA.S_mo_176735.boundary G S ≤ S.card * Sᶜ.card := by
      unfold OMA.S_mo_176735.boundary
      exact (Finset.card_filter_le _ _).trans (Finset.card_product S Sᶜ).le
    have h2 : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have h1' : (OMA.S_mo_176735.boundary G S : ℝ) ≤ (S.card : ℝ) * (Sᶜ.card : ℝ) := by
      exact_mod_cast h1
    have h2' : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast h2
    rw [← h2']
    nlinarith [sq_nonneg ((S.card : ℝ) - (Sᶜ.card : ℝ))]
  have hmR : (m : ℝ) = 20 * ((k : ℝ) + 1) := by exact_mod_cast hm
  have hnR : (n : ℝ) = (m : ℝ) + 2 + 2 * (k : ℝ) := by exact_mod_cast hn
  have hvolR : (m : ℝ) * ((m : ℝ) - 1) ≤ (OMA.S_mo_176735.vol G : ℝ) := by
    have h1 : ((m * (m - 1) : ℕ) : ℝ) ≤ (OMA.S_mo_176735.vol G : ℝ) := by exact_mod_cast hvol
    rwa [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one] at h1
  have hmm : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    rw [hmR]
    nlinarith [sq_nonneg (k : ℝ)]
  have hvpos : (0 : ℝ) < (OMA.S_mo_176735.vol G : ℝ) := lt_of_lt_of_le hmm hvolR
  rw [le_div_iff₀ hvpos] at hS
  have e1 : 3 * ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * ((n : ℝ) * n) := by linarith
  rw [hnR, hmR] at e1
  nlinarith [sq_nonneg (k : ℝ)]
