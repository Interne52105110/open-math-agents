import OMAStatements.S_mo_363258
import Mathlib

/-!
Part 1 is direct expansion using `d² = ι² = b² = j² = 0` and the pairing rules;
the Kronecker identity is proved by induction on the truncation length, the
defect being `⟨c_N, ι ω_{N-1}⟩`. Part 2 reduces to the vanishing of the double sum
`∑_{a,b} u_a u_b j_a j_b x`, proved by induction on the rank using
`j_a² = 0` and `j_a j_b + j_b j_a = 0` (no division by 2 needed).
Part 3: `b_eS y` only depends on the coordinates `y_k 2`, so every sequence with
vanishing `e`-coordinate is a cycle; the canonical representative is obtained by
adding `b_eS w` with `w_k = z_k(S) • e`.
-/

open OMA.S_mo_363258 in
theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d ι b j pair hdd hιι hbb hjj hpb hpj d_e b_BM b_ord
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      refine ⟨by simp only [d_e, hdd], fun k => ?_⟩
      rcases k with _ | k <;> simp only [d_e, map_sub, hdd, hιι] <;> abel
    · intro c
      refine ⟨by simp only [b_BM, hbb], fun k => ?_⟩
      rcases k with _ | k <;> simp only [b_BM, map_sub, hbb, hjj] <;> abel
    · intro c k
      simp only [b_ord, map_sub, hbb, hjj]
      abel
    · intro c x
      simp only [map_add, AddMonoidHom.add_apply, hpb, hpj]
      abel
    · intro N c ω hcN
      have key : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), pair (b_ord c k) (ω k) =
          ∑ k ∈ Finset.range (m + 1), pair (c k) (d_e ω k) - pair (c (m + 1)) (ι (ω m)) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          show pair (b (c 0) - j (c 1)) (ω 0) = pair (c 0) (d (ω 0)) - pair (c 1) (ι (ω 0))
          rw [map_sub, AddMonoidHom.sub_apply, hpb, hpj]
        | succ m ih =>
          rw [Finset.sum_range_succ (fun k => pair (b_ord c k) (ω k)), ih,
            Finset.sum_range_succ (fun k => pair (c k) (d_e ω k)) (m + 1)]
          have h1 : d_e ω (m + 1) = d (ω (m + 1)) - ι (ω m) := rfl
          have h2 : b_ord c (m + 1) = b (c (m + 1)) - j (c (m + 1 + 1)) := rfl
          rw [h1, h2]
          simp only [map_sub, AddMonoidHom.sub_apply, hpb, hpj]
          abel
      rw [Fin.sum_univ_eq_sum_range (fun k => pair (b_ord c k) (ω k)) N,
        Fin.sum_univ_eq_sum_range (fun k => pair (c k) (d_e ω k)) N]
      rcases N with _ | m
      · simp
      · rw [key m, hcN, map_zero, AddMonoidHom.zero_apply, sub_zero]
  · intro R C _ _ _ r b j u hbb hjj hanti b_e x
    have hsum : ∀ (r : ℕ) (f : Fin r → Fin r → C), (∀ a, f a a = 0) →
        (∀ a b', f a b' + f b' a = 0) → ∑ a, ∑ b', f a b' = 0 := by
      intro r
      induction r with
      | zero => intro f _ _; simp
      | succ r ih =>
        intro f hd ha
        simp only [Fin.sum_univ_succ, Finset.sum_add_distrib, hd, zero_add]
        rw [ih (fun a b' => f a.succ b'.succ) (fun a => hd _) (fun a b' => ha _ _), add_zero,
          ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun b' _ => ha _ _
    have hT : ∑ a : Fin r, u a • j a (∑ b' : Fin r, u b' • j b' x) = 0 := by
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
      exact hsum r (fun a b' => (u a * u b') • j a (j b' x))
        (fun a => by simp only [hjj, smul_zero])
        (fun a b' => by simp only [mul_comm (u b') (u a), ← smul_add, hanti, smul_zero])
    have e1 : b (b x - ∑ a : Fin r, u a • j a x) = -∑ a : Fin r, u a • b (j a x) := by
      rw [map_sub, hbb, map_sum, zero_sub]
      simp only [map_smul]
    have e2 : ∑ a : Fin r, u a • j a (b x - ∑ a : Fin r, u a • j a x) =
        ∑ a : Fin r, u a • j a (b x) - ∑ a : Fin r, u a • j a (∑ b' : Fin r, u b' • j b' x) := by
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    simp only [b_e]
    rw [e1, e2, hT, sub_zero]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · intro bS jS b_eS N0 S0 e0 σ0
    have hcyc : ∀ y : ℕ → (Fin 4 → ℤ), (∀ k, y k 2 = 0) → b_eS y = 0 := by
      intro y hy
      funext k i
      rcases k with _ | k
      · fin_cases i
        · show y 0 2 = 0
          exact hy 0
        · show -y 0 2 = 0
          rw [hy, neg_zero]
        · rfl
        · rfl
      · fin_cases i
        · show y (k + 1) 2 - 0 = 0
          rw [hy, sub_zero]
        · show -y (k + 1) 2 - 0 = 0
          rw [hy, neg_zero, sub_zero]
        · rfl
        · show 0 - y k 2 = 0
          rw [hy, sub_zero]
    have hcyc2 : ∀ z : ℕ → (Fin 4 → ℤ), b_eS z = 0 → ∀ k, z k 2 = 0 := by
      intro z hz k
      have hk := congrFun (congrFun hz k) 0
      rcases k with _ | k
      · exact hk
      · have h' : z (k + 1) 2 - 0 = 0 := hk
        rwa [sub_zero] at h'
    refine ⟨?_, ?_, ?_, fun c => hcyc _ fun k => by rcases k with _ | k <;> rfl, ?_, ?_, ?_, ?_⟩
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro v i
      fin_cases i <;> rfl
    · intro eConst
      refine ⟨?_, ?_, fun k => ?_⟩
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
    · intro z hz k
      have h2 := hcyc2 z hz k
      refine ⟨h2, ?_⟩
      funext i
      fin_cases i
      · exact h2
      · show -z k 2 = 0
        rw [h2, neg_zero]
      · rfl
      · rfl
    · intro z hz
      have hz2 := hcyc2 z hz
      refine ⟨fun k i => z k i + b_eS (fun k i => if i = 2 then z k 1 else 0) k i,
        fun k i => if i = 2 then z k 1 else 0, ?_, ?_, fun k i => rfl, ?_⟩
      · funext k i
        rcases k with _ | k
        · fin_cases i
          · show z 0 2 + 0 = 0
            rw [hz2, add_zero]
          · show -(z 0 2 + 0) = 0
            rw [hz2, add_zero, neg_zero]
          · rfl
          · rfl
        · fin_cases i
          · show z (k + 1) 2 + (0 - 0) - 0 = 0
            rw [hz2, sub_zero, sub_zero, add_zero]
          · show -(z (k + 1) 2 + (0 - 0)) - 0 = 0
            rw [hz2, sub_zero, sub_zero, add_zero, neg_zero]
          · rfl
          · rcases k with _ | k
            · show 0 - (z 0 2 + 0) = 0
              rw [hz2, add_zero, sub_zero]
            · show 0 - (z (k + 1) 2 + (0 - 0)) = 0
              rw [hz2, sub_zero, add_zero, sub_zero]
      · intro k
        rcases k with _ | k
        · refine ⟨?_, ?_⟩
          · show z 0 1 + -z 0 1 = 0
            exact add_neg_cancel _
          · show z 0 2 + 0 = 0
            simp [hz2]
        · refine ⟨?_, ?_⟩
          · show z (k + 1) 1 + (-z (k + 1) 1 - 0) = 0
            rw [sub_zero, add_neg_cancel]
          · show z (k + 1) 2 + (0 - 0) = 0
            simp [hz2]
      · intro K hK k hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h1 := hK (k' + 1) (by omega)
        have h2 := hK k' (by omega)
        funext i
        fin_cases i
        · show z (k' + 1) 0 + (z (k' + 1) 1 - 0) = 0
          simp [h1]
        · show z (k' + 1) 1 + (-z (k' + 1) 1 - 0) = 0
          simp [h1]
        · show z (k' + 1) 2 + (0 - 0) = 0
          simp [h1]
        · show z (k' + 1) 3 + (0 - z k' 1) = 0
          simp [h1, h2]
    · intro z₁ z₂ w h₁ h₂ hd
      have hw : ∀ k, w k 2 = 0 := by
        intro k
        have e := hd k 1
        rw [(h₁ k).1, (h₂ k).1, sub_zero] at e
        rcases k with _ | k
        · have e' : (0 : ℤ) = -w 0 2 := e
          linarith
        · have e' : (0 : ℤ) = -w (k + 1) 2 - 0 := e
          linarith
      have hb := hcyc w hw
      funext k i
      have e := hd k i
      rw [hb] at e
      exact sub_eq_zero.1 e
