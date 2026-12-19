import OMAStatements.S_mo_221026
import Mathlib

/-!
Take C = budget k + 1. A tuple x gives multiplicities a, the list raw p a k (entries p j - 1)
padded with ones up to total n. Its Betti number is 2^pad times the product of p j ^ a j, and the
valuation v i of it recovers a i, so equal classes give equal tuples.
-/

open OMA.S_mo_221026 in
theorem OMA.solution : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v h0 hcons hp hv1 hv2 hvp k
  have hcs : ∀ d m l, (copies d m l).sum = m * d + l.sum := by
    intro d m l
    induction m with
    | zero => simp [copies]
    | succ m ih =>
      simp only [copies, List.sum_cons, ih]
      ring
  have hcm : ∀ d m l, ∀ e ∈ copies d m l, e = d ∨ e ∈ l := by
    intro d m l
    induction m with
    | zero =>
      intro e he
      simp only [copies] at he
      exact Or.inr he
    | succ m ih =>
      intro e he
      simp only [copies, List.mem_cons] at he
      rcases he with h | h
      · exact Or.inl h
      · exact ih e h
  have hcb : ∀ d m l, 0 < d → betti (cls (copies d m l)) = (d+1)^m * betti (cls l) := by
    intro d m l hd
    induction m with
    | zero => simp [copies]
    | succ m ih =>
      simp only [copies]
      rw [hcons _ _ hd, ih]
      ring
  have hv2pow : ∀ i m N, 0 < N → v i (2^m * N) = v i N := by
    intro i m N hN
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_comm (2^m) 2, mul_assoc, hv2 _ _ (Nat.mul_pos (pow_pos (by norm_num) _) hN), ih]
  have hvppow : ∀ i j e N, 0 < N → v i (p j ^ e * N) = v i N + if i = j then e else 0 := by
    intro i j e N hN
    have hpj : 0 < p j := by
      have := hp j
      omega
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, mul_comm (p j ^ e) (p j), mul_assoc,
        hvp _ _ _ (Nat.mul_pos (pow_pos hpj _) hN), ih]
      split_ifs <;> omega
  have hrs : ∀ (a : ℕ → ℕ) (M j : ℕ), (∀ i < j, a i ≤ M) → (raw p a j).sum ≤ M * budget p j := by
    intro a M j
    induction j with
    | zero => simp [raw]
    | succ j ih =>
      intro h
      simp only [raw, budget]
      rw [hcs, mul_add]
      have h1 := ih (fun i hi => h i (by omega))
      have h2 : a j * (p j - 1) ≤ M * (p j - 1) := Nat.mul_le_mul_right _ (h j (by omega))
      omega
  have hrp : ∀ (a : ℕ → ℕ) (j : ℕ), ∀ e ∈ raw p a j, 0 < e := by
    intro a j
    induction j with
    | zero => simp [raw]
    | succ j ih =>
      intro e he
      simp only [raw] at he
      rcases hcm _ _ _ e he with h | h
      · have := hp j
        omega
      · exact ih e h
  have hrv : ∀ (a : ℕ → ℕ) (j : ℕ), 0 < betti (cls (raw p a j)) ∧
      ∀ i, v i (betti (cls (raw p a j))) = if i < j then a i else 0 := by
    intro a j
    induction j with
    | zero => exact ⟨by simp [raw, h0], fun i => by simp [raw, h0, hv1]⟩
    | succ j ih =>
      obtain ⟨hpos, hval⟩ := ih
      have hpj : 0 < p j - 1 := by
        have := hp j
        omega
      have heq : betti (cls (raw p a (j+1))) = p j ^ a j * betti (cls (raw p a j)) := by
        simp only [raw]
        rw [hcb _ _ _ hpj, Nat.sub_add_cancel (by omega)]
      rw [heq]
      refine ⟨Nat.mul_pos (pow_pos (by omega) _) hpos, fun i => ?_⟩
      rw [hvppow _ _ _ _ hpos, hval i]
      split_ifs <;> subst_vars <;> omega
  refine ⟨budget p k + 1, Nat.succ_pos _, fun n => ?_⟩
  generalize hM : n / (budget p k + 1) = M
  have hMb : M * budget p k ≤ n := by
    rw [← hM]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.div_mul_le_self _ _)
  let a : (Fin k → Fin (M+1)) → ℕ → ℕ := fun x j => if h : j < k then (x ⟨j, h⟩ : ℕ) else 0
  have hS : ∀ x, (raw p (a x) k).sum ≤ n := by
    intro x
    refine le_trans (hrs (a x) M k (fun i hi => ?_)) hMb
    simp only [a, dif_pos hi]
    have := (x ⟨i, hi⟩).isLt
    omega
  have key : ∀ (i : Fin k) (z : Fin k → Fin (M+1)),
      v i (betti (cls (copies 1 (n - (raw p (a z) k).sum) (raw p (a z) k)))) = (z i : ℕ) := by
    intro i z
    obtain ⟨hpz, hvz⟩ := hrv (a z) k
    rw [hcb _ _ _ Nat.one_pos, show (1+1 : ℕ) = 2 from rfl, hv2pow _ _ _ hpz, hvz, if_pos i.isLt]
    simp [a]
  refine ⟨fun x => copies 1 (n - (raw p (a x) k).sum) (raw p (a x) k), fun x => ⟨?_, ?_⟩,
    fun x y hxy => ?_⟩
  · rw [hcs]
    have := hS x
    omega
  · intro d hd
    rcases hcm _ _ _ d hd with h | h
    · omega
    · exact hrp _ _ d h
  · funext i
    apply Fin.ext
    have := key i x
    rw [show cls (copies 1 (n - (raw p (a x) k).sum) (raw p (a x) k)) =
      cls (copies 1 (n - (raw p (a y) k).sum) (raw p (a y) k)) from hxy, key i y] at this
    exact this.symm
