import OMAStatements.S_mo_277047
import Mathlib

/-!
The zero vector lies in `vectors p n`, so `r p n + 1` is the number of vectors. Upper bound: a
vector `a` satisfies `a i * p^(i+1) ≤ wt ≤ n`, so the values lie in a box of the stated size.
Lower bound: a vector `b` of the smaller box, extended by zero to `Fin (Nat.log p n)`, has weight
at most `m * (n / m) ≤ n`; the extension is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_277047.main := by
  intro p n hp m hm
  have hp0 : ∀ k, 0 < p ^ k := fun k => pow_pos hp.pos k
  have h0 : (0 : Fin (Nat.log p n) → Fin (n+1)) ∈ OMA.S_mo_277047.vectors p n := by
    simp [OMA.S_mo_277047.vectors, OMA.S_mo_277047.wt]
  have hcard : OMA.S_mo_277047.r p n + 1 = (OMA.S_mo_277047.vectors p n).card := by
    unfold OMA.S_mo_277047.r
    exact Finset.card_erase_add_one h0
  rw [hcard]
  have hmem : ∀ a : Fin (Nat.log p n) → Fin (n+1), a ∈ OMA.S_mo_277047.vectors p n ↔
      ∑ i, (a i).val * p ^ (i.val + 1) ≤ n := by
    intro a
    simp [OMA.S_mo_277047.vectors, OMA.S_mo_277047.wt]
  constructor
  · let φ : (Fin m → ℕ) → (Fin (Nat.log p n) → Fin (n+1)) := fun b j =>
      if h : j.val < m then ⟨min (b ⟨j.val, h⟩) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 0
    let P := Fintype.piFinset (fun i : Fin m => Finset.range (n / m / p ^ (i.val + 1) + 1))
    have hP : P.card = ∏ i : Fin m, (n / m / p ^ (i.val + 1) + 1) := by
      simp [P, Fintype.card_piFinset]
    have hbnd : ∀ b ∈ P, ∀ i : Fin m, b i ≤ n / m / p ^ (i.val + 1) := by
      intro b hb i
      have := (Fintype.mem_piFinset.mp hb) i
      rw [Finset.mem_range] at this
      omega
    have hval : ∀ b ∈ P, ∀ (j : Fin (Nat.log p n)) (h : j.val < m),
        (φ b j).val = b ⟨j.val, h⟩ := by
      intro b hb j h
      have h1 : b ⟨j.val, h⟩ ≤ n / m / p ^ (j.val + 1) := hbnd b hb ⟨j.val, h⟩
      have h2 : n / m / p ^ (j.val + 1) ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
      simp only [φ, dif_pos h]
      exact min_eq_left (by omega)
    rw [← hP]
    apply Finset.card_le_card_of_injOn φ
    · intro b hb
      have hb' : b ∈ P := hb
      show φ b ∈ OMA.S_mo_277047.vectors p n
      rw [hmem]
      calc ∑ j : Fin (Nat.log p n), (φ b j).val * p ^ (j.val + 1)
          ≤ ∑ j : Fin (Nat.log p n), (if j.val < m then n / m else 0) := by
            apply Finset.sum_le_sum
            intro j _
            split_ifs with h
            · rw [hval b hb' j h]
              exact (Nat.mul_le_mul_right _ (hbnd b hb' ⟨j.val, h⟩)).trans
                (Nat.div_mul_le_self _ _)
            · simp [φ, h]
        _ = (Finset.univ.filter (fun j : Fin (Nat.log p n) => j.val < m)).card * (n / m) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        _ ≤ m * (n / m) := by
            apply Nat.mul_le_mul_right
            calc _ ≤ (Finset.range m).card := by
                  apply Finset.card_le_card_of_injOn (fun j : Fin (Nat.log p n) => j.val)
                  · intro j hj
                    have hj' : j ∈ Finset.univ.filter (fun j : Fin (Nat.log p n) => j.val < m) :=
                      hj
                    show j.val ∈ Finset.range m
                    rw [Finset.mem_range]
                    exact (Finset.mem_filter.mp hj').2
                  · intro x _ y _ hxy
                    exact Fin.ext hxy
              _ = m := Finset.card_range m
        _ ≤ n := Nat.mul_div_le n m
    · intro b1 hb1 b2 hb2 heq
      funext i
      have hi : i.val < Nat.log p n := lt_of_lt_of_le i.2 hm
      have := congrArg Fin.val (congrFun heq ⟨i.val, hi⟩)
      rw [hval b1 hb1 ⟨i.val, hi⟩ i.2, hval b2 hb2 ⟨i.val, hi⟩ i.2] at this
      exact this
  · let ψ : (Fin (Nat.log p n) → Fin (n+1)) → (Fin (Nat.log p n) → ℕ) := fun a i => (a i).val
    calc (OMA.S_mo_277047.vectors p n).card
        ≤ (Fintype.piFinset (fun i : Fin (Nat.log p n) =>
            Finset.range (n / p ^ (i.val + 1) + 1))).card := by
          apply Finset.card_le_card_of_injOn ψ
          · intro a ha
            have ha' := (hmem a).mp ha
            show ψ a ∈ Fintype.piFinset _
            rw [Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_range]
            have h1 : (a i).val * p ^ (i.val + 1) ≤ n :=
              (Finset.single_le_sum (f := fun j : Fin (Nat.log p n) => (a j).val * p ^ (j.val + 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha'
            have h2 : (a i).val ≤ n / p ^ (i.val + 1) := (Nat.le_div_iff_mul_le (hp0 _)).mpr h1
            show (a i).val < n / p ^ (i.val + 1) + 1
            omega
          · intro a1 _ a2 _ h
            funext i
            exact Fin.ext (congrFun h i)
      _ = _ := by simp [Fintype.card_piFinset]
