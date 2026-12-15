import OMAStatements.S_mo_312399
import Mathlib

/-!
Count half edges twice. Under contraction, each new vertex receives the sum
of the quantities twice weight plus valence minus two over its old vertices.
Summing gives genus preservation, and paths project by skipping the deleted edge.
-/

open OMA.S_mo_312399 in
theorem OMA.solution : type_of% @OMA.S_mo_312399.main := by
  intro g hg
  have count (G : DualGraph) (v : Fin G.n) :
      G.deg v = (∑ e, if G.s e = v then 1 else 0) +
        ∑ e, if G.t e = v then 1 else 0 := by
    simp [DualGraph.deg]
  have total (G : DualGraph) : ∑ v, G.deg v = G.m + G.m := by
    simp only [count, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => if G.t e = v then 1 else 0)]
    simp
  have data (G H : DualGraph) (e : Fin G.m) (hc : G.ContractsAt e H) :
      ∃ (q : Fin G.n → Fin H.n) (E : {i : Fin G.m // i ≠ e} ≃ Fin H.m),
        Function.Surjective q ∧ q (G.s e) = q (G.t e) ∧
        (∀ i, H.s (E i) = q (G.s i.val) ∧ H.t (E i) = q (G.t i.val)) ∧
        (∀ y, H.w y + (∑ x, if q x = y then 1 else 0) =
          (∑ x, if q x = y then G.w x else 0) + 1 + (if q (G.s e) = y then 1 else 0)) ∧
        ((∀ v, 1 ≤ G.w v) → ∀ v, 1 ≤ H.w v) := by
    rcases hc with ⟨hl, V, E, he, hw⟩ | ⟨hn, q, E, hs, hq, hf, he, hw, ho⟩
    · refine ⟨V, E, V.surjective, congrArg V hl, he, ?_, ?_⟩
      · intro y
        obtain ⟨v, rfl⟩ := V.surjective y
        simp only [hw, V.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases h : v = G.s e
        · simp [h, Nat.add_assoc]
        · simp [h, Ne.symm h]
      · intro h y
        obtain ⟨v, rfl⟩ := V.surjective y
        rw [hw]
        specialize h v
        split <;> omega
    · refine ⟨q, E, hs, hq, he, ?_, ?_⟩
      · intro y
        by_cases h : q (G.s e) = y
        · subst y
          have pair (f : Fin G.n → ℕ) :
              (∑ x, if q x = q (G.s e) then f x else 0) = f (G.s e) + f (G.t e) := by
            calc
              _ = ∑ x, ((if x = G.s e then f x else 0) +
                  (if x = G.t e then f x else 0)) := by
                apply Finset.sum_congr rfl
                intro x _
                by_cases hx : x = G.s e
                · simp [hx, hn]
                by_cases ht : x = G.t e
                · simp [ht, hn.symm, hq]
                have hne : q x ≠ q (G.s e) := by
                  intro hh
                  rcases hf _ _ hh with h1 | h1 | h1
                  · exact hx h1
                  · exact hx h1.1
                  · exact ht h1.1
                simp [hx, ht, hne]
              _ = _ := by simp [Finset.sum_add_distrib]
          rw [pair (fun _ => 1), pair G.w, hw, if_pos rfl]
        · obtain ⟨v, rfl⟩ := hs y
          have h1 : v ≠ G.s e := fun hv => h (congrArg q hv.symm)
          have h2 : v ≠ G.t e := fun hv => h (hq.trans (congrArg q hv.symm))
          have iffQ (x) : q x = q v ↔ x = v := by
            constructor
            · intro hh
              rcases hf _ _ hh with heq | hp | hp
              · exact heq
              · exact (h2 hp.2).elim
              · exact (h1 hp.2).elim
            · exact congrArg q
          simp [iffQ, ho v h1 h2, Ne.symm h1]
      · intro h y
        obtain ⟨v, rfl⟩ := hs y
        by_cases h1 : v = G.s e
        · rw [h1, hw]
          exact le_add_right (h _)
        by_cases h2 : v = G.t e
        · rw [h2, ← hq, hw]
          exact le_add_right (h _)
        rw [ho v h1 h2]
        exact h v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro G ⟨_, _, ha, h⟩
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => show 3 ≤ 2 * G.w v + G.deg v from h v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, total] at hh
    omega
  · intro G hG
    constructor
    · intro e
      let A := {i : Fin G.m // i ≠ e}
      let E := Fintype.equivFin A
      by_cases hl : G.s e = G.t e
      · exact ⟨⟨G.n, Fintype.card A, fun i => G.s (E.symm i).val,
            fun i => G.t (E.symm i).val, fun v => if v = G.s e then G.w v + 1 else G.w v⟩,
          Or.inl ⟨hl, Equiv.refl _, E, by simp, fun _ => rfl⟩⟩
      let B := {v : Fin G.n // v ≠ G.t e}
      let V := Fintype.equivFin B
      let a : B := ⟨G.s e, hl⟩
      let q := fun v : Fin G.n => if h : v = G.t e then V a else V ⟨v, h⟩
      have qs : q (G.s e) = V a := dif_neg hl
      have qt : q (G.t e) = V a := dif_pos rfl
      refine ⟨⟨Fintype.card B, Fintype.card A, fun i => q (G.s (E.symm i).val),
            fun i => q (G.t (E.symm i).val),
            fun y => if y = V a then G.w (G.s e) + G.w (G.t e) else G.w (V.symm y).val⟩,
        Or.inr ⟨hl, q, E, ?_, qs.trans qt.symm, ?_, ?_, ?_, ?_⟩⟩
      · intro y
        obtain ⟨v, rfl⟩ := V.surjective y
        exact ⟨v.val, dif_neg v.property⟩
      · intro x y he
        unfold q at he
        split at he <;> split at he <;> rename_i hx hy
        · exact Or.inl (hx.trans hy.symm)
        · exact Or.inr (Or.inr ⟨hx, (congrArg Subtype.val (V.injective he)).symm⟩)
        · exact Or.inr (Or.inl ⟨congrArg Subtype.val (V.injective he), hy⟩)
        · exact Or.inl (congrArg Subtype.val (V.injective he))
      · simp
      · simp [qs]
      · intro v hv ht
        have ne : (⟨v, ht⟩ : B) ≠ a := fun h => hv (congrArg Subtype.val h)
        simp [q, ht, ne]
    · rintro H ⟨e, hc⟩
      obtain ⟨q, E, hs, he, hed, hw, _⟩ := data G H e hc
      obtain ⟨_, conn, genus, stable⟩ := hG
      have splitSum (f : Fin G.m → ℕ) :
          (∑ i, f i) = (∑ i : {i : Fin G.m // i ≠ e}, f i.val) + f e := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
        congr 1
        exact Finset.sum_subtype _ (by simp) f
      have hm := splitSum (fun _ => 1)
      have card := Fintype.card_congr E
      simp only [Fintype.card_fin] at card
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hm
      refine ⟨⟨(q (G.s e)).pos, ?_, ?_, ?_⟩, by omega⟩
      · intro u v
        obtain ⟨x, rfl⟩ := hs u
        obtain ⟨y, rfl⟩ := hs v
        induction conn x y with
        | refl => exact .refl
        | @tail b c _ step ih =>
          obtain ⟨i, hi⟩ := step
          by_cases h : i = e
          · subst i
            have eq : q b = q c := by
              rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he
              · exact he.symm
            rw [← eq]
            exact ih
          · apply Relation.ReflTransGen.tail ih
            refine ⟨E ⟨i, h⟩, ?_⟩
            rw [(hed _).1, (hed _).2]
            rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
      · have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => hw y)
        simp only [Finset.sum_add_distrib] at hh
        rw [Finset.sum_comm (f := fun y x => if q x = y then 1 else 0),
          Finset.sum_comm (f := fun y x => if q x = y then G.w x else 0)] at hh
        simp at hh
        omega
      · intro y
        have side (f : Fin G.m → Fin G.n) (k : Fin H.m → Fin H.n)
            (hk : ∀ i, k (E i) = q (f i.val)) :
            (∑ x, if q x = y then (∑ i, if f i = x then 1 else 0) else 0) =
            (∑ i, if k i = y then 1 else 0) + (if q (f e) = y then 1 else 0) := by
          calc
            _ = ∑ i, if q (f i) = y then 1 else 0 := by
              rw [← Finset.sum_filter]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              simp [Finset.sum_ite_eq]
            _ = _ := by
              rw [splitSum, ← Equiv.sum_comp E (fun i => if k i = y then 1 else 0)]
              simp only [hk]
        have hd : (∑ x, if q x = y then G.deg x else 0) =
            H.deg y + 2 * (if q (G.s e) = y then 1 else 0) := by
          simp only [count, ite_add_zero, Finset.sum_add_distrib]
          rw [side G.s H.s (fun i => (hed i).1), side G.t H.t (fun i => (hed i).2), he]
          omega
        have bound : (∑ x, if q x = y then 2 * G.w x + G.deg x else 0) ≥
            ∑ x, if q x = y then 3 else 0 := by
          apply Finset.sum_le_sum
          intro x _
          specialize stable x
          split <;> omega
        have pos : 1 ≤ ∑ x, if q x = y then 1 else 0 := by
          obtain ⟨v, rfl⟩ := hs y
          have hh := Finset.single_le_sum (f := fun x => if q x = q v then 1 else (0 : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          rw [if_pos (rfl : q v = q v)] at hh
          exact hh
        have triple : (∑ x, if q x = y then 3 else 0) =
            3 * ∑ x, if q x = y then 1 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          split <;> simp
        rw [triple] at bound
        simp only [ite_add_zero, ← mul_ite_zero, Finset.sum_add_distrib, ← Finset.mul_sum] at bound
        specialize hw y
        omega
  · intro G H _ path h
    induction path with
    | refl => exact h
    | tail _ step ih =>
      obtain ⟨e, hc⟩ := step
      obtain ⟨_, _, _, _, _, _, hp⟩ := data _ _ e hc
      exact hp ih
  · rintro G ⟨_, _, _, h⟩ ⟨v, hv⟩
    specialize h v
    have hh := Finset.single_le_sum (f := G.deg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [total] at hh
    omega
  · let G : DualGraph := ⟨2, 2, fun _ => 0, id, fun v => if v = 0 then 0 else g - 1⟩
    refine ⟨G, ⟨show 0 < 2 by decide, ?_, ?_, ?_⟩, rfl, ⟨(0 : Fin 2), rfl⟩⟩
    · intro u v
      apply Relation.ReflTransGen.tail (b := (0 : Fin 2))
      · exact Relation.ReflTransGen.single ⟨u, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
    · simp [G, Fin.sum_univ_two]
      omega
    · intro v
      rw [count]
      change Fin 2 at v
      fin_cases v <;> simp only [G, Fin.sum_univ_two] <;> norm_num
      omega
  · let G : DualGraph := ⟨1, 0, Fin.elim0, Fin.elim0, fun _ => g⟩
    refine ⟨G, ⟨show 0 < 1 by decide, ?_, ?_, ?_⟩, rfl, fun _ => show 1 ≤ g by omega⟩
    · intro u v
      have h : u = v := Subsingleton.elim (α := Fin 1) u v
      rw [h]
    · simp [G, Nat.add_comm]
    · intro v
      change 2 < 2 * g + G.deg v
      omega
