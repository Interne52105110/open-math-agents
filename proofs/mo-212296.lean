import OMAStatements.S_mo_212296
import Mathlib

/-!
Let a = b+1 and N = 2^a. For n < N let S n be the set made of the point none and the points
some (i, bit i of n). These N sets have a+1 elements each and are pairwise distinct.

Good order: S 0, S 1, ..., S (N-1). For the target S m, every earlier S n has a class, the bit
position d where n and m first agree above (n / 2^(d+1) = m / 2^(d+1)); classes do not increase
along the prefix and a block of equal class d misses the point some (d, bit d of m), so it is legal.
The greedy cut then always passes the whole current class, so there are at most a chunks.

Bad order: S k is followed by S (k xor (2^a - 1)); these two cover every set of the design, so any
three consecutive sets are illegal, every chunk has at most two sets, and the chunk count at position
t is at least t/2; summing gives the mean bound.
-/

open OMA.S_mo_212296 in
theorem OMA.solution : type_of% @OMA.S_mo_212296.main := by
  intro b
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Point (b+1)), ∀ n, S n =
      insert none (Finset.univ.image (fun i : Fin (b+1) => some (i, n.testBit i.val))) :=
    ⟨_, fun _ => rfl⟩
  have hmem : ∀ n (i : Fin (b+1)) (c : Bool), some (i, c) ∈ S n ↔ n.testBit i.val = c := by
    intro n i c
    rw [hS]
    simp
  have hnone : ∀ n, none ∈ S n := by
    intro n
    rw [hS]
    exact Finset.mem_insert_self _ _
  have hcard : ∀ n, (S n).card = b + 2 := by
    intro n
    rw [hS, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj (Option.some.inj h)).1),
      Finset.card_univ, Fintype.card_fin]
  have hlegmono : ∀ (T : Finset (Point (b+1))) (L1 L2 : List (Finset (Point (b+1)))),
      (∀ x ∈ L1, x ∈ L2) → Legal T (b+1) L2 → Legal T (b+1) L1 := by
    intro T L1 L2 h h2
    unfold Legal at *
    refine le_trans (Finset.card_le_card ?_) h2
    intro p hp
    rw [Finset.mem_inter, Finset.mem_biUnion] at hp ⊢
    obtain ⟨⟨x, hx, hpx⟩, hpT⟩ := hp
    exact ⟨⟨x, List.mem_toFinset.2 (h x (List.mem_toFinset.1 hx)), hpx⟩, hpT⟩
  have htakesub : ∀ (L : List (Finset (Point (b+1)))) (m k : ℕ), m ≤ k →
      ∀ y ∈ L.take m, y ∈ L.take k := by
    intro L m k hmk y hy
    rw [show L.take m = (L.take k).take m by rw [List.take_take, min_eq_left hmk]] at hy
    exact List.mem_of_mem_take hy
  have hgr : ∀ (T : Finset (Point (b+1))) (L : List (Finset (Point (b+1)))), L ≠ [] →
      greedy T (b+1) L = L.take (cut T (b+1) L) :: greedy T (b+1) (L.drop (cut T (b+1) L)) := by
    intro T L hL
    cases L with
    | nil => exact absurd rfl hL
    | cons x xs => rw [greedy]
  have hgr0 : ∀ T : Finset (Point (b+1)), greedy T (b+1) [] = [] := by
    intro T
    rw [greedy]
  have hcut1 : ∀ (T : Finset (Point (b+1))) L, 1 ≤ cut T (b+1) L := fun T L => le_max_left _ _
  have hcutge : ∀ (T : Finset (Point (b+1))) L k, k ≤ L.length → Legal T (b+1) (L.take k) →
      k ≤ cut T (b+1) L :=
    fun T L k hk hl => le_trans (Nat.le_findGreatest hk hl) (le_max_right _ _)
  -- lower bound: chunks of at most two sets
  have hlow : ∀ (T : Finset (Point (b+1))) (n : ℕ) (L : List (Finset (Point (b+1)))),
      L.length ≤ n → (∀ i, i + 3 ≤ L.length → ¬ Legal T (b+1) ((L.drop i).take 3)) →
      L.length ≤ 2 * (greedy T (b+1) L).length := by
    intro T n
    induction n with
    | zero =>
      intro L hL _
      omega
    | succ n ih =>
      intro L hL hQ
      rcases eq_or_ne L [] with h0 | h0
      · subst h0
        simp
      have hc2 : cut T (b+1) L ≤ 2 := by
        unfold cut
        refine max_le (by norm_num) ?_
        by_contra hc
        rw [not_le] at hc
        generalize hg : Nat.findGreatest (fun k => Legal T (b+1) (L.take k)) L.length = g at hc
        have hP := Nat.findGreatest_of_ne_zero hg (by omega)
        have hle : g ≤ L.length := hg ▸ Nat.findGreatest_le _
        refine hQ 0 (by omega) (hlegmono T _ _ ?_ hP)
        rw [List.drop_zero]
        exact htakesub _ 3 g (by omega)
      have hc1 := hcut1 T L
      have hd := ih (L.drop (cut T (b+1) L)) (by rw [List.length_drop]; omega) (by
        intro i hi
        rw [List.drop_drop]
        exact hQ _ (by rw [List.length_drop] at hi; omega))
      rw [hgr T L h0, List.length_cons]
      rw [List.length_drop] at hd
      omega
  -- upper bound: classes
  have hup : ∀ (T : Finset (Point (b+1))) (cls : ℕ → ℕ) (Q : ℕ → Prop),
      (∀ C : List ℕ, ∀ j, (∀ x ∈ C, Q x ∧ cls x = j) → Legal T (b+1) (C.map S)) →
      ∀ c (Ln : List ℕ), (∀ x ∈ Ln, Q x ∧ cls x < c) → Ln.Pairwise (fun x y => cls y ≤ cls x) →
      (greedy T (b+1) (Ln.map S)).length ≤ c := by
    intro T cls Q hleg c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
    intro Ln hLn hpw
    rcases Ln with _ | ⟨x, xs⟩
    · rw [List.map_nil, hgr0, List.length_nil]
      exact Nat.zero_le _
    have hx := hLn x List.mem_cons_self
    rw [hgr T _ (by simp), ← List.map_drop, List.length_cons]
    generalize hk : cut T (b+1) ((x :: xs).map S) = k
    have hk1 : 1 ≤ k := hk ▸ hcut1 T _
    have hdrop : ∀ y ∈ (x :: xs).drop k, Q y ∧ cls y < cls x := by
      intro y hy
      refine ⟨(hLn y (List.mem_of_mem_drop hy)).1, ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [List.getElem_drop]
      rw [List.length_drop] at hi
      by_contra hge
      rw [not_lt] at hge
      have hall : ∀ z ∈ (x :: xs).take (k + i + 1), Q z ∧ cls z = cls x := by
        intro z hz
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hz
        rw [List.length_take] at hl
        rw [List.getElem_take]
        refine ⟨(hLn _ (List.getElem_mem _)).1, le_antisymm ?_ ?_⟩
        · rcases Nat.eq_zero_or_pos l with h0 | h0
          · subst h0
            exact le_rfl
          · exact List.pairwise_iff_getElem.1 hpw 0 l (by simp) (by omega) h0
        · rcases Nat.lt_or_ge l (k + i) with h1 | h1
          · exact le_trans hge (List.pairwise_iff_getElem.1 hpw l (k + i) (by omega) (by omega) h1)
          · have : l = k + i := by omega
            subst this
            exact hge
      have hlg := hcutge T ((x :: xs).map S) (k + i + 1) (by rw [List.length_map]; omega)
        (by rw [← List.map_take]; exact hleg _ _ hall)
      rw [hk] at hlg
      omega
    have := ih (cls x) hx.2 ((x :: xs).drop k) hdrop (hpw.sublist (List.drop_sublist _ _))
    omega
  have hN : 2^(b+1) = 2 * 2^b := by ring
  have hSinj : ∀ x, x < 2^(b+1) → ∀ y, y < 2^(b+1) → S x = S y → x = y := by
    intro x hx y hy h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < b+1
    · have h1 : some ((⟨i, hi⟩ : Fin (b+1)), x.testBit i) ∈ S y := by
        rw [← h]
        exact (hmem x ⟨i, hi⟩ _).2 rfl
      exact ((hmem y ⟨i, hi⟩ _).1 h1).symm
    · have hp : 2^(b+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, ∀ t, u t =
      if t % 2 = 0 then t / 2 else (t / 2) ^^^ (2^(b+1) - 1) := ⟨_, fun _ => rfl⟩
  have hfull : 2^(b+1) - 1 < 2^(b+1) := Nat.sub_lt (by positivity) one_pos
  have hult : ∀ t, t < 2^(b+1) → u t < 2^(b+1) := by
    intro t ht
    rw [hu]
    split_ifs
    · omega
    · exact Nat.xor_lt_two_pow (by omega) hfull
  have hbitb : ∀ t, t < 2^(b+1) → (t / 2).testBit b = false :=
    fun t ht => Nat.testBit_eq_false_of_lt (by omega)
  have hxorinj : ∀ p q : ℕ, p ^^^ (2^(b+1) - 1) = q ^^^ (2^(b+1) - 1) → p = q := by
    intro p q h
    have := congrArg (· ^^^ (2^(b+1) - 1)) h
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    exact this
  have huinj : ∀ t, t < 2^(b+1) → ∀ t', t' < 2^(b+1) → u t = u t' → t = t' := by
    intro t ht t' ht' h
    rw [hu, hu] at h
    split_ifs at h with h1 h2 h2
    · omega
    · have := congrArg (fun z => z.testBit b) h
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hbitb t ht, hbitb t' ht'] at this
      simp at this
    · have := congrArg (fun z => z.testBit b) h
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hbitb t ht, hbitb t' ht'] at this
      simp at this
    · have := hxorinj _ _ h
      omega
  have hcov : ∀ m l, S m ⊆ S l ∪ S (l ^^^ (2^(b+1) - 1)) := by
    intro m l p _
    rw [Finset.mem_union]
    rcases p with _ | ⟨i, c⟩
    · exact Or.inl (hnone l)
    · rw [hmem, hmem, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have : decide (i.val < b+1) = true := decide_eq_true i.isLt
      rw [this]
      cases l.testBit i.val <;> cases c <;> simp
  have hnl : ∀ (L : List (Finset (Point (b+1)))) m A B, A ∈ L → B ∈ L → S m ⊆ A ∪ B →
      ¬ Legal (S m) (b+1) L := by
    intro L m A B hA hB hsub hleg
    unfold Legal at hleg
    have hsub2 : S m ⊆ L.toFinset.biUnion id ∩ S m := by
      intro p hp
      rw [Finset.mem_inter, Finset.mem_biUnion]
      refine ⟨?_, hp⟩
      rcases Finset.mem_union.1 (hsub hp) with h | h
      exacts [⟨A, List.mem_toFinset.2 hA, h⟩, ⟨B, List.mem_toFinset.2 hB, h⟩]
    have := Finset.card_le_card hsub2
    rw [hcard] at this
    omega
  have hpair : ∀ j, j % 2 = 0 → ∀ m, S m ⊆ S (u j) ∪ S (u (j+1)) := by
    intro j hj m
    rw [hu j, hu (j+1), if_pos hj, if_neg (by omega), show (j+1)/2 = j/2 by omega]
    exact hcov m _
  have hex : ∀ m n : ℕ, ∃ d, n / 2^(d+1) = m / 2^(d+1) := by
    intro m n
    refine ⟨n + m, ?_⟩
    have h1 : n < 2^(n+m+1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : m < 2^(n+m+1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  have hbit : ∀ m n j, n < m → Nat.find (hex m n) = j → n.testBit j ≠ m.testBit j := by
    intro m n j hnm hj
    have h1 := Nat.find_spec (hex m n)
    rw [hj] at h1
    have h2 : n / 2^j ≠ m / 2^j := by
      rcases j with _ | j
      · simp only [pow_zero, Nat.div_one]
        omega
      · exact Nat.find_min (hex m n) (show j < Nat.find (hex m n) by omega)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    intro h
    rw [decide_eq_decide] at h
    omega
  have hgood : ∀ m, m < 2^(b+1) → (greedy (S m) (b+1) ((List.range m).map S)).length ≤ b+1 := by
    intro m hm
    refine hup (S m) (fun n => Nat.find (hex m n)) (fun n => n < m) ?_ (b+1) (List.range m) ?_ ?_
    · intro C j hC
      rcases C with _ | ⟨z, zs⟩
      · simp [Legal]
      have hj : j < b+1 := by
        obtain ⟨hz1, hz2⟩ := hC z List.mem_cons_self
        rw [← hz2]
        exact Nat.lt_succ_of_le (Nat.find_min' (hex m z)
          (by rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hm]))
      unfold Legal
      have hpm : some ((⟨j, hj⟩ : Fin (b+1)), m.testBit j) ∈ S m := (hmem m ⟨j, hj⟩ _).2 rfl
      calc _ ≤ ((S m).erase (some (⟨j, hj⟩, m.testBit j))).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_inter, Finset.mem_biUnion] at hp
            obtain ⟨⟨A, hA, hpA⟩, hpm'⟩ := hp
            rw [List.mem_toFinset, List.mem_map] at hA
            obtain ⟨n, hn, rfl⟩ := hA
            obtain ⟨hn1, hn2⟩ := hC n hn
            refine Finset.mem_erase.2 ⟨?_, hpm'⟩
            rintro rfl
            exact hbit m n j hn1 hn2 ((hmem n ⟨j, hj⟩ _).1 hpA)
        _ = b+1 := by
            rw [Finset.card_erase_of_mem hpm, hcard]
            omega
    · intro x hx
      rw [List.mem_range] at hx
      refine ⟨hx, Nat.lt_succ_of_le (Nat.find_min' (hex m x) ?_)⟩
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hm]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      apply Nat.find_min'
      have h1 := Nat.find_spec (hex m i)
      have h2 : i / 2^(Nat.find (hex m i) + 1) ≤ j / 2^(Nat.find (hex m i) + 1) :=
        Nat.div_le_div_right (by omega)
      have h3 : j / 2^(Nat.find (hex m i) + 1) ≤ m / 2^(Nat.find (hex m i) + 1) :=
        Nat.div_le_div_right (by omega)
      omega
  obtain ⟨good, hgood_def⟩ : ∃ g : List (Finset (Point (b+1))), g = (List.range (2^(b+1))).map S :=
    ⟨_, rfl⟩
  obtain ⟨bad, hbad⟩ : ∃ g : List (Finset (Point (b+1))),
      g = (List.range (2^(b+1))).map (fun t => S (u t)) := ⟨_, rfl⟩
  have himg : (Finset.range (2^(b+1))).image u = Finset.range (2^(b+1)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨t, ht, rfl⟩ := hn
      rw [Finset.mem_range] at ht ⊢
      exact hult t ht
    · rw [Finset.card_image_of_injOn
        (fun x hx y hy h => huinj x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) h)]
  have hlenb : bad.length = 2 * 2^b := by rw [hbad, List.length_map, List.length_range, hN]
  have h10 : ∀ t : Fin bad.length,
      t.val ≤ 2 * (greedy bad[t.val] (b+1) (bad.take t.val)).length := by
    intro t
    have ht := t.isLt
    have hbt : bad[t.val] = S (u t.val) := by
      subst hbad
      simp
    rw [hbt]
    have := hlow (S (u t)) t (bad.take t) (by simp) ?_
    · rw [List.length_take, min_eq_left (by omega)] at this
      exact this
    · intro i hi
      rw [List.length_take] at hi
      have hel : ∀ r, r < 3 → S (u (i + r)) ∈ ((bad.take t).drop i).take 3 := by
        intro r hr
        have hrl : r < (((bad.take t).drop i).take 3).length := by
          simp
          omega
        have := List.getElem_mem hrl
        subst hbad
        simpa using this
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
      · exact hnl _ _ _ _ (hel 0 (by norm_num)) (hel 1 (by norm_num)) (hpair i hi2 _)
      · exact hnl _ _ _ _ (hel 1 (by norm_num)) (hel 2 (by norm_num)) (hpair (i+1) (by omega) _)
  refine ⟨(Finset.range (2^(b+1))).image S, good, bad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h10, ?_⟩
  · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  · rw [Finset.card_image_of_injOn
      (fun x hx y hy h => hSinj x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) h),
      Finset.card_range]
  · rw [hgood_def]
    exact List.Nodup.map_on
      (fun x hx y hy h => hSinj x (List.mem_range.1 hx) y (List.mem_range.1 hy) h) List.nodup_range
  · rw [hbad]
    exact List.Nodup.map_on (fun x hx y hy h => huinj x (List.mem_range.1 hx) y
      (List.mem_range.1 hy) (hSinj _ (hult x (List.mem_range.1 hx)) _
      (hult y (List.mem_range.1 hy)) h)) List.nodup_range
  · rw [hgood_def]
    ext p
    simp
  · rw [hbad, ← himg]
    ext p
    simp
  · intro T hT
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hT
    exact hcard m
  · intro T hT U hU hne
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨m', _, rfl⟩ := Finset.mem_image.1 hU
    by_contra hc
    rw [not_le] at hc
    have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S m' ∩ S m ⊆ S m')
      (by rw [hcard]; omega)
    have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S m' ∩ S m ⊆ S m)
      (by rw [hcard]; omega)
    exact hne (h1.symm.trans h2)
  · intro T hT
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hT
    rw [Finset.mem_range] at hm
    refine ⟨good.take m, good.drop (m+1), ?_, ?_⟩
    · have hlen : m < good.length := by rw [hgood_def, List.length_map, List.length_range]; exact hm
      have hgm : good[m] = S m := by
        subst hgood_def
        simp
      conv_lhs => rw [← List.take_append_drop m good]
      rw [List.drop_eq_getElem_cons hlen, hgm]
    · rw [hgood_def, ← List.map_take, List.take_range, min_eq_left hm.le]
      exact hgood m hm
  · have hpt : ∀ t : Fin bad.length,
        (t.val + 1) / 2 ≤ (greedy bad[t.val] (b+1) (bad.take t.val)).length := by
      intro t
      have := h10 t
      omega
    have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hpt t)
    have e : ∑ t : Fin bad.length, (t.val + 1) / 2 = ∑ i ∈ Finset.range bad.length, (i + 1) / 2 :=
      Fin.sum_univ_eq_sum_range (fun i => (i + 1) / 2) bad.length
    have hr : ∀ n, ∑ i ∈ Finset.range (2 * n), (i + 1) / 2 = n^2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih]
        have e1 : (2 * n + 1) / 2 = n := by omega
        have e2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        rw [e1, e2]
        ring
    have h2 := hr (2^b)
    rw [← hlenb] at h2
    rw [e, h2] at hsum
    have h3 : bad.length^2 = 4 * (2^b)^2 := by rw [hlenb]; ring
    rw [h3]
    linarith
