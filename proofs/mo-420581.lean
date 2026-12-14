import OMAStatements.S_mo_420581
import Mathlib

/-!
A successful base generates the given primitive element, so it has full order.
The first power of two reaching the threshold suffices, and its geometric sum bounds the cost.
-/

open OMA.S_mo_420581 in
theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n _ _ F _ _ _ hc solver l b₀ hb hp g
  let N := p ^ n - 1
  let test (t : ℕ) (b : Fˣ) : Option (Fˣ × ℕ) :=
    if l.all (fun h => (checkedLog solver t b h).isSome) then
      (checkedLog solver t b g).map fun e => (b, N / Nat.gcd N e.val)
    else none
  have found (t : ℕ) (z : Fˣ × ℕ) (s : List Fˣ) :
      s.findSome? (test t) = some z → ∃ a ∈ s, test t a = some z := by
    induction s with
    | nil => simp
    | cons a s ih =>
      cases ha : test t a with
      | none =>
        intro h
        obtain ⟨b,hb',he⟩ := ih (by simpa [List.findSome?, ha] using h)
        exact ⟨b,List.mem_cons_of_mem _ hb',he⟩
      | some v =>
        intro h
        have hv : v = z := by simpa [List.findSome?, ha] using h
        exact ⟨a,List.mem_cons_self,ha.trans (congrArg some hv)⟩
  have valid (t : ℕ) (a x : Fˣ) (e : Fin N) (h : checkedLog solver t a x = some e) :
      a ^ e.val = x := by
    unfold checkedLog at h
    simp at h
    exact h.2
  constructor
  · intro k b r h
    have hex : ∃ t, attempt solver l g t = some (b,r) := by
      induction k with
      | zero => exact ⟨1,h⟩
      | succ k ih =>
        rw [throughRound] at h
        cases hh : throughRound (attempt solver l g) k with
        | none => exact ⟨2 ^ (k+1), by rw [hh] at h; exact h⟩
        | some z =>
          rw [hh] at h
          exact ih (hh.trans (show some z = some (b,r) from h))
    obtain ⟨t,ht⟩ := hex
    obtain ⟨a,ha,he⟩ := found t (b,r) l ht
    unfold test at he
    split at he
    · rename_i hall
      have h₀ := List.all_eq_true.mp hall b₀ hb
      cases hlog : checkedLog solver t a b₀ with
      | none => simp [hlog] at h₀
      | some v =>
        have hv := valid t a b₀ v hlog
        have ho : orderOf a = p ^ n - 1 := by
          apply le_antisymm
          · simpa only [Fintype.card_units, hc] using orderOf_le_card_univ (x := a)
          · rw [← hp, ← hv]
            exact Nat.le_of_dvd (orderOf_pos a) (orderOf_pow_dvd v.val)
        cases hg : checkedLog solver t a g with
        | none => simp [hg] at he
        | some w =>
          simp [hg] at he
          obtain ⟨hb',hr'⟩ := he
          subst b r
          have hr : orderOf g = N / Nat.gcd N w.val := by
            rw [← valid t a g w hg, orderOf_pow, ho]
          rw [← hr]
          exact ⟨ha,ho,⟨⟨orderOf_pos g,pow_orderOf_eq_one g⟩,
            fun _ hx hx' => orderOf_le_of_pow_eq_one hx hx'⟩,Iff.rfl⟩
    · contradiction
  · intro T hT hs
    have ex : ∃ k : ℕ, T ≤ 2 ^ k := ⟨T, (Nat.lt_two_pow_self).le⟩
    let k := Nat.find ex
    have hk : T ≤ 2 ^ k := Nat.find_spec ex
    have hu : 2 ^ k ≤ 2 * T := by
      suffices ∀ j, k = j → 2 ^ j ≤ 2 * T from this k rfl
      rintro (_|j) hj
      · simp; omega
      · have hlt : ¬ T ≤ 2 ^ j := Nat.find_min ex (show j < k by omega)
        rw [pow_succ]
        omega
    have ok (x : Fˣ) (hx : x ∈ g :: l) : (checkedLog solver (2^k) b₀ x).isSome = true := by
      obtain ⟨e,he,hv⟩ := hs _ hk x hx
      simp [checkedLog, he, hv]
    have good : test (2^k) b₀ ≠ none := by
      have hall : l.all (fun h => (checkedLog solver (2^k) b₀ h).isSome) = true :=
        List.all_eq_true.mpr (fun x hx => ok x (List.mem_cons_of_mem _ hx))
      have hg := ok g List.mem_cons_self
      unfold test
      rw [if_pos hall]
      cases he : checkedLog solver (2^k) b₀ g with
      | none => simp [he] at hg
      | some e => simp
    have hit (s : List Fˣ) (hm : b₀ ∈ s) : s.findSome? (test (2^k)) ≠ none := by
      induction s with
      | nil => contradiction
      | cons a s ih =>
        cases ha : test (2^k) a with
        | some v => simp [List.findSome?, ha]
        | none =>
          rcases List.mem_cons.mp hm with rfl | hm
          · exact (good ha).elim
          · simpa [List.findSome?, ha] using ih hm
    have last (j : ℕ) (hj : attempt solver l g (2^j) ≠ none) :
        throughRound (attempt solver l g) j ≠ none := by
      cases j with
      | zero => simpa [throughRound] using hj
      | succ j =>
        rw [throughRound]
        cases throughRound (attempt solver l g) j with
        | none => exact hj
        | some v => simp
    have hn := last k (hit l hb)
    obtain ⟨⟨b,r⟩,hbr⟩ := Option.ne_none_iff_exists'.mp hn
    refine ⟨k,b,r,hbr,?_⟩
    have bound (j : ℕ) :
        (∑ i ∈ Finset.range (j+1), ((2 : ℕ)^i + 1)) + 2 ≤ 4 * 2^j := by
      induction j with
      | zero => simp
      | succ j =>
        rw [Finset.sum_range_succ, pow_succ]
        have : 0 < 2 ^ j := by positivity
        omega
    unfold totalBudget
    calc
      _ ≤ l.length * (l.length + 1) * (8*T) := Nat.mul_le_mul_left _ (by have := bound k; omega)
      _ = _ := by ring
