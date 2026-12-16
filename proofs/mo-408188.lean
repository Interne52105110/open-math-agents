import OMAStatements.S_mo_408188
import Mathlib

/-!
Use the Euler identity to express both ranks in terms of the defect.
Interleave odd and even indices to realize arbitrary defects.
The exceptional indices inject into the roots of the polynomial.
-/

open OMA.S_mo_408188 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_408188.main := by
  classical
  have arch : ∀ a b n : ℕ, ((a+2*b : ℕ) : ℤ) - archInvDim a b n = (borelRank a b n : ℤ) := by
    intro a b n
    unfold archInvDim borelRank
    split_ifs <;> omega
  have odd (a b : ℕ) (S : QLTateSystem a b) (n : ℕ) (hn : 2 ≤ n) :
      S.kRank (2*n-1) = borelRank a b n + S.hEt 2 n := by
    rw [S.ql_odd n hn]
    have := S.tate_euler n hn
    rw [S.h0_vanish n hn] at this
    have := arch a b n
    omega
  have build (a b : ℕ) (δ : ℕ → ℕ) : ∃ S : QLTateSystem a b,
      ∀ n : ℕ, 2 ≤ n → S.hEt 2 n = δ n ∧ S.kRank (2*n-2) = δ n ∧
        S.kRank (2*n-1) = borelRank a b n + δ n := by
    let k := fun i : ℕ => (if i%2 = 1 then borelRank a b (i/2+1) else 0) + δ (i/2+1)
    have ho (n : ℕ) (hn : 2 ≤ n) : k (2*n-1) = borelRank a b n + δ n := by
      unfold k
      rw [if_pos (by omega), show (2*n-1)/2+1 = n by omega]
    have he (n : ℕ) (hn : 2 ≤ n) : k (2*n-2) = δ n := by
      unfold k
      rw [if_neg (by omega), show (2*n-2)/2+1 = n by omega, zero_add]
    refine ⟨⟨k, fun i n => if i = 0 then 0 else if i = 1 then borelRank a b n + δ n else δ n,
      ho, he, fun _ _ => rfl, ?_⟩, fun n hn => ⟨rfl, he n hn, ho n hn⟩⟩
    intro n _
    change (0 : ℤ) - ↑(borelRank a b n + δ n) + ↑(δ n) = _
    have := arch a b n
    omega
  refine ⟨arch, ?_, ?_, build, ?_, ?_, ?_⟩
  · intro a b S n hn
    rw [odd a b S n hn, S.ql_even n hn]
    omega
  · intro S
    constructor
    · intro m hm
      have h := odd 1 0 S (2*m+1) (by omega)
      rw [show 2*(2*m+1)-1 = 4*m+1 by omega] at h
      unfold borelRank at h
      split at h <;> omega
    · intro hv i hi
      let n := i/2+1
      have hn : 2 ≤ n := by unfold n; omega
      by_cases h : i%2 = 1
      · rw [show i = 2*n-1 by unfold n; omega, odd 1 0 S n hn, hv n hn]
        unfold borelRank
        split_ifs <;> omega
      · rw [show i = 2*n-2 by unfold n; omega, S.ql_even n hn, hv n hn]
        split <;> omega
  · obtain ⟨S,h⟩ := build 1 0 (fun _ => 1)
    exact ⟨S,(h 2 le_rfl).2.1,(h 2 le_rfl).2.2⟩
  · intro K _ f a
    constructor
    · rintro ⟨u,v,e⟩ h
      have := congrArg (Polynomial.eval a) e
      simp [h] at this
    · intro h
      let u := C (f.eval a)⁻¹
      have hd : X - C a ∣ 1 - u*f := by
        rw [dvd_iff_isRoot, IsRoot.def]
        simp [u, h]
      obtain ⟨v,hv⟩ := hd
      exact ⟨u,v,by rw [mul_comm v, ← hv]; ring⟩
  · intro K _ a b f κ S hf hi hv
    let bad := f.roots.toFinset.preimage κ hi.injOn
    refine ⟨bad, ?_, ?_⟩
    · calc
        bad.card ≤ f.roots.toFinset.card := Finset.card_le_card_of_injOn κ
          (fun i h => (Finset.mem_preimage.mp h)) hi.injOn
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := card_roots' f
    · intro n hn h
      have hnz : f.eval (κ n) ≠ 0 := fun e =>
        h (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr e)))
      let u := C (f.eval (κ n))⁻¹
      have hd : X - C (κ n) ∣ 1 - u*f := by
        rw [dvd_iff_isRoot, IsRoot.def]
        simp [u, hnz]
      obtain ⟨v,hv'⟩ := hd
      have hz := hv n hn ⟨u,v,by rw [mul_comm v, ← hv']; ring⟩
      rw [odd a b S n hn, S.ql_even n hn, hz, add_zero]
      exact ⟨rfl,rfl⟩
