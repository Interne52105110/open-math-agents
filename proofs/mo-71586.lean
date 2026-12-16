import OMAStatements.S_mo_71586
import Mathlib

/-!
Contract the coproduct in both orders for Haar uniqueness. On a group basis the
coproduct is diagonal, so the braiding is determined by an invertible bicharacter.
-/

open OMA.S_mo_71586 in
theorem OMA.solution : type_of% @OMA.S_mo_71586.main := by
  have unique (ι : Type) [Fintype ι] [DecidableEq ι] (k : Type) [CommRing k]
      (H : FinHopfAlg ι k) (l r : ι → k) (hl : IsLeftHaar H l) (hr : IsRightHaar H r) : l = r := by
    funext a
    calc
      l a = ∑ c, (∑ b, H.comul a b c * l b) * r c := by
        simp_rw [hl.2, mul_assoc, ← Finset.mul_sum, hr.1, mul_one]
      _ = ∑ b, (∑ c, H.comul a b c * r c) * l b := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _
      _ = r a := by simp_rw [hr.2, mul_assoc, ← Finset.mul_sum, hl.1, mul_one]
  have haar (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k] :
      IsHaar (groupHopfAlg G k) (groupHaar G k) ∧
      ∀ h : G → k, IsHaar (groupHopfAlg G k) h → h = groupHaar G k := by
    have hh : IsHaar (groupHopfAlg G k) (groupHaar G k) := by
      have norm : ∑ a, (groupHopfAlg G k).one a * groupHaar G k a = 1 := by
        simp [groupHopfAlg, groupHaar]
      refine ⟨⟨norm, ?_⟩, norm, ?_⟩
      · intro a c
        rw [Finset.sum_eq_single a]
        · by_cases h : a = 1 <;> simp [groupHopfAlg, groupHaar, h]
        · intro b _ hb
          simp [groupHopfAlg, hb]
        · simp
      · intro a b
        rw [Finset.sum_eq_single a]
        · by_cases h : a = 1 <;> simp [groupHopfAlg, groupHaar, h]
        · intro c _ hc
          simp [groupHopfAlg, hc]
        · simp
    exact ⟨hh, fun h hx => unique G k _ h _ hx.1 hh.2⟩
  have collapse (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k]
      (a b : G) (f g : G → G → k) :
      (∑ i, ∑ j, ∑ m, ∑ n, (groupHopfAlg G k).comul a i j *
        (groupHopfAlg G k).comul b m n * f i m * g j n) = f a b * g a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]
          · simp [groupHopfAlg]
          · intro n _ hn
            simp [groupHopfAlg, hn]
          · simp
        · intro m _ hm
          simp [groupHopfAlg, hm]
        · simp
      · intro j _ hj
        simp [groupHopfAlg, hj]
      · simp
    · intro i _ hi
      simp [groupHopfAlg, hi]
    · simp
  have diag (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k]
      (a : G) (f g : G → k) :
      (∑ i, ∑ j, (groupHopfAlg G k).comul a i j * f i * g j) = f a * g a := by
    rw [Finset.sum_eq_single a]
    · simp [groupHopfAlg, ite_mul]
    · intro i _ hi
      simp [groupHopfAlg, hi]
    · simp
  have build (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k]
      (comm : ∀ a b : G, a * b = b * a) (r : G → G → k)
      (sq : ∀ a b, r a b * r a b = 1)
      (left : ∀ a b c, r (a * b) c = r a c * r b c)
      (right : ∀ a b c, r a (b * c) = r a c * r a b) :
      ∃ C : Coquasitriangular (groupHopfAlg G k), C.r = r := by
    refine ⟨⟨r, r, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro a b
      rw [collapse, sq]
      simp [groupHopfAlg]
    · intro a b
      rw [collapse, sq]
      simp [groupHopfAlg]
    · intro a b c
      rw [collapse G k a b r (fun i j => (groupHopfAlg G k).mul i j c),
        collapse G k a b (fun i j => (groupHopfAlg G k).mul j i c) r]
      simp [groupHopfAlg, comm a b, mul_comm]
    · intro a b c
      rw [diag G k c (r a) (r b)]
      simp [groupHopfAlg, ite_mul, left]
    · intro a b c
      rw [diag G k a (fun i => r i c) (fun i => r i b)]
      simp [groupHopfAlg, ite_mul, right]
  have iffcomm (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k]
      [Nontrivial k] : Nonempty (Coquasitriangular (groupHopfAlg G k)) ↔
      ∀ a b : G, a * b = b * a := by
    constructor
    · rintro ⟨C⟩ a b
      by_contra hn
      have h := C.braided_comm a b (a * b)
      have hi := C.conv_right_inv a b
      rw [collapse G k a b C.r (fun i j => (groupHopfAlg G k).mul i j (a * b)),
        collapse G k a b (fun i j => (groupHopfAlg G k).mul j i (a * b)) C.r] at h
      rw [collapse] at hi
      simp [groupHopfAlg, Ne.symm hn] at h
      simp [groupHopfAlg, h] at hi
    · intro hc
      exact ⟨(build G k hc (fun _ _ => 1) (by simp) (by simp) (by simp)).choose⟩
  refine ⟨unique, ?_, haar, ?_, iffcomm, ⟨(haar _ ℚ).1, ?_⟩, ?_⟩
  · intro k _ _ h2
    let r : Fin 2 → Fin 2 → k := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    constructor
    · refine ⟨⟨r, r, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals
        intro a b
        fin_cases a <;> fin_cases b
      all_goals
        try intro c; fin_cases c
      all_goals simp [dualNumbersHopf, r, Fin.sum_univ_two]
    · rintro ⟨h, hn, hh⟩
      specialize hh 1 1
      simp [dualNumbersHopf] at hn hh
      exact zero_ne_one (hh.symm.trans hn)
  · intro G _ _ _ x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have e : evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x) =
        ∑ a, x a⁻¹ * x a⁻¹ := by
      simp only [evalFun, groupHaar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a⁻¹]
      · simp [groupHopfAlg, groupStar]
      · intro b _ hb
        simp [groupHopfAlg, show a * b ≠ 1 from fun he => hb (by rw [← mul_left_cancel_iff (a := a), he, mul_inv_cancel])]
      · simp
    rw [e]
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg _)
      ⟨i⁻¹, Finset.mem_univ _, by rw [inv_inv]; exact mul_self_pos.mpr hi⟩
  · refine ⟨fun C => ?_⟩
    have e := (iffcomm _ ℚ).mp ⟨C⟩ (Equiv.swap 0 1) (Equiv.swap 1 2)
    have h := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) e
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h
  · let s : (Equiv.Perm (Fin 2)) := Equiv.swap 0 1
    have casesG (a : (Equiv.Perm (Fin 2))) : a = 1 ∨ a = s := by
      have h := a.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      by_cases ha : a 0 = 0
      · left
        apply Equiv.ext
        intro i
        fin_cases i
        · exact ha
        · change a 1 = 1
          omega
      · right
        apply Equiv.ext
        intro i
        fin_cases i
        · change a 0 = 1
          omega
        · change a 1 = 0
          omega
    have comm (a b : (Equiv.Perm (Fin 2))) : a * b = b * a := by
      rcases casesG a with rfl | rfl <;> rcases casesG b with rfl | rfl <;> simp
    obtain ⟨A, ha⟩ := build (Equiv.Perm (Fin 2)) ℚ comm (fun _ _ => 1) (by simp) (by simp) (by simp)
    let r : (Equiv.Perm (Fin 2)) → (Equiv.Perm (Fin 2)) → ℚ := fun a b => if a 0 = 0 ∨ b 0 = 0 then 1 else -1
    have hs : s 0 = 1 := rfl
    have hss : s * s = 1 := by simp [s]
    have hl (a b c : (Equiv.Perm (Fin 2))) : r (a * b) c = r a c * r b c := by
      rcases casesG a with rfl | rfl <;> rcases casesG b with rfl | rfl <;>
        rcases casesG c with rfl | rfl <;> norm_num [r, hss, hs]
    have sym (a b : (Equiv.Perm (Fin 2))) : r a b = r b a := by simp only [r, or_comm]
    obtain ⟨B, hb⟩ := build (Equiv.Perm (Fin 2)) ℚ comm r (by intros; unfold r; split <;> norm_num) hl
      (fun a b c => by rw [sym, hl, sym b, sym c, mul_comm])
    refine ⟨A, B, ?_, (haar (Equiv.Perm (Fin 2)) ℚ).2⟩
    rw [ha, hb]
    intro he
    have h := congrFun (congrFun he s) s
    norm_num [r, hs] at h
