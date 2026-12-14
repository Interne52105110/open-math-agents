import OMAStatements.S_mo_491694
import Mathlib

/-!
The reduced denominator divides a multiplier exactly when the scaled fraction
is integral. The global criterion follows from the least common multiple.
Reciprocity prevents a multiplier from failing at exactly one place.
-/

open OMA.S_mo_491694 in
theorem OMA.solution : type_of% @OMA.S_mo_491694.main := by
  let q := fun x : QFrac => (x.num : ℚ) / x.den
  have nz (x : QFrac) : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have qa (x y : QFrac) : q (qAdd x y) = q x + q y := by
    simp only [q, qAdd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [div_add_div _ _ (nz x) (nz y), mul_comm (y.num : ℚ) (x.den : ℚ)]
  have pos (x : QFrac) : 0 < qOrder x :=
    Nat.div_pos (Nat.le_of_dvd x.den_pos (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ x.den_pos)
  have ord (x : QFrac) (r : ℕ) :
      qModZEq (qSmul r x) qZero ↔ qOrder x ∣ r := by
    have d : qModZEq (qSmul r x) qZero ↔ (x.den : ℤ) ∣ (r : ℤ) * x.num := by
      simp [qModZEq, qSmul, qZero, dvd_def, mul_comm]
    rw [d, ← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul,
      Int.natAbs_natCast, qOrder, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right _ _)
        (Nat.gcd_pos_of_pos_right _ x.den_pos)]
    simpa only [← Nat.gcd_mul_left, mul_comm] using
      (show x.den ∣ r * x.num.natAbs ↔ x.den ∣ Nat.gcd (r * x.num.natAbs) (r * x.den) from
        ⟨fun h => Nat.dvd_gcd h (dvd_mul_left _ _),
         fun h => h.trans (Nat.gcd_dvd_left _ _)⟩)
  have crit (x : QFrac) (r : ℕ) :
      qOrder x ∣ r ↔ ∃ k : ℤ, (r : ℚ) * q x = k := by
    rw [← ord]
    simp only [qModZEq, qSmul, qZero, Nat.cast_one, mul_one, zero_mul, sub_zero]
    apply exists_congr
    intro k
    rw [show (r : ℚ) * q x = r * (x.num : ℚ) / x.den by unfold q; rw [mul_div_assoc],
      div_eq_iff (nz x)]
    norm_cast
  have integral (x : QFrac) (h : qModZEq x qZero) (r : ℕ) : qOrder x ∣ r := by
    apply dvd_trans _ (one_dvd r)
    apply (ord x 1).mp
    simpa [qSmul] using h
  have lc (l : List ℕ) (f : ℕ → ℕ) (r : ℕ) :
      listLcm l f ∣ r ↔ ∀ v ∈ l, f v ∣ r := by
    induction l with
    | nil => simp [listLcm]
    | cons a l ih => simp [listLcm, Nat.lcm_dvd_iff, ih]
  have localGlobal (a : GlobalBrauerClass) (r : ℕ) :
      globalIndex a ∣ r ↔ ∀ v, localIndex a v ∣ r := by
    rw [globalIndex, lc]
    exact ⟨fun h v => if hv : v ∈ a.supp then h v hv else
      integral _ (a.unramified_outside v hv) r, fun h v _ => h v⟩
  have bad (a : GlobalBrauerClass) (r : ℕ) (h : ¬ globalIndex a ∣ r) :
      ∃ v ∈ a.supp, ¬ localIndex a v ∣ r := by
    rw [globalIndex, lc] at h
    push Not at h
    exact h
  refine ⟨⟨pos, ord, ?_⟩, ⟨localGlobal, ?_, ?_⟩, ?_, ?_⟩
  · rintro x y ⟨k, hk⟩
    have e : q x - q y = k := by
      unfold q
      rw [div_sub_div _ _ (nz x) (nz y), div_eq_iff (mul_ne_zero (nz x) (nz y))]
      rw [mul_comm (x.den : ℚ) (y.num : ℚ)]
      exact_mod_cast hk
    apply Nat.dvd_antisymm
    · obtain ⟨n, hn⟩ := (crit y (qOrder y)).mp (dvd_refl _)
      refine (crit x _).mpr ⟨n + (qOrder y : ℤ) * k, ?_⟩
      push_cast
      linear_combination hn + (qOrder y : ℚ) * e
    · obtain ⟨n, hn⟩ := (crit x (qOrder x)).mp (dvd_refl _)
      refine (crit y _).mpr ⟨n - (qOrder x : ℤ) * k, ?_⟩
      push_cast
      linear_combination hn - (qOrder x : ℚ) * e
  · intro a h
    obtain ⟨v, _, hv⟩ := bad a 2 (fun d => h.not_ge (Nat.le_of_dvd (by decide) d))
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex a v := pos _
    by_contra ht
    rcases (show localIndex a v = 1 ∨ localIndex a v = 2 by omega) with e | e <;>
      simp [e] at hv
  · intro a h
    obtain ⟨v, _, hv⟩ := bad a 1 (fun d => h.not_ge (Nat.le_of_dvd (by decide) d))
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex a v := pos _
    by_contra ht
    exact hv (by simp [show localIndex a v = 1 by omega])
  · let f := fun v : ℕ => if v < 2 then (⟨1,2,by decide⟩ : QFrac)
      else if v = 2 then ⟨1,3,by decide⟩ else if v = 3 then ⟨-1,3,by decide⟩ else qZero
    let a : GlobalBrauerClass :=
      { supp := [0,1,2,3]
        supp_nodup := by decide
        inv := f
        unramified_outside := by
          intro v hv
          simp at hv
          have e : f v = qZero := by simp only [f, if_neg (show ¬ v < 2 by omega), if_neg hv.2.2.1, if_neg hv.2.2.2]
          rw [e]
          exact ⟨0, by decide⟩
        reciprocity := ⟨1, by decide +kernel⟩ }
    have six : globalIndex a = 6 := by decide +kernel
    refine ⟨a, six, ?_, ?_⟩
    · rw [six]
      unfold SBIsotropic
      decide
    intro v
    change qOrder (f v) < 4
    unfold f
    split_ifs <;> decide
  · intro a ha low
    have twice (r : ℕ) (hr : ¬ 6 ∣ r) :
        ∃ v w, v ∈ a.supp ∧ w ∈ a.supp ∧ v ≠ w ∧
          (¬ localIndex a v ∣ r) ∧ (¬ localIndex a w ∣ r) := by
      obtain ⟨v, hv, dv⟩ := bad a r (by rwa [ha])
      by_contra no
      have other (w : ℕ) (hw : w ∈ a.supp) (ne : w ≠ v) : localIndex a w ∣ r := by
        by_contra dw
        exact no ⟨v, w, hv, hw, ne.symm, dv, dw⟩
      have aux (l : List ℕ) (nd : l.Nodup) (sub : l ⊆ a.supp) :
          ∃ k : ℤ, (r : ℚ) * q (sumQFrac l a.inv) =
            (if v ∈ l then (r : ℚ) * q (a.inv v) else 0) + k := by
        induction l with
        | nil => exact ⟨0, by simp [sumQFrac, q, qZero]⟩
        | cons b l ih =>
          obtain ⟨nb, nl⟩ := List.nodup_cons.mp nd
          obtain ⟨k,hk⟩ := ih nl (fun _ h => sub (List.mem_cons_of_mem _ h))
          rw [sumQFrac, qa, mul_add, hk]
          by_cases e : b = v
          · subst b
            exact ⟨k, by simp [nb]⟩
          · obtain ⟨m, hm⟩ := (crit (a.inv b) r).mp (other b (sub (by simp)) e)
            refine ⟨m+k, ?_⟩
            simp only [hm, Int.cast_add, List.mem_cons, or_iff_right (Ne.symm e)]
            ring
      obtain ⟨k,hk⟩ := aux a.supp a.supp_nodup (by exact fun _ h => h)
      obtain ⟨m, hm⟩ := (crit _ r).mp (integral _ a.reciprocity r)
      rw [if_pos hv] at hk
      apply dv
      refine (crit _ _).mpr ⟨m-k, ?_⟩
      rw [Int.cast_sub]
      linear_combination hm - hk
    obtain ⟨u,v,hu,hv,uv,du,dv⟩ := twice 3 (by decide)
    obtain ⟨w,z,hw,hz,wz,dw,dz⟩ := twice 2 (by decide)
    have small (i) : localIndex a i = 1 ∨ localIndex a i = 2 ∨ localIndex a i = 3 := by
      have hp : 0 < localIndex a i := pos _
      have := low i
      omega
    have two (i) (d : ¬ localIndex a i ∣ 3) : localIndex a i = 2 := by
      rcases small i with e | e | e <;> simp [e] at d ⊢
    have three (i) (d : ¬ localIndex a i ∣ 2) : localIndex a i = 3 := by
      rcases small i with e | e | e <;> simp [e] at d ⊢
    have eu := two u du
    have ev := two v dv
    have ew := three w dw
    have ez := three z dz
    refine ⟨⟨u,v,hu,hv,uv,eu,ev⟩, ⟨w,z,hw,hz,wz,ew,ez⟩, ?_⟩
    have sub : ({u,v,w,z} : Finset ℕ) ⊆ a.supp.toFinset := by
      simp [Finset.insert_subset_iff, hu, hv, hw, hz]
    have card := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup a.supp_nodup] at card
    have ne (i j) (hi : localIndex a i = 2) (hj : localIndex a j = 3) : i ≠ j :=
      fun h => by subst j; omega
    simpa [uv, wz, ne u w eu ew, ne u z eu ez, ne v w ev ew, ne v z ev ez] using card
