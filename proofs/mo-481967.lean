import OMAStatements.S_mo_481967
import Mathlib

/-!
Project the image of the positive coordinates onto the negative ones. The sign of the form forces injectivity. Apply the same argument to the opposite form.
-/

open OMA.S_mo_481967 in
theorem OMA.solution : type_of% @OMA.S_mo_481967.main := by
  have van : ∀ M : Manifold8Data, IsCommensurableWithNonOrientable M →
      M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0 := by
    rintro M ⟨N, d, ⟨hd, a, b, c⟩, h⟩
    have z : (d : ℤ) ≠ 0 := by omega
    have s := congrArg Manifold8Data.sig h
    have t := congrArg Manifold8Data.p1sq h
    have u := congrArg Manifold8Data.p2 h
    simp only [Manifold8Data.reverse] at s t u
    exact ⟨(mul_eq_zero.mp (show (d : ℤ) * M.sig = 0 by omega)).resolve_left z,
      (mul_eq_zero.mp (show (d : ℤ) * M.p1sq = 0 by omega)).resolve_left z,
      (mul_eq_zero.mp (show (d : ℤ) * M.p2 = 0 by omega)).resolve_left z⟩
  refine ⟨?_, ⟨?_, van⟩, ?_, fun M _ h H => h (van M H).2.2⟩
  · rintro m d ⟨f⟩
    have fs : ∀ n (g : Fin n → ℤ), finSum g = ∑ i, g i := by
      intro n
      induction n with
      | zero => simp [finSum]
      | succ n ih => intro g; rw [finSum, ih, Fin.sum_univ_castSucc]; rfl
    have ct : ∀ n (p : Fin n → Bool), countFin p = ∑ i, if p i then 1 else 0 := by
      intro n
      induction n with
      | zero => simp [countFin]
      | succ n ih => intro p; rw [countFin, ih, Fin.sum_univ_castSucc]; rfl
    have bound (a : Fin m → ℤ)
        (rev : ∀ v, quadForm a (f.toFun v) = -quadForm a v) :
        posCount a ≤ negCount a := by
      let P := {i : Fin m // 0 < a i}
      let N := {i : Fin m // a i < 0}
      let E : (P → ℤ) →ₗ[ℤ] Fin m → ℤ :=
        { toFun := fun x i => if h : 0 < a i then x ⟨i,h⟩ else 0
          map_add' := by intro x y; funext i; by_cases h : 0 < a i <;> simp [h]
          map_smul' := by intro c x; funext i; by_cases h : 0 < a i <;> simp [h] }
      let L : (P → ℤ) →ₗ[ℤ] N → ℤ :=
        { toFun := fun x i => f.toFun (E x) i.val
          map_add' := by
            intro x y
            rw [map_add]
            exact funext fun i => f.map_add _ _ i.val
          map_smul' := by
            intro c x
            rw [map_smul]
            exact funext fun i => f.map_smul c _ i.val }
      have inj : Function.Injective L := by
        apply (injective_iff_map_eq_zero L).2
        intro x hx
        have hq := rev (E x)
        simp only [quadForm, fs] at hq
        have nn (i : Fin m) : 0 ≤ a i * (E x i * E x i) := by
          by_cases h : 0 < a i
          · exact mul_nonneg h.le (mul_self_nonneg _)
          · simp [E,h]
        have hn : 0 ≤ ∑ i, a i * (f.toFun (E x) i * f.toFun (E x) i) := by
          apply Finset.sum_nonneg
          intro i _
          by_cases h : a i < 0
          · have hz : f.toFun (E x) i = 0 := congrFun hx ⟨i,h⟩
            simp [hz]
          · exact mul_nonneg (le_of_not_gt h) (mul_self_nonneg _)
        funext i
        have hi := Finset.single_le_sum (f := fun j => a j * (E x j * E x j))
          (fun j _ => nn j) (Finset.mem_univ i.val)
        have hz : a i.val * (E x i.val * E x i.val) = 0 := by
          have := nn i.val
          omega
        simpa [E,i.property,i.property.ne'] using hz
      have hh := LinearMap.finrank_le_finrank_of_injective inj
      simp only [Module.finrank_pi] at hh
      simpa [P,N,Fintype.card_subtype,posCount,negCount,ct,Finset.sum_boole] using hh
    have b := bound d f.rev_quad
    have c := bound (fun i => -d i) (by
      intro v
      have h := f.rev_quad v
      simp only [quadForm, fs] at h
      simp [quadForm, fs, Finset.sum_neg_distrib,h])
    simp [posCount,negCount] at b c
    unfold signature posCount negCount
    rw [le_antisymm b c, sub_self]
  · rintro M N ⟨T, i, j, ⟨hi,a,b,c⟩, hj,d,e,f⟩
    have aux (x y : ℤ) (h : (i : ℤ) * x = j * y) : x = 0 ↔ y = 0 := by
      have := congrArg (· = (0 : ℤ)) h
      simpa [hi.ne',hj.ne'] using this
    exact ⟨aux _ _ (c.symm.trans f), aux _ _ (a.symm.trans d), aux _ _ (b.symm.trans e)⟩
  · refine ⟨by decide, by decide, by decide, fun h => ?_⟩
    exact (by decide : (cp4Data.connSum cp2ProdData.reverse).p2 ≠ 0) (van _ h).2.2
