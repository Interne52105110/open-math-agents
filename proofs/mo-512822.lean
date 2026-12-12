import OMAStatements.S_mo_512822
import Mathlib

/-!
Choose a finite input segment producing an output above the coordinate in question.
It persists locally, and comparable initial segments agree below that output.
-/

open OMA.S_mo_512822 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_512822.main := by
  classical
  intro α ha hinf
  have stable (X : InfSub) (x : Finset ℕ) (hx : IsInitSegOf x X.val) :
      ∀ᶠ Y : InfSub in nhds X, IsInitSegOf x Y.val := by
    have he (i : ℕ) : ∀ᶠ Y : InfSub in nhds X, Y.val i = X.val i := by
      have h : Continuous (fun Y : InfSub => Y.val i) := (continuous_apply i).comp continuous_subtype_val
      exact h.continuousAt.preimage_mem_nhds (isOpen_discrete {X.val i} |>.mem_nhds rfl)
    have hg : ∀ᶠ Y : InfSub in nhds X, ∀ i ∈ x, ∀ j ∈ Finset.range (i+1), Y.val j = X.val j :=
      (eventually_all_finset x).mpr fun i _ =>
        (eventually_all_finset _).mpr fun j _ => he j
    filter_upwards [hg] with Y h
    exact ⟨fun i hi => (h i hi i (by simp)).trans (hx.1 i hi),
      fun i hi j hj hji => hx.2 i hi j ((h i hi j (Finset.mem_range.mpr (by omega))).symm.trans hj) hji⟩
  have compare (X : InfSub) (x y : Finset ℕ) (hx : IsInitSegOf x X.val)
      (hy : IsInitSegOf y X.val) : IsInitSeg x y ∨ IsInitSeg y x := by
    by_cases h : x ⊆ y
    · exact Or.inl ⟨h, fun i hi j hj => hx.2 i hi j (hy.1 _ hj)⟩
    obtain ⟨i,hi,hiy⟩ := Finset.not_subset.mp h
    refine Or.inr ⟨?_, fun j hj k hk => hy.2 j hj k (hx.1 _ hk)⟩
    intro j hj
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hx.2 i hi j (hy.1 j hj) hji
    · exact (hiy hj).elim
    · exact (hiy (hy.2 j hj i (hx.1 i hi) hij)).elim
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  rw [continuous_iff_continuousAt]
  intro X
  obtain ⟨m,hm,hnm⟩ := (hinf X).exists_gt n
  change inducedIndicator α X.val m = true at hm
  unfold inducedIndicator at hm
  obtain ⟨x,hx,hmx⟩ := of_decide_eq_true hm
  have fixed (Y : InfSub) (hy : IsInitSegOf x Y.val) :
      inducedIndicator α Y.val n = true ↔ n ∈ α x := by
    unfold inducedIndicator
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y,hy',hn⟩
      rcases compare Y x y hy hy' with h | h
      · exact (ha _ _ h).2 m hmx n hn hnm
      · exact (ha _ _ h).1 hn
    · exact fun hn => ⟨x,hy,hn⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [stable X x hx] with Y hy
  exact Bool.eq_iff_iff.mpr ((fixed X hx).trans (fixed Y hy).symm)
