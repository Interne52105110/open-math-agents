import OMAStatements.S_mo_326332
import Mathlib

/-!
Pigeonhole on the finite ideal below a chosen element gives an infinite subfamily with constant
meet against it. Iterating (dependent choice) yields distinct x 0, x 1, ... in F with
x i ⊓ x j = z i for i < j. All z i with i < M lie below x M, so the z i take finitely many values;
an infinite fibre of z gives the required subfamily.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  intro P _ F k hF hFk
  have key : ∀ G : {G : Set P // G ⊆ F ∧ G.Infinite}, ∃ x : P, ∃ z : P,
      ∃ G' : {G : Set P // G ⊆ F ∧ G.Infinite},
      x ∈ G.1 ∧ G'.1 ⊆ G.1 ∧ x ∉ G'.1 ∧ ∀ y ∈ G'.1, x ⊓ y = z := by
    rintro ⟨G, hGF, hG⟩
    obtain ⟨x, hx⟩ := hG.nonempty
    obtain ⟨s, hs, -⟩ := hFk x (hGF hx)
    have hGx : (G \ {x}).Infinite := hG.sdiff (Set.finite_singleton x)
    have : ∃ z ∈ (s : Set P), {y | y ∈ G ∧ y ≠ x ∧ x ⊓ y = z}.Infinite := by
      by_contra hc
      simp only [not_exists, not_and, Set.not_infinite] at hc
      apply hGx
      refine (s.finite_toSet.biUnion fun z hz => hc z hz).subset ?_
      intro y hy
      rw [Set.mem_iUnion₂]
      refine ⟨x ⊓ y, ?_, ?_⟩
      · rw [hs]
        exact inf_le_left
      · exact show y ∈ G ∧ y ≠ x ∧ x ⊓ y = x ⊓ y from ⟨hy.1, hy.2, rfl⟩
    obtain ⟨z, -, hz⟩ := this
    refine ⟨x, z, ⟨{y | y ∈ G ∧ y ≠ x ∧ x ⊓ y = z}, fun y hy => hGF hy.1, hz⟩, hx,
      fun y hy => hy.1, fun h => h.2.1 rfl, fun y hy => hy.2.2⟩
  choose X Z N hX using key
  obtain ⟨g, -, hgs⟩ : ∃ g : ℕ → {G : Set P // G ⊆ F ∧ G.Infinite},
      g 0 = ⟨F, subset_rfl, hF⟩ ∧ ∀ n, g (n + 1) = N (g n) :=
    ⟨fun n => Nat.rec ⟨F, subset_rfl, hF⟩ (fun _ G => N G) n, rfl, fun _ => rfl⟩
  have hmono : ∀ i j, i ≤ j → (g j).1 ⊆ (g i).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih =>
      rw [hgs]
      exact (hX (g j)).2.1.trans ih
  have hmeet : ∀ i j, i < j → X (g i) ⊓ X (g j) = Z (g i) := by
    intro i j hij
    have h1 : X (g j) ∈ (g (i + 1)).1 := hmono (i + 1) j hij (hX (g j)).1
    rw [hgs] at h1
    exact (hX (g i)).2.2.2 _ h1
  have hne : ∀ i j, i < j → X (g i) ≠ X (g j) := by
    intro i j hij h
    have h1 : X (g j) ∈ (g (i + 1)).1 := hmono (i + 1) j hij (hX (g j)).1
    rw [hgs, ← h] at h1
    exact (hX (g i)).2.2.1 h1
  have hinj : Function.Injective (fun n => X (g n)) := by
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact hne i j h2 h
    · exact hne j i h2 h.symm
  have hfin : (Set.range (fun n => Z (g n))).Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have hidx : ∀ a ∈ t, ∃ i, Z (g i) = a := fun a ha => ht ha
    choose idx hidx using hidx
    let M := t.attach.sup (fun a => idx a.1 a.2) + 1
    obtain ⟨s, hs, hsk⟩ := hFk (X (g M)) ((g M).2.1 (hX (g M)).1)
    have hts : t ⊆ s := by
      intro a ha
      have hlt : idx a ha < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun a : t => idx a.1 a.2) (Finset.mem_attach _ ⟨a, ha⟩))
      have : a ∈ (s : Set P) := by
        rw [hs, ← hidx a ha, ← hmeet _ _ hlt]
        exact inf_le_right
      exact this
    have := Finset.card_le_card hts
    omega
  have : Finite (Set.range (fun n => Z (g n))) := hfin.to_subtype
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization (fun n => Z (g n)))
  have hJ : {i | Z (g i) = r.1}.Infinite := by
    refine (Set.infinite_coe_iff.mp hr).mono ?_
    intro i hi
    exact congrArg Subtype.val hi
  refine ⟨(fun n => X (g n)) '' {i | Z (g i) = r.1}, ?_, hJ.image hinj.injOn, r.1, ?_⟩
  · rintro _ ⟨i, -, rfl⟩
    exact (g i).2.1 (hX (g i)).1
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    rcases lt_or_gt_of_ne hij' with h2 | h2
    · exact (hmeet i j h2).trans hi
    · exact (inf_comm _ _).trans ((hmeet j i h2).trans hj)
