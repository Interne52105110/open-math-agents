import OMAStatements.S_mo_180439
import Mathlib

/-!
Degree two makes the self-bracket a coboundary. With zero differential
the linear series suffices. Polarize the bracket and compute in the given coordinates.
-/

open OMA.S_mo_180439 in
theorem OMA.solution : type_of% @OMA.S_mo_180439.main := by
  have az (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
    rw [A.add_comm, A.zero_add]
  have nz (A : AbGroup) : A.neg A.zero = A.zero :=
    (az A _).symm.trans (A.add_left_neg _)
  have cancel (A : AbGroup) (x y : A.Carrier) (h : A.add x y = A.zero) :
      y = A.neg x := by
    rw [← A.zero_add y, ← A.add_left_neg x, A.add_assoc, h, az]
  have idem (A : AbGroup) (x : A.Carrier) (h : x = A.add x x) : x = A.zero := by
    have e := congrArg (A.add (A.neg x)) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add] at e
    exact e.symm
  have zl (L : DGLA) {a b : ℕ} (u : (L.L b).Carrier) :
      L.br (L.L a).zero u = (L.L (a+b)).zero := by
    apply idem
    rw [← L.br_add_left, AbGroup.zero_add]
  have zr (L : DGLA) {a b : ℕ} (u : (L.L a).Carrier) :
      L.br u (L.L b).zero = (L.L (a+b)).zero := by
    apply idem
    rw [← L.br_add_right, AbGroup.zero_add]
  have obs (L : DGLA) (s : FormalMCSeries L) :
      IsCoboundary2 L (L.br (s.α 1) (s.α 1)) := by
    have h := s.mc_higher 2 (by decide)
    change (L.L 2).add _ ((L.L 2).add (L.L 2).zero (L.br (s.α 1) (s.α 1))) = _ at h
    rw [AbGroup.zero_add] at h
    let x := (L.L 1).add (s.α 2) (s.α 2)
    refine ⟨(L.L 1).neg x, ?_⟩
    have e := L.d_add 1 ((L.L 1).neg x) x
    have dz : L.d 1 (L.L 1).zero = (L.L 2).zero := by
      apply idem
      rw [← L.d_add, AbGroup.zero_add]
    rw [AbGroup.add_left_neg, dz, AbGroup.add_comm] at e
    rw [cancel _ _ _ e.symm]
    unfold x
    rw [L.d_add]
    exact (cancel _ _ _ h).symm
  have formal (L : DGLA) (hf : IsFormalDGLA L) (u : (L.L 1).Carrier) :
      IntegratesToMC L u ↔ L.br u u = (L.L 2).zero := by
    constructor
    · rintro ⟨s,rfl⟩
      obtain ⟨v,hv⟩ := obs L s
      exact hv.symm.trans (hf 1 v)
    · intro hu
      let f := fun i : ℕ => if i = 1 then u else (L.L 1).zero
      have hb (i j : ℕ) : L.br (f i) (f j) = (L.L 2).zero := by
        unfold f
        split
        · split
          · exact hu
          · exact zr L _
        · exact zl L _
      have hs (m : ℕ) (g : Fin m → (L.L 2).Carrier) (hg : ∀ i, g i = (L.L 2).zero) :
          sumAb (L.L 2) m g = (L.L 2).zero := by
        induction m with
        | zero => rfl
        | succ m ih => rw [sumAb, ih _ (fun i => hg _), AbGroup.zero_add, hg]
      refine ⟨⟨f, rfl, hf _ _, ?_⟩, rfl⟩
      intro k _
      rw [hf, AbGroup.zero_add, AbGroup.zero_add]
      exact hs _ _ (fun _ => hb _ _)
  have hf : IsFormalDGLA kahlerSl2DGLA := fun _ _ => rfl
  have hn : kahlerSl2DGLA.br obstructedDef obstructedDef ≠ (kahlerSl2DGLA.L 2).zero :=
    fun h => (by decide : (4 : ℤ) ≠ 0) (congrArg Sl2Int.e h)
  refine ⟨⟨fun L s => ⟨s.mc_one, obs L s⟩, ?_, ?_, ?_⟩, formal, ?_, ⟨hf, ?_, ?_⟩,
    rfl, ⟨rfl, ?_⟩, fun h => hn ((formal _ hf _).mp h), rfl, (formal _ hf _).mpr rfl⟩
  · rintro L _ h ⟨s,rfl⟩
    exact h.2 (obs L s)
  · intro L u v hu hv
    unfold IsCocycle1 at hu hv
    rw [L.leibniz_11, hu, hv, zl, zr, nz, AbGroup.zero_add]
  · intro L z u hu
    unfold IsCocycle1 at hu
    exact ⟨L.br z u, by rw [L.leibniz_01, hu, zr, az]⟩
  · intro L ht
    refine ⟨?_, fun h u => h u u⟩
    intro h u v
    apply ht
    have e := h ((L.L 1).add u v)
    rw [L.br_add_left, L.br_add_right, L.br_add_right, h u, h v, AbGroup.zero_add,
      az, L.br_symm_11 u v] at e
    exact e
  · change IsTwoTorsionFree sl2AbGroup
    rintro ⟨a,b,c⟩ h
    change Sl2Int.mk (a+a) (b+b) (c+c) = Sl2Int.mk 0 0 0 at h
    change Sl2Int.mk a b c = Sl2Int.mk 0 0 0
    simp only [Sl2Int.mk.injEq] at h ⊢
    omega
  · intro x y z
    simp only [sl2Add, sl2Bracket, sl2Zero, Sl2Int.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨v,hv⟩
    exact hn hv.symm
