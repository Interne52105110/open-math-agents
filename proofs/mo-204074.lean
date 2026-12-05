import OMAStatements.S_mo_204074
import Mathlib

/-!
The orbit of a configuration is a finite union (over permutations) of continuous images of the
compact set of admissible matrices, hence compact; its image under `coordinates` is compact.
A nonempty compact subset of `Fin m → ℝ` has a lexicographically least element (minimise the
coordinates one after the other). `N A` is a least element of the orbit of `A`, chosen as a
function of the orbit (as a set), and the orbit relation is an equivalence relation.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  classical
  intro n d proper
  -- lexicographic minimum of a nonempty compact set
  have hmin : ∀ (m : ℕ) (S : Set (Fin m → ℝ)), IsCompact S → S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, ¬ toLex y < toLex x := by
    intro m S hS hSne
    have step : ∀ k : ℕ, k ≤ m → ∃ T ⊆ S, IsCompact T ∧ T.Nonempty ∧
        (∀ x ∈ T, ∀ x' ∈ T, ∀ j : Fin m, (j : ℕ) < k → x j = x' j) ∧
        (∀ x ∈ T, ∀ y ∈ S, y ∉ T → toLex x < toLex y) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨S, subset_rfl, hS, hSne, fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _),
          fun _ _ y hy hyn => absurd hy hyn⟩
      | succ k ih =>
        intro hk
        obtain ⟨T, hTS, hTc, hTne, hTa, hTl⟩ := ih (by omega)
        have hk' : k < m := by omega
        have hfc : Continuous fun x : Fin m → ℝ => x ⟨k, hk'⟩ := continuous_apply _
        have hc : IsCompact ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) := hTc.image hfc
        have hne : ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T).Nonempty := hTne.image _
        obtain ⟨x0, hx0T, hx0⟩ := hc.sInf_mem hne
        have hbdd := hc.bddBelow
        refine ⟨T ∩ (fun x : Fin m → ℝ => x ⟨k, hk'⟩) ⁻¹'
            {sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T)},
          fun x hx => hTS hx.1, hTc.inter_right (isClosed_singleton.preimage hfc),
          ⟨x0, hx0T, hx0⟩, ?_, ?_⟩
        · intro x hx x' hx' j hj
          by_cases hjk : (j : ℕ) < k
          · exact hTa x hx.1 x' hx'.1 j hjk
          · have hj0 : j = ⟨k, hk'⟩ := Fin.ext (by simp only; omega)
            have h1 : x ⟨k, hk'⟩ = sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) := hx.2
            have h2 : x' ⟨k, hk'⟩ = sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) := hx'.2
            rw [hj0, h1, h2]
        · intro x hx y hyS hyT'
          by_cases hyT : y ∈ T
          · have h1 : x ⟨k, hk'⟩ = sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) := hx.2
            have hne' : y ⟨k, hk'⟩ ≠ sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) :=
              fun h => hyT' ⟨hyT, h⟩
            have hle : sInf ((fun x : Fin m → ℝ => x ⟨k, hk'⟩) '' T) ≤ y ⟨k, hk'⟩ :=
              csInf_le hbdd ⟨y, hyT, rfl⟩
            have hlt : x ⟨k, hk'⟩ < y ⟨k, hk'⟩ := by
              rw [h1]; exact lt_of_le_of_ne hle (Ne.symm hne')
            exact (show ∃ i : Fin m, (∀ j, j < i → x j = y j) ∧ x i < y i from
              ⟨⟨k, hk'⟩, fun j hj => hTa x hx.1 y hyT j (Fin.lt_def.mp hj), hlt⟩)
          · exact hTl x hx.1 y hyS hyT
    obtain ⟨T, hTS, -, ⟨x, hxT⟩, hTa, hTl⟩ := step m le_rfl
    refine ⟨x, hTS hxT, fun y hy hlt => ?_⟩
    by_cases hyT : y ∈ T
    · have hyx : y = x := funext fun j => hTa y hyT x hxT j j.isLt
      rw [hyx] at hlt
      exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hTl x hxT y hy hyT)
  -- the admissible matrices form a compact set
  have hG : IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | OMA.S_mo_204074.Admissible proper Q} := by
    have hset : {Q : Matrix (Fin d) (Fin d) ℝ | OMA.S_mo_204074.Admissible proper Q} =
        {Q : Matrix (Fin d) (Fin d) ℝ | Qᵀ * Q = 1} ∩
          {Q : Matrix (Fin d) (Fin d) ℝ | proper = true → Q.det = 1} := by
      ext Q
      exact ⟨fun h => ⟨(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp h.1, h.2⟩,
        fun h => ⟨(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr h.1, h.2⟩⟩
    have hc1 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Qᵀ * Q = 1} :=
      isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    have hc2 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | proper = true → Q.det = 1} := by
      cases proper
      · simp
      · simp only [forall_const]
        exact isClosed_eq continuous_id.matrix_det continuous_const
    have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hK.of_isClosed_subset (hset ▸ hc1.inter hc2) ?_
    rintro (Q : Matrix (Fin d) (Fin d) ℝ) hQ
    have hQ1 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ.1
    intro i _ j _
    have hjj := congrFun (congrFun hQ1 j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
    have hle : Q i j * Q i j ≤ ∑ x, Q x j * Q x j :=
      Finset.single_le_sum (f := fun x => Q x j * Q x j) (fun x _ => mul_self_nonneg (Q x j))
        (Finset.mem_univ i)
    rw [hjj] at hle
    exact ⟨by nlinarith, by nlinarith⟩
  -- equivalence relation
  have hrefl : ∀ A : OMA.S_mo_204074.Config n d, OMA.S_mo_204074.Equivalent proper A A := by
    intro A
    refine ⟨1, 1, ⟨(Matrix.orthogonalGroup (Fin d) ℝ).one_mem, fun _ => Matrix.det_one⟩, ?_⟩
    intro i
    simp
  have hsymm : ∀ A B : OMA.S_mo_204074.Config n d, OMA.S_mo_204074.Equivalent proper A B →
      OMA.S_mo_204074.Equivalent proper B A := by
    rintro A B ⟨Q, p, ⟨hQ, hQd⟩, hB⟩
    have hQ1 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
    refine ⟨Qᵀ, p⁻¹, ⟨?_, fun h => by rw [Matrix.det_transpose]; exact hQd h⟩, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff (Fin d) ℝ, Matrix.transpose_transpose]
      exact hQ1
    · intro i
      rw [hB, show p (p⁻¹ i) = i from p.apply_symm_apply i,Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  have htrans : ∀ A B C : OMA.S_mo_204074.Config n d, OMA.S_mo_204074.Equivalent proper A B →
      OMA.S_mo_204074.Equivalent proper B C → OMA.S_mo_204074.Equivalent proper A C := by
    rintro A B C ⟨Q, p, ⟨hQ, hQd⟩, hB⟩ ⟨R, q, ⟨hR, hRd⟩, hC⟩
    refine ⟨R * Q, p * q, ⟨Submonoid.mul_mem _ hR hQ, fun h => ?_⟩, ?_⟩
    · rw [Matrix.det_mul, hRd h, hQd h, one_mul]
    · intro i
      rw [hC, hB, Matrix.mulVec_mulVec, Equiv.Perm.mul_apply]
  -- orbits have least elements
  have hex : ∀ A : OMA.S_mo_204074.Config n d,
      ∃ B ∈ {B | OMA.S_mo_204074.Equivalent proper A B},
        ∀ C ∈ {B | OMA.S_mo_204074.Equivalent proper A B}, ¬ OMA.S_mo_204074.Earlier C B := by
    intro A
    have hOrb : {B | OMA.S_mo_204074.Equivalent proper A B} =
        ⋃ p : Equiv.Perm (Fin n), (fun Q : Matrix (Fin d) (Fin d) ℝ =>
          fun i => Q *ᵥ A (p i)) '' {Q | OMA.S_mo_204074.Admissible proper Q} := by
      ext B
      constructor
      · rintro ⟨Q, p, hQ, hB⟩
        exact Set.mem_iUnion.mpr ⟨p, Q, hQ, funext fun i => (hB i).symm⟩
      · intro h
        obtain ⟨p, Q, hQ, hB⟩ := Set.mem_iUnion.mp h
        exact ⟨Q, p, hQ, fun i => (congrFun hB i).symm⟩
    have hcomp : IsCompact {B | OMA.S_mo_204074.Equivalent proper A B} := by
      rw [hOrb]
      exact isCompact_iUnion fun p => hG.image
        (continuous_pi fun i => continuous_id.matrix_mulVec continuous_const)
    have hcc : Continuous (@OMA.S_mo_204074.coordinates n d) :=
      continuous_pi fun k => (continuous_apply _).comp (continuous_apply _)
    obtain ⟨x, ⟨B, hB, rfl⟩, hx⟩ := hmin (n * d) _ (hcomp.image hcc) ⟨_, ⟨A, hrefl A, rfl⟩⟩
    exact ⟨B, hB, fun C hC => hx _ ⟨C, hC, rfl⟩⟩
  let g : Set (OMA.S_mo_204074.Config n d) → OMA.S_mo_204074.Config n d := fun S =>
    if h : ∃ B ∈ S, ∀ C ∈ S, ¬ OMA.S_mo_204074.Earlier C B then h.choose else 0
  have hg : ∀ S, (∃ B ∈ S, ∀ C ∈ S, ¬ OMA.S_mo_204074.Earlier C B) →
      g S ∈ S ∧ ∀ C ∈ S, ¬ OMA.S_mo_204074.Earlier C (g S) := by
    intro S h
    have e : g S = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  have hset : ∀ A B : OMA.S_mo_204074.Config n d, OMA.S_mo_204074.Equivalent proper A B →
      {C | OMA.S_mo_204074.Equivalent proper A C} =
        {C | OMA.S_mo_204074.Equivalent proper B C} := by
    intro A B hAB
    ext C
    exact ⟨fun h => htrans _ _ _ (hsymm _ _ hAB) h, fun h => htrans _ _ _ hAB h⟩
  refine ⟨fun A => g {B | OMA.S_mo_204074.Equivalent proper A B}, fun A => (hg _ (hex A)).1,
    fun A B hAB => (hg _ (hex A)).2 B hAB, fun A B => ⟨fun h => ?_, fun h => ?_⟩, fun A => ?_⟩
  · have h1 : OMA.S_mo_204074.Equivalent proper A
        (g {C | OMA.S_mo_204074.Equivalent proper A C}) := (hg _ (hex A)).1
    have h2 : OMA.S_mo_204074.Equivalent proper B
        (g {C | OMA.S_mo_204074.Equivalent proper B C}) := (hg _ (hex B)).1
    have h3 : g {C | OMA.S_mo_204074.Equivalent proper A C} =
        g {C | OMA.S_mo_204074.Equivalent proper B C} := h
    rw [h3] at h1
    exact htrans _ _ _ h1 (hsymm _ _ h2)
  · show g _ = g _
    rw [hset A B h]
  · show g _ = g _
    rw [hset _ A (hsymm _ _ (hg _ (hex A)).1)]
