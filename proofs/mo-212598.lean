import OMAStatements.S_mo_212598
import Mathlib

/-!
Prescribe opposite points of the zero-sphere over two points of a line.
The intermediate value theorem prevents any extension to a section,
whereas a constant map always gives a based map.
-/

open OMA.S_mo_212598 Set Bundle in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212598.main) := by
  classical
  intro h
  let v : Euc 1 := PiLp.single 2 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  let z : Sphere 0 := ⟨v, by rw [Metric.mem_sphere, dist_zero_right, hv]⟩
  let w : Sphere 0 := ⟨-v, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, hv]⟩
  let A : Set (Euc 1) := {0, v}
  have hf : A.Finite := (finite_singleton v).insert 0
  let _ : Finite A := hf.to_subtype
  let a : C(A, Euc 1 × Sphere 0) :=
    ⟨fun x => (x.val, if x.val = 0 then w else z), continuous_of_discreteTopology⟩
  have hp : ManifoldPair A := by
    refine ⟨inferInstance, inferInstance, 1, 0, ⟨inferInstance⟩, ?_⟩
    intro x hx
    refine ⟨OpenPartialHomeomorph.ofSet (A \ {x})ᶜ
      (hf.sdiff.isClosed.isOpen_compl), affineSpan ℝ ({x} : Set (Euc 1)), ?_, ?_, ?_⟩
    · exact fun h' => h'.2 rfl
    · simp [direction_affineSpan]
    · intro y hy
      change y ∈ A ↔ y ∈ affineSpan ℝ ({x} : Set (Euc 1))
      rw [AffineSubspace.mem_affineSpan_singleton]
      exact ⟨fun ha => Classical.byContradiction fun he => hy ⟨ha, he⟩, fun he => he.symm ▸ hx⟩
  let t : Trivialization (Sphere 0) (Prod.fst : Euc 1 × Sphere 0 → Euc 1) :=
    { toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  obtain ⟨e⟩ := h 0 (Euc 1) (Euc 1 × Sphere 0) A Prod.fst a z
    (.inl hp) (fun _ => ⟨t, trivial⟩) (fun _ => rfl)
  let s := e.symm ⟨ContinuousMap.const _ z, rfl⟩
  let f : Euc 1 → ℝ := fun x => (s.val x).2.val 0
  have hc : Continuous f := by
    unfold f
    fun_prop
  have h₀ : f 0 = -1 := by
    unfold f
    rw [show s.val 0 = a ⟨0, by simp [A]⟩ from s.property.2 ⟨0, by simp [A]⟩]
    simp [a, w, v]
  have h₁ : f v = 1 := by
    unfold f
    rw [show s.val v = a ⟨v, by simp [A]⟩ from s.property.2 ⟨v, by simp [A]⟩]
    simp only [a, ContinuousMap.coe_mk, if_neg hn]
    simp [z, v]
  obtain ⟨x, hx⟩ := intermediate_value_univ 0 v hc
    (show (0 : ℝ) ∈ Icc (f 0) (f v) by rw [h₀, h₁]; constructor <;> norm_num)
  have hz : (s.val x).2.val = 0 := by
    ext i
    fin_cases i
    exact hx
  have hm := (s.val x).2.property
  rw [Metric.mem_sphere, hz, dist_self] at hm
  exact zero_ne_one hm
