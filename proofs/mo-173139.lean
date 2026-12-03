import OMAStatements.S_mo_173139
import Mathlib

/-!
The statement is false. Take sigma = v = (1 2) and w = (0 1)(1 2). The Richardson set for (v, w)
consists of the flags with p 2 = 0 and l 2 = 0. If its translate by sigma were the Richardson set
for (s, t), testing two explicit flags of the translate forces s 0 = 0, s 2 = 2, t 0 = 2, t 2 = 0,
so the Richardson set for (s, t) is everything; but the flag with p = (0, 1, 0), l = (1, 0, 0)
is not a translate of a flag with p 2 = 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := by
  intro h
  obtain ⟨s, t, -, hst⟩ := h (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2)
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
    (by unfold OMA.S_mo_173139.bruhatLE; decide)
  let y1 : OMA.S_mo_173139.Flag :=
    { p := ![1, 0, 0], l := ![0, 1, 0],
      p_ne := fun h => by simpa using congrFun h 0,
      l_ne := fun h => by simpa using congrFun h 1,
      incident := by simp [Fin.sum_univ_three] }
  let y2 : OMA.S_mo_173139.Flag :=
    { p := ![0, 1, 0], l := ![1, 0, 0],
      p_ne := fun h => by simpa using congrFun h 1,
      l_ne := fun h => by simpa using congrFun h 0,
      incident := by simp [Fin.sum_univ_three] }
  have keyp : ∀ i : Fin 3, i < Equiv.swap (1 : Fin 3) 2 0 ∨
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 < i → i = 2 := by decide
  have keyl : ∀ i : Fin 3, i < (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2 ∨
      Equiv.swap (1 : Fin 3) 2 2 < i → i = 2 := by decide
  have A1 : ∀ a : Fin 3, a ≠ 0 → 0 < a := by decide
  have A2 : ∀ a : Fin 3, a ≠ 2 → a < 2 := by decide
  have B : ∀ i : Fin 3, ¬ (i < 0 ∨ 2 < i) := by decide
  have hy1 : y1 ∈ OMA.S_mo_173139.richardson (Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
    rw [OMA.S_mo_173139.richardson, Set.mem_ofPred]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl := keyp i hi
      simp [y1]
    · obtain rfl := keyl i hi
      simp [y1]
  have hy2 : y2 ∈ OMA.S_mo_173139.richardson (Equiv.swap (1 : Fin 3) 2)
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
    rw [OMA.S_mo_173139.richardson, Set.mem_ofPred]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl := keyp i hi
      simp [y2]
    · obtain rfl := keyl i hi
      simp [y2]
  have h1 : OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y1 ∈
      OMA.S_mo_173139.richardson s t := by
    rw [← hst]
    exact Set.mem_image_of_mem _ hy1
  have h2 : OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y2 ∈
      OMA.S_mo_173139.richardson s t := by
    rw [← hst]
    exact Set.mem_image_of_mem _ hy2
  rw [OMA.S_mo_173139.richardson, Set.mem_ofPred] at h1 h2
  obtain ⟨h1p, h1l⟩ := h1
  obtain ⟨h2p, h2l⟩ := h2
  have e1 : (OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y1).p 0 ≠ 0 := by
    show y1.p ((Equiv.swap (1 : Fin 3) 2).symm 0) ≠ 0
    rw [show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 by decide]
    simp [y1]
  have e2 : (OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y1).l 2 ≠ 0 := by
    show y1.l ((Equiv.swap (1 : Fin 3) 2).symm 2) ≠ 0
    rw [show (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 by decide]
    simp [y1]
  have e3 : (OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y2).p 2 ≠ 0 := by
    show y2.p ((Equiv.swap (1 : Fin 3) 2).symm 2) ≠ 0
    rw [show (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 by decide]
    simp [y2]
  have e4 : (OMA.S_mo_173139.translate (Equiv.swap (1 : Fin 3) 2) y2).l 0 ≠ 0 := by
    show y2.l ((Equiv.swap (1 : Fin 3) 2).symm 0) ≠ 0
    rw [show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 by decide]
    simp [y2]
  have hs0 : s 0 = 0 := by
    by_contra hne
    exact e1 (h1p 0 (Or.inl (A1 _ hne)))
  have hs2 : s 2 = 2 := by
    by_contra hne
    exact e2 (h1l 2 (Or.inr (A2 _ hne)))
  have ht0 : t 0 = 2 := by
    by_contra hne
    exact e3 (h2p 2 (Or.inr (A2 _ hne)))
  have ht2 : t 2 = 0 := by
    by_contra hne
    exact e4 (h2l 0 (Or.inl (A1 _ hne)))
  have hx3 : y2 ∈ OMA.S_mo_173139.richardson s t := by
    rw [OMA.S_mo_173139.richardson, Set.mem_ofPred]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hs0, ht0] at hi
      exact absurd hi (B i)
    · rw [hs2, ht2] at hi
      exact absurd hi (B i)
  rw [← hst] at hx3
  obtain ⟨y, hy, hyx⟩ := hx3
  rw [OMA.S_mo_173139.richardson, Set.mem_ofPred] at hy
  obtain ⟨hyp, -⟩ := hy
  have hyp2 : y.p 2 = 0 := hyp 2 (by decide)
  have := congrFun (congrArg OMA.S_mo_173139.Flag.p hyx) 1
  change y.p ((Equiv.swap (1 : Fin 3) 2).symm 1) = y2.p 1 at this
  rw [show (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 by decide, hyp2] at this
  simp [y2] at this
