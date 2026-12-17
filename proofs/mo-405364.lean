import OMAStatements.S_mo_405364
import Mathlib

/-!
A cycle acts by the same scalar at every sink. Testing the other augmentation
forces that scalar to vanish between distinct objects. Thus any choice of
linear complements is preserved by composition.
-/

open OMA.S_mo_405364 in
theorem OMA.solution : type_of% @OMA.S_mo_405364.main := by
  have cyc {i j : Interval} (f : HomZero i j) :
      f ∈ Cycles i j ↔ ∀ l (x : Kernel i l), (f.2 l x : Stalk) = f.1 • (x : Stalk) := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h l x
      exact sub_eq_zero.mp (congrArg (fun z : HomOne i j => z l x) h)
    · intro h
      funext l
      apply LinearMap.ext
      intro x
      exact sub_eq_zero.mpr (h l x)
  have off {i j : Interval} (f : HomZero i j) (hf : f ∈ Cycles i j) (h : i ≠ j) :
      f.1 = 0 := by
    let x : Kernel i j := ⟨![1, 0], by simp [augmentation, h]⟩
    have hx := (f.2 j x).property
    rw [LinearMap.mem_ker, (cyc f).mp hf j x] at hx
    simpa [augmentation, x] using hx
  choose reps hr using fun i j => (Boundaries i j).exists_isCompl
  refine ⟨reps, hr, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [cyc]
    intro l x
    exact (one_smul ℂ (x : Stalk)).symm
  · intro i j k g f hg hf
    rw [cyc]
    intro l x
    change (g.2 l (f.2 l x) : Stalk) = (g.1 * f.1) • (x : Stalk)
    rw [(cyc g).mp hg, (cyc f).mp hf, mul_smul]
  · intro i j k g f hg hf
    by_cases h : j = k
    · subst k
      exact (reps i j).smul_mem _ hf
    · unfold compLeft
      rw [off g hg h, zero_smul]
      exact (reps i k).zero_mem
  · intro i j k g f hg hf
    by_cases h : i = j
    · subst j
      have e : compRight (k := k) g f = f.1 • g := by
        funext l
        apply LinearMap.ext
        intro x
        have ex : f.2 l x = f.1 • x := Subtype.ext ((cyc f).mp hf l x)
        change g l (f.2 l x) = f.1 • g l x
        rw [ex, map_smul]
      rw [e]
      exact (reps i k).smul_mem _ hg
    · have e : compRight (k := k) g f = 0 := by
        funext l
        apply LinearMap.ext
        intro x
        have ex : f.2 l x = 0 := Subtype.ext (by
          rw [(cyc f).mp hf, off f hf h, zero_smul]
          rfl)
        change g l (f.2 l x) = 0
        rw [ex, map_zero]
      rw [e]
      exact (reps i k).zero_mem
