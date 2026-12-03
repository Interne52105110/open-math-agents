import OMAStatements.S_mo_337578
import Mathlib

/-!
The family `c ↦ single c 1` is not in the image. If it came from a finitely supported `s`, then
`s c c = 1` for every `c`, so every `c` would lie in the finite support of `s`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj (fun c => Finsupp.single c 1)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset s.support
  have h1 := congrFun hs c
  have h2 := DFunLike.congr_fun h1 c
  have h3 : s c = 0 := Finsupp.notMem_support_iff.mp hc
  have h4 : (OMA.S_mo_337578.componentComparison s c) c = s c c := rfl
  rw [h4, h3, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2
