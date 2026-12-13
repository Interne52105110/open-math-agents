import OMAStatements.S_mo_230165
import Mathlib

/-!
Choose the unique leaf through each point. The resulting function agrees
on each open chart domain with its smooth representative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E _ _ M _ _ _ A F f
  constructor
  · rintro ⟨g, ⟨hg, h⟩, _⟩ i
    exact ⟨g, hg.contMDiffOn, fun a x _ => h a x⟩
  intro h
  choose a ha using fun x => (F.isPartition x).exists
  let g := fun x => f (a x) ⟨x, ha x⟩
  have hg (b : A) (x : F.leaf b) : g x = f b x := by
    obtain ⟨x,hx⟩ := x
    have e := (F.isPartition x).unique hx (ha x)
    subst b
    rfl
  refine ⟨g, ⟨?_, hg⟩, ?_⟩
  · intro x
    have hx : x ∈ ⋃ i, F.U i := by rw [F.cover_U]; trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨u,hu,he⟩ := h i
    have eq : Set.EqOn g u (F.U i) := fun y hy => (he (a y) ⟨y, ha y⟩ hy).symm
    exact (hu.congr eq).contMDiffAt ((F.isOpen_U i).mem_nhds hi)
  · intro u hu
    funext x
    exact hu.2 (a x) ⟨x, ha x⟩
