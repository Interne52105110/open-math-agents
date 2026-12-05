import OMAStatements.S_mo_153929
import Mathlib

/-!
Pick a coordinate `i ∉ e`. The conditions `p = {((i,0), true)}` and `q = {((i,0), false)}` are
incompatible, so `j p ⊓ j q = ⊥`, while both restrict to the empty condition. Meet preservation
then gives `⊥ = f ⊥ = k r ⊓ k r = k r` for the common restriction `r`, contradicting `k r ≠ ⊥`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153929.main := by
  intro e B C _ _ j k hj hk
  rintro ⟨f, hbot, hinf, hf⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset e
  let p : OMA.S_mo_153929.P := ⟨{((i, 0), true)}, by
    intro i' a b ha hb
    rw [Finset.mem_singleton] at ha hb
    rw [(Prod.mk.inj ha).2, (Prod.mk.inj hb).2]⟩
  let q : OMA.S_mo_153929.P := ⟨{((i, 0), false)}, by
    intro i' a b ha hb
    rw [Finset.mem_singleton] at ha hb
    rw [(Prod.mk.inj ha).2, (Prod.mk.inj hb).2]⟩
  have hdisj : Disjoint (j p) (j q) := by
    apply hj
    rintro ⟨r, hp, hq⟩
    have := r.property (i, 0) true false (hp (Finset.mem_singleton_self _))
      (hq (Finset.mem_singleton_self _))
    exact Bool.noConfusion this
  have hres : OMA.S_mo_153929.restrict e p = OMA.S_mo_153929.restrict e q := by
    apply Subtype.ext
    apply Subtype.ext
    show Finset.filter (fun t : (ℕ × ℕ) × Bool => t.1.1 ∈ e) {((i, 0), true)} =
      Finset.filter (fun t : (ℕ × ℕ) × Bool => t.1.1 ∈ e) {((i, 0), false)}
    rw [Finset.filter_singleton, Finset.filter_singleton, if_neg hi, if_neg hi]
  have h := hinf (j p) (j q)
  rw [disjoint_iff.mp hdisj, hbot, hf, hf, hres, inf_idem] at h
  exact hk _ h.symm
