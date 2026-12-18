import OMAStatements.S_mo_512906
import Mathlib

/-!
The normalized axes are clopen and each contracts along its last coordinate.
In the cone both base points can instead be joined to the node.
-/

open OMA.S_mo_512906 in
theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h hn
    have ne : x + y ≠ 0 := by
      rcases mul_eq_zero.mp h with hx | hy
      · simpa [hx] using hn
      · simpa [hy] using hn
    refine ⟨(x+y)⁻¹, ⟨inv_ne_zero ne, ⟨⟨_, ?_⟩, rfl⟩⟩, ?_⟩
    · change _ * x * (_ * y) = 0 ∧ _ * x + _ * y = 1
      rw [mul_mul_mul_comm, h, mul_zero, ← mul_add, inv_mul_cancel₀ ne]
      exact ⟨rfl, rfl⟩
    · rintro r ⟨_,p,hp⟩
      have e := p.property.2
      rw [hp] at e
      change r * x + r * y = 1 at e
      rw [← mul_add] at e
      calc
        r = r * ((x+y) * (x+y)⁻¹) := by rw [mul_inv_cancel₀ ne, mul_one]
        _ = _ := by rw [← mul_assoc, e, one_mul]
  · intro a b
    refine ⟨?_, by simp [classes, left], by simp [classes, right]⟩
    intro γ hγ
    let S := {t | (γ t).val.1 = 0}
    have hc : IsClopen S := by
      constructor
      · exact isClosed_eq hγ.subtype_val.fst continuous_const
      · rw [← isClosed_compl_iff]
        have e : Sᶜ = {t | (γ t).val.2.1 = 0} := by
          ext t
          change (γ t).val.1 ≠ 0 ↔ (γ t).val.2.1 = 0
          constructor
          · exact (mul_eq_zero.mp (γ t).property.1).resolve_left
          · intro hy hx
            have hh := (γ t).property.2
            simp [hx, hy] at hh
        rw [e]
        exact isClosed_eq hγ.subtype_val.snd.fst continuous_const
    change (if 0 ∈ S then b else a) = (if 1 ∈ S then b else a)
    rcases isClopen_iff.mp hc with e | e <;> simp [e]
  · intro f hf
    funext p
    obtain ⟨⟨x,y,z⟩,h,e⟩ := p
    change x * y = 0 at h
    change x + y = 1 at e
    rcases mul_eq_zero.mp h with rfl | rfl
    · rw [zero_add] at e
      subst y
      have eq := hf (fun t => right ((t.val : ℂ) * z)) (by unfold right; fun_prop)
      simpa [classes, right] using eq.symm
    · rw [add_zero] at e
      subst x
      have eq := hf (fun t => left ((t.val : ℂ) * z)) (by unfold left; fun_prop)
      simpa [classes, left] using eq.symm
  · rintro ⟨g,hg,h⟩
    let node : Cone := ⟨(0,0,1), by simp⟩
    have aux (p : Regular) (hz : p.val.2.2 = 0) : classes 1 0 p = g node := by
      let q : unitInterval → Cone := fun t =>
        ⟨((1-(t.val : ℂ))*p.val.1, (1-(t.val : ℂ))*p.val.2.1, (t.val : ℂ)), by
          constructor
          · dsimp
            rw [mul_mul_mul_comm, p.property.1, mul_zero]
          · intro e
            simp only [Prod.mk.injEq] at e
            have he := p.property.2
            simp [e.2.2] at e
            simp [e.1, e.2] at he⟩
      rw [← h p (q 0) (by simp [q, Prod.ext_iff, hz]), hg q (by unfold q; fun_prop)]
      congr 1
      apply Subtype.ext
      simp [q, node]
    have e := (aux (left 0) rfl).trans (aux (right 0) rfl).symm
    simp [classes, left, right] at e
