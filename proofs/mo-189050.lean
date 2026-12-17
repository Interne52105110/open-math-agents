import OMAStatements.S_mo_189050
import Mathlib

/-!
Take directional derivatives along the three boundary lines.
The two basis images and their sum lie on the axes, forcing a common zero coordinate.
-/

open OMA.S_mo_189050 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_189050.main := by
  rintro ⟨f,L,h0,hf,hs,hb⟩
  have hh (v : Plane) (hv : ∀ t : ℂ, boundary (t • v)) :
      (L v).1 = 0 ∨ (L v).2 = 0 := by
    have ht := (hf.hasLineDerivAt v).tendsto_slope_zero
    simp only [zero_add, h0, sub_zero] at ht
    have he : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (zero_smul ℂ v)).mono_left nhdsWithin_le_nhds
    apply mul_eq_zero.mp
    apply tendsto_nhds_unique (ht.fst_nhds.mul ht.snd_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards [he.eventually hb] with t h
    change 0 = (t⁻¹ * (f (t • v)).1) * (t⁻¹ * (f (t • v)).2)
    rw [mul_mul_mul_comm, h (hv t), mul_zero]
  let a : Plane := (1,0)
  let b : Plane := (0,1)
  have ha := hh a (fun t => Or.inr (Or.inl (by simp [a])))
  have hb' := hh b (fun t => Or.inl (by simp [b]))
  have hc := hh (a+b) (fun t => Or.inr (Or.inr (by simp [a,b])))
  rw [map_add, Prod.fst_add, Prod.snd_add] at hc
  obtain ⟨⟨x,y⟩,hp⟩ := hs (1,1)
  have hd : (x,y) = x • a + y • b := by simp [a,b]
  rw [hd, map_add, map_smul, map_smul, Prod.ext_iff] at hp
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp
  have hx : (L a).1 = 0 ∧ (L b).1 = 0 ∨ (L a).2 = 0 ∧ (L b).2 = 0 := by
    rcases ha with ha | ha <;> rcases hb' with hy | hy <;>
      rcases hc with hc | hc <;> simp_all
  rcases hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂] at hp
