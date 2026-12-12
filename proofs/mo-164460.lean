import OMAStatements.S_mo_164460
import Mathlib

/-!
Take the product of the structure constant denominators times D. Expanding
two scaled vectors in the standard basis leaves a full lattice factor even
after division. Equivariance follows by cancelling the common scalar.
-/

open OMA.S_mo_164460 in
theorem OMA.solution : type_of% @OMA.S_mo_164460.main := by
  classical
  intro n br _ _ A hA D hD
  let e := fun i : Fin n => (Pi.single i (1 : ℚ) : Fin n → ℚ)
  let c := fun t : Fin n × Fin n × Fin n => br (e t.1) (e t.2.1) t.2.2
  let N := ∏ t, (c t).den
  let M := D * N
  have hN : 0 < N := Finset.prod_pos fun t _ => (c t).den_pos
  have hM : 0 < M := Nat.mul_pos hD hN
  have decomp (u : Fin n → ℚ) (hu : u ∈ scaledLattice n M) :
      ∃ z : Fin n → ℤ, u = ∑ i, ((M : ℚ) * z i) • e i := by
    choose z hz using hu
    refine ⟨z,?_⟩
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e,hz k]
    · intro i _ hi
      simp [e,Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have scale (u : Fin n → ℚ) :
      u ∈ scaledLattice n M ↔ (M : ℚ)⁻¹ • u ∈ scaledLattice n 1 := by
    have hm : (M : ℚ) ≠ 0 := by positivity
    constructor
    · intro hu i
      obtain ⟨z,hz⟩ := hu i
      exact ⟨z, by simp [hz, hm]⟩
    · intro hu i
      obtain ⟨z,hz⟩ := hu i
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul] at hz
      exact ⟨z,by rw [← hz, mul_inv_cancel_left₀ hm]⟩
  have closed (u : Fin n → ℚ) (hu : u ∈ scaledLattice n M)
      (v : Fin n → ℚ) (hv : v ∈ scaledLattice n M)
      (p : ℤ) (q : ℕ) (hq : q ∣ D) :
      ((p : ℚ) / q) • br u v ∈ scaledLattice n M := by
    have hq0 := Nat.pos_of_dvd_of_pos hq hD
    obtain ⟨z,rfl⟩ := decomp u hu
    obtain ⟨w,rfl⟩ := decomp v hv
    intro k
    have term (i j : Fin n) : ∃ a : ℤ,
        (p : ℚ) / q * ((M * (w j : ℚ)) * (M * (z i : ℚ) * br (e i) (e j) k)) =
          (M : ℚ) * a := by
      let r := br (e i) (e j) k
      have hd : r.den ∣ N := Finset.dvd_prod_of_mem (fun t => (c t).den)
        (Finset.mem_univ (i,j,k))
      obtain ⟨l,hl⟩ := Nat.mul_dvd_mul hq hd
      have hl' : (M : ℚ) = q * (r.den : ℚ) * l := by
        change M = q * r.den * l at hl
        exact_mod_cast hl
      refine ⟨p * z i * w j * r.num * l, ?_⟩
      change (p : ℚ) / q * ((M * (w j : ℚ)) * (M * (z i : ℚ) * r)) = _
      push_cast
      have he : (r.num : ℚ) = r * r.den :=
        (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp r.num_div_den
      rw [he,hl']
      field_simp
    choose a ha using term
    refine ⟨∑ j, ∑ i, a i j,?_⟩
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Finset.mul_sum, ha]
  refine ⟨M,hM,?_,?_,?_,?_,?_,closed⟩
  · exact fun _ => ⟨0,by simp⟩
  · intro u hu v hv i
    obtain ⟨z,hz⟩ := hu i
    obtain ⟨w,hw⟩ := hv i
    exact ⟨z+w, by simp [hz,hw,mul_add]⟩
  · intro u hu i
    obtain ⟨z,hz⟩ := hu i
    exact ⟨-z,by simp [hz]⟩
  · intro u hu v hv
    simpa using closed u hu v hv 1 1 (one_dvd _)
  · intro v
    rw [scale, scale (A v), hA, map_smul]
