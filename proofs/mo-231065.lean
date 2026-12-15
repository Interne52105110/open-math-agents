import OMAStatements.S_mo_231065
import Mathlib

/-!
Expand along a nonzero minor to obtain dependence coefficients.
Conversely a relation annihilates each determinant. Expand the remaining identities.
-/

open OMA.S_mo_231065 in
theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I _ u v w
    have two (x y : I → K) : LinDep2 x y ↔ ∀ i j, plucker2 x y i j = 0 := by
      constructor
      · rintro ⟨a,b,h,e⟩ i j
        unfold plucker2
        by_cases ha : a = 0
        · have hb : b ≠ 0 := fun hb => h (Prod.ext ha hb)
          apply mul_left_cancel₀ hb
          linear_combination x i * e j - x j * e i
        · apply mul_left_cancel₀ ha
          linear_combination y j * e i - y i * e j
      · intro h
        by_cases hx : ∀ i, x i = 0
        · exact ⟨1,0,by simp,by simp [hx]⟩
        push Not at hx
        obtain ⟨i,hi⟩ := hx
        refine ⟨-y i,x i,fun e => hi (congrArg Prod.snd e),fun j => ?_⟩
        unfold plucker2 at h
        linear_combination h i j
    refine ⟨two u v, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a,b,c,h,e⟩ i j k
      unfold plucker3
      by_cases h0 : a = 0
      case neg =>
        apply mul_left_cancel₀ h0
        linear_combination (v j * w k - v k * w j) * e i - (v i * w k - v k * w i) * e j + (v i * w j - v j * w i) * e k
      by_cases h1 : b = 0
      case neg =>
        apply mul_left_cancel₀ h1
        linear_combination (w j * u k - w k * u j) * e i - (w i * u k - w k * u i) * e j + (w i * u j - w j * u i) * e k
      by_cases h2 : c = 0
      · exact (h (Prod.ext h0 (Prod.ext h1 h2))).elim
      · apply mul_left_cancel₀ h2
        linear_combination (u j * v k - u k * v j) * e i - (u i * v k - u k * v i) * e j + (u i * v j - u j * v i) * e k
    · intro h
      by_cases d : LinDep2 u v
      · obtain ⟨a,b,hn,e⟩ := d
        exact ⟨a,b,0,fun t => hn (congrArg (fun z : K × K × K => (z.1,z.2.1)) t),
          by simp [e]⟩
      rw [two] at d
      push Not at d
      obtain ⟨i,j,hij⟩ := d
      refine ⟨plucker2 v w i j, plucker2 w u i j, plucker2 u v i j,
        fun t => hij (congrArg (fun z : K × K × K => z.2.2) t), fun k => ?_⟩
      unfold plucker2
      unfold plucker3 at h
      linear_combination h i j k
    · intro h
      rw [two] at h
      refine ⟨fun d => h ?_, fun d => h ?_, ?_⟩
      · rw [two] at d
        intro i j
        unfold plucker2 at *
        linear_combination d i j
      · rw [two] at d
        intro i j
        unfold plucker2 at *
        linear_combination -d i j
      · intro i j k
        unfold plucker3
        ring
  · intros
    unfold plucker3
    ring
  · intros
    constructor <;> unfold plucker3 <;> ring
  · intros
    unfold plucker3
    ring
