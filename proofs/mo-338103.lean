import OMAStatements.S_mo_338103
import Mathlib

/-!
Determine maps by their values on coordinate vectors.
The radical condition propagates vanishing through each step.
-/

open OMA.S_mo_338103 in
theorem OMA.solution : type_of% @OMA.S_mo_338103.main := by
  have cover (t : ℂ) : Cover t := by
    have hr (x : ℂ × ℂ) : row t x = x.1 + t*x.2 := rfl
    refine ⟨by simp [hr, a], by simp [hr, b], fun x => ⟨(x,0), by simp [hr]⟩,
      fun _ _ h => congrArg Prod.snd h, ?_, fun _ => ⟨rfl,rfl⟩⟩
    rintro ⟨x,y⟩
    change x + t*y = 0 ↔ ∃ z, (-t*z,z) = (x,y)
    constructor
    · intro h
      exact ⟨y,Prod.ext (by dsimp; linear_combination -h) rfl⟩
    · rintro ⟨z,h⟩
      cases h
      ring
  refine ⟨?_, fun t => ⟨cover t, cover (-t), neg_neg t⟩, ?_, ?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro V W _ _ _ _ f g u v hu hv he
    let l := B.smulRight u + A.smulRight v
    let r := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v)
    refine ⟨(l,r), ⟨by simp [l,B,A,a], by simp [l,B,A,b], ?_, ?_⟩, ?_⟩
    · intro x
      simp [l,r,hu]
    · intro x
      simp [l,r,hv,he]
    · rintro ⟨p,q⟩ ⟨ha,hb,hf,_⟩
      change p a = u at ha
      change p b = v at hb
      have hq : q 1 = f v := (hf b).symm.trans (congrArg f hb)
      apply Prod.ext
      · change p = l
        apply LinearMap.ext
        intro x
        have hx : x = x.1 • a + x.2 • b := by simp [a,b]
        calc
          p x = p (x.1 • a + x.2 • b) := congrArg p hx
          _ = l x := by simp [ha,hb,l,A,B]
      · change q = r
        apply LinearMap.ext
        intro x
        calc
          q x = q (x • (1 : ℂ)) := by simp
          _ = r x := by rw [map_smul, hq]; rfl
  · rintro s t h j ⟨hj,hs⟩
    have hh (x : ℂ) : h x = x * h 1 := by
      simpa using h.map_smul x (1 : ℂ)
    by_cases hz : h 1 = 0
    · left
      exact ⟨LinearMap.ext (fun x => by rw [hh x,hz,mul_zero]; rfl),
        LinearMap.ext (fun x => by rw [hj,hh x,hz,mul_zero]; rfl)⟩
    · right
      refine ⟨mul_right_cancel₀ hz ?_, h 1,hz,fun x => ⟨hh x,(hj x).trans (hh x)⟩⟩
      have e := hs 1
      rwa [mul_one,hj,hh s] at e
  · intro X Y Z W _ _ _ _ _ _ f g h
    have step {U V : ℕ → Type} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
        (F : Step U V) (n : ℕ) (hn : Starts U n) : Starts V (n+1) := by
      let _ := F.addP
      have hp (i : ℕ) (hi : i < n) (p : F.P i) : p = 0 := by
        induction i with
        | zero => exact F.first p ((hn 0 hi).elim _ _)
        | succ i ih =>
          obtain ⟨u,v,e⟩ := F.radical i p ((hn _ hi).elim _ _)
          rw [e,ih (by omega) u,ih (by omega) v,map_zero,map_zero,add_zero]
      intro i hi
      have hz (v : V i) : F.inc i v = 0 := by
        cases i with
        | zero => exact F.first _ (F.zero _ _)
        | succ i =>
          obtain ⟨u,w,e⟩ := F.radical i _ (F.zero _ v)
          rw [e,hp i (by omega) u,hp i (by omega) w,map_zero,map_zero,add_zero]
      exact ⟨fun x y => F.inj i ((hz x).trans (hz y).symm)⟩
    exact ⟨step h 2 (step g 1 (step f 0 (fun _ hi => by omega))),
      ⟨(Module.finBasis ℂ (W 3)).equivFun⟩⟩
