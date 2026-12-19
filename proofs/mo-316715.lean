import OMAStatements.S_mo_316715
import Mathlib

/-!
Factor the difference of line equations. The intersection is indexed
by all seven indices at one half and by indices one through six at zero.
-/

open OMA.S_mo_316715 in
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  classical
  refine ⟨?_,by simp,by norm_num [norm_div],?_⟩
  · rintro (⟨x,y⟩|d) i j k hi hj hk
    · change y = i*x+(i:ℂ)^2 at hi
      change y = j*x+(j:ℂ)^2 at hj
      change y = k*x+(k:ℂ)^2 at hk
      have aux (a b : ℕ) (h : y = a*x+(a:ℂ)^2) (g : y = b*x+(b:ℂ)^2) :
          a = b ∨ x+a+b = 0 := by
        have e : ((a:ℂ)-b)*(x+a+b) = 0 := by linear_combination g - h
        rcases mul_eq_zero.mp e with v|v
        · exact Or.inl (by exact_mod_cast sub_eq_zero.mp v)
        · exact Or.inr v
      rcases aux i j hi hj with v|v
      · exact Or.inl v
      rcases aux i k hi hk with w|w
      · exact Or.inr (Or.inl w)
      have e : (j:ℂ) = k := by linear_combination v - w
      exact Or.inr (Or.inr (by exact_mod_cast e))
    · change d = some (i:ℂ) at hi
      change d = some (j:ℂ) at hj
      exact Or.inl (by exact_mod_cast Option.some.inj (hi.symm.trans hj))
  intro χ b hf hm hb hc he
  let p (t : ℂ) (i : ℕ) : Plane := .inl (2*t-1,i*(2*t-1)+(i:ℂ)^2)
  have inter (t : ℂ) : fixed ∩ moving t = ↑((Finset.range 7).image (p t)) := by
    ext z
    constructor
    · rintro ⟨⟨i,hi,h⟩,g⟩
      cases z with
      | inl z =>
        obtain ⟨x,y⟩ := z
        change x = 2*t-1 at g
        change y = i*x+(i:ℂ)^2 at h
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,by simp [p,h,g]⟩
      | inr d =>
        change d = none at g
        change d = some (i:ℂ) at h
        simp [g] at h
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨i,Finset.mem_range.mp hi,rfl⟩,rfl⟩
  have inj (t : ℂ) (s : Finset ℕ) (pos : ∀ i ∈ s, t = 0 → 0 < i)
      (ht : t = 0 ∨ t = 1/2) : (s.image (p t)).card = s.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    have e := congrArg Prod.snd (Sum.inl.inj h)
    change (i:ℂ)*(2*t-1)+i^2 = (j:ℂ)*(2*t-1)+j^2 at e
    have z : ((i:ℂ)-j)*(2*t-1+i+j) = 0 := by linear_combination e
    rcases mul_eq_zero.mp z with g|g
    · exact_mod_cast sub_eq_zero.mp g
    rcases ht with rfl|rfl
    · have h1 := pos i hi rfl
      have h2 := pos j hj rfl
      have a : (i:ℂ)+j = 1 := by linear_combination g
      have : i+j = 1 := by exact_mod_cast a
      omega
    · have a : (i:ℂ)+j = 0 := by linear_combination g
      have : i+j = 0 := by exact_mod_cast a
      omega
  have a := hb (1/2)
  have c := hb 0
  rw [inter,hf,inj _ _ (by norm_num) (Or.inr rfl),Finset.card_range,hm] at a
  have eq : (Finset.range 7).image (p 0) = (Finset.Ico 1 7).image (p 0) := by
    ext z
    simp only [Finset.mem_image,Finset.mem_range,Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i = 0
      · exact ⟨1,by decide,by norm_num [p,h]⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi.2,rfl⟩
  rw [inter,eq,hf,inj _ _ (fun i h _ => (Finset.mem_Ico.mp h).1) (Or.inl rfl),
    Nat.card_Ico,hm] at c
  have d : euler b (1/2) = euler b 0 + 1 := by
    norm_num at a c
    linarith [hc (1/2),hc 0,he (1/2),he 0]
  refine ⟨d,fun h => ?_⟩
  unfold euler at d
  simp only [h] at d
  omega
