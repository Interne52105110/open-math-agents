import OMAStatements.S_mo_258482
import Mathlib

/-!
Map the bottom degree to the top by repeating one coordinate.
A homotopy would put one in the proper ideal. In the single degree case
a right linear map is determined by evaluation at one.
-/

open OMA.S_mo_258482 in
theorem OMA.solution : type_of% @OMA.S_mo_258482.main := by
  intro R _ I n d a b hI hd hmin bd ha hb
  obtain ⟨hz, hadd, hmul, hone⟩ := hI
  have zero {m l : ℕ} (f : (Fin m → R) → Fin l → R) (hf : IsRightLin f)
      (j : Fin l) : f 0 j = 0 := by
    change f (fun _ => 0) j = 0
    simpa using hf.2 0 0 j
  have closed {m l : ℕ} (f : (Fin m → R) → Fin l → R) (hf : IsRightLin f)
      (x : Fin m → R) (hx : ∀ i, I (x i)) (j : Fin l) : I (f x j) := by
    let e (i k : Fin m) : R := if i = k then 1 else 0
    have aux (S : Finset (Fin m)) : I (f (fun k => ∑ i ∈ S, e i k * x i) j) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [show (fun _ : Fin m => (0 : R)) = 0 from rfl, zero f hf]
        exact hz
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        rw [hf.1 (fun k => e i k * x i) (fun k => ∑ t ∈ S, e t k * x t), hf.2 (e i)]
        exact hadd _ _ (hmul _ _ (hx i)) ih
    simpa [e, ite_mul] using aux Finset.univ
  have obstruction (_hab : a < b) :
      ∃ f : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + (b - a))) → R,
        IsChainMap n d (b - a) f ∧ ¬ IsNullHomotopic n d (b - a) f := by
    let f : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + (b - a))) → R :=
      fun i v _ => if h : i = a then v ⟨0, by rwa [h]⟩ else 0
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i = a <;> constructor <;> intros <;> simp [f, h]
    · intro i v j
      have hi : i < a := by
        by_contra! h
        have := bd (i + 1 + (b - a)) (Or.inr (by omega))
        have := j.isLt
        omega
      have hv : v = 0 := by
        funext k
        have := bd i (Or.inl hi)
        have := k.isLt
        omega
      have dz : d i v = 0 := by rw [hv]; exact funext (zero _ (hd.1 i))
      have fz : f i v = 0 := by funext k; simp [f, hi.ne]
      rw [dz, fz]
      unfold castVec
      rw [zero _ (hd.1 _)]
      simp [f]
    · rintro ⟨s, hs, eq⟩
      let j : Fin (n (a + (b - a))) := ⟨0, by rwa [show a + (b - a) = b by omega]⟩
      have e := eq a (fun _ => 1) j
      simp only [f, dif_pos rfl, castVec] at e
      apply hone
      rw [e]
      exact hadd _ _ (hmin _ _ _) (closed _ (hs _) _ (hmin _ _) _)
  have short (le : a ≤ b) (tilt : IsTilting n d) : a = b := by
    by_contra h
    obtain ⟨f, hf, hn⟩ := obstruction (lt_of_le_of_ne le h)
    exact hn (tilt _ (by omega) f hf)
  refine ⟨obstruction, short, ?_⟩
  intro le tilt h1
  have ab := short le tilt
  have index (i : ℤ) (j : Fin (n i)) : i = a := by
    by_contra h
    have := bd i (by omega)
    have := j.isLt
    omega
  have dz (i : ℤ) (v : Fin (n i) → R) : d i v = 0 := by
    funext j
    have := index _ j
    have hv : v = 0 := by
      funext k
      have := index _ k
      omega
    rw [hv]
    exact zero _ (hd.1 _) _
  constructor
  · rintro f ⟨s, hs, eq⟩ i v j
    rw [eq, dz, dz]
    unfold castVec
    rw [zero _ (hs _)]
    exact zero_add _
  · let ev := fun (f : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + 0)) → R) =>
      f a (fun _ => 1) ⟨0, by simpa using ha⟩
    let sc := fun (r : R) (i : ℤ) (v : Fin (n i) → R) (j : Fin (n (i + 0))) =>
      r * v ⟨j.val, by simpa using j.isLt⟩
    have rep (f : ∀ i : ℤ, (Fin (n i) → R) → Fin (n (i + 0)) → R)
        (hf : IsChainMap n d 0 f) (i : ℤ) (v : Fin (n i) → R) (j : Fin (n (i + 0))) :
        f i v j = sc (ev f) i v j := by
      have hi : i = a := by simpa using index _ j
      subst i
      have hj : j = ⟨0, by simpa using ha⟩ := Fin.ext (by
        have hn : n (a + 0) = 1 := by simpa using h1
        have := j.isLt
        change j.val = 0
        omega)
      subst j
      let k : Fin (n a) := ⟨0, ha⟩
      have hv : (fun _ : Fin (n a) => (1 : R) * v k) = v := by
        funext l
        rw [one_mul, show k = l from Fin.ext (by have := k.isLt; have := l.isLt; omega)]
      have e := (hf.1 a).2 (fun _ => 1) (v k) ⟨0, by simpa using ha⟩
      rw [hv] at e
      exact e
    refine ⟨ev, sc, ?_, ?_, rep, rfl, fun _ _ => rfl, ?_⟩
    · intro r
      constructor
      · intro i
        constructor <;> intros <;> simp [sc, mul_add, mul_assoc]
      · intro i v j
        rw [dz, dz]
        simp [castVec, sc]
    · intro r
      exact mul_one _
    · intro f g hg
      exact rep g hg a (castVec (congrArg n (Int.add_zero a)) (f a (fun _ => 1))) ⟨0, by simpa using ha⟩
