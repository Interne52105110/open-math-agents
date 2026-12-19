import OMAStatements.S_mo_253906
import Mathlib

/-!
The ideal `I` is the set of `a` killed by every point of `H`. Points of the closed
subscheme of `I` are the points killing `I`, which gives the first two items.
A slice function over `R` is determined by its value `t` on the universal pair in
`R ⊗ A`. Writing `t = ∑ bᵢ ⊗ cᵢ` in a `k`-basis of `R`, the vanishing on `H` (tested
on `R ⊗ B`) forces every `cᵢ ∈ I`, so the value at a point killing `I` is `0`.
The subgroup property follows from this test by natural slice functions built from
the group laws, applied twice (first with one factor in `H`).
-/

open scoped TensorProduct in
open OMA.S_mo_253906 in
theorem OMA.solution : type_of% @OMA.S_mo_253906.main := by
  intro k _ A H
  have hCP : ∀ (J : Ideal A) (B : CommAlgCat k) (g : A →ₐ[k] B),
      g ∈ ClosedPoints J B ↔ ∀ a ∈ J, g a = 0 := by
    intro J B g
    constructor
    · rintro ⟨q, rfl⟩ a ha
      show q (Ideal.Quotient.mk J a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · intro hg
      exact ⟨Ideal.Quotient.liftₐ J g hg, Ideal.Quotient.liftₐ_comp J g hg⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal A,
      ∀ a, a ∈ I ↔ ∀ (B : CommAlgCat k), ∀ h ∈ H.points B, h a = 0 :=
    ⟨{ carrier := {a | ∀ (B : CommAlgCat k), ∀ h ∈ H.points B, h a = 0}
       add_mem' := fun {a b} ha hb B h hh => by rw [map_add, ha B h hh, hb B h hh, add_zero]
       zero_mem' := fun B h _ => map_zero h
       smul_mem' := fun c {a} ha B h hh => by rw [smul_eq_mul, map_mul, ha B h hh, mul_zero] },
     fun _ => Iff.rfl⟩
  have hHI : ∀ (B : CommAlgCat k), H.points B ⊆ ClosedPoints I B := by
    intro B h hh
    rw [hCP]
    intro a ha
    exact (hI a).mp ha B h hh
  have hFwd : ∀ (R : CommAlgCat k) (g : A →ₐ[k] R), (∀ a ∈ I, g a = 0) →
      ∀ s : SliceFunction A R,
        (∀ (B : CommAlgCat k) (r : R →ₐ[k] B) (h : A →ₐ[k] B),
          h ∈ H.points B → s.value B r h = 0) →
        s.value R (AlgHom.id k R) g = 0 := by
    intro R g hg s hs
    obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left (Module.Free.chooseBasis k R)
      (s.value (CommAlgCat.of k (R ⊗[k] A))
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A)
        (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) : R ⊗[k] A)
    have hcI : ∀ i, c i ∈ I := by
      intro i
      rw [hI]
      intro B h hh
      have h0 : s.value (CommAlgCat.of k (R ⊗[k] B))
          (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] B)
          ((Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).comp h) = 0 :=
        hs _ _ _ (H.map_mem (C := CommAlgCat.of k (R ⊗[k] B))
          Algebra.TensorProduct.includeRight hh)
      have hn := s.natural (B := CommAlgCat.of k (R ⊗[k] A)) (C := CommAlgCat.of k (R ⊗[k] B))
        (Algebra.TensorProduct.map (AlgHom.id k R) h)
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A)
        (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
      rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id,
        Algebra.TensorProduct.map_comp_includeRight, h0, ← hc, Finsupp.sum, map_sum] at hn
      have hz := TensorProduct.sum_tmul_basis_left_eq_zero (Module.Free.chooseBasis k R)
        (c.mapRange h (map_zero h))
        (by rw [Finsupp.sum_mapRange_index (fun _ => TensorProduct.tmul_zero _ _)]; exact hn.symm)
      have hi := DFunLike.congr_fun hz i
      rw [Finsupp.mapRange_apply] at hi
      exact hi
    obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L : R ⊗[k] A →ₐ[k] R,
        L.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A) = AlgHom.id k R ∧
        L.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A) = g ∧
        ∀ (x : R) (y : A), L (x ⊗ₜ[k] y) = x * g y :=
      ⟨Algebra.TensorProduct.lift (AlgHom.id k R) g (fun _ _ => Commute.all _ _),
        Algebra.TensorProduct.lift_comp_includeLeft _ _ _,
        Algebra.TensorProduct.lift_comp_includeRight' _ _ _, fun _ _ => rfl⟩
    have hE := s.natural (B := CommAlgCat.of k (R ⊗[k] A)) (C := R) L
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A)
      (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
    rw [hL1, hL2, ← hc, Finsupp.sum, map_sum] at hE
    rw [hE]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hL3, hg (c x) (hcI x), mul_zero]
  refine ⟨I, hHI, ?_, ?_, ?_⟩
  · intro J hJ B g hg
    rw [hCP] at hg ⊢
    intro a ha
    apply hg
    rw [hI]
    intro B' h hh
    exact (hCP J B' h).mp (hJ B' hh) a ha
  · intro R g
    constructor
    · intro hg s hs
      exact hFwd R g ((hCP I R g).mp hg) s hs
    · intro hs
      rw [hCP]
      intro a ha
      exact hs ⟨fun _ _ h => h a, fun _ _ _ => rfl⟩ (fun B _ h hh => (hI a).mp ha B h hh)
  · intro G hHG
    have hm : ∀ (B C : CommAlgCat k) (f : B →ₐ[k] C) (x y : A →ₐ[k] B) (a : A),
        f ((let _ : Group (A →ₐ[k] B) := G.group B; x * y) a) =
          (let _ : Group (A →ₐ[k] C) := G.group C; f.comp x * f.comp y) a :=
      fun B C f x y a => congrArg (fun φ : A →ₐ[k] C => φ a) (G.map_mul f x y)
    have hinv : ∀ (B C : CommAlgCat k) (f : B →ₐ[k] C) (x : A →ₐ[k] B) (a : A),
        f ((let _ : Group (A →ₐ[k] B) := G.group B; x⁻¹) a) =
          (let _ : Group (A →ₐ[k] C) := G.group C; (f.comp x)⁻¹) a := by
      intro B C f x a
      let _ : Group (A →ₐ[k] B) := G.group B
      let _ : Group (A →ₐ[k] C) := G.group C
      exact congrArg (fun φ : A →ₐ[k] C => φ a)
        (map_inv (MonoidHom.mk' (fun y : A →ₐ[k] B => f.comp y) (G.map_mul f)) x)
    have hHmul : ∀ (C : CommAlgCat k) (x y : A →ₐ[k] C), x ∈ H.points C → y ∈ H.points C →
        (let _ : Group (A →ₐ[k] C) := G.group C; x * y) ∈ H.points C := by
      intro C x y hx hy
      let _ : Group (A →ₐ[k] C) := G.group C
      obtain ⟨K, hK⟩ := hHG C
      rw [← hK] at hx hy ⊢
      exact K.mul_mem hx hy
    have hHinv : ∀ (C : CommAlgCat k) (x : A →ₐ[k] C), x ∈ H.points C →
        (let _ : Group (A →ₐ[k] C) := G.group C; x⁻¹) ∈ H.points C := by
      intro C x hx
      let _ : Group (A →ₐ[k] C) := G.group C
      obtain ⟨K, hK⟩ := hHG C
      rw [← hK] at hx ⊢
      exact K.inv_mem hx
    have hHone : ∀ (C : CommAlgCat k),
        (let _ : Group (A →ₐ[k] C) := G.group C; (1 : A →ₐ[k] C)) ∈ H.points C := by
      intro C
      let _ : Group (A →ₐ[k] C) := G.group C
      obtain ⟨K, hK⟩ := hHG C
      rw [← hK]
      exact K.one_mem
    have hcomp : ∀ (B C : CommAlgCat k) (f : B →ₐ[k] C) (x : A →ₐ[k] B),
        x ∈ ClosedPoints I B → f.comp x ∈ ClosedPoints I C := by
      intro B C f x hx
      rw [hCP] at hx ⊢
      intro a ha
      rw [AlgHom.comp_apply, hx a ha, map_zero]
    have stepA : ∀ (B : CommAlgCat k) (x y : A →ₐ[k] B), x ∈ H.points B →
        y ∈ ClosedPoints I B →
        (let _ : Group (A →ₐ[k] B) := G.group B; x * y) ∈ ClosedPoints I B := by
      intro B x y hx hy
      rw [hCP]
      intro a ha
      exact hFwd B y ((hCP I B y).mp hy)
        ⟨fun C r g => (let _ : Group (A →ₐ[k] C) := G.group C; r.comp x * g) a,
          fun f r g => (hm _ _ f (r.comp x) g a).symm⟩
        (fun C r h hh => (hI a).mp ha C _ (hHmul C _ _ (H.map_mem r hx) hh))
    have stepB : ∀ (B : CommAlgCat k) (x y : A →ₐ[k] B), x ∈ ClosedPoints I B →
        y ∈ ClosedPoints I B →
        (let _ : Group (A →ₐ[k] B) := G.group B; x * y) ∈ ClosedPoints I B := by
      intro B x y hx hy
      rw [hCP]
      intro a ha
      exact hFwd B x ((hCP I B x).mp hx)
        ⟨fun C r g => (let _ : Group (A →ₐ[k] C) := G.group C; g * r.comp y) a,
          fun f r g => (hm _ _ f g (r.comp y) a).symm⟩
        (fun C r h hh => (hCP I C _).mp (stepA C h (r.comp y) hh (hcomp B C r y hy)) a ha)
    have stepInv : ∀ (B : CommAlgCat k) (x : A →ₐ[k] B), x ∈ ClosedPoints I B →
        (let _ : Group (A →ₐ[k] B) := G.group B; x⁻¹) ∈ ClosedPoints I B := by
      intro B x hx
      rw [hCP]
      intro a ha
      exact hFwd B x ((hCP I B x).mp hx)
        ⟨fun C _ g => (let _ : Group (A →ₐ[k] C) := G.group C; g⁻¹) a,
          fun f _ g => (hinv _ _ f g a).symm⟩
        (fun C _ h hh => (hI a).mp ha C _ (hHinv C h hh))
    intro B
    let _ : Group (A →ₐ[k] B) := G.group B
    exact ⟨{ carrier := ClosedPoints I B
             mul_mem' := fun {x y} hx hy => stepB B x y hx hy
             one_mem' := hHI B (hHone B)
             inv_mem' := fun {x} hx => stepInv B x hx }, rfl⟩
