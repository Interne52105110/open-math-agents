import OMAStatements.S_mo_146793
import Mathlib

/-!
Since `I ⊓ J = ⊥`, `e ∈ I` and `1 - e ∈ J`, the element `e` is a central idempotent killing `J`
and `1 - e` is a central idempotent killing `I`. Lift a separability element of `A ⧸ J` (resp.
`A ⧸ I`) along any section of the quotient map and multiply both entries by `e` (resp. `1 - e`):
this is well defined because `e` kills `J`. The concatenation of the two lists sums to
`e + (1 - e) = 1`, and centrality follows from the separability of the quotients applied to
the balanced maps `(p, q) ↦ f (e * σ p) (e * σ q)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146793.main := by
  intro A _ B I J _ _ hIJ e _ heI heJ hSJ hSI
  unfold OMA.S_mo_146793.Sep at hSJ hSI ⊢
  obtain ⟨l1, hl1s, hl1c⟩ := hSJ
  obtain ⟨l2, hl2s, hl2c⟩ := hSI
  have hJ0 : ∀ k ∈ J, e * k = 0 := by
    intro k hk
    have h : e * k ∈ I ⊓ J := Submodule.mem_inf.mpr ⟨I.mul_mem_right k heI, J.mul_mem_left e hk⟩
    rw [hIJ] at h
    exact (Submodule.mem_bot A).mp h
  have hI0 : ∀ k ∈ I, (1 - e) * k = 0 := by
    intro k hk
    have h : (1 - e) * k ∈ I ⊓ J :=
      Submodule.mem_inf.mpr ⟨I.mul_mem_left (1 - e) hk, J.mul_mem_right k heJ⟩
    rw [hIJ] at h
    exact (Submodule.mem_bot A).mp h
  have hcent : ∀ x, e * x = x * e := by
    intro x
    have h1 : e * x * (1 - e) = 0 := by
      rw [mul_assoc]
      exact hJ0 _ (J.mul_mem_left x heJ)
    have h2 : (1 - e) * (x * e) = 0 := hI0 _ (I.mul_mem_left x heI)
    calc e * x = e * x * e + e * x * (1 - e) := by noncomm_ring
      _ = e * x * e := by rw [h1, add_zero]
      _ = e * (x * e) + (1 - e) * (x * e) := by rw [h2, add_zero, mul_assoc]
      _ = x * e := by noncomm_ring
  have hee : e * e = e := by
    have h := hJ0 _ heJ
    calc e * e = e - e * (1 - e) := by noncomm_ring
      _ = e := by rw [h, sub_zero]
  have hcent' : ∀ x, (1 - e) * x = x * (1 - e) := by
    intro x
    rw [sub_mul, mul_sub, one_mul, mul_one, hcent x]
  have hee' : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [hee, sub_self, sub_zero]
  have hkgen : ∀ (K : Ideal A) [K.IsTwoSided] (g : A), (∀ k ∈ K, g * k = 0) →
      ∀ x y, Ideal.Quotient.mk K x = Ideal.Quotient.mk K y → g * x = g * y := by
    intro K _ g h0 x y hxy
    have h := h0 _ (Ideal.Quotient.eq.mp hxy)
    rw [mul_sub, sub_eq_zero] at h
    exact h
  have hkJ := hkgen J e hJ0
  have hkI := hkgen I (1 - e) hI0
  obtain ⟨σJ, hσJ⟩ : ∃ σ : A ⧸ J → A, ∀ z, Ideal.Quotient.mk J (σ z) = z :=
    ⟨fun z => (Ideal.Quotient.mk_surjective z).choose,
      fun z => (Ideal.Quotient.mk_surjective z).choose_spec⟩
  obtain ⟨σI, hσI⟩ : ∃ σ : A ⧸ I → A, ∀ z, Ideal.Quotient.mk I (σ z) = z :=
    ⟨fun z => (Ideal.Quotient.mk_surjective z).choose,
      fun z => (Ideal.Quotient.mk_surjective z).choose_spec⟩
  have gsum : ∀ (K : Ideal A) [K.IsTwoSided] (g : A) (σ : A ⧸ K → A), (∀ x, g * x = x * g) →
      g * g = g → (∀ z, Ideal.Quotient.mk K (σ z) = z) →
      (∀ x y, Ideal.Quotient.mk K x = Ideal.Quotient.mk K y → g * x = g * y) →
      ∀ l : List ((A ⧸ K) × (A ⧸ K)), (l.map (fun p => p.1 * p.2)).sum = 1 →
      ((l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => p.1 * p.2)).sum = g := by
    intro K _ g σ hc hgg hσ hk l hl
    have e1 : (l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => p.1 * p.2) =
        l.map (fun p => g * (σ p.1 * σ p.2)) := by
      rw [List.map_map]
      congr 1
      funext p
      show g * σ p.1 * (g * σ p.2) = g * (σ p.1 * σ p.2)
      rw [hc (σ p.1), mul_assoc (σ p.1) g (g * σ p.2), ← mul_assoc g g (σ p.2), hgg,
        ← mul_assoc (σ p.1) g (σ p.2), ← hc (σ p.1), mul_assoc g]
    rw [e1, List.sum_map_mul_left]
    have hs : Ideal.Quotient.mk K (l.map (fun p => σ p.1 * σ p.2)).sum = Ideal.Quotient.mk K 1 := by
      rw [map_list_sum, List.map_map, map_one, ← hl]
      congr 1
      congr 1
      funext p
      show Ideal.Quotient.mk K (σ p.1 * σ p.2) = p.1 * p.2
      rw [map_mul, hσ, hσ]
    rw [hk _ _ hs, mul_one]
  refine ⟨(l1.map (fun p => (e * σJ p.1, e * σJ p.2))) ++
    (l2.map (fun p => ((1 - e) * σI p.1, (1 - e) * σI p.2))), ?_, ?_⟩
  · rw [List.map_append, List.sum_append, gsum J e σJ hcent hee hσJ hkJ l1 hl1s,
      gsum I (1 - e) σI hcent' hee' hσI hkI l2 hl2s]
    abel
  · intro a G _ f hf
    have gcen : ∀ (K : Ideal A) [K.IsTwoSided] (g : A) (σ : A ⧸ K → A), (∀ x, g * x = x * g) →
        (∀ z, Ideal.Quotient.mk K (σ z) = z) →
        (∀ x y, Ideal.Quotient.mk K x = Ideal.Quotient.mk K y → g * x = g * y) →
        ∀ l : List ((A ⧸ K) × (A ⧸ K)),
        (∀ (a' : A ⧸ K) (F : A ⧸ K → A ⧸ K → G),
          OMA.S_mo_146793.Balanced (B.map (Ideal.Quotient.mk K)) F →
          (l.map (fun p => F (a' * p.1) p.2)).sum = (l.map (fun p => F p.1 (p.2 * a'))).sum) →
        ((l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => f (a * p.1) p.2)).sum =
          ((l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => f p.1 (p.2 * a))).sum := by
      intro K _ g σ hc hσ hk l hl
      let F : A ⧸ K → A ⧸ K → G := fun p q => f (g * σ p) (g * σ q)
      have hF : OMA.S_mo_146793.Balanced (B.map (Ideal.Quotient.mk K)) F := by
        refine ⟨fun x y z => ?_, fun x y z => ?_, fun b x y => ?_⟩
        · show f (g * σ (x + y)) (g * σ z) = f (g * σ x) (g * σ z) + f (g * σ y) (g * σ z)
          rw [hk (σ (x + y)) (σ x + σ y) (by rw [hσ, map_add, hσ, hσ]), mul_add, hf.1]
        · show f (g * σ x) (g * σ (y + z)) = f (g * σ x) (g * σ y) + f (g * σ x) (g * σ z)
          rw [hk (σ (y + z)) (σ y + σ z) (by rw [hσ, map_add, hσ, hσ]), mul_add, hf.2.1]
        · obtain ⟨b', hb'B, hb'⟩ := Subring.mem_map.mp b.2
          show f (g * σ (x * b)) (g * σ y) = f (g * σ x) (g * σ (b * y))
          have hbal : f (g * σ x * b') (g * σ y) = f (g * σ x) (b' * (g * σ y)) :=
            hf.2.2 ⟨b', hb'B⟩ _ _
          rw [hk (σ (x * b)) (σ x * b') (by rw [hσ, map_mul, hσ, hb']),
            hk (σ (b * y)) (b' * σ y) (by rw [hσ, map_mul, hσ, hb']),
            ← mul_assoc g (σ x) b', hbal, ← mul_assoc b' g (σ y), ← mul_assoc g b' (σ y), hc b']
      have e1 : (l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => f (a * p.1) p.2) =
          l.map (fun p => F (Ideal.Quotient.mk K a * p.1) p.2) := by
        rw [List.map_map]
        congr 1
        funext p
        show f (a * (g * σ p.1)) (g * σ p.2) =
          f (g * σ (Ideal.Quotient.mk K a * p.1)) (g * σ p.2)
        rw [hk (σ (Ideal.Quotient.mk K a * p.1)) (a * σ p.1) (by rw [hσ, map_mul, hσ]),
          ← mul_assoc a g, ← mul_assoc g a, hc a]
      have e2 : (l.map (fun p => (g * σ p.1, g * σ p.2))).map (fun p => f p.1 (p.2 * a)) =
          l.map (fun p => F p.1 (p.2 * Ideal.Quotient.mk K a)) := by
        rw [List.map_map]
        congr 1
        funext p
        show f (g * σ p.1) (g * σ p.2 * a) =
          f (g * σ p.1) (g * σ (p.2 * Ideal.Quotient.mk K a))
        rw [hk (σ (p.2 * Ideal.Quotient.mk K a)) (σ p.2 * a) (by rw [hσ, map_mul, hσ]),
          mul_assoc g]
      rw [e1, e2]
      exact hl (Ideal.Quotient.mk K a) F hF
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      gcen J e σJ hcent hσJ hkJ l1 (fun a' F hF => hl1c a' G F hF),
      gcen I (1 - e) σI hcent' hσI hkI l2 (fun a' F hF => hl2c a' G F hF)]
