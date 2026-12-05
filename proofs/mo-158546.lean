import OMAStatements.S_mo_158546
import Mathlib

/-!
Inflation of cocycles along the quotient `q`. Continuity out of discrete spaces is automatic, and
equivalence of inflated cocycles descends by injectivity of `ι` and surjectivity of `q`. For the
image: a cocycle trivial on `ker q` is twisted to one vanishing on `ker q`; its values are then
fixed by `ker q`, hence come from `B`, and it factors through `q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi fixed equiv V I hI
  have hqs : Function.Surjective q := hq.surjective
  have hqc : Continuous q := hq.continuous
  have hone_b : ∀ d : Q → B, (∀ x y, d (x * y) = d x * b x (d y)) → d 1 = 1 := by
    intro d hd
    have h := hd 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  refine ⟨fun d hd => ?_, fun d e hd he => ?_, fun c hc => ?_⟩
  · refine ⟨⟨continuous_of_discreteTopology.comp (hd.1.comp hqc), fun x y => ?_⟩, fun v => ?_⟩
    · show ι (d (q (x * y))) = ι (d (q x)) * a x (ι (d (q y)))
      rw [map_mul q, hd.2, map_mul, equiv]
    · refine ⟨1, fun n hn => ?_⟩
      have hqn : q n = 1 := (MonoidHom.mem_ker).mp (hI v hn)
      show ι (d (q n)) = 1 * (a n 1)⁻¹
      simp [hqn, hone_b d hd.2]
  · constructor
    · rintro ⟨t, ht⟩
      have hfix : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have h := ht n
        rw [(MonoidHom.mem_ker).mp hn, hone_b e he.2, hone_b d hd.2, map_one, mul_one] at h
        exact (inv_mul_eq_one.mp h.symm).symm
      obtain ⟨u, hu⟩ := (fixed t).mpr hfix
      refine ⟨u, fun y => ?_⟩
      obtain ⟨x, rfl⟩ := hqs y
      apply hi
      rw [ht x, ← hu, equiv]
      simp only [map_mul, map_inv]
    · rintro ⟨u, hu⟩
      refine ⟨ι u, fun x => ?_⟩
      rw [hu, equiv]
      simp only [map_mul, map_inv]
  · constructor
    · rintro ⟨d, hd, t, ht⟩
      refine ⟨t, fun n hn => ?_⟩
      have h := ht n
      rw [(MonoidHom.mem_ker).mp hn, hone_b d hd.2, map_one] at h
      calc c n = t * (t⁻¹ * c n * a n t) * (a n t)⁻¹ := by group
        _ = t * (a n t)⁻¹ := by rw [← h, mul_one]
    · rintro ⟨t, ht⟩
      obtain ⟨c', hc'def⟩ : ∃ c' : Γ → A, ∀ x, c' x = t⁻¹ * c x * a x t := ⟨_, fun _ => rfl⟩
      have hcoc : ∀ x y, c' (x * y) = c' x * a x (c' y) := by
        intro x y
        rw [hc'def, hc'def, hc'def, hc.2, map_mul a, MulAut.mul_apply]
        simp only [map_mul, map_inv]
        group
      have hker : ∀ n ∈ q.ker, c' n = 1 := by
        intro n hn
        rw [hc'def, ht n hn]
        group
      have hright : ∀ x, ∀ n ∈ q.ker, c' (x * n) = c' x := by
        intro x n hn
        rw [hcoc, hker n hn, map_one, mul_one]
      have hfix : ∀ x, ∀ n ∈ q.ker, a n (c' x) = c' x := by
        intro x n hn
        have hm : x⁻¹ * n * x ∈ q.ker := by
          rw [MonoidHom.mem_ker] at hn ⊢
          simp [hn]
        have h1 := hcoc n x
        rw [hker n hn, one_mul] at h1
        rw [← h1, show n * x = x * (x⁻¹ * n * x) by group]
        exact hright x _ hm
      have hex : ∀ x, ∃ u : B, ι u = c' x := fun x => (fixed (c' x)).mpr (hfix x)
      choose β hβ using hex
      have hcq : ∀ x x', q x = q x' → c' x = c' x' := by
        intro x x' h
        have hm : x⁻¹ * x' ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
        rw [← hright x _ hm, mul_inv_cancel_left]
      obtain ⟨d, hd⟩ : ∃ d : Q → B, ∀ x, ι (d (q x)) = c' x :=
        ⟨fun y => β (Function.surjInv hqs y),
          fun x => (hβ _).trans (hcq _ _ (Function.surjInv_eq hqs (q x)))⟩
      have hdcoc : ∀ y z, d (y * z) = d y * b y (d z) := by
        intro y z
        obtain ⟨x, rfl⟩ := hqs y
        obtain ⟨x', rfl⟩ := hqs z
        apply hi
        rw [← map_mul q, hd, hcoc, ← hd, ← hd, map_mul, equiv]
      have hdcont : Continuous d := by
        have : Nonempty B := ⟨1⟩
        rw [hq.continuous_iff]
        have hc'cont : Continuous c' := by
          have e : c' = fun x => t⁻¹ * c x * a x t := funext hc'def
          rw [e]
          exact (continuous_of_discreteTopology (f := fun p : A × A => t⁻¹ * p.1 * p.2)).comp
            (hc.1.prodMk (ha t))
        have e2 : d ∘ q = Function.invFun ι ∘ c' := funext fun x => by
          show d (q x) = Function.invFun ι (c' x)
          rw [← hd x]
          exact (Function.leftInverse_invFun hi (d (q x))).symm
        rw [e2]
        exact continuous_of_discreteTopology.comp hc'cont
      exact ⟨d, ⟨hdcont, hdcoc⟩, t, fun x => (hd x).trans (hc'def x)⟩
