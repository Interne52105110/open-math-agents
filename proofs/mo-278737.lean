import OMAStatements.S_mo_278737
import Mathlib

/-!
The representing form is `θ x v := w.val (aff x v) 0 basis`. For a plot `p`, slice reduces
`w.val p a u` to the plot `p ∘ aff a u`, which by Taylor expansion is `extend … ∘ graph true`;
the graph axiom replaces it by `extend … ∘ graph false = aff (p a) (D p a ∘ u)`. Multilinearity
and the alternating property follow from those of `w.val (aff x vs) 0`, smoothness from the
smoothness of `w.val` on the plot `family x v`, continuity from `detect`, and uniqueness from
evaluating on affine plots.
-/

open scoped ContDiff in
open OMA.S_mo_278737 in
theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  have hsingle : ∀ {I : Type} [Fintype I] [DecidableEq I] (vs : I → E) (o : I) (c : ℝ),
      lin vs (Pi.single o c) = c • vs o := by
    intro I _ _ vs o c
    unfold lin
    rw [Finset.sum_eq_single o]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ o) h
  have hsingleB : ∀ (vs : K k → E) (i : K k), lin vs (basis i) = vs i :=
    fun vs i => (hsingle vs i 1).trans (one_smul ℝ (vs i))
  have hadd : ∀ {I : Type} [Fintype I] (vs : I → E) (a b : V I),
      lin vs (a + b) = lin vs a + lin vs b := by
    intro I _ vs a b
    simp only [lin, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hsmul : ∀ {I : Type} [Fintype I] (vs : I → E) (c : ℝ) (a : V I),
      lin vs (c • a) = c • lin vs a := by
    intro I _ vs c a
    simp only [lin, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have haff0 : ∀ {I : Type} [Fintype I] (x : E) (vs : I → E), aff x vs 0 = x := by
    intro I _ x vs
    simp [aff, lin]
  have hDb : ∀ (x : E) (v : K k → E), C.D (aff x v) 0 ∘ basis = v := by
    intro x v
    funext i
    exact (C.daff x v (basis i)).trans (hsingleB v i)
  have key : ∀ {I : Type} [Fintype I] (p : V I → E), C.plot p → ∀ (a : V I) (u : K k → V I),
      w.val p a u = w.val (aff (p a) (C.D p a ∘ u)) 0 basis := by
    intro I _ p hp a u
    obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
    have hP := C.extendPlot (p a) (C.D p a ∘ u) r hr
    have e1 : p ∘ aff a u = extend (p a) (C.D p a ∘ u) r ∘ graph true := by
      funext t
      exact ht t
    have e2 : extend (p a) (C.D p a ∘ u) r ∘ graph false = aff (p a) (C.D p a ∘ u) := by
      funext t
      simp [extend, graph]
    rw [w.slice p hp a u, e1, w.graphs _ hP true, ← w.graphs _ hP false, e2]
  have keyAff : ∀ {I : Type} [Fintype I] (vs : I → E) (x : E) (u : K k → V I),
      w.val (aff x vs) 0 u = w.val (aff x (fun i => lin vs (u i))) 0 basis := by
    intro I _ vs x u
    rw [key (aff x vs) (C.affine x vs) 0 u, haff0,
      show C.D (aff x vs) 0 ∘ u = fun i => lin vs (u i) from funext fun i => C.daff x vs (u i)]
  have hsmooth : ∀ {I : Type} [Fintype I] (x : V I → E) (v : K k → V I → E), C.plot x →
      (∀ i, C.plot (v i)) → ContDiff ℝ ∞ (fun t => w.val (aff (x t) (fun i => v i t)) 0 basis) := by
    intro I _ x v hx hv
    classical
    have hP := C.families x v hx hv
    have hemb : ContDiff ℝ ∞ (fun t : V I => (Sum.elim t 0 : V (I ⊕ K k))) := by
      refine contDiff_pi.2 fun o => ?_
      cases o with
      | inl i => exact contDiff_apply ℝ ℝ i
      | inr l => exact contDiff_const
    have hval : ∀ t : V I, w.val (aff (x t) (fun i => v i t)) 0 basis =
        w.val (family x v) (Sum.elim t 0) (fun j => Pi.single (Sum.inr j) 1) := by
      intro t
      have hl : ∀ s : V (K k), aff (Sum.elim t 0 : V (I ⊕ K k))
          (fun j => (Pi.single (Sum.inr j) 1 : V (I ⊕ K k))) s = Sum.elim t s := by
        intro s
        funext o
        cases o with
        | inl i => simp [aff, lin]
        | inr l =>
          simp only [aff, lin, Pi.add_apply, Finset.sum_apply, Sum.elim_inr, Pi.zero_apply,
            zero_add]
          rw [Finset.sum_eq_single l]
          · simp
          · intro b _ hb
            rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hb (Sum.inr_injective h).symm),
              smul_zero]
          · intro h
            exact absurd (Finset.mem_univ l) h
      have hf : family x v ∘ aff (Sum.elim t 0 : V (I ⊕ K k))
          (fun j => (Pi.single (Sum.inr j) 1 : V (I ⊕ K k))) = aff (x t) (fun i => v i t) := by
        funext s
        rw [Function.comp_apply, hl s]
        rfl
      rw [w.slice _ hP, hf]
    have hcomp : (fun t => w.val (aff (x t) (fun i => v i t)) 0 basis) =
        (fun a => w.val (family x v) a (fun j => (Pi.single (Sum.inr j) 1 : V (I ⊕ K k)))) ∘
          (fun t : V I => (Sum.elim t 0 : V (I ⊕ K k))) := funext hval
    rw [hcomp]
    exact (w.smooth _ hP _).comp hemb
  refine ⟨fun x =>
    { toFun := fun v => w.val (aff x v) 0 basis
      map_update_add' := ?_
      map_update_smul' := ?_
      map_eq_zero_of_eq' := ?_ }, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro _ m i y z
    obtain ⟨vs, hvn, hvs⟩ : ∃ vs : Option (K k) → E, vs none = z ∧
        ∀ j, vs (some j) = Function.update m i y j :=
      ⟨fun o => o.elim z (fun j => Function.update m i y j), rfl, fun _ => rfl⟩
    have hlu : ∀ t : V (Option (K k)), (fun j => lin vs (Function.update
        (fun l => (Pi.single (some l) 1 : V (Option (K k)))) i t j)) =
        Function.update m i (lin vs t) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hsingle vs (some j) 1).trans
          ((one_smul ℝ _).trans ((hvs j).trans (Function.update_of_ne hj y m)))
    have hA : lin vs (Pi.single (some i) 1) = y :=
      (hsingle vs (some i) 1).trans ((one_smul ℝ _).trans ((hvs i).trans
        (Function.update_self i y m)))
    have hB : lin vs (Pi.single none 1) = z :=
      (hsingle vs none 1).trans ((one_smul ℝ _).trans hvn)
    have k1 : w.val (aff x vs) 0 (Function.update
        (fun l => (Pi.single (some l) 1 : V (Option (K k)))) i
        (Pi.single (some i) 1 + Pi.single none 1)) =
        w.val (aff x (Function.update m i (y + z))) 0 basis :=
      (keyAff vs x _).trans (by rw [hlu (Pi.single (some i) 1 + Pi.single none 1), hadd, hA, hB])
    have k2 : w.val (aff x vs) 0 (Function.update
        (fun l => (Pi.single (some l) 1 : V (Option (K k)))) i (Pi.single (some i) 1)) =
        w.val (aff x (Function.update m i y)) 0 basis :=
      (keyAff vs x _).trans (by rw [hlu (Pi.single (some i) 1), hA])
    have k3 : w.val (aff x vs) 0 (Function.update
        (fun l => (Pi.single (some l) 1 : V (Option (K k)))) i (Pi.single none 1)) =
        w.val (aff x (Function.update m i z)) 0 basis :=
      (keyAff vs x _).trans (by rw [hlu (Pi.single none 1), hB])
    exact k1.symm.trans ((AlternatingMap.map_update_add _ _ _ _ _).trans (by rw [k2, k3]))
  · intro _ m i c y
    have hlu : ∀ t : V (K k), (fun j => lin (Function.update m i y)
        (Function.update basis i t j)) = Function.update m i (lin (Function.update m i y) t) := by
      intro t
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, hsingleB,
          Function.update_of_ne hj]
    have hy : lin (Function.update m i y) (basis i) = y :=
      (hsingleB _ i).trans (Function.update_self i y m)
    have k1 : w.val (aff x (Function.update m i y)) 0 (Function.update basis i (c • basis i)) =
        w.val (aff x (Function.update m i (c • y))) 0 basis :=
      (keyAff _ x _).trans (by rw [hlu (c • basis i), hsmul, hy])
    have k2 : w.val (aff x (Function.update m i y)) 0 (Function.update basis i (basis i)) =
        w.val (aff x (Function.update m i y)) 0 basis :=
      (keyAff _ x _).trans (by rw [hlu (basis i), hy])
    exact k1.symm.trans ((AlternatingMap.map_update_smul _ _ _ _ _).trans (by rw [k2]))
  · intro v i j hij hne
    have hfun : (fun l => lin v (Function.update basis j (basis i) l)) = v := by
      funext l
      by_cases hl : l = j
      · rw [hl, Function.update_self, hsingleB, hij]
      · rw [Function.update_of_ne hl, hsingleB]
    have k : w.val (aff x v) 0 (Function.update basis j (basis i)) =
        w.val (aff x v) 0 basis :=
      (keyAff v x _).trans (by rw [hfun])
    have hu : Function.update basis j (basis i) i = Function.update basis j (basis i) j := by
      rw [Function.update_of_ne hne, Function.update_self]
    exact k.symm.trans (AlternatingMap.map_eq_zero_of_eq _ _ hu hne)
  · intro x
    exact C.detect _ (fun v hv => hsmooth (fun _ => x) v (C.constant x) hv)
  · intro I _ x v hx hv
    exact hsmooth x v hx hv
  · intro I _ p hp a u
    exact key p hp a u
  · intro θ' hθ'
    obtain ⟨-, -, h3⟩ := hθ'
    funext x
    ext v
    have h := h3 (aff x v) (C.affine x v) 0 basis
    rw [haff0, hDb] at h
    exact h.symm
