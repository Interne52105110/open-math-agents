import OMAStatements.S_mo_361513
import Mathlib

/-!
The structure map for an injection `e` sends `(t, f)` to `(t ∘ e, f ∘ plug e t)`; it preserves the
collapsed set, is continuous (evaluation on the compact cube is continuous), and is functorial
because `plug` composes. The evaluation `(t, f) ↦ f t` is constant on the collapsed set and
compatible with the face maps since `plug e t (t ∘ e) = t`, so it descends to the realization.
-/

open OMA.S_mo_361513 in
theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y _ y
  have plug_e : ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (k : Fin m),
      plug e t s (e k) = s k := by
    intro m n e t s k
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [plug, dif_pos h]
    exact congrArg s (e.injective h.choose_spec)
  have plug_ne : ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n),
      (¬ ∃ k, e k = j) → plug e t s j = t j := by
    intro m n e t s j h
    simp only [plug, dif_neg h]
  have plug_edge : ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m),
      edge s → edge (plug e t s) := by
    intro m n e t s hs
    obtain ⟨i, hi⟩ := hs
    refine Exists.intro (e i) ?_
    show (plug e t s (e i)).val = 0 ∨ (plug e t s (e i)).val = 1
    rw [plug_e]
    exact hi
  have plug_cont : ∀ {m n : ℕ} (e : Fin m ↪ Fin n),
      Continuous (fun p : Box n × Box m => plug e p.1 p.2) := by
    intro m n e
    refine continuous_pi fun j => ?_
    by_cases h : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := h
      have hf : (fun p : Box n × Box m => plug e p.1 p.2 (e k)) = fun p => p.2 k :=
        funext fun p => plug_e e p.1 p.2 k
      rw [hf]
      exact (continuous_apply k).comp continuous_snd
    · have hf : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.1 j :=
        funext fun p => plug_ne e p.1 p.2 j h
      rw [hf]
      exact (continuous_apply j).comp continuous_fst
  have plug_refl : ∀ (n : ℕ) (t s : Box n), plug (Function.Embedding.refl (Fin n)) t s = s := by
    intro n t s
    funext j
    exact plug_e (Function.Embedding.refl _) t s j
  have plug_self : ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n), plug e t (t ∘ e) = t := by
    intro m n e t
    funext j
    by_cases h : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := h
      exact plug_e e t (t ∘ e) k
    · exact plug_ne e t _ j h
  have plug_trans : ∀ {l m n : ℕ} (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (t : Box n)
      (s : Box l), plug a t (plug e (t ∘ a) s) = plug (e.trans a) t s := by
    intro l m n e a t s
    funext j
    by_cases h1 : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := h1
      rw [plug_e]
      by_cases h2 : ∃ k', e k' = k
      · obtain ⟨k', rfl⟩ := h2
        rw [plug_e]
        exact (plug_e (e.trans a) t s k').symm
      · rw [plug_ne e _ s k h2]
        refine (plug_ne (e.trans a) t s (a k) ?_).symm
        rintro ⟨k', hk'⟩
        exact h2 ⟨k', a.injective hk'⟩
    · rw [plug_ne a t _ j h1, plug_ne (e.trans a) t s j ?_]
      rintro ⟨k', hk'⟩
      exact h1 ⟨e k', hk'⟩
  let φ : ∀ m n : ℕ, (Fin m ↪ Fin n) → Pair y n → Pair y m := fun m n e x =>
    (x.1 ∘ e, ⟨x.2.val.comp ⟨plug e x.1, (plug_cont e).comp
      (continuous_const.prodMk continuous_id)⟩,
      fun s hs => x.2.prop _ (plug_edge e x.1 s hs)⟩)
  have φ_cont : ∀ m n (e : Fin m ↪ Fin n), Continuous (φ m n e) := by
    intro m n e
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun k => (continuous_apply (e k)).comp continuous_fst
    · refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
        ((plug_cont e).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have φ_wedge : ∀ m n (e : Fin m ↪ Fin n) (x : Pair y n), wedge y x → wedge y (φ m n e x) := by
    intro m n e x hx
    rcases hx with ⟨i, hi⟩ | hc
    · by_cases h : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := h
        exact Or.inl (Exists.intro k hi)
      · refine Or.inr fun s => x.2.prop _ (Exists.intro i ?_)
        show (plug e x.1 s i).val = 0 ∨ (plug e x.1 s i).val = 1
        rw [plug_ne e x.1 s i h]
        exact hi
    · exact Or.inr fun s => hc _
  let d : Diagram y := fun m n e =>
    ⟨Quot.lift (fun x => point y (φ m n e x))
      (fun a b hab => Quot.sound ⟨φ_wedge m n e a hab.1, φ_wedge m n e b hab.2⟩),
     continuous_quot_lift _ (continuous_quot_mk.comp (φ_cont m n e))⟩
  have hw : ∀ n (a : Pair y n), wedge y a → a.2.val a.1 = y := by
    intro n a ha
    rcases ha with he | hc
    · exact a.2.prop _ he
    · exact hc _
  have ev_wd : ∀ n (a b : Pair y n), wedge y a ∧ wedge y b → a.2.val a.1 = b.2.val b.1 := by
    intro n a b hab
    rw [hw n a hab.1, hw n b hab.2]
  let ev : ∀ n, Level y n → Y := fun n =>
    Quot.lift (fun x : Pair y n => x.2.val x.1) (ev_wd n)
  have ev_cont : ∀ n, Continuous (ev n) := fun n =>
    continuous_quot_lift _ ((continuous_subtype_val.comp continuous_snd).eval continuous_fst)
  have ev_glue : ∀ a b : Pieces y, Glue y d a b → ev _ a.2.2 = ev _ b.2.2 := by
    intro a b hab
    cases hab with
    | face e he u v h₁ h₂ x =>
      obtain ⟨x⟩ := x
      show x.2.val x.1 = x.2.val (plug e x.1 (x.1 ∘ e))
      rw [plug_self]
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro m n e x
    exact ⟨(φ m n e x).2, fun s => rfl, rfl⟩
  · intro n x
    obtain ⟨x⟩ := x
    show point y (φ n n (Function.Embedding.refl _) x) = point y x
    refine congrArg (point y) (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun s => ?_)))
    show x.2.val (plug (Function.Embedding.refl (Fin n)) x.1 s) = x.2.val s
    rw [plug_refl]
  · intro l m n e a x
    obtain ⟨x⟩ := x
    show point y (φ l m e (φ m n a x)) = point y (φ l n (e.trans a) x)
    refine congrArg (point y) (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun s => ?_)))
    show x.2.val (plug a x.1 (plug e (x.1 ∘ a) s)) = x.2.val (plug (e.trans a) x.1 s)
    rw [plug_trans]
  · let ε : C(Quot (Glue y d), Y) := ⟨Quot.lift (fun P : Pieces y => ev _ P.2.2) ev_glue,
      continuous_quot_lift _ (continuous_sigma fun p => (ev_cont (p + 1)).comp continuous_snd)⟩
    exact ⟨ε, fun p u x => rfl⟩
