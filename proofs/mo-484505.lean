import OMAStatements.S_mo_484505
import Mathlib

/-!
Apply the modal rules directly and prove soundness by induction on derivations.
For the frame conditions use valuations excluding two points or an infinite path.
Finally apply the derivability conditions to the given fixed point.
-/

open OMA.S_mo_484505 in
theorem OMA.solution : type_of% @OMA.S_mo_484505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A I φ
    constructor
    · intro h
      exact h.mp ((IPrv.ax_lob φ).mp h.nec)
    · intro h
      exact h.mp ((IPrv.ax_lob .bot).mp h.nec)
  · intro A I φ
    exact IPrv.r_conj_intro _ _ fun i =>
      (IPrv.ax_K _ _).mp (IPrv.ax_conj_elim φ i).nec
  · intro A I W R tr wf V φ w
    constructor
    · intro h
      induction h generalizing w with
      | ax_k => simp only [eval]; tauto
      | ax_s => simp only [eval]; tauto
      | ax_dne => simp only [eval]; tauto
      | ax_conj_elim φ i => simp only [eval]; exact fun h => h i
      | r_conj_intro ψ φ _ ih => simp only [eval] at ih ⊢; exact fun h i => ih i w h
      | ax_K => simp only [eval]; exact fun h g v e => h v e (g v e)
      | ax_4 => simp only [eval]; exact fun h v e z d => h z (tr _ _ _ e d)
      | ax_lob ψ =>
        simp only [eval]
        intro h v
        induction v using wf.induction with
        | h v ih =>
          intro e
          exact h v e fun z d => ih z d (tr _ _ _ e d)
      | mp _ _ ih ig => simp only [eval] at ih; exact ih w (ig w)
      | nec _ ih => rw [eval]; exact fun v _ => ih v
    · intro ψ
      simp only [eval]
      exact ⟨fun h i v e => h v e i, fun h v e i => h i v e⟩
  · intro A I W a R h
    simp only [eval] at h
    constructor
    · intro x y z xy yz
      by_contra xz
      have t := h (fun _ u => u ≠ y ∧ u ≠ z) x
      apply (t ?_ y xy).1 rfl
      intro v xv hv
      refine ⟨?_, fun e => xz (e ▸ xv)⟩
      intro ev
      subst v
      exact (hv z yz).2 rfl
    · rintro ⟨f, hf⟩
      have t := h (fun _ u => ∀ n, u ≠ f n) (f 0)
      apply t ?_ (f 1) (hf 0) 1 rfl
      intro v _ hv n e
      subst v
      exact hv _ (hf n) (n+1) rfl
  · intro L imp Pr T mp nec K four S k fix φ h
    have comp (a b c) (u : T (imp a b)) (v : T (imp b c)) : T (imp a c) :=
      mp _ _ (S _ _ _ (mp _ _ (k _ _) v)) u
    obtain ⟨ψ, u, v⟩ := fix φ
    have t := mp _ _ (K _ _) (nec _ u)
    have r := comp _ _ _ t (K (Pr ψ) φ)
    have s := mp _ _ (S _ _ _ r) (four ψ)
    have p := comp _ _ _ s h
    have q := mp _ _ v p
    exact mp _ _ p (nec _ q)
