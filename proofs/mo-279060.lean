import OMAStatements.S_mo_279060
import Mathlib

/-!
End extensions reflect bounded formulas and preserve existential formulas.
Renaming commutes with evaluation under the corresponding environment change,
so the existential composition has the expected graph.
-/

open OMA.S_mo_279060 in
theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  constructor
  · intro M N E φ hf x y h z
    have hc (a : M.Dom) (e : ℕ → M.Dom) :
        E.emb ∘ consEnv a e = consEnv (E.emb a) (E.emb ∘ e) := by
      funext i
      cases i <;> rfl
    have hd (p : Delta0Formula) (e : ℕ → M.Dom) :
        evalDelta0 M e p ↔ evalDelta0 N (E.emb ∘ e) p := by
      induction p generalizing e with
      | eq i j => exact ⟨congrArg E.emb, E.inj _ _⟩
      | mem i j => exact E.pres_mem _ _
      | not p ih => exact not_congr (ih e)
      | and p q ih jh => exact and_congr (ih e) (jh e)
      | or p q ih jh => exact or_congr (ih e) (jh e)
      | bExists b p ih =>
        rw [evalDelta0, evalDelta0]
        constructor
        · rintro ⟨a,ha,hp⟩
          exact ⟨E.emb a, (E.pres_mem _ _).mp ha, hc a e ▸ (ih _).mp hp⟩
        · rintro ⟨a,ha,hp⟩
          obtain ⟨u,rfl,hu⟩ := E.end_ext _ _ ha
          exact ⟨u,hu,(ih _).mpr (by rw [hc]; exact hp)⟩
      | bForall b p ih =>
        rw [evalDelta0, evalDelta0]
        constructor
        · intro hp a ha
          obtain ⟨u,rfl,hu⟩ := E.end_ext _ _ ha
          rw [← hc]
          exact (ih _).mp (hp u hu)
        · intro hp u hu
          apply (ih _).mpr
          rw [hc]
          exact hp _ ((E.pres_mem _ _).mp hu)
    have hs (p : Sigma1Formula) (e : ℕ → M.Dom) :
        evalSigma1 M e p → evalSigma1 N (E.emb ∘ e) p := by
      induction p generalizing e with
      | ofDelta0 p => exact (hd p e).mp
      | and p q ih jh => exact fun hh => ⟨ih e hh.1,jh e hh.2⟩
      | or p q ih jh => exact Or.imp (ih e) (jh e)
      | bExists b p ih =>
        rw [evalSigma1, evalSigma1]
        rintro ⟨a,ha,hp⟩
        exact ⟨E.emb a,(E.pres_mem _ _).mp ha,by rw [← hc]; exact ih _ hp⟩
      | bForall b p ih =>
        rw [evalSigma1, evalSigma1]
        intro hp a ha
        obtain ⟨u,rfl,hu⟩ := E.end_ext _ _ ha
        rw [← hc]
        exact ih _ (hp u hu)
      | uExists p ih =>
        rw [evalSigma1, evalSigma1]
        rintro ⟨a,ha⟩
        exact ⟨E.emb a,by rw [← hc]; exact ih _ ha⟩
    have he : E.emb ∘ env2 x y = env2 (E.emb x) (E.emb y) := by
      funext i
      cases i <;> rfl
    have hy := hs φ (env2 x y) h
    rw [he] at hy
    exact ⟨fun hz => hf _ _ _ hz hy, fun hz => hz.symm ▸ hy⟩
  · intro φ ψ
    refine ⟨compSigma1 φ ψ, fun M => ?_⟩
    have hc (a : M.Dom) (e : ℕ → M.Dom) (σ : ℕ → ℕ) :
        consEnv a e ∘ upRen σ = consEnv a (e ∘ σ) := by
      funext i
      cases i <;> rfl
    have hd (p : Delta0Formula) (e : ℕ → M.Dom) (σ : ℕ → ℕ) :
        evalDelta0 M e (substDelta0 σ p) ↔ evalDelta0 M (e ∘ σ) p := by
      induction p generalizing e σ <;> simp_all only [substDelta0, evalDelta0, Function.comp_apply]
    have hs (p : Sigma1Formula) (e : ℕ → M.Dom) (σ : ℕ → ℕ) :
        evalSigma1 M e (substSigma1 σ p) ↔ evalSigma1 M (e ∘ σ) p := by
      induction p generalizing e σ <;> simp_all only [substSigma1, evalSigma1, Function.comp_apply]
    have he (x y : M.Dom) : OMA.S_mo_279060.Graph M (compSigma1 φ ψ) x y ↔
        ∃ z, OMA.S_mo_279060.Graph M φ x z ∧ OMA.S_mo_279060.Graph M ψ z y := by
      simp only [OMA.S_mo_279060.Graph, compSigma1, evalSigma1, hs]
      apply exists_congr
      intro z
      have h₁ : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 1 else 0) = env2 x z := by
        funext i
        cases i <;> rfl
      have h₂ : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 0 else 2) = env2 z y := by
        funext i
        cases i <;> rfl
      rw [h₁,h₂]
    refine ⟨he, ?_⟩
    intro hf hg x y z hy hz
    obtain ⟨u,hu,hu'⟩ := (he _ _).mp hy
    obtain ⟨v,hv,hv'⟩ := (he _ _).mp hz
    obtain rfl := hf _ _ _ hu hv
    exact hg _ _ _ hu' hv'
