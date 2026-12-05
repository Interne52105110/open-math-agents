import OMAStatements.S_mo_220132
import Mathlib

/-!
The determinant of a permutation matrix is the sign, and a transposition has sign -1.
For the bundle, the map (g, v) ↦ v ∘ g is constant on classes and identifies the quotient
with the fibre, with inverse w ↦ class of (1, w); it is continuous since the group is discrete.
On the class of (g, v) it is the linear map v ↦ v ∘ g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  have h1 : ∀ (n : ℕ) (σ : OMA.S_mo_220132.G n),
      (σ.permMatrix ℝ).det = (σ.sign : ℤ) := fun n σ => Matrix.det_permutation σ
  refine ⟨h1, fun n hn => ⟨?_, fun K _ _ => ?_⟩⟩
  · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
    rw [h1, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  · let T₀ : OMA.S_mo_220132.G n × (Fin n → K) → (Fin n → K) := fun p => p.2 ∘ p.1
    have hT₀ : ∀ p q, OMA.S_mo_220132.Rel n K p q → T₀ p = T₀ q := by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
      change g' = h * g at h1
      change v' = v ∘ h.symm at h2
      subst h1 h2
      funext i
      simp [T₀]
    have hc : Continuous T₀ := by
      rw [continuous_prod_of_discrete_left]
      intro g
      exact continuous_pi fun i => continuous_apply (g i)
    let T : Quot (OMA.S_mo_220132.Rel n K) → (Fin n → K) := Quot.lift T₀ hT₀
    let S : (Fin n → K) → Quot (OMA.S_mo_220132.Rel n K) := fun w => Quot.mk _ (1, w)
    have hl : Function.LeftInverse S T := by
      intro q
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨g, v⟩ := p
        show Quot.mk _ ((1 : OMA.S_mo_220132.G n), v ∘ g) = Quot.mk _ (g, v)
        apply Quot.sound
        refine ⟨g, ?_, ?_⟩
        · simp
        · funext i
          simp
    have hr : Function.RightInverse S T := fun w => rfl
    have cT : Continuous T := continuous_quot_lift hT₀ hc
    have cS : Continuous S := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
    exact ⟨⟨⟨T, S, hl, hr⟩, cT, cS⟩, fun g => ⟨LinearEquiv.funCongrLeft K K g, fun v => rfl⟩⟩
