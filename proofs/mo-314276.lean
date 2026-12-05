import OMAStatements.S_mo_314276
import Mathlib

/-!
Part 1: in dimension 1 + 1 take the null line γ t = t • (1, 1) and the constant field
J = (1, 0). Writing J = a • γ' + N forces metric N γ' = -1, never 0.
Part 2: A t kills v, so it preserves the span S of v and induces the quotient map mapQ,
unique because the quotient map is surjective; the equations pass to the quotient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314276.main := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨v₀, hv₀⟩ : ∃ v : OMA.S_mo_314276.V 1, v = (1, fun _ => 1) := ⟨_, rfl⟩
    obtain ⟨w₀, hw₀⟩ : ∃ w : OMA.S_mo_314276.V 1, w = (1, fun _ => 0) := ⟨_, rfl⟩
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v₀) v₀ t := fun t => by
      have := (hasDerivAt_id' t).smul_const v₀
      rwa [one_smul] at this
    have hd : deriv (fun s : ℝ => s • v₀) = fun _ => v₀ := funext fun t => (hγ t).deriv
    have hdJ : deriv (fun _ : ℝ => w₀) = fun _ => 0 := funext fun t => deriv_const t w₀
    obtain ⟨P, N, hPN, hP, hN⟩ := h 1 le_rfl (fun s : ℝ => s • v₀) (fun _ => w₀)
      ⟨fun t => by rw [hd]; exact hγ t, fun t => by rw [hd]; exact hasDerivAt_const t v₀⟩
      (fun t => by
        simp only [hd]
        subst hv₀
        refine ⟨fun h0 => ?_, ?_⟩
        · have := congrArg Prod.fst h0
          simp at this
        · norm_num [OMA.S_mo_314276.metric])
      ⟨fun t => by rw [hdJ]; exact hasDerivAt_const t w₀,
        fun t => by rw [hdJ]; exact hasDerivAt_const t 0⟩
    obtain ⟨a, ha⟩ := hP 0
    have h0 := hN 0
    simp only [hd] at ha h0
    have e : w₀ = a • v₀ + N 0 := by
      rw [← ha]
      exact hPN 0
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z : OMA.S_mo_314276.V 1 => z.2 0) e
    subst hv₀ hw₀
    simp [OMA.S_mo_314276.metric] at e1 e2 h0
    linarith
  · intro E _ _ _ v A hA S q
    have hS : ∀ t, S ≤ S.comap (A t).toLinearMap := fun t =>
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
        show A t v ∈ S
        rw [hA t]
        exact S.zero_mem))
    refine ⟨fun x y => (Submodule.Quotient.eq (p := S)).trans
      (Submodule.mem_span_singleton.trans (exists_congr fun _ => eq_comm)),
      fun t => Submodule.mapQ (p := S) (q := S) (A t).toLinearMap (hS t),
      fun _ _ => rfl, fun C hC => ?_, fun J K hJ hK => ⟨fun t => by rw [(hJ t).deriv], fun t => ?_⟩⟩
    · funext t
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (p := S) z
      exact hC t x
    · rw [(hK t).deriv]
      exact map_neg q _
