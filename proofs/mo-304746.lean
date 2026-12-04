import OMAStatements.S_mo_304746
import Mathlib

/-! Equivariance is closed under identity and composition. For the subalgebra of `K × K × K` whose last
two coordinates agree, the swap of the last two coordinates is equivariant but not linear over the
whole algebra, and a rotation of the coordinates is not equivariant. -/

theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun f b x => ?_, fun b x => rfl, fun f g hf hg b x => ?_⟩
    · exact f.map_smul (b : A) x
    · show g (f ((b : A) • x)) = (b : A) • g (f x)
      rw [hf b x, hg b (f x)]
  · intro K _
    refine ⟨AlgHom.equalizer ((AlgHom.fst K K K).comp (AlgHom.snd K K (K × K)))
      ((AlgHom.snd K K K).comp (AlgHom.snd K K (K × K))),
      ⟨{ toFun := fun x => (x.1, x.2.2, x.2.1), map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl }, ?_, ?_⟩,
      ⟨{ toFun := fun x => (x.2.1, x.1, x.2.2), map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl }, ?_⟩⟩
    · intro b x
      obtain ⟨⟨b1, b2, b3⟩, hb⟩ := b
      obtain ⟨x1, x2, x3⟩ := x
      have hb' : b2 = b3 := (AlgHom.mem_equalizer _ _ _).mp hb
      subst hb'
      rfl
    · intro h
      have h1 : (1 : K) * 1 = 0 * 1 :=
        congrArg (fun p : K × K × K => p.2.2) (h (0, 1, 0) (0, 1, 0))
      simp at h1
    · intro h
      have hmem : ((1, 0, 0) : K × K × K) ∈ AlgHom.equalizer
          ((AlgHom.fst K K K).comp (AlgHom.snd K K (K × K)))
          ((AlgHom.snd K K K).comp (AlgHom.snd K K (K × K))) :=
        (AlgHom.mem_equalizer _ _ _).mpr rfl
      have h1 : (1 : K) * 1 = 0 * 1 :=
        congrArg (fun p : K × K × K => p.2.1) (h ⟨(1, 0, 0), hmem⟩ (1, 0, 0))
      simp at h1
