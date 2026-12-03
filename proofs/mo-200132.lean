import OMAStatements.S_mo_200132
import Mathlib

/-!
Nonemptiness: build a compatible sequence by recursion using surjectivity of the transition maps.
Regularity: take the unique element of each `H r` sending `s r` to `t r`; uniqueness forces
compatibility. Compactness: the inverse limit is a closed subset of a compact product of finite
discrete spaces. Separation properties are inherited from the product, and the action is
coordinatewise given by maps out of discrete spaces, hence continuous.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200132.main := by
  intro S H _ _ _ _ _ _ _ _ hreg π hπ φ heq hS0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s0⟩ := hS0
    let seq : ∀ r, S r := fun r => Nat.rec (motive := fun r => S r) s0 (fun r sr => (hπ r sr).choose) r
    have hseq : ∀ r, π r (seq (r+1)) = seq r := fun r => (hπ r (seq r)).choose_spec
    exact ⟨⟨seq, hseq⟩⟩
  · intro s t
    have ex := fun r => (hreg r (s.1 r) (t.1 r)).exists
    choose hh hh1 using ex
    have hc : ∀ r, φ r (hh (r+1)) = hh r := by
      intro r
      refine (hreg r (s.1 r) (t.1 r)).unique ?_ (hh1 r)
      rw [← s.2 r, ← heq r, hh1 (r+1), t.2 r]
    refine ⟨⟨hh, hc⟩, Subtype.ext (funext hh1), ?_⟩
    intro h' hh'
    apply Subtype.ext
    funext r
    have e : h'.1 r • s.1 r = t.1 r := congrFun (congrArg Subtype.val hh') r
    exact (hreg r (s.1 r) (t.1 r)).unique e (hh1 r)
  · have hcl : IsClosed {s : ∀ r, S r | ∀ r, π r (s (r+1)) = s r} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_eq
        ((continuous_of_discreteTopology).comp (continuous_apply (r+1))) (continuous_apply r)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  · infer_instance
  · infer_instance
  · refine continuous_induced_rng.mpr (continuous_pi fun r => ?_)
    have hpair : Continuous fun p : OMA.S_mo_200132.Hinf φ × OMA.S_mo_200132.Sinf π =>
        (p.1.1 r, p.2.1 r) :=
      ((continuous_apply r).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_of_discreteTopology (f := fun q : H r × S r => q.1 • q.2)).comp hpair
