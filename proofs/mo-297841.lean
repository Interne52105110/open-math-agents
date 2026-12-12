import OMAStatements.S_mo_297841
import Mathlib

/-!
For f : ℕ → Bool let g_f flip the i-th letter of a word exactly when f i is true
(`List.mapIdx`). Each g_f is an involution of `List Bool` preserving the prefix order, and
f is recovered from g_f applied to the all-false word of length n + 1. So f ↦ g_f is an
injective family of involutive tree automorphisms; as ℕ → Bool is uncountable (Cantor's
diagonal argument), the automorphism type is uncountable too.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  have inv : ∀ (f : ℕ → Bool) (u : List Bool),
      (u.mapIdx fun i b => xor b (f i)).mapIdx (fun i b => xor b (f i)) = u := by
    intro f u
    rw [List.mapIdx_mapIdx]
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    simp only [List.getElem_mapIdx, Function.comp_apply]
    cases u[i] <;> cases f i <;> rfl
  have mono : ∀ (f : ℕ → Bool) (u v : List Bool), u <+: v →
      (u.mapIdx fun i b => xor b (f i)) <+: (v.mapIdx fun i b => xor b (f i)) := by
    intro f u v h
    obtain ⟨t, rfl⟩ := h
    rw [List.mapIdx_append]
    exact List.prefix_append _ _
  let Φ : (ℕ → Bool) → OMA.S_mo_297841.BinaryTreeAut := fun f =>
    ⟨{ toFun := fun u => u.mapIdx fun i b => xor b (f i)
       invFun := fun u => u.mapIdx fun i b => xor b (f i)
       left_inv := inv f
       right_inv := inv f },
     fun u v => ⟨mono f u v, fun h => by
       have h' : ((u.mapIdx fun i b => xor b (f i)).mapIdx fun i b => xor b (f i)) <+:
           ((v.mapIdx fun i b => xor b (f i)).mapIdx fun i b => xor b (f i)) := mono f _ _ h
       rwa [inv, inv] at h'⟩⟩
  have hinj : Function.Injective Φ := by
    intro f₁ f₂ h
    funext n
    have h1 := congrArg (fun φ : OMA.S_mo_297841.BinaryTreeAut =>
      (φ.1 (List.replicate (n + 1) false))[n]?) h
    simpa [Φ] using h1
  have hU : Uncountable (ℕ → Bool) := uncountable_iff_forall_not_surjective.mpr fun F hF => by
    obtain ⟨n, hn⟩ := hF (fun m => !(F m m))
    have h : F n n = !(F n n) := congrFun hn n
    cases h' : F n n <;> rw [h'] at h <;> exact absurd h (by decide)
  refine ⟨fun hc => not_countable hinj.countable, Φ, hinj, fun f u => inv f u⟩
