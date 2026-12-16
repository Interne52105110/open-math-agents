import OMAStatements.S_mo_383063
import Mathlib

/-!
Embed the interval on countably many horizontal levels. Each slice has dimension
one, but choosing the same slice at every level precludes injectivity.
-/

open OMA.S_mo_383063 Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383063.main) := by
  intro h
  let I := Set.Icc (0 : ℝ) 1
  let a : levels := ⟨0, Set.mem_insert _ _⟩
  let b : levels := ⟨1, Or.inr ⟨0, by norm_num⟩⟩
  have hc : levels.Countable := (Set.countable_range _).insert _
  have : Countable ↥levels := hc.to_subtype
  let f : ↥I × ↥levels → ℝ × ℝ := fun p => (p.1.val, p.2.val)
  have hf : IsEmbedding f := IsEmbedding.prodMap IsEmbedding.subtypeVal IsEmbedding.subtypeVal
  have hd : ∀ t : ↥levels, dimH (Set.range fun x : ↥I => f (x,t)) = 1 := by
    intro t
    have hi : Isometry (fun x : ℝ => (x,t.val)) := by
      apply Isometry.of_dist_eq
      intro x y
      simp [Prod.dist_eq]
    rw [show (Set.range fun x : ↥I => f (x,t)) = (fun x : ℝ => (x,t.val)) '' I by
      ext p
      exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩, fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩,
      hi.dimH_image, Real.dimH_of_nonempty_interior]
    · simp
    · simp [I, Set.nonempty_Ioo]
  have hr : dimH (Set.range f) = 1 := by
    have : Nonempty ↥levels := ⟨a⟩
    rw [show Set.range f = ⋃ t : ↥levels, Set.range fun x : ↥I => f (x,t) by
      ext p
      simp only [Set.mem_range, Set.mem_iUnion, Prod.exists]
      exact exists_comm, dimH_iUnion]
    simp [hd]
  obtain ⟨G,hG,e⟩ := h ↥I f hf hr (fun _ x => f (x,a))
    (fun _ => hf.comp (isEmbedding_prodMkLeft a)) (fun _ => hd a)
  let x : ↥I := ⟨0, by simp [I]⟩
  have he := hG.injective ((e x a).trans (e x b).symm)
  exact zero_ne_one (congrArg (fun p : ↥I × ↥levels => p.2.val) he)
