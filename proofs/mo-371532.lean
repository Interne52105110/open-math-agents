import OMAStatements.S_mo_371532
import Mathlib

/-!
The map ℤ → ℚ is injective, hence a mono. It is also an epi, since two ring
homs out of ℚ always agree. A regular mono that is an epi is an iso, so the
map would be surjective, but 1/2 is not the image of an integer.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  refine ⟨ConcreteCategory.mono_of_injective _ (fun a b hab => by simpa using hab), ?_⟩
  rintro ⟨hr⟩
  have : Epi (CommRingCat.ofHom (Int.castRingHom ℚ)) :=
    ⟨fun g h _ => CommRingCat.hom_ext (RingHom.ext_rat _ _)⟩
  have := isIso_of_regularMono_of_epi _ hr
  obtain ⟨n, hn⟩ :=
    (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (Int.castRingHom ℚ))).2 (1 / 2 : ℚ)
  simp at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k = 1 := ⟨n, h3⟩
  omega
