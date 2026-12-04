import OMAStatements.S_mo_236984
import Mathlib

/-!
Since `ker d = E ⊔ H`, the map `d` vanishes on `E` and on `H`. For `k ∈ H` this gives
`d (s + k + L (ψ + h)) = d s + L₂ (d ψ)`, using `d ∘ L = L₂ ∘ d` and `d h = 0`. Applying `P` to
`x = s + k + L (ψ + h)` gives `P x = k + P (L ψ)`, because `P s = 0`, `P k = k` and
`L h ∈ E` is killed by `P`. If `x ∈ E` then `d x = 0` and `P x = 0`, which are the two stated
conditions. Conversely, under these conditions `d x = 0`, so `x = e + η` with `e ∈ E`, `η ∈ H`,
and `η = P x = 0`, hence `x = e ∈ E`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L L₂ closed pe pc ph comm cartan ψ h s _hψ hh hs
  have hHker : ∀ x ∈ H, d x = 0 := fun x hx => by
    have h0 : x ∈ LinearMap.ker d := by
      rw [closed]
      exact Submodule.mem_sup_right hx
    exact LinearMap.mem_ker.mp h0
  have hEker : ∀ x ∈ E, d x = 0 := fun x hx => by
    have h0 : x ∈ LinearMap.ker d := by
      rw [closed]
      exact Submodule.mem_sup_left hx
    exact LinearMap.mem_ker.mp h0
  have h1 : ∀ k ∈ H, d (s + k + L (ψ + h)) = d s + L₂ (d ψ) := by
    intro k hk
    rw [map_add, map_add, comm, map_add, hHker k hk, hHker h hh, add_zero, add_zero]
  have hP : ∀ k ∈ H, P (s + k + L (ψ + h)) = k + P (L ψ) := by
    intro k hk
    simp only [map_add, pc s hs, ph k hk, pe _ (cartan h hh), zero_add, add_zero]
  refine ⟨h1, fun k hk => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [← h1 k hk]
    exact hEker _ hx
  · have h2 := pe _ hx
    rw [hP k hk] at h2
    exact eq_neg_of_add_eq_zero_left h2
  · rintro ⟨hd, hkeq⟩
    have hxker : s + k + L (ψ + h) ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, h1 k hk]
      exact hd
    rw [closed] at hxker
    obtain ⟨e, he, η, hη, hsum⟩ := Submodule.mem_sup.mp hxker
    have h3 : P (e + η) = 0 := by
      rw [hsum, hP k hk, hkeq]
      exact neg_add_cancel _
    rw [map_add, pe e he, ph η hη, zero_add] at h3
    rw [← hsum, h3, add_zero]
    exact he
