import OMAStatements.S_mo_272369

/-!
Inversion is the bijection: `-k ≤ π(j) - j ≤ n` for all `j` if and only if
`-n ≤ π⁻¹(i) - i ≤ k` for all `i` (put `i = π(j)`). The two sets live on `Fin (n + k)` and
`Fin (k + n)`, which are identified by the value-preserving cast.
-/

open OMA.S_mo_272369

theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  refine Finset.card_equiv ((Equiv.inv (Equiv.Perm (Fin (n + k)))).trans
    (Equiv.permCongr (finCongr (add_comm n k)))) (fun π => ?_)
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.inv_apply,
    Equiv.permCongr_apply]
  have hπ1 : ∀ x, π (π⁻¹ x) = x := fun x => Equiv.apply_symm_apply π x
  have hπ2 : ∀ x, π⁻¹ (π x) = x := fun x => Equiv.symm_apply_apply π x
  constructor
  · intro h j'
    have h1 := h (π⁻¹ ((finCongr (add_comm n k)).symm j'))
    rw [hπ1] at h1
    have e1 : (((finCongr (add_comm n k)).symm j' : Fin (n + k)) : ℕ) = (j' : ℕ) := rfl
    have e2 : ((finCongr (add_comm n k) (π⁻¹ ((finCongr (add_comm n k)).symm j')) : Fin (k + n)) : ℕ)
        = ((π⁻¹ ((finCongr (add_comm n k)).symm j') : Fin (n + k)) : ℕ) := rfl
    rw [e1] at h1
    rw [e2]
    omega
  · intro h j
    have h1 := h (finCongr (add_comm n k) (π j))
    rw [Equiv.symm_apply_apply, hπ2] at h1
    have e1 : ((finCongr (add_comm n k) (π j) : Fin (k + n)) : ℕ) = ((π j : Fin (n + k)) : ℕ) := rfl
    have e2 : ((finCongr (add_comm n k) j : Fin (k + n)) : ℕ) = (j : ℕ) := rfl
    rw [e1, e2] at h1
    omega
