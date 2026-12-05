import OMAStatements.S_mo_323554
import Mathlib

/-!
Counterexample: a = 1 and b x = (1 + x^2)⁻¹, k = 0. The hypothesis only bounds |a - b| ≤ 1.
With u = id and i = 1 the first conclusion says √(1 + x^2) ≤ C for every x, which fails at x = C.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323554.main) := by
  intro h
  have hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    ContDiff.inv (by fun_prop) (fun x => by positivity)
  obtain ⟨C, hC, h1, -⟩ := h (fun _ => 1) (fun x => (1 + x ^ 2)⁻¹) contDiff_const hb
    (fun x => ⟨one_pos, by positivity⟩) 0 ⟨1, fun j hj x => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      have h0 : 0 < (1 + x ^ 2)⁻¹ := by positivity
      have h2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
      simp [OMA.S_mo_323554.tensorLength, OMA.S_mo_323554.tensorDer]
      rw [abs_le]
      constructor <;> linarith⟩
  have h3 := (h1 id contDiff_id 1 le_rfl (by norm_num) C).1
  simp [OMA.S_mo_323554.tensorLength, OMA.S_mo_323554.tensorDer] at h3
  have h4 : C < Real.sqrt (1 + C ^ 2) := (Real.lt_sqrt hC.le).2 (by linarith)
  linarith
