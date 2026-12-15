import OMAStatements.S_mo_500856
import Mathlib

/-!
Specialize a binary program uniformly in its first input.
In the reverse direction use the family of result sets restricted
to programs terminating on every oracle in the first set.
-/

open OMA.S_mo_500856 in
theorem OMA.solution : type_of% @OMA.S_mo_500856.main := by
  intro A B ha _
  have univ : Partrec₂ program :=
    (Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp
      Computable.fst) Computable.snd).to₂
  have spec (s : ℕ → ℕ →. ℕ) (hs : Partrec₂ s) :
      ∃ c : ℕ → ℕ, Computable c ∧ ∀ n, program (c n) = s n := by
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.exists_code.mp (Partrec₂.unpaired'.mpr hs)
    obtain ⟨f, hf, he⟩ := Nat.Partrec.Code.smn
    refine ⟨fun n => Encodable.encode (f k n),
      Computable.encode.comp (hf.comp (Computable.const k) Computable.id), ?_⟩
    intro n
    funext x
    simp [program, he, hk, Nat.unpaired]
  constructor
  · rintro ⟨ρ, hρ, hsim⟩ P ⟨s, hs, hp⟩
    obtain ⟨c, hc, he⟩ := spec s hs
    refine ⟨fun n x => (ρ (c n)).bind (fun d => program d x), ?_, ?_⟩
    · exact ((hρ.comp (hc.comp Computable.fst)).bind
        (univ.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂
    · intro n hn
      obtain ⟨ht, hr⟩ := hp n hn
      obtain ⟨d, hd, ht', hr'⟩ := hsim (c n) (by rwa [he])
      rw [he] at hr'
      simp only [Part.bind_of_mem hd]
      exact ⟨ht', hr'.trans hr⟩
  · intro h
    let P := fun e => {y | Terminates A (program e) ∧ y ∈ Results A (program e)}
    have low : BelowConstant P A := by
      refine ⟨program, univ, ?_⟩
      rintro n ⟨_, ht, _⟩
      exact ⟨ht, fun _ hy => ⟨ht, hy⟩⟩
    obtain ⟨s, hs, hp⟩ := h P low
    obtain ⟨c, hc, he⟩ := spec s hs
    refine ⟨fun n => Part.some (c n), hc.partrec, ?_⟩
    intro e ht
    obtain ⟨f, hf⟩ := ha
    obtain ⟨y, hy⟩ := ht f hf
    obtain ⟨ht', hr⟩ := hp e ⟨y, ht, f, hf, hy⟩
    refine ⟨c e, Part.mem_some _, ?_⟩
    rw [he]
    exact ⟨ht', fun _ hz => (hr hz).2⟩
