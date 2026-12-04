import OMAStatements.S_mo_395085
import Mathlib

/-!
Proof for ruben-deev's statement in PR #166818, head f877c29.
The first-order logarithmic obstruction is already described in that statement.
For transparency, the later public PR #171660 was inspected; it independently
uses the same obstruction. This draft targets #166818's distinct definitions.
Targets the ordinary improper-integral interpretation with zero lower bounds.
Submit with its statement as a batch, or after that statement reaches main.
-/

open Filter MeasureTheory intervalIntegral OMA.S_mo_395085
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz _
  rintro ⟨S, hS⟩
  rcases hS with ⟨M, hM, _⟩
  let p : Equiv.Perm (Fin 1) := Equiv.refl _
  let c : ℝ := M 0 p 0 1
  have hfinite : Tendsto (fun a : ℝ => ∫ t in a..z, 1 / t)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa [c, p, cutoff, simplex, kernel, List.ofFn_succ] using hM 0 p 0 1
  have hpositive : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a :=
    self_mem_nhdsWithin
  have hbelow : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < z :=
    (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
  have hbounded : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (∫ t in a..z, 1 / t) < c + 1 :=
    hfinite.eventually (eventually_lt_nhds (by linarith : c < c + 1))
  have hdiverges : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      Real.log a ≤ Real.log z - c - 2 :=
    (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) _
  obtain ⟨a, ha, haz, hb, hd⟩ :=
    (hpositive.and (hbelow.and (hbounded.and hdiverges))).exists
  have hzero : (0 : ℝ) ∉ Set.uIcc a z := by
    rw [Set.uIcc_of_le haz.le]
    exact fun h => (not_le_of_gt ha) h.1
  have hformula : (∫ t in a..z, 1 / t) = Real.log z - Real.log a := by
    simpa [one_div, Real.log_div hz.ne' ha.ne'] using (integral_inv hzero)
  rw [hformula] at hb
  linarith
