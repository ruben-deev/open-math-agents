import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! A divisor obstruction for the 5-exponent branch of Erdős 1052 (#81283 H2). -/
namespace RubenDeev.FiveExponent

/-- An odd multiple of half the period r-1 has a forced prime divisor
whenever 5 is a quadratic nonresidue modulo the odd prime r. -/
theorem witness {r : ℕ} (hr : r.Prime) (hodd : r ≠ 2)
    (h5 : r % 5 = 2 ∨ r % 5 = 3) (k : ℕ) :
    r ∣ 1 + 5 ^ ((r / 2) * (2*k+1)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact r.Prime := ⟨hr⟩
  have hcast : (r : ZMod 5) = ((r % 5 : ℕ) : ZMod 5) := by simp
  have hn : ¬ IsSquare (r : ZMod 5) := by
    rw [hcast]
    rcases h5 with h | h <;> rw [h] <;> decide
  have hs : ¬ IsSquare (5 : ZMod r) := by
    intro h
    exact hn ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := r)
      (by decide) hodd).mpr (by simpa using h))
  have hleg : legendreSym r 5 = -1 := by
    apply (legendreSym.eq_neg_one_iff' r).mpr
    simpa using hs
  have hpow := legendreSym.eq_pow r 5
  rw [hleg] at hpow
  have hx : (5 : ZMod r) ^ (r/2) = -1 := by simpa using hpow.symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul, hx, pow_add, pow_one, pow_mul]
  ring_nf

/-- Under the prime-residue hypothesis of H2, these exponent classes are impossible. -/
theorem exclude {e r : ℕ} (hr : r.Prime) (hodd : r ≠ 2) (h3 : r % 3 = 2)
    (h5 : r % 5 = 2 ∨ r % 5 = 3)
    (allowed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1)
    (k : ℕ) : e ≠ (r / 2) * (2*k+1) := by
  rintro rfl
  have := allowed r hr hodd (witness hr hodd h5 k)
  omega

/-- The two finite lists of previously excluded bases in #81283 H2. -/
def previous : List ℕ :=
  [5120, 7168, 29696, 35840, 60416, 94208, 183296, 214016, 232448,
   278528, 324608, 398336, 416768, 429056]

/-- Unbounded new bases with exact 2-adic valuation 10. None is even a
multiple of any of the fourteen bases in the parent lists. -/
theorem unbounded_new_bases (N : ℕ) :
    ∃ d > N, d % 2048 = 1024 ∧ (∀ t ∈ previous, ¬ t ∣ d) ∧
      ∀ k : ℕ, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧
        p ∣ 1 + 5 ^ (d * (2*k+1)) := by
  -- This period is the lcm of 4096, 15 and twice each previous base.
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*N+3) (q := 37369370823299554038586245120) (a := 2148353)
    (by decide) (by decide)
  change p % 37369370823299554038586245120 = 2148353 at hmod
  let u := p / 37369370823299554038586245120
  have hform : p = 37369370823299554038586245120*u + 2148353 := by
    dsimp [u]
    omega
  refine ⟨p/2, by omega, by omega, ?_, ?_⟩
  · intro t ht
    simp [previous] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k
    exact ⟨p, hprime, by omega, by omega,
      witness hprime (by omega) (Or.inr (by omega)) k⟩

end RubenDeev.FiveExponent
