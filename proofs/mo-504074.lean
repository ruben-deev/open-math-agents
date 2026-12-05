import OMAStatements.S_mo_504074
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

-- Credit: @ruben-deev
-- In (Z/729)[x]/(x^6), the three squares vanish and the product is 486*x^5.
noncomputable section
namespace MO504074Witness

private abbrev B := MvPolynomial (Fin 1) (ZMod 729)
private abbrev x : B := MvPolynomial.X 0
private abbrev relations : Fin 1 → MvPolynomial (Fin 1) ℤ :=
  fun _ => MvPolynomial.X 0 ^ 6
private abbrev J : Ideal B := Ideal.span (Set.range (fun i =>
  MvPolynomial.map (Int.castRingHom (ZMod 729)) (relations i)))
private abbrev R := B ⧸ J
private abbrev π := Ideal.Quotient.mk J
private abbrev u : R := π (MvPolynomial.C 3)
private abbrev v : R := π x

private theorem ideal_eq : J = Ideal.span ({x ^ 6} : Set B) := by
  simp [J, relations, x, Set.range_const]

private theorem uSix : u ^ 6 = 0 := by
  have hc : (3 : ZMod 729) ^ 6 = 0 := by decide
  calc
    u ^ 6 = π (MvPolynomial.C ((3 : ZMod 729) ^ 6)) := by simp [u]
    _ = 0 := by simp [hc]

private theorem vSix : v ^ 6 = 0 := by
  change π x ^ 6 = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ideal_eq]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem surviving : π (MvPolynomial.C (486 : ZMod 729) * x ^ 5) ≠ 0 := by
  intro h
  have hj := (Ideal.Quotient.eq_zero_iff_mem).mp h
  rw [ideal_eq, Ideal.mem_span_singleton] at hj
  let E : B →+* Polynomial (ZMod 729) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  obtain ⟨q,hq⟩ := hj
  have he := congrArg E hq
  have hd : (Polynomial.X : Polynomial (ZMod 729)) ^ 6 ∣
      Polynomial.C (486 : ZMod 729) * Polynomial.X ^ 5 := by
    refine ⟨E q, ?_⟩
    simpa [E, x] using he
  have hc := (Polynomial.X_pow_dvd_iff.mp hd) 5 (by decide)
  have hn : (486 : ZMod 729) ≠ 0 := by decide
  apply hn
  simpa [Polynomial.coeff_C_mul] using hc

private theorem witness :
    ∃ S : Finset R, (∀ g ∈ S, g ^ 2 = 0) ∧ S.prod id ≠ 0 ∧ 4 < S.card + 2 := by
  classical
  let a := u^3
  let b := v^3
  let c := u^4 + 2*u^2*v^2 - 2*v^4
  have ha : a^2=0 := by dsimp [a]; linear_combination uSix
  have hb : b^2=0 := by dsimp [b]; linear_combination vSix
  have hc : c^2=0 := by
    dsimp [c]
    linear_combination (u^2+4*v^2)*uSix + (4*v^2-8*u^2)*vSix
  have hprod : a*b*c ≠ 0 := by
    have hc486 : (486 : ZMod 729) = 2 * 3^5 := by decide
    have h : a*b*c = 2*u^5*v^5 := by
      dsimp [a,b,c]
      linear_combination (u*v^3)*uSix - (2*u^3*v)*vSix
    rw [h]
    have htwo : π (MvPolynomial.C (2 : ZMod 729)) = 2 := by
      change (π.comp MvPolynomial.C) (2 : ZMod 729) = 2
      exact map_ofNat _ _
    simpa [u,v,hc486,htwo] using surviving
  have hab : a ≠ b := by
    intro he
    apply hprod
    calc
      a*b*c = a^2*c := by rw [← he]; ring
      _ = 0 := by rw [ha,zero_mul]
  have hac : a ≠ c := by
    intro he
    apply hprod
    calc
      a*b*c = a^2*b := by rw [← he]; ring
      _ = 0 := by rw [ha,zero_mul]
  have hbc : b ≠ c := by
    intro he
    apply hprod
    calc
      a*b*c = a*b^2 := by rw [← he]; ring
      _ = 0 := by rw [hb,mul_zero]
  refine ⟨{a,b,c}, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · simpa [hab,hac,hbc,mul_assoc] using hprod
  · simp [hab,hac,hbc]

end MO504074Witness

theorem OMA.solution : type_of% @OMA.S_mo_504074.main := by
  obtain ⟨S,hS,hprod,hcard⟩ := MO504074Witness.witness
  exact ⟨729,1,2,1,MO504074Witness.relations,S,by decide,by decide,by decide,by decide,
    hS,hprod,hcard⟩
