import OMAStatements.S_mo_204074
open OMA.S_mo_204074 Matrix Set
namespace VectorNormalForm

private theorem adm_one (d : ℕ) (proper : Bool) :
    Admissible proper (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨(Matrix.orthogonalGroup _ _).one_mem, fun _ => Matrix.det_one⟩

private theorem adm_mul {d : ℕ} {p : Bool} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hq : Admissible p Q) (hr : Admissible p R) : Admissible p (Q * R) :=
  ⟨(Matrix.orthogonalGroup _ _).mul_mem hq.1 hr.1,
    fun h => by rw [Matrix.det_mul, hq.2 h, hr.2 h, one_mul]⟩

private theorem eqv_refl {n d : ℕ} (p : Bool) (A : Config n d) : Equivalent p A A :=
  ⟨1, Equiv.refl _, adm_one _ _, fun i => by simp⟩

private theorem eqv_trans {n d : ℕ} {p : Bool} {A B C : Config n d}
    (hab : Equivalent p A B) (hbc : Equivalent p B C) : Equivalent p A C := by
  obtain ⟨Q,s,hq,hb⟩ := hab
  obtain ⟨R,t,hr,hc⟩ := hbc
  exact ⟨R*Q,t.trans s,adm_mul hr hq,fun i => by
    rw [hc, hb, Matrix.mulVec_mulVec]; rfl⟩

private theorem eqv_symm {n d : ℕ} {p : Bool} {A B : Config n d}
    (h : Equivalent p A B) : Equivalent p B A := by
  obtain ⟨Q,s,hq,hb⟩ := h
  have hleft := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hq.1
  refine ⟨Q.transpose,s.symm,⟨?_,fun h => Q.det_transpose.trans (hq.2 h)⟩,fun i => ?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2
    simpa using hleft
  · rw [hb, Equiv.apply_symm_apply, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]

private theorem compactMatrices (d : ℕ) (p : Bool) :
    IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | Admissible p Q} := by
  have orth : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q * Q.transpose = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  have det : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Q.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have closed : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Admissible p Q} := by
    cases p
    · simpa [Admissible, Matrix.mem_orthogonalGroup_iff] using orth
    · simpa [Admissible, Matrix.mem_orthogonalGroup_iff, Set.inter_def] using orth.inter det
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset closed
  intro Q hQ i j
  have theRow := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ.1) i) i
  have hs : ∑ k, Q i k * Q i k = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using theRow
  have hj : Q i j * Q i j ≤ ∑ k, Q i k * Q i k :=
    Finset.single_le_sum (f := fun k => Q i k * Q i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [hs] at hj
  exact ⟨by nlinarith [sq_nonneg (Q i j + 1)], by nlinarith [sq_nonneg (Q i j - 1)]⟩

private theorem orbitCompact {n d : ℕ} (p : Bool) (A : Config n d) :
    IsCompact {B | Equivalent p A B} := by
  let f (s : Equiv.Perm (Fin n)) (Q : Matrix (Fin d) (Fin d) ℝ) : Config n d :=
    fun i => Q *ᵥ A (s i)
  have hf (s) : Continuous (f s) := continuous_pi fun i =>
    continuous_id.matrix_mulVec (continuous_const (y := A (s i)))
  have he : {B | Equivalent p A B} = ⋃ s, f s '' {Q | Admissible p Q} := by
    ext B
    constructor
    · rintro ⟨Q,s,hQ,h⟩
      exact Set.mem_iUnion_of_mem s ⟨Q,hQ,(funext h).symm⟩
    · intro h
      obtain ⟨s,Q,hQ,rfl⟩ := Set.mem_iUnion.mp h
      exact ⟨Q,s,hQ,fun _ => rfl⟩
  rw [he]
  exact isCompact_iUnion fun s => (compactMatrices d p).image (hf s)

/-- Minimize one continuous coordinate, restrict to its compact set of minimizers,
then minimize the remaining coordinates. -/
private theorem compactLex {X : Type*} [TopologicalSpace X] (m : ℕ)
    (S : Set X) (hS : IsCompact S) (hne : S.Nonempty)
    (f : Fin m → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ (toLex (fun i => f i b) < toLex (fun i => f i a)) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,ha,fun b hb ⟨i,_,_⟩ => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha,hmin⟩ := hS.exists_isMinOn hne (hf 0).continuousOn
    let T := S ∩ {x | f 0 x = f 0 a}
    have hT : IsCompact T := hS.inter_right (isClosed_eq (hf 0) continuous_const)
    obtain ⟨w,hw,hwmin⟩ := ih T hT ⟨a,ha,rfl⟩ (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨w,hw.1,?_⟩
    intro b hb hlt
    obtain ⟨j,hpre,hj⟩ := hlt
    cases j using Fin.cases with
    | zero =>
      have hle : f 0 w ≤ f 0 b := (show f 0 w = f 0 a from hw.2).le.trans (isMinOn_iff.mp hmin b hb)
      exact (not_lt_of_ge hle) hj
    | succ j =>
      have h0 : f 0 b = f 0 w := hpre 0 j.succ_pos
      exact hwmin b ⟨hb,h0.trans hw.2⟩
        ⟨j,fun t ht => hpre t.succ (Fin.succ_lt_succ_iff.mpr ht),hj⟩

private theorem coords_inj {n d : ℕ} : Function.Injective (@coordinates n d) := by
  intro A B h
  funext i j
  have he := congrFun h (finProdFinEquiv (i,j))
  simpa only [coordinates, Equiv.symm_apply_apply] using he

end VectorNormalForm

open VectorNormalForm
theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  intro n d p
  have least (A : Config n d) :
      ∃ w, Equivalent p A w ∧ ∀ b, Equivalent p A b → ¬ Earlier b w := by
    exact compactLex (n*d) _ (orbitCompact p A) ⟨A,eqv_refl p A⟩
      (fun i Z => coordinates Z i) (fun i =>
        (continuous_apply _).comp (continuous_apply _))
  choose N hN hmin using least
  have complete (A B : Config n d) : N A = N B ↔ Equivalent p A B := by
    constructor
    · intro h
      exact eqv_trans (hN A) (h ▸ eqv_symm (hN B))
    · intro h
      have h₁ := hmin A (N B) (eqv_trans h (hN B))
      have h₂ := hmin B (N A) (eqv_trans (eqv_symm h) (hN A))
      apply coords_inj
      exact (toLex.injective (le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)))
  exact ⟨N,hN,hmin,complete,fun A => ((complete A (N A)).2 (hN A)).symm⟩
