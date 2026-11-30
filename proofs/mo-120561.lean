import OMAStatements.S_mo_120561
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_120561
namespace GaussianFibres
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem moments (γ : Measure E) [IsGaussian γ] (a : E)
    (h0 : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0) (L : StrongDual ℝ E) :
    (∫ z, L z ∂(shift γ a)) = L a ∧ Var[L; shift γ a] = Var[L; γ] := by
  unfold shift
  rw [integral_map (by fun_prop) (by fun_prop), variance_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, map_add]
  rw [integral_add (by fun_prop) (by fun_prop), variance_add_const (by fun_prop)]
  simp [h0]

private theorem identify (γ ρ : Measure E) [IsGaussian γ] [IsGaussian ρ] (a : E)
    (h0 : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0)
    (h : ∀ L : StrongDual ℝ E, (∫ z, L z ∂ρ) = L a ∧ Var[L; ρ] = Var[L; γ]) :
    ρ = shift γ a := by
  let _ : IsGaussian (shift γ a) := by unfold shift; infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    integral_complex_ofReal, integral_complex_ofReal, (h L).1, (h L).2,
    (moments γ a h0 L).1, (moments γ a h0 L).2]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem disint (μ γ : Measure E) [IsProbabilityMeasure μ] [IsGaussian γ]
    (φ : E →L[ℝ] F) (m : F → E) (hm : Measurable m) :
    Disintegrates μ φ (fun y => shift γ (m y)) ↔
      μ.map (fun x => (φ x, x - m (φ x))) = (μ.map φ).prod γ := by
  let f : F × E → F × E := fun p => (p.1, p.2 + m p.1)
  let g : F × E → F × E := fun p => (p.1, p.2 - m p.1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have aux (B : Set (F × E)) (hB : MeasurableSet B) :
      ((μ.map φ).prod γ).map f B =
        ∫⁻ y, shift γ (m y) (Prod.mk y ⁻¹' B) ∂(μ.map φ) := by
    rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB)]
    apply lintegral_congr
    intro y
    rw [shift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hB)]
    rfl
  constructor
  · intro h
    have he : μ.map (fun x => (φ x, x)) = ((μ.map φ).prod γ).map f := by
      ext B hB
      rw [aux B hB, h B hB]
    have he' := congrArg (Measure.map g) he
    rw [Measure.map_map hg (by fun_prop), Measure.map_map hg hf] at he'
    simpa [g, f, Function.comp_def] using he'
  · intro h B hB
    rw [← aux B hB, ← h, Measure.map_map hf (by fun_prop)]
    simp [f, Function.comp_def]
open Filter
open scoped Topology Pointwise
omit [CompleteSpace E] in
private theorem forward (γ : Measure E) [IsGaussian γ] {u : ℕ → E} {a : E}
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => shiftProba γ (u n)) atTop (𝓝 (shiftProba γ a)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  change Tendsto (fun n => ∫ x, f x ∂(γ.map (fun z => z + u n))) atTop
    (𝓝 (∫ x, f x ∂(γ.map (fun z => z + a))))
  have hm (c : E) : (∫ x, f x ∂(γ.map (fun z => z+c))) = ∫ z, f (z+c) ∂γ :=
    integral_map (by fun_prop) f.continuous.aestronglyMeasurable
  simp only [hm]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n; fun_prop
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun x => f.norm_coe_le_norm _
  · exact ae_of_all _ fun x => f.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.add hu)

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem trapped (γ : Measure E) [IsGaussian γ] {K : Set E} (hK : IsCompact K) (b : E)
    (h : γ Kᶜ ≤ 1/4) (hb : shift γ b Kᶜ ≤ 1/4) : b ∈ K - K := by
  rw [shift, Measure.map_apply (by fun_prop) hK.isClosed.measurableSet.compl] at hb
  have hmeet : ∃ x ∈ K, x + b ∈ K := by
    by_contra! hn
    have cover : (Set.univ : Set E) ⊆ Kᶜ ∪ (fun x => x+b) ⁻¹' Kᶜ := by
      intro x hx
      by_cases hx' : x ∈ K
      · exact Or.inr (hn x hx')
      · exact Or.inl hx'
    have hc := (measure_mono (μ := γ) cover).trans ((measure_union_le _ _).trans (add_le_add h hb))
    have hh := ENNReal.toReal_mono (by norm_num : (1/4+1/4 : ENNReal) ≠ ⊤) hc
    norm_num [ENNReal.toReal_add] at hh
  obtain ⟨x,hx,hxb⟩ := hmeet
  exact ⟨x+b,hxb,x,hx,by simp⟩

private theorem backward (γ : Measure E) [IsGaussian γ]
    (h0 : ∀ L : StrongDual ℝ E, (∫ z, L z ∂γ) = 0) {u : ℕ → E} {a : E}
    (hu : Tendsto (fun n => shiftProba γ (u n)) atTop (𝓝 (shiftProba γ a))) :
    Tendsto u atTop (𝓝 a) := by
  let v := fun n => shiftProba γ (u n)
  let S := insert (⟨γ,inferInstance⟩ : ProbabilityMeasure E) (insert (shiftProba γ a) (Set.range v))
  have hS : IsCompact S := hu.isCompact_insert_range.insert _
  have ht := isTightMeasureSet_of_isCompact_closure (S := S) hS.closure
  obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht (1/4) (by norm_num)
  have hbase : γ Kᶜ ≤ 1/4 := h _ ⟨⟨γ,inferInstance⟩,Set.mem_insert _ _,rfl⟩
  have hr (n : ℕ) : u n ∈ K - K := trapped γ hK _ hbase
    (h _ ⟨v n,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n,rfl⟩),rfl⟩)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hc := (hK.prod hK).image (f := fun p : E × E => p.1 - p.2) continuous_sub
  have hmem (i : ℕ) : u (ns i) ∈ (fun p : E × E => p.1 - p.2) '' (K ×ˢ K) := by
    obtain ⟨x,hx,y,hy,he⟩ := hr (ns i)
    exact ⟨(x,y),⟨hx,hy⟩,he⟩
  obtain ⟨b,_,js,hjs,hb⟩ := hc.tendsto_subseq hmem
  have eq := tendsto_nhds_unique (forward γ hb) ((hu.comp hns).comp hjs.tendsto_atTop)
  have eq' : shift γ b = shift γ a := congrArg Subtype.val eq
  have hab : b = a := by
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    rw [map_sub, sub_eq_zero, ← (moments γ b h0 L).1, ← (moments γ a h0 L).1, eq']
  subst b
  exact ⟨js,hb⟩

private theorem stepObstruction {T : Type*} [TopologicalSpace T] [T2Space T] {a b : T}
    (hab : a ≠ b) :
    ¬ ∃ g : ℝ → T, Continuous g ∧ g =ᵐ[gaussianReal 0 1] fun y => if y < 0 then a else b := by
  rintro ⟨g,hg,he⟩
  have he' : g =ᵐ[(volume : Measure ℝ)] fun y => if y < 0 then a else b :=
    he.filter_mono (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).ae_le
  have left : Set.EqOn g (fun _ => a) (Set.Iio 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Iio hg.continuousOn continuousOn_const
    apply (ae_restrict_iff' measurableSet_Iio).2
    filter_upwards [he'] with y hy hlt
    change y < 0 at hlt
    simpa [hlt] using hy
  have right : Set.EqOn g (fun _ => b) (Set.Ioi 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Ioi hg.continuousOn continuousOn_const
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [he'] with y hy hgt
    change 0 < y at hgt
    simpa [not_lt.mpr (le_of_lt hgt)] using hy
  have hL : g 0 = a := left.closure hg continuous_const (by simp)
  have hR : g 0 = b := right.closure hg continuous_const (by simp)
  exact hab (hL.symm.trans hR)

private theorem noContinuousStep : StepObstruction := by
  constructor
  · exact stepObstruction zero_ne_one
  · intro γ _ h0
    apply stepObstruction
    intro h
    have heq : shift γ 0 = shift γ 1 := congrArg Subtype.val h
    let L := ContinuousLinearMap.id ℝ ℝ
    have hL := (moments γ 0 h0 L).1.symm.trans
      ((congrArg (fun ρ : Measure ℝ => ∫ x, L x ∂ρ) heq).trans (moments γ 1 h0 L).1)
    exact zero_ne_one (show (0 : ℝ) = 1 from hL)

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem supportChart (μ : Measure E) [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop] :
    ∃ S : Submodule ℝ E, IsClosed (S : Set E) ∧ TopologicalSpace.IsSeparable (S : Set E) ∧
      ∃ σ : Measure S, IsProbabilityMeasure σ ∧ σ.map (fun z : S => (z : E)) = μ := by
  obtain ⟨ε, -, hε, hεlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ENNReal)
  have hK (n : ℕ) := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (μ := μ) (measure_ne_top _ _) (hε n).1.ne'
  choose K _ hcomp hsmall using hK
  let C := ⋃ n, K n
  let S := (Submodule.span ℝ C).topologicalClosure
  have hc : IsClosed (S : Set E) := isClosed_closure
  have hsep : TopologicalSpace.IsSeparable C :=
    TopologicalSpace.IsSeparable.iUnion (fun n => (hcomp n).isSeparable)
  have hsub (n : ℕ) : K n ⊆ (S : Set E) := by
    intro x hx
    exact (Submodule.span ℝ C).le_topologicalClosure
      (Submodule.subset_span (Set.mem_iUnion_of_mem n hx))
  have hfull : ∀ᵐ x ∂μ, x ∈ (S : Set E) := by
    apply ae_iff.2
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hεlim
    apply Filter.Eventually.of_forall
    intro n
    have hle : {x : E | x ∉ S} ⊆ Set.univ \ K n := fun x hx =>
      ⟨Set.mem_univ x, fun h => hx (hsub n h)⟩
    exact (measure_mono hle).trans (hsmall n).le
  let σ := μ.comap (fun z : S => (z : E))
  have heq : σ.map (fun z : S => (z : E)) = μ := by
    exact (map_comap_subtype_coe hc.measurableSet μ).trans (Measure.restrict_eq_self_of_ae_mem hfull)
  have hp : IsProbabilityMeasure σ := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
    rw [heq]
    infer_instance
  exact ⟨S,hc,hsep.span.closure,σ,hp,heq⟩

omit [CompleteSpace F] in
private theorem localResult : Classification (E := E) (F := F) ∧
    ContinuityCriterion (E := E) (F := F) := by
  constructor
  · intro μ γ _ _ φ m hm h0 R
    constructor
    · rintro ⟨κ,hR,hκ,h⟩
      have eq : κ = fun y => shift γ (m y) := by
        funext y
        let _ := (h y).1
        exact identify γ (κ y) (m y) h0 (h y).2
      rw [eq] at hκ hR
      exact ⟨(disint μ γ φ m hm).1 hκ,hR⟩
    · rintro ⟨h,hR⟩
      refine ⟨_,hR,(disint μ γ φ m hm).2 h,fun y => ⟨?_,moments γ (m y) h0⟩⟩
      unfold shift
      infer_instance
  · intro γ _ h0 m
    constructor
    · intro h
      apply SeqContinuous.continuous
      intro u a hu
      exact backward γ h0 (h.continuousAt.tendsto.comp hu)
    · intro h
      apply SeqContinuous.continuous
      intro u a hu
      exact forward γ (h.continuousAt.tendsto.comp hu)

end GaussianFibres

open GaussianFibres
theorem OMA.solution : type_of% @OMA.S_mo_120561.main := by
  intro E F _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, fun [_] => localResult, noContinuousStep⟩
  intro μ _ _
  obtain ⟨S,hc,hs,σ,hσ,hpush⟩ := supportChart μ
  let : CompleteSpace S := hc.completeSpace_coe
  let : TopologicalSpace.SeparableSpace S := hs.separableSpace
  exact ⟨S,hc,hs,σ,hσ,hpush,localResult⟩
