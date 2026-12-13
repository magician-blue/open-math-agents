import OMAStatements.S_mo_116040

-- Problem: Invariant curves of rational functions
-- Upstream: statements/mo-116040.lean (OMA.S_mo_116040.main)
-- Credit: @magician-blue

open Filter
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_116040

private theorem one_le_chordal_factor (z : ℂ) : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem chordalDist_some_le (z w : ℂ) :
    chordalDist (OnePoint.some z) (OnePoint.some w) ≤ 2 * ‖w - z‖ := by
  change 2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ≤ _
  rw [norm_sub_rev z w]
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_chordal_factor z) (one_le_chordal_factor w))

private theorem chordal_ball_subset_some (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ w : OnePoint ℂ, chordalDist (OnePoint.some z) w < ε →
      ∃ v : ℂ, w = OnePoint.some v ∧ ‖v - z‖ < r := by
  let s := Real.sqrt (1 + ‖z‖ ^ 2)
  let b := 1 + ‖z‖
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2 * r / (s * (b + r)), by positivity, ?_⟩
  intro w hw
  cases w with
  | infty =>
    change 2 / s < 2 * r / (s * (b + r)) at hw
    have hn : 2 * (s * (b + r)) < (2 * r) * s :=
      (div_lt_div_iff₀ hs (by positivity)).mp hw
    nlinarith [mul_pos hs hb]
  | coe v =>
    refine ⟨v, rfl, ?_⟩
    by_contra! hv
    let d := ‖v - z‖
    have hfactor : Real.sqrt (1 + ‖v‖ ^ 2) ≤ b + d := by
      have h₁ : Real.sqrt (1 + ‖v‖ ^ 2) ≤ 1 + ‖v‖ := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [norm_nonneg v]
      have h₂ : ‖v‖ ≤ ‖z‖ + d := by
        simpa [d, norm_sub_rev z v] using (norm_le_norm_add_norm_sub z v)
      dsimp [b]
      linarith
    have hcross : (2 * d) * (s * (b + r)) <
        (2 * r) * (s * Real.sqrt (1 + ‖v‖ ^ 2)) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mp
      simpa only [chordalDist, norm_sub_rev z v] using hw
    have hright : (2 * r) * (s * Real.sqrt (1 + ‖v‖ ^ 2)) ≤
        (2 * r) * (s * (b + d)) := by gcongr
    have hdiff : 0 ≤ (2 * s * b) * (d - r) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hv)
    nlinarith [hcross.trans_le hright]

-- Source: https://github.com/google-deepmind/formal-papers-2025/blob/main/arxiv/2512.00278/Papers/arxiv_2512_00278/AnalyticSpectralDecomp.lean#L98
private theorem exists_complex_extension_real_analytic {f : ℝ → ℂ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (t₀ : ℂ) ∧ ∀ᶠ t : ℝ in 𝓝 t₀, g (t : ℂ) = f t := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ p.coeff n)
  have hq_rad : (r₀ : ENNReal) ≤ q.radius := q.le_radius_of_tendsto <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (p.summable_norm_mul_pow (hr₀_lt.trans_le hp.r_le)).tendsto_atTop_zero (fun _ ↦ by positivity)
      fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.coeff]
        exact mul_le_mul_of_nonneg_right (by simp) (pow_nonneg r₀.coe_nonneg n)
  have hq_pos : 0 < q.radius := lt_of_lt_of_le hr₀_pos hq_rad
  refine ⟨fun z ↦ q.sum (z - (t₀ : ℂ)), ((q.hasFPowerSeriesOnBall hq_pos).analyticAt).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self _), ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₀_pos))] with t ht
  have htR : t - t₀ ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    apply lt_trans _ hr₀_lt
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₀_pos)) |>.2
      (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  have hsum : f t = p.sum (t - t₀) := by simpa using hp.sum htR
  rw [← Complex.ofReal_sub, hsum]
  unfold FormalMultilinearSeries.sum
  exact tsum_congr fun n ↦ by
    rw [q.apply_eq_pow_smul_coeff, p.apply_eq_pow_smul_coeff]
    dsimp only [q]
    rw [FormalMultilinearSeries.coeff_ofScalars]
    simp [Complex.real_smul, mul_comm]

/-- A regular real-analytic parametrization has a local Schwarz function at every parameter. -/
theorem exists_schwarzFunction_germ {γ : ℝ → ℂ} {t : ℝ}
    (ha : AnalyticAt ℝ γ t) (hd : deriv γ t ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S (γ t) ∧ ∀ᶠ s in 𝓝 t, S (γ s) = starRingEnd ℂ (γ s) := by
  obtain ⟨G, hG, hGeq⟩ := exists_complex_extension_real_analytic ha
  have hGeq' : (fun s : ℝ ↦ G (s : ℂ)) =ᶠ[𝓝 t] γ := hGeq
  have hG0 := hGeq'.eq_of_nhds
  have hGd : HasDerivAt (fun s : ℝ ↦ G (s : ℂ)) (deriv G (t : ℂ)) t :=
    hG.differentiableAt.hasDerivAt.comp_ofReal
  have hG' : deriv G (t : ℂ) ≠ 0 := by
    have heq : deriv γ t = deriv G (t : ℂ) := (hGd.congr_of_eventuallyEq hGeq'.symm).deriv
    simpa [heq] using hd
  have haConj : AnalyticAt ℝ (fun s ↦ starRingEnd ℂ (γ s)) t :=
    (Complex.conjCLE.toContinuousLinearMap.analyticAt (γ t)).comp ha
  obtain ⟨H, hH, hHeq⟩ := exists_complex_extension_real_analytic haConj
  let L := hG.hasStrictDerivAt.localInverse _ _ _ hG'
  have hL : AnalyticAt ℂ L (G (t : ℂ)) := hG.analyticAt_localInverse hG'
  have hleft : (fun z ↦ L (G z)) =ᶠ[𝓝 (t : ℂ)] id := HasStrictDerivAt.eventually_left_inverse ..
  refine ⟨H ∘ L, hG0 ▸ hH.comp_of_eq hL hleft.eq_of_nhds, ?_⟩
  filter_upwards [hGeq, hHeq, Complex.continuous_ofReal.continuousAt.tendsto.eventually hleft]
    with s hsG hsH hsL
  calc
    H (L (γ s)) = H (L (G (s : ℂ))) := congrArg (fun w ↦ H (L w)) hsG.symm
    _ = H (s : ℂ) := congrArg H hsL
    _ = starRingEnd ℂ (γ s) := hsH

private theorem eventually_mem_image_of_mem_nhds {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ)
    {t : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht : t ∈ U) :
    ∀ᶠ z in 𝓝[Set.range γ] (γ t), z ∈ γ '' U := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : Function.Periodic γ (1 : ℝ) := hγ.2.1
  let c : ℝ → AddCircle (1 : ℝ) := (↑)
  let F : AddCircle (1 : ℝ) → ℂ := hp.lift
  have hF : Continuous F :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
      (continuousOn_univ.mp hγ.1.continuousOn)
  have hci : c '' Set.Ico 0 1 = Set.univ := by
    simpa [c] using AddCircle.coe_image_Ico_eq (1 : ℝ) (0 : ℝ)
  have hFi : Function.Injective F := by
    intro a b hab
    obtain ⟨x, hx, rfl⟩ := hci.ge (Set.mem_univ a)
    obtain ⟨y, hy, rfl⟩ := hci.ge (Set.mem_univ b)
    exact congrArg c (hγ.2.2.1 hx hy hab)
  have hopen : IsOpen (c '' U) := QuotientAddGroup.isOpenMap_coe U hU
  obtain ⟨O, hO, hcO⟩ := (hF.isClosedEmbedding hFi).isEmbedding.isInducing.isOpen_iff.mp hopen
  have hOt : γ t ∈ O := by
    change F (c t) ∈ O
    rw [← Set.mem_preimage, hcO]
    exact Set.mem_image_of_mem c ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hOt), self_mem_nhdsWithin]
    with z hzO hzγ
  obtain ⟨s, rfl⟩ := hzγ
  have hs : c s ∈ c '' U := hcO ▸ (show c s ∈ F ⁻¹' O from hzO)
  obtain ⟨r, hr, hrs⟩ := hs
  exact ⟨r, hr, congrArg F hrs⟩

private theorem eventuallyEq_of_eq_on_regular_arc {γ : ℝ → ℂ} {t : ℝ} {a b : ℂ → ℂ}
    (hγ : HasDerivAt γ (deriv γ t) t) (hγ' : deriv γ t ≠ 0)
    (ha : AnalyticAt ℂ a (γ t)) (hb : AnalyticAt ℂ b (γ t))
    (heq : ∀ᶠ s in 𝓝 t, a (γ s) = b (γ s)) : a =ᶠ[𝓝 (γ t)] b := by
  apply (ha.frequently_eq_iff_eventually_eq hb).mp
  intro hne
  have h₁ := (hγ.tendsto_nhdsNE hγ').eventually hne
  have h₂ : ∀ᶠ s in 𝓝[≠] t, a (γ s) = b (γ s) := heq.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs₁, hs₂⟩ := (h₁.and h₂).exists
  exact hs₁ hs₂

private theorem exists_local_schwarzFunction {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ)
    (z : Set.range γ) : ∃ (S : ℂ → ℂ) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ S (Metric.ball (z : ℂ) r) ∧
      ∀ w ∈ Metric.ball (z : ℂ) r, w ∈ Set.range γ → S w = starRingEnd ℂ w := by
  obtain ⟨t, ht⟩ := z.property
  obtain ⟨S, hS, hSeq⟩ := exists_schwarzFunction_germ (hγ.1 t (Set.mem_univ _)) (hγ.2.2.2 t)
  obtain ⟨U, hU, hUopen, htU⟩ := mem_nhds_iff.mp hSeq
  have hAgree : ∀ᶠ w in 𝓝[Set.range γ] (γ t), S w = starRingEnd ℂ w :=
    (eventually_mem_image_of_mem_nhds hγ hUopen htU).mono fun _ ⟨s, hs, heq⟩ ↦ heq ▸ hU hs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hS.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hAgree))
  refine ⟨S, r, hr, ?_, ?_⟩
  · intro w hw
    exact (hball (ht.symm ▸ hw)).1
  · intro w hw hwγ
    exact (hball (ht.symm ▸ hw)).2 hwγ

-- Source: https://www.math.univ-toulouse.fr/~buff/Preprints/Conjugacy/Conjugacy.pdf (Lemma 3)
private theorem exists_analytic_extension_of_local {C : Set ℂ} {f : ℂ → ℂ}
    (hacc : ∀ z ∈ C, ∃ᶠ w in 𝓝[≠] z, w ∈ C)
    (hlocal : ∀ i : C, ∃ (F : ℂ → ℂ) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ F (Metric.ball (i : ℂ) r) ∧
      ∀ w ∈ Metric.ball (i : ℂ) r, w ∈ C → F w = f w) :
    ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧ C ⊆ U ∧ AnalyticOnNhd ℂ G U ∧
      Set.EqOn G f C := by
  classical
  choose F r hr hA hAgree using hlocal
  let B (i : C) := Metric.ball (i : ℂ) (r i / 3)
  have hismall (i : C) : B i ⊆ Metric.ball (i : ℂ) (r i) :=
    Metric.ball_subset_ball (by linarith [hr i])
  have hiB (i : C) : (i : ℂ) ∈ B i := Metric.mem_ball_self (div_pos (hr i) (by norm_num))
  have hcompat_of_le (i j : C) (hij : r i ≤ r j) {z : ℂ} (hzi : z ∈ B i) (hzj : z ∈ B j) :
      F i z = F j z := by
    have hsmall (w : ℂ) (hw : w ∈ B i) : w ∈ Metric.ball (j : ℂ) (r j) := by
      have h₁ := Metric.mem_ball.mp hw
      have h₂ := Metric.mem_ball.mp hzi
      have h₃ := Metric.mem_ball.mp hzj
      rw [dist_comm z (i : ℂ)] at h₂
      exact Metric.mem_ball.mpr ((dist_triangle _ (i : ℂ) _).trans_lt (by
        linarith [dist_triangle (i : ℂ) z (j : ℂ)]))
    apply (hA i).mono (hismall i) |>.eqOn_of_preconnected_of_frequently_eq
      ((hA j).mono hsmall) (convex_ball (i : ℂ) (r i / 3)).isPreconnected (hiB i) ?_ hzi
    have hball : ∀ᶠ w in 𝓝[≠] (i : ℂ), w ∈ B i :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (div_pos (hr i) (by norm_num)))
    exact ((hacc i i.2).and_eventually hball).mono fun w hw ↦
      (hAgree i w (hismall i hw.2) hw.1).trans (hAgree j w (hsmall w hw.2) hw.1).symm
  let U := ⋃ i, B i
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hCU : C ⊆ U := fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hiB ⟨z, hz⟩⟩
  let G (z : ℂ) := if hz : z ∈ U then F (Set.mem_iUnion.mp hz).choose z else 0
  have hG (i : C) {z : ℂ} (hzi : z ∈ B i) : G z = F i z := by
    have hz : z ∈ U := Set.mem_iUnion.mpr ⟨i, hzi⟩
    simp only [G, dif_pos hz]
    let j := (Set.mem_iUnion.mp hz).choose
    have hzj : z ∈ B j := (Set.mem_iUnion.mp hz).choose_spec
    exact (le_total (r j) (r i)).elim (fun h ↦ hcompat_of_le j i h hzj hzi)
      (fun h ↦ (hcompat_of_le i j h hzi hzj).symm)
  refine ⟨U, G, hU, hCU, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact (hA i z (hismall i hi)).congr <| Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hi)
      (fun _ hw ↦ (hG i hw).symm)
  · intro z hz
    let i : C := ⟨z, hz⟩
    exact (hG i (hiB i)).trans (hAgree i z (hismall i (hiB i)) hz)

/-- Schwarz functions of a regular real-analytic Jordan curve patch on a neighborhood
of its full trace. -/
theorem exists_schwarzFunction {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ) :
    ∃ (U : Set ℂ) (S : ℂ → ℂ), IsOpen U ∧ Set.range γ ⊆ U ∧ AnalyticOnNhd ℂ S U ∧
      ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z := by
  apply exists_analytic_extension_of_local ?_ (exists_local_schwarzFunction hγ)
  rintro _ ⟨t, rfl⟩
  exact ((hγ.1 t (Set.mem_univ _)).differentiableAt.hasDerivAt.tendsto_nhdsNE
    (hγ.2.2.2 t)).frequently (Frequently.of_forall Set.mem_range_self)

/-- A forward invariant set in the finite plane contains no zero of the denominator. -/
theorem evalRat_mapsTo_some {P Q : Polynomial ℂ} {s : Set ℂ}
    (h : Set.MapsTo (evalRat P Q) (OnePoint.some '' s) (OnePoint.some '' s)) :
    ∀ z ∈ s, Q.eval z ≠ 0 ∧ P.eval z / Q.eval z ∈ s := by
  intro z hz
  obtain ⟨w, hw, heq⟩ := h (Set.mem_image_of_mem OnePoint.some hz)
  change Option.some w = (if Q.eval z = 0 then none else Option.some (P.eval z / Q.eval z)) at heq
  by_cases hQ : Q.eval z = 0
  · simp [hQ] at heq
  · have hzw := Option.some.inj (by simpa only [if_neg hQ] using heq)
    exact ⟨hQ, hzw ▸ hw⟩

/-- A Schwarz function for an invariant regular curve intertwines the rational map
with the map obtained by conjugating its coefficients, as germs along the curve. -/
theorem schwarzFunction_eventually_semiconj {P Q : Polynomial ℂ} {γ : ℝ → ℂ}
    (hγ : IsAnalyticJordanCurve γ)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' Set.range γ)
      (OnePoint.some '' Set.range γ))
    {S : ℂ → ℂ} (hS : AnalyticOnNhd ℂ S (Set.range γ))
    (hSΓ : ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) (t : ℝ) :
    (fun z ↦ S (P.eval z / Q.eval z)) =ᶠ[𝓝 (γ t)]
      (fun z ↦ (P.map (starRingEnd ℂ)).eval (S z) / (Q.map (starRingEnd ℂ)).eval (S z)) := by
  let g := fun z ↦ P.eval z / Q.eval z
  have hg (z : ℂ) (hz : z ∈ Set.range γ) : g z ∈ Set.range γ :=
    (evalRat_mapsTo_some hmap z hz).2
  have hmem : γ t ∈ Set.range γ := Set.mem_range_self t
  have hQ := (evalRat_mapsTo_some hmap (γ t) hmem).1
  refine eventuallyEq_of_eq_on_regular_arc
    ((hγ.1 t (Set.mem_univ _)).differentiableAt.hasDerivAt) (hγ.2.2.2 t)
    ((hS _ (hg _ hmem)).comp ((P.differentiable.analyticAt _).div (Q.differentiable.analyticAt _) hQ))
    ?_ ?_
  · have hPS : AnalyticAt ℂ (fun z ↦ (P.map (starRingEnd ℂ)).eval (S z)) (γ t) :=
      ((P.map (starRingEnd ℂ)).differentiable.analyticAt _).comp (hS _ hmem)
    have hQS : AnalyticAt ℂ (fun z ↦ (Q.map (starRingEnd ℂ)).eval (S z)) (γ t) :=
      ((Q.map (starRingEnd ℂ)).differentiable.analyticAt _).comp (hS _ hmem)
    apply hPS.div hQS
    rw [hSΓ _ hmem, Polynomial.eval_map_apply]
    exact (map_ne_zero (starRingEnd ℂ)).2 hQ
  · apply Eventually.of_forall
    intro s
    have hs : γ s ∈ Set.range γ := Set.mem_range_self s
    change S (g (γ s)) = _
    rw [hSΓ _ (hg _ hs), hSΓ _ hs, Polynomial.eval_map_apply, Polynomial.eval_map_apply]
    exact map_div₀ (starRingEnd ℂ) _ _

private theorem analyticAt_conj_comp_conj {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ ((starRingEnd ℂ) ∘ f ∘ (starRingEnd ℂ)) (starRingEnd ℂ z) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  have hc : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ z)) (𝓝 z) := by
    simpa only [starRingEnd_self_apply] using
      (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ z)).tendsto
  exact (hc.eventually h).mono fun _ hw ↦ differentiableAt_conj_conj_iff.mpr hw

/-- Composing a Schwarz function with its conjugate gives the identity near the curve. -/
theorem schwarzFunction_eventually_involutive {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ)
    {S : ℂ → ℂ} (hS : AnalyticOnNhd ℂ S (Set.range γ))
    (hSΓ : ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) (t : ℝ) :
    (fun z ↦ starRingEnd ℂ (S (starRingEnd ℂ (S z)))) =ᶠ[𝓝 (γ t)] id := by
  have hmem : γ t ∈ Set.range γ := Set.mem_range_self t
  have hR : AnalyticAt ℂ ((starRingEnd ℂ) ∘ S ∘ (starRingEnd ℂ)) (S (γ t)) := by
    rw [hSΓ _ hmem]
    exact analyticAt_conj_comp_conj (hS _ hmem)
  refine eventuallyEq_of_eq_on_regular_arc
    ((hγ.1 t (Set.mem_univ _)).differentiableAt.hasDerivAt) (hγ.2.2.2 t)
    (hR.comp (hS _ hmem)) analyticAt_id (Eventually.of_forall fun s ↦ ?_)
  simp only [hSΓ _ (Set.mem_range_self s), starRingEnd_self_apply, id_eq]

/-- Equicontinuous lifts with values in a fixed compact set at the base point descend to
chordally equicontinuous iterates. -/
theorem inFatouSet_of_equicontinuous_cover_lifts {X : Type*} [PseudoMetricSpace X]
    {F : OnePoint ℂ → OnePoint ℂ} {π : X → OnePoint ℂ} {K : Set X}
    (hK : IsCompact K) (hπ : Continuous π) (hπK : Set.MapsTo π K (Set.range OnePoint.some))
    {p : ℂ} {lift : ℂ → X} (hlift : ContinuousAt lift p)
    (hsec : ∀ᶠ z in 𝓝 p, π (lift z) = OnePoint.some z)
    (B : ℕ → X → X) (hS : ∀ n, Function.Semiconj π (B n) (F^[n]))
    (hBK : ∀ n, B n (lift p) ∈ K)
    (hB : ∀ ε > 0, ∀ᶠ w in 𝓝 (lift p), ∀ n, dist (B n (lift p)) (B n w) < ε) :
    InFatouSet F (OnePoint.some p) := by
  intro ε hε
  let g : OnePoint ℂ → ℂ := fun z ↦ z.getD 0
  have hg (x : X) (hx : x ∈ K) : ContinuousAt (g ∘ π) x := by
    obtain ⟨z, hz⟩ := hπK hx
    apply ContinuousAt.comp _ (hπ.continuousAt (x := x))
    rw [← hz, OnePoint.continuousAt_coe]
    exact continuousAt_id
  obtain ⟨a, ha, huniform⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (g ∘ π) hg
      (Metric.dist_mem_uniformity (half_pos hε)))
  have hopen : IsOpen (π ⁻¹' Set.range OnePoint.some) :=
    OnePoint.isOpen_range_coe.preimage hπ
  obtain ⟨b, hb, hfinite⟩ := hK.exists_thickening_subset_open hopen hπK
  have hnear := hlift.tendsto.eventually (hB (min a b) (lt_min ha hb))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hsec.and hnear)
  have hpval : π (lift p) = OnePoint.some p := hsec.self_of_nhds
  obtain ⟨δ, hδ, hδball⟩ := chordal_ball_subset_some p hr
  refine ⟨δ, hδ, fun w hw n ↦ ?_⟩
  obtain ⟨z, rfl, hz⟩ := hδball w hw
  obtain ⟨hzval, hdist⟩ := hball (y := z) (by simpa [dist_eq_norm] using hz)
  have hd := hdist n
  obtain ⟨u, hu⟩ := hπK (hBK n)
  obtain ⟨v, hv⟩ := hfinite (Metric.mem_thickening_iff.mpr
    ⟨B n (lift p), hBK n, by rw [dist_comm]; exact hd.trans_le (min_le_right _ _)⟩)
  have hp' : F^[n] (OnePoint.some p) = OnePoint.some u := by
    rw [← hpval, ← hS n (lift p), ← hu]
  have hz' : F^[n] (OnePoint.some z) = OnePoint.some v := by
    rw [← hzval, ← hS n (lift z), ← hv]
  have huv : dist u v < ε / 2 := by
    have he := (huniform (hd.trans_le (min_le_left _ _))) (hBK n)
    change dist (g (π (B n (lift p)))) (g (π (B n (lift z)))) < ε / 2 at he
    rw [← hu, ← hv] at he
    exact he
  rw [hp', hz']
  exact (chordalDist_some_le _ _).trans_lt (by rw [dist_comm, dist_eq_norm] at huv; linarith)

/-- Iterates represented by nonexpanding maps are equicontinuous whenever
their values at the lifted point can be taken in one compact set above the finite plane. -/
theorem inFatouSet_of_nonexpanding_lifts {X : Type*} [PseudoMetricSpace X]
    {F : OnePoint ℂ → OnePoint ℂ} {π : X → OnePoint ℂ} {K : Set X}
    (hK : IsCompact K) (hπ : Continuous π) (hπK : Set.MapsTo π K (Set.range OnePoint.some))
    {p : ℂ} {lift : ℂ → X} (hlift : ContinuousAt lift p)
    (hsec : ∀ᶠ z in 𝓝 p, π (lift z) = OnePoint.some z)
    (hB : ∀ n : ℕ, ∃ B : X → X,
      LipschitzWith 1 B ∧ Function.Semiconj π B (F^[n]) ∧ B (lift p) ∈ K) :
    InFatouSet F (OnePoint.some p) := by
  choose B hLip hS hBK using hB
  refine inFatouSet_of_equicontinuous_cover_lifts hK hπ hπK hlift hsec B hS hBK ?_
  intro ε hε
  filter_upwards [(continuousAt_const (y := lift p) |>.dist continuousAt_id).eventually_lt
    (continuousAt_const (y := ε)) (by simpa using hε)] with w hw n
  exact (by simpa using (hLip n).dist_le_mul (lift p) w :
    dist (B n (lift p)) (B n w) ≤ dist (lift p) w).trans_lt hw

section RationalIteration

open Polynomial
open scoped IntermediateField

private noncomputable def polynomialFraction (P Q : ℂ[X]) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q

private theorem polynomialFraction_degree {P Q : ℂ[X]} (hC : IsCoprime P Q) (hQ : Q ≠ 0) :
    max (polynomialFraction P Q).num.natDegree (polynomialFraction P Q).denom.natDegree =
      max P.natDegree Q.natDegree := by
  let r := polynomialFraction P Q
  have h := (RatFunc.num_mul_eq_mul_denom_iff (x := r) hQ).mpr rfl
  have hP₁ : P ∣ r.num := hC.dvd_of_dvd_mul_right (h ▸ dvd_mul_right P r.denom)
  have hQ₁ : Q ∣ r.denom := hC.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left Q r.num)
  have hP₂ : r.num ∣ P := r.isCoprime_num_denom.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right r.num Q)
  have hQ₂ : r.denom ∣ Q := RatFunc.denom_div_dvd _ _
  have hn : r.num.natDegree = P.natDegree := by
    by_cases hP : P = 0
    · have hnum : r.num = 0 := by
        rw [hP, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_right hQ
      simp [hP, hnum]
    · have hr : r.num ≠ 0 := by
        intro he
        rw [he, zero_mul] at h
        exact (mul_ne_zero hP r.denom_ne_zero) h.symm
      exact (natDegree_le_of_dvd hP₂ hP).antisymm (natDegree_le_of_dvd hP₁ hr)
  change max r.num.natDegree r.denom.natDegree = _
  rw [hn, (natDegree_le_of_dvd hQ₂ hQ).antisymm (natDegree_le_of_dvd hQ₁ r.denom_ne_zero)]

private theorem aeval_homogenize_fraction {K L : Type*} [Field K] [Field L] [Algebra K L]
    {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) {x y : L} (hy : y ≠ 0) :
    MvPolynomial.aeval ![x, y] (P.homogenize d) = aeval (x / y) P * y ^ d := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← Polynomial.homogenize_map]
  rw [Polynomial.eval_homogenize (Polynomial.natDegree_map_le.trans hP) _ (by simpa using hy)]
  simp [Polynomial.eval_map, Polynomial.aeval_def]

private theorem eval_homogenize_fraction {P : ℂ[X]} {d : ℕ} (hP : P.natDegree ≤ d)
    {A B : ℂ[X]} {z : ℂ} (hB : B.eval z ≠ 0) :
    (MvPolynomial.aeval ![A, B] (P.homogenize d)).eval z =
      P.eval (A.eval z / B.eval z) * B.eval z ^ d := by
  change (Polynomial.aeval z) (MvPolynomial.aeval ![A, B] (P.homogenize d)) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hvec : (fun i ↦ Polynomial.aeval z (![A, B] i)) = ![A.eval z, B.eval z] := by
    funext i
    fin_cases i <;> simp
  rw [hvec, aeval_homogenize_fraction hP hB, Polynomial.coe_aeval_eq_eval]

private theorem polynomialFraction_homogenize {P Q A B : ℂ[X]} (hQ : Q ≠ 0) :
    let d := max A.natDegree B.natDegree
    polynomialFraction (MvPolynomial.aeval ![P, Q] (A.homogenize d))
      (MvPolynomial.aeval ![P, Q] (B.homogenize d)) =
      aeval (polynomialFraction P Q) A / aeval (polynomialFraction P Q) B := by
  dsimp only
  let r := polynomialFraction P Q
  let d := max A.natDegree B.natDegree
  let ι := IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)
  have hQ' : ι Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hvec : (fun i ↦ ι (![P, Q] i)) = ![ι P, ι Q] := by
    funext i
    fin_cases i <;> rfl
  have hmap (C : ℂ[X]) (hC : C.natDegree ≤ d) :
      ι (MvPolynomial.aeval ![P, Q] (C.homogenize d)) = aeval r C * (ι Q) ^ d := by
    rw [MvPolynomial.comp_aeval_apply, hvec]
    exact aeval_homogenize_fraction hC hQ'
  change ι (MvPolynomial.aeval ![P, Q] (A.homogenize d)) /
    ι (MvPolynomial.aeval ![P, Q] (B.homogenize d)) = _
  rw [hmap A (le_max_left _ _), hmap B (le_max_right _ _),
    mul_div_mul_right _ _ (pow_ne_zero _ hQ')]

private theorem exists_iterate_eval_fraction {P Q : ℂ[X]} {s : Set ℂ} (hQ : Q ≠ 0)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' s) (OnePoint.some '' s)) (n : ℕ) :
    ∃ A B : ℂ[X], (∀ z ∈ s, B.eval z ≠ 0 ∧
      (evalRat P Q)^[n] (OnePoint.some z) = OnePoint.some (A.eval z / B.eval z)) ∧
      (0 < n → polynomialFraction A B ∈ ℂ⟮polynomialFraction P Q⟯) := by
  induction n with
  | zero => exact ⟨X, 1, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, hAB, _⟩ := ih
    let d := max A.natDegree B.natDegree
    refine ⟨MvPolynomial.aeval ![P, Q] (A.homogenize d),
      MvPolynomial.aeval ![P, Q] (B.homogenize d), ?_, fun _ ↦ ?_⟩
    · intro z hz
      obtain ⟨hQz, hx⟩ := evalRat_mapsTo_some hmap z hz
      obtain ⟨hB, hn⟩ := hAB _ hx
      rw [eval_homogenize_fraction (le_max_left _ _) hQz,
        eval_homogenize_fraction (le_max_right _ _) hQz]
      refine ⟨mul_ne_zero hB (pow_ne_zero _ hQz), ?_⟩
      rw [Function.iterate_succ_apply, show evalRat P Q (OnePoint.some z) =
        OnePoint.some (P.eval z / Q.eval z) from if_neg hQz, hn,
        mul_div_mul_right _ _ (pow_ne_zero _ hQz)]
    · rw [polynomialFraction_homogenize hQ]
      exact (IntermediateField.mem_adjoin_simple_iff _ _).mpr ⟨A, B, rfl⟩

/-- A positive iterate that fixes an infinite forward-invariant subset of the finite
plane forces the rational function to have degree at most one. -/
theorem evalRat_natDegree_le_one_of_iterate_eqOn {P Q : Polynomial ℂ} {s : Set ℂ}
    (hC : IsCoprime P Q) (hs : s.Infinite)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' s) (OnePoint.some '' s))
    {n : ℕ} (hn : 0 < n)
    (hfix : Set.EqOn (evalRat P Q)^[n] id (OnePoint.some '' s)) :
    max P.natDegree Q.natDegree ≤ 1 := by
  obtain ⟨z, hz⟩ := hs.nonempty
  have hQ : Q ≠ 0 := fun hQ ↦ (evalRat_mapsTo_some hmap z hz).1 (by simp [hQ])
  obtain ⟨U, V, hUV, hmem⟩ := exists_iterate_eval_fraction hQ hmap n
  have hV : V ≠ 0 := fun h ↦ (hUV z hz).1 (by simp [h])
  have hU : U = X * V := Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono fun w hw ↦ by
    obtain ⟨hVw, hvalue⟩ := hUV w hw
    have he := hfix (Set.mem_image_of_mem OnePoint.some hw)
    rw [hvalue] at he
    simpa [Polynomial.eval_mul] using (div_eq_iff hVw).mp (Option.some.inj he))
  let r := polynomialFraction P Q
  have hX : polynomialFraction U V = RatFunc.X := by
    rw [polynomialFraction, hU, map_mul, RatFunc.algebraMap_X,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hV)]
  have hx : (RatFunc.X : RatFunc ℂ) ∈ ℂ⟮r⟯ := hX ▸ hmem hn
  have he : ℂ⟮r⟯ = ⊤ := by
    have hle := IntermediateField.adjoin_simple_le_iff.mpr hx
    rw [RatFunc.adjoin_X] at hle
    exact top_le_iff.mp hle
  have hdeg := IntermediateField.finrank_eq_one_iff_eq_top.mpr he
  rw [RatFunc.finrank_eq_max_natDegree, polynomialFraction_degree hC hQ] at hdeg
  exact hdeg.le

/-- A rational map of degree at least two has no finite-order restriction to its
invariant analytic Jordan curve. -/
theorem evalRat_not_iterate_eqOn_analyticJordanCurve {P Q : Polynomial ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree) (hγ : IsAnalyticJordanCurve γ)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' Set.range γ)
      (OnePoint.some '' Set.range γ)) {n : ℕ} (hn : 0 < n) :
    ¬ Set.EqOn (evalRat P Q)^[n] id (OnePoint.some '' Set.range γ) := by
  intro hfix
  have hI : (Set.Ico (0 : ℝ) 1).Infinite := Set.Ico_infinite zero_lt_one
  have hs : (Set.range γ).Infinite := (hI.image hγ.2.2.1).mono (Set.image_subset_range _ _)
  exact (by omega : ¬ max P.natDegree Q.natDegree ≤ 1)
    (evalRat_natDegree_le_one_of_iterate_eqOn hC hs hmap hn hfix)

/-- A uniform upper bound for the cardinalities of the fibers of a nonconstant
reduced rational function on the sphere. -/
theorem evalRat_fiber_encard_le {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (w : OnePoint ℂ) :
    ((evalRat P Q) ⁻¹' {w}).encard ≤ (↑(max P.natDegree Q.natDegree) : ℕ∞) + 1 := by
  classical
  have hQ : Q ≠ 0 := by
    intro hQ
    have hP : IsUnit P := hC.isUnit_of_dvd (by simp [hQ])
    simp [hQ, Polynomial.natDegree_eq_zero_of_isUnit hP] at hd
  have hpoly : ∃ H : ℂ[X], H ≠ 0 ∧ H.natDegree ≤ max P.natDegree Q.natDegree ∧
      ∀ z : ℂ, evalRat P Q (OnePoint.some z) = w → H.eval z = 0 := by
    induction w using OnePoint.rec with
    | infty =>
      refine ⟨Q, hQ, le_max_right _ _, fun z hz ↦ ?_⟩
      by_contra h
      change (if Q.eval z = 0 then none else Option.some (P.eval z / Q.eval z)) = none at hz
      simp [h] at hz
    | coe w =>
      refine ⟨P - C w * Q, ?_, ?_, fun z hz ↦ ?_⟩
      · intro h
        have he : P = C w * Q := sub_eq_zero.mp h
        have hu : IsUnit Q := hC.symm.isUnit_of_dvd ⟨C w, he.trans (mul_comm _ _)⟩
        have hqd := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hpd : P.natDegree = 0 := by
          rw [he]
          simpa [hqd] using Polynomial.natDegree_mul_le (p := C w) (q := Q)
        simp [hpd, hqd] at hd
      · exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le_max le_rfl (by
            simpa using (Polynomial.natDegree_mul_le (p := C w) (q := Q))))
      · change (if Q.eval z = 0 then none else Option.some (P.eval z / Q.eval z)) = Option.some w at hz
        by_cases h : Q.eval z = 0
        · simp [h] at hz
        have hzw := Option.some.inj (by simpa only [if_neg h] using hz)
        simp [show P.eval z = w * Q.eval z from (div_eq_iff h).mp hzw]
  obtain ⟨H, hH, hDeg, hroot⟩ := hpoly
  let R : Set ℂ := H.roots.toFinset
  have hR : R.encard ≤ (↑(max P.natDegree Q.natDegree) : ℕ∞) := by
    rw [show R = (↑H.roots.toFinset : Set ℂ) from rfl, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Polynomial.card_le_degree_of_subset_roots
      (fun z hz ↦ Multiset.mem_toFinset.mp hz)).trans hDeg
  have hsub : (evalRat P Q) ⁻¹' {w} ⊆ insert (none : OnePoint ℂ) (OnePoint.some '' R) := by
    intro x hx
    change evalRat P Q x = w at hx
    induction x using OnePoint.rec with
    | infty => exact Set.mem_insert _ _
    | coe z => exact Set.mem_insert_of_mem _ ⟨z,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH).mpr (hroot z hx)), rfl⟩
  exact (Set.encard_le_encard hsub).trans
    ((Set.encard_insert_le _ _).trans (add_le_add_left
      ((Set.encard_image_le _ _).trans hR) _))

/-- All fibers of a nonconstant reduced rational map on the sphere are finite. -/
theorem evalRat_finite_fiber {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (w : OnePoint ℂ) :
    ((evalRat P Q) ⁻¹' {w}).Finite := by
  apply Set.finite_of_encard_le_coe (k := max P.natDegree Q.natDegree + 1)
  simpa using evalRat_fiber_encard_le hC hd w


/-- The product of two reduced nonconstant rational maps has uniformly
bounded fibers. -/
theorem evalRat_prod_fiber_encard_le {P Q R S : ℂ[X]}
    (hPQ : IsCoprime P Q) (hRS : IsCoprime R S)
    (hP : 0 < max P.natDegree Q.natDegree) (hR : 0 < max R.natDegree S.natDegree)
    (w : OnePoint ℂ × OnePoint ℂ) :
    ((fun z : OnePoint ℂ × OnePoint ℂ ↦ (evalRat P Q z.1, evalRat R S z.2)) ⁻¹' {w}).encard ≤
      (↑((max P.natDegree Q.natDegree + 1) * (max R.natDegree S.natDegree + 1)) : ℕ∞) := by
  rw [show (fun z : OnePoint ℂ × OnePoint ℂ ↦ (evalRat P Q z.1, evalRat R S z.2)) ⁻¹' {w} =
    (evalRat P Q ⁻¹' {w.1}) ×ˢ (evalRat R S ⁻¹' {w.2}) by
    ext z
    simp [Prod.ext_iff],
    Set.encard_prod, Nat.cast_mul]
  exact mul_le_mul' (by simpa using evalRat_fiber_encard_le hPQ hP w.1)
    (by simpa using evalRat_fiber_encard_le hRS hR w.2)

end RationalIteration

section ImageGermFibers

open Function

/-- A family of pairwise disjoint filters with the same nontrivial pushforward
under a map of uniformly bounded fibers has a finite index type. -/
theorem finite_of_disjoint_filter_pushforwards {X Y ι : Type*} {T : X → Y} {N : ℕ}
    (hN : ∀ y : Y, (T ⁻¹' {y}).encard ≤ (↑N : ℕ∞)) {B : Filter Y} [B.NeBot]
    {l : ι → Filter X} (hMap : ∀ i, Filter.map T (l i) = B)
    (hSep : Pairwise (Disjoint on l)) : Finite ι := by
  classical
  by_contra h
  let : Infinite ι := not_finite_iff_infinite.mp h
  let j : Fin (N + 1) → ι := fun a ↦ Infinite.natEmbedding ι a.val
  have hj : Function.Injective j := (Infinite.natEmbedding ι).injective.comp Fin.val_injective
  have hDis : Pairwise (Disjoint on (l ∘ j)) := fun _ _ hne ↦ hSep (hj.ne hne)
  obtain ⟨S, hS, hDisS⟩ := hDis.exists_mem_filter_of_disjoint
  have himg (i : Fin (N + 1)) : T '' S i ∈ B :=
    hMap (j i) ▸ Filter.image_mem_map (hS i)
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem (Filter.iInter_mem.mpr himg)
  have hChoice (i : Fin (N + 1)) : ∃ x ∈ S i, T x = y := Set.mem_iInter.mp hy i
  choose x hx hTx using hChoice
  have hxi : Function.Injective x := by
    intro a b hab
    by_contra hne
    exact Set.disjoint_left.mp (hDisS hne) (hx a) (hab ▸ hx b)
  have hrange : Set.range x ⊆ T ⁻¹' {y} := by
    rintro _ ⟨i, rfl⟩
    exact hTx i
  have hbound := hxi.encard_range.trans ((Set.encard_le_encard hrange).trans (hN y))
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hbound
  have hfalse : N + 1 ≤ N := ENat.natCast_le_natCast.mp hbound
  omega

/-- Uniform ambient fiber bounds give finite fibers on image germs once branches
at the same center separate off that center. -/
theorem finite_of_punctured_image_filter_fiber {X Y ι : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → Y} {N : ℕ} (hN : ∀ y : Y, (T ⁻¹' {y}).encard ≤ (↑N : ℕ∞))
    {B : Filter Y} {w : Y} (hB : (B ⊓ 𝓟 ({w}ᶜ : Set Y)).NeBot)
    {l : ι → Filter X} {p : ι → X} (hLim : ∀ i, l i ≤ 𝓝 (p i))
    (hp : ∀ i, T (p i) = w) (hMap : ∀ i, Filter.map T (l i) = B)
    (hSep : ∀ ⦃i j⦄, i ≠ j → p i = p j →
      Disjoint (l i ⊓ 𝓟 ({p i}ᶜ : Set X)) (l j ⊓ 𝓟 ({p j}ᶜ : Set X))) : Finite ι := by
  let : (B ⊓ 𝓟 ({w}ᶜ : Set Y)).NeBot := hB
  let f (i : ι) := l i ⊓ 𝓟 (T ⁻¹' ({w}ᶜ : Set Y))
  have hMap' (i : ι) : Filter.map T (f i) = B ⊓ 𝓟 ({w}ᶜ : Set Y) := by
    change Filter.map T (l i ⊓ 𝓟 (T ⁻¹' ({w}ᶜ : Set Y))) = _
    rw [Filter.map_inf_principal_preimage, hMap]
  have hLe (i : ι) : f i ≤ l i ⊓ 𝓟 ({p i}ᶜ : Set X) := by
    refine inf_le_inf_left _ (Filter.principal_mono.mpr ?_)
    intro x hx he
    have hxp : x = p i := Set.mem_singleton_iff.mp he
    exact hx (hxp ▸ hp i)
  apply finite_of_disjoint_filter_pushforwards hN hMap'
  intro i j hij
  by_cases h : p i = p j
  · exact (hSep hij h).mono (hLe i) (hLe j)
  · have hi (k : ι) : f k ≤ 𝓝 (p k) := inf_le_left.trans (hLim k)
    exact (disjoint_nhds_nhds.mpr h).mono (hi i) (hi j)

end ImageGermFibers

section AnalyticImageGerms

open Set

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1117.lean
/-- A nonvanishing analytic germ admits an analytic root of any positive order. -/
private theorem exists_analytic_root {u : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hu : AnalyticAt ℂ u a) (hu0 : u a ≠ 0) (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, (r z) ^ n = u z := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (u a) hn
  have hb0 : b ≠ 0 := by
    intro hzero
    exact hu0 (hb.symm.trans (by simp [hzero, Nat.ne_of_gt hn]))
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ n) b := analyticAt_id.pow n
  have hderiv : deriv (fun z : ℂ => z ^ n) b ≠ 0 := by
    rw [(hasDerivAt_pow n b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (pow_ne_zero _ hb0)
  let R : ℂ → ℂ := hpow.hasStrictDerivAt.localInverse _ _ _ hderiv
  have hR : AnalyticAt ℂ R (u a) := by
    simpa only [hb] using hpow.analyticAt_localInverse hderiv
  have hright : ∀ᶠ x in 𝓝 (u a), (R x) ^ n = x := by
    simpa only [hb] using hpow.hasStrictDerivAt.eventually_right_inverse hderiv
  have heq : ∀ᶠ z in 𝓝 a, (R (u z)) ^ n = u z :=
    hu.continuousAt.tendsto.eventually hright
  refine ⟨fun z => R (u z), hR.comp hu, ?_, heq⟩
  intro hzero
  exact hu0 ((Filter.EventuallyEq.eq_of_nhds heq).symm.trans
    (by simp [hzero, Nat.ne_of_gt hn]))

/-- The local power normal form at a nonconstant analytic germ. -/
private theorem exists_local_power_coordinate {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a)
    (hnonconstant : ¬ ∀ᶠ z in 𝓝 a, h z = h a) :
    ∃ (n : ℕ) (e : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ e a ∧ e a = 0 ∧
      deriv e a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, h z = h a + (e z) ^ n := by
  have hsub : AnalyticAt ℂ (fun z => h z - h a) a := hh.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, h z - h a = 0 := by
    simpa only [sub_eq_zero] using hnonconstant
  obtain ⟨n, u, hu, hu0, heq⟩ :=
    hsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hcenter := Filter.EventuallyEq.eq_of_nhds heq
    have : u a = 0 := by simpa [hn0] using hcenter.symm
    exact hu0 this
  obtain ⟨r, hr, hr0, hroot⟩ := exists_analytic_root hu hu0 hn
  let e : ℂ → ℂ := fun z => (z - a) * r z
  have he : AnalyticAt ℂ e a := (analyticAt_id.sub analyticAt_const).mul hr
  have he0 : e a = 0 := by simp [e]
  have hederiv : deriv e a = r a := by
    have hd := ((hasDerivAt_id a).sub_const a).fun_mul hr.differentiableAt.hasDerivAt
    simpa [e] using hd.deriv
  refine ⟨n, e, hn, he, he0, hederiv ▸ hr0, ?_⟩
  filter_upwards [heq, hroot] with z hz hzr
  change h z - h a = (z - a) ^ n • u z at hz
  rw [smul_eq_mul] at hz
  calc
    h z = h a + (z - a) ^ n * u z := (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
    _ = h a + (e z) ^ n := by
      change h a + (z - a) ^ n * u z = h a + ((z - a) * r z) ^ n
      rw [mul_pow, hzr]

/-- Equal powers differ by a root of unity, including when both bases vanish. -/
private theorem exists_root_of_unity_mul {n : ℕ} (hn : 0 < n) {x y : ℂ}
    (hxy : x ^ n = y ^ n) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ x = ζ * y := by
  by_cases hy : y = 0
  · have hx : x = 0 := by
      by_contra hx
      exact pow_ne_zero n hx (by simpa only [hy, zero_pow (Nat.ne_of_gt hn)] using hxy)
    exact ⟨1, one_pow n, by simp [hx, hy]⟩
  · refine ⟨x / y, ?_, ?_⟩
    · rw [div_pow, hxy, div_self (pow_ne_zero n hy)]
    · exact (div_mul_cancel₀ x hy).symm


private theorem map_nhds_analyticAt {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) : Filter.map f (𝓝 a) = 𝓝 (f a) :=
  hf.continuousAt.tendsto.antisymm (hf.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnc)

private theorem map_nhds_nonzero_deriv {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hd : deriv f a ≠ 0) : Filter.map f (𝓝 a) = 𝓝 (f a) := by
  apply map_nhds_analyticAt hf
  intro h
  exact hd ((hasDerivAt_const a (f a)).congr_of_eventuallyEq h).deriv

private theorem map_nhds_pow_zero {n : ℕ} (hn : 0 < n) :
    Filter.map (fun z : ℂ ↦ z ^ n) (𝓝 0) = 𝓝 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  simpa only [zero_pow hn.ne'] using (Complex.isOpenQuotientMap_pow n).isOpenMap.map_nhds_eq
    ((continuous_id.pow n).continuousAt (x := (0 : ℂ)))

/-- The local image of an analytic pair with nonconstant first coordinate can be
parametrized by a positive power in the first coordinate. The image is encoded
by the pushforward of the neighborhood filter under the parametrization. -/
theorem exists_power_image_filter {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ (n : ℕ) (G : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ G 0 ∧ G 0 = g a ∧
      Filter.map (fun z ↦ (f z, g z)) (𝓝 a) =
      Filter.map (fun z : ℂ ↦ (f a + z ^ n, G z)) (𝓝 0) := by
  obtain ⟨n, e, hn, he, he0, he', hform⟩ := exists_local_power_coordinate hf hnc
  let L := he.hasStrictDerivAt.localInverse _ _ _ he'
  have hleft : ∀ᶠ z in 𝓝 a, L (e z) = z :=
    he.hasStrictDerivAt.eventually_left_inverse he'
  have hL0 : L 0 = a := by simpa only [he0] using EventuallyEq.eq_of_nhds hleft
  have hL : AnalyticAt ℂ L 0 := by simpa only [he0] using he.analyticAt_localInverse he'
  refine ⟨n, g ∘ L, hn, (hL0.symm ▸ hg).comp hL, by simp [hL0], ?_⟩
  calc
    _ = Filter.map ((fun z : ℂ ↦ (f a + z ^ n, g (L z))) ∘ e) (𝓝 a) := by
      apply Filter.map_congr
      filter_upwards [hform, hleft] with z hz hz'
      simp [hz, hz']
    _ = _ := by rw [← Filter.map_map, map_nhds_nonzero_deriv he he', he0]; rfl

private theorem map_pow_pair_expand (c : ℂ) (G : ℂ → ℂ) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Filter.map (fun z : ℂ ↦ (c + z ^ n, G z)) (𝓝 0) =
    Filter.map (fun z : ℂ ↦ (c + z ^ (k * n), G (z ^ k))) (𝓝 0) := by
  calc
    _ = Filter.map (fun z : ℂ ↦ (c + z ^ n, G z))
        (Filter.map (fun z : ℂ ↦ z ^ k) (𝓝 0)) := by rw [map_nhds_pow_zero hk]
    _ = _ := by
      rw [Filter.map_map]
      change Filter.map (fun z : ℂ ↦ (c + (z ^ k) ^ n, G (z ^ k))) (𝓝 0) = _
      simp only [pow_mul]

private theorem power_image_filters_eq_or_disjoint (c : ℂ) {G H : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (hH : AnalyticAt ℂ H 0) (hc : G 0 = H 0)
    {n : ℕ} (hn : 0 < n) :
    let F : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, G z)
    let K : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, H z)
    let l := Filter.map F (𝓝 0)
    let m := Filter.map K (𝓝 0)
    l = m ∨ Disjoint (l ⊓ 𝓟 ({(c, G 0)}ᶜ : Set (ℂ × ℂ)))
      (m ⊓ 𝓟 ({(c, G 0)}ᶜ : Set (ℂ × ℂ))) := by
  classical
  dsimp only
  let F : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, G z)
  let K : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, H z)
  let R := {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ)}
  have hroot (ζ : R) : (ζ : ℂ) ^ n = 1 :=
    (Polynomial.mem_nthRootsFinset hn 1).mp ζ.property
  have hzero (ζ : R) : (ζ : ℂ) ≠ 0 := by
    intro he
    have h := hroot ζ
    simp [he, zero_pow hn.ne'] at h
  have hGζ (ζ : R) : AnalyticAt ℂ (fun z ↦ G ((ζ : ℂ) * z)) 0 := by
    apply AnalyticAt.comp (f := fun z : ℂ ↦ (ζ : ℂ) * z) (g := G)
    · simpa using hG
    · exact analyticAt_const.mul analyticAt_id
  by_cases hEq : ∃ ζ : R, (fun z ↦ G ((ζ : ℂ) * z)) =ᶠ[𝓝 0] H
  · obtain ⟨ζ, hζ⟩ := hEq
    left
    have hMul : Filter.map (fun z : ℂ ↦ (ζ : ℂ) * z) (𝓝 0) = 𝓝 0 := by
      have hd : deriv (fun z : ℂ ↦ (ζ : ℂ) * z) 0 = ζ :=
        by simp
      have ha : AnalyticAt ℂ (fun z : ℂ ↦ (ζ : ℂ) * z) 0 :=
        analyticAt_const.mul analyticAt_id
      simpa using map_nhds_nonzero_deriv ha (hd.trans_ne (hzero ζ))
    change Filter.map F (𝓝 0) = Filter.map K (𝓝 0)
    calc
      _ = Filter.map (F ∘ fun z : ℂ ↦ (ζ : ℂ) * z) (𝓝 0) := by
        rw [← Filter.map_map, hMul]
      _ = _ := by
        apply Filter.map_congr
        filter_upwards [hζ] with z hz
        simp [F, K, mul_pow, hroot ζ, hz]
  · right
    have hNe (ζ : R) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G ((ζ : ℂ) * z) ≠ H z :=
      ((hGζ ζ).eventually_eq_or_eventually_ne hH).resolve_left (fun h ↦ hEq ⟨ζ, h⟩)
    let V : Set ℂ := {z | ∀ ζ : R, G ((ζ : ℂ) * z) ≠ H z}
    have hV : V ∈ 𝓝[≠] (0 : ℂ) := eventually_all.mpr hNe
    have hpre (A : ℂ → ℂ) (hA : A 0 = G 0) :
        (fun z : ℂ ↦ (c + z ^ n, A z)) ⁻¹' {(c, G 0)}ᶜ = ({0}ᶜ : Set ℂ) := by
      ext z
      by_cases hz : z = 0
      · simp [hz, zero_pow hn.ne', hA]
      · have hf : c + z ^ n ≠ c := by simpa using pow_ne_zero n hz
        simp [hz, hf]
    change Disjoint (Filter.map F (𝓝 0) ⊓ 𝓟 {(c, G 0)}ᶜ)
      (Filter.map K (𝓝 0) ⊓ 𝓟 {(c, G 0)}ᶜ)
    rw [← Filter.map_inf_principal_preimage, ← Filter.map_inf_principal_preimage,
      show F ⁻¹' {(c, G 0)}ᶜ = {0}ᶜ from hpre G rfl,
      show K ⁻¹' {(c, G 0)}ᶜ = {0}ᶜ from hpre H hc.symm]
    refine Filter.disjoint_iff.mpr ⟨_, Filter.image_mem_map self_mem_nhdsWithin,
      _, Filter.image_mem_map hV, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨s, _, rfl⟩ ⟨t, ht, he⟩
    have hpow : s ^ n = t ^ n := add_left_cancel (congrArg Prod.fst he.symm)
    obtain ⟨ζ, hζ, hst⟩ := exists_root_of_unity_mul hn hpow
    let i : R := ⟨ζ, (Polynomial.mem_nthRootsFinset hn 1).mpr hζ⟩
    exact ht i (by simpa only [i, ← hst] using congrArg Prod.snd he.symm)

/-- Local images of analytic parametrizations with a common center and nonconstant first
coordinates agree as image filters or separate on deleting the center. -/
theorem analytic_image_filters_eq_or_disjoint
    {f g h k : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hh : AnalyticAt ℂ h b) (hk : AnalyticAt ℂ k b)
    (hf' : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hh' : ¬ ∀ᶠ z in 𝓝 b, h z = h b)
    (hfst : f a = h b) (hsnd : g a = k b) :
    let l := Filter.map (fun z ↦ (f z, g z)) (𝓝 a)
    let m := Filter.map (fun z ↦ (h z, k z)) (𝓝 b)
    l = m ∨ Disjoint (l ⊓ 𝓟 ({(f a, g a)}ᶜ : Set (ℂ × ℂ)))
      (m ⊓ 𝓟 ({(f a, g a)}ᶜ : Set (ℂ × ℂ))) := by
  dsimp only
  obtain ⟨m, G, hm, hG, hG0, hmapG⟩ := exists_power_image_filter hf hg hf'
  obtain ⟨n, H, hn, hH, hH0, hmapH⟩ := exists_power_image_filter hh hk hh'
  rw [hmapG, hmapH, ← hfst, map_pow_pair_expand (f a) G m hn, map_pow_pair_expand (f a) H n hm,
    Nat.mul_comm m n]
  have hG' : AnalyticAt ℂ (fun z : ℂ ↦ G (z ^ n)) 0 := by
    apply AnalyticAt.comp (f := fun z : ℂ ↦ z ^ n)
    · simpa [zero_pow hn.ne'] using hG
    · exact analyticAt_id.pow n
  have hH' : AnalyticAt ℂ (fun z : ℂ ↦ H (z ^ m)) 0 := by
    apply AnalyticAt.comp (f := fun z : ℂ ↦ z ^ m)
    · simpa [zero_pow hm.ne'] using hH
    · exact analyticAt_id.pow m
  have hG₀ : G ((0 : ℂ) ^ n) = g a := by simpa [zero_pow hn.ne'] using hG0
  have hH₀ : H ((0 : ℂ) ^ m) = k b := by simpa [zero_pow hm.ne'] using hH0
  have hGH : G ((0 : ℂ) ^ n) = H ((0 : ℂ) ^ m) := hG₀.trans (hsnd.trans hH₀.symm)
  simpa only [hG₀] using power_image_filters_eq_or_disjoint (f a) hG' hH' hGH (Nat.mul_pos hn hm)

/-- An analytic germ invariant under all `n`-th roots of unity descends through
the map `z ↦ z ^ n`. Away from zero one uses the local analytic inverse of
the power map, and at zero one uses removability. -/
theorem exists_analytic_factor_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {n : ℕ} (hn : 0 < n)
    (hInv : ∀ ζ : ℂ, ζ ^ n = 1 → (fun z ↦ g (ζ * z)) =ᶠ[𝓝 0] g) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = g 0 ∧
      (fun z ↦ G (z ^ n)) =ᶠ[𝓝 0] g := by
  let R := {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ)}
  let root : ℂ → ℂ := fun w ↦ (IsAlgClosed.exists_pow_nat_eq w hn).choose
  have hRoot (w : ℂ) : root w ^ n = w := (IsAlgClosed.exists_pow_nat_eq w hn).choose_spec
  let G : ℂ → ℂ := g ∘ root
  have hSym : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ ζ : R, g ((ζ : ℂ) * z) = g z :=
    eventually_all.mpr fun ζ ↦ hInv ζ ((Polynomial.mem_nthRootsFinset hn 1).mp ζ.property)
  have hEq : (fun z ↦ G (z ^ n)) =ᶠ[𝓝 0] g := by
    filter_upwards [hSym] with z hz
    obtain ⟨ζ, hζ, hR⟩ := exists_root_of_unity_mul hn (hRoot (z ^ n))
    change g (root (z ^ n)) = g z
    rw [hR]
    exact hz ⟨ζ, (Polynomial.mem_nthRootsFinset hn 1).mpr hζ⟩
  have h0 : G 0 = g 0 := by simpa [zero_pow hn.ne'] using hEq.eq_of_nhds
  have hCont : ContinuousAt G 0 := by
    change Filter.map G (𝓝 0) ≤ 𝓝 (G 0)
    rw [h0, ← map_nhds_pow_zero hn, Filter.map_map,
      Filter.map_congr (show (G ∘ fun z : ℂ ↦ z ^ n) =ᶠ[𝓝 0] g from hEq)]
    exact hg.continuousAt
  have hLoc : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ g z ∧
      (fun t ↦ G (t ^ n)) =ᶠ[𝓝 z] g :=
    hg.eventually_analyticAt.and (Eventually.eventually_nhds hEq)
  let U : Set ℂ := {z | AnalyticAt ℂ g z ∧ (fun t ↦ G (t ^ n)) =ᶠ[𝓝 z] g}
  have hU : U ∈ 𝓝 0 := hLoc
  have hW : (fun z : ℂ ↦ z ^ n) '' U ∈ 𝓝 0 :=
    map_nhds_pow_zero hn ▸ Filter.image_mem_map hU
  refine ⟨G, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hCont,
    h0, hEq⟩
  have hP : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds hW, hP] with w hw hw0
  obtain ⟨z, hz, rfl⟩ := hw
  have hz0 : z ≠ 0 := by
    intro he
    exact hw0 (by simp [he, zero_pow hn.ne'])
  let p : ℂ → ℂ := fun t ↦ t ^ n
  have hp : AnalyticAt ℂ p z := analyticAt_id.pow _
  have hd : deriv p z ≠ 0 := by
    rw [(hasDerivAt_pow n z).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz0)
  let L := hp.hasStrictDerivAt.localInverse _ _ _ hd
  have hL : AnalyticAt ℂ L (z ^ n) := hp.analyticAt_localInverse hd
  have hLz : L (z ^ n) = z := EventuallyEq.eq_of_nhds (hp.hasStrictDerivAt.eventually_left_inverse hd)
  have hRight : ∀ᶠ y in 𝓝 (z ^ n), p (L y) = y :=
    hp.hasStrictDerivAt.eventually_right_inverse hd
  apply AnalyticAt.differentiableAt
  refine ((hLz.symm ▸ hz.1).comp hL).congr ?_
  have hLT : Tendsto L (𝓝 (z ^ n)) (𝓝 z) := by
    have ht := hL.continuousAt.tendsto
    rwa [hLz] at ht
  filter_upwards [hLT.eventually hz.2, hRight] with y hy hy'
  exact hy.symm.trans (congrArg G hy')

private theorem germ_eq_mul_pow {g : ℂ → ℂ} {ζ : ℂ}
    (hζ : (fun z ↦ g (ζ * z)) =ᶠ[𝓝 0] g) (m : ℕ) :
    (fun z ↦ g (ζ ^ m * z)) =ᶠ[𝓝 0] g := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hCont : ContinuousAt (fun z : ℂ ↦ ζ ^ m * z) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have hT : Tendsto (fun z : ℂ ↦ ζ ^ m * z) (𝓝 0) (𝓝 0) := by
      simpa using hCont.tendsto
    filter_upwards [hT.eventually hζ, ih] with z hz hz'
    simpa only [pow_succ', mul_assoc] using hz.trans hz'

private theorem exists_injOn_power_pair {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (c : ℂ)
    {n : ℕ} (hn : 0 < n)
    (hRigid : ∀ ζ : ℂ, ζ ^ n = 1 → ζ ≠ 1 →
      ¬ (fun z ↦ G (ζ * z)) =ᶠ[𝓝 0] G) :
    ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun z : ℂ ↦ (c + z ^ n, G z)) U := by
  let R := {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ)}
  have hNe (ζ : R) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (ζ : ℂ) ≠ 1 → G ((ζ : ℂ) * z) ≠ G z := by
    by_cases h₁ : (ζ : ℂ) = 1
    · simp [h₁]
    have hGζ : AnalyticAt ℂ (fun z ↦ G ((ζ : ℂ) * z)) 0 := by
      apply AnalyticAt.comp (f := fun z : ℂ ↦ (ζ : ℂ) * z) (g := G)
      · simpa using hG
      · exact analyticAt_const.mul analyticAt_id
    exact ((hGζ.eventually_eq_or_eventually_ne hG).resolve_left
      (hRigid ζ ((Polynomial.mem_nthRootsFinset hn 1).mp ζ.property) h₁)).mono fun _ h _ ↦ h
  let U : Set ℂ := {z | z ≠ 0 → ∀ ζ : R, (ζ : ℂ) ≠ 1 → G ((ζ : ℂ) * z) ≠ G z}
  have hU : U ∈ 𝓝 0 := eventually_nhdsWithin_iff.mp (eventually_all.mpr hNe)
  refine ⟨U, hU, ?_⟩
  intro s _ t ht he
  have hpow : s ^ n = t ^ n := add_left_cancel (congrArg Prod.fst he)
  obtain ⟨ζ, hζ, hst⟩ := exists_root_of_unity_mul hn hpow
  by_cases ht0 : t = 0
  · simp [ht0, hst]
  by_cases hζ1 : ζ = 1
  · simpa [hζ1] using hst
  let i : R := ⟨ζ, (Polynomial.mem_nthRootsFinset hn 1).mpr hζ⟩
  exact False.elim (ht ht0 i hζ1 (by simpa only [i, ← hst] using congrArg Prod.snd he))

/-- An analytic pair with nonconstant first coordinate has a locally injective
power parametrization of the same image germ. -/
theorem exists_injective_power_image_filter {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ (n : ℕ) (G : ℂ → ℂ) (U : Set ℂ), 0 < n ∧ AnalyticAt ℂ G 0 ∧ G 0 = g a ∧
      U ∈ 𝓝 0 ∧ Set.InjOn (fun z : ℂ ↦ (f a + z ^ n, G z)) U ∧
      Filter.map (fun z ↦ (f z, g z)) (𝓝 a) =
      Filter.map (fun z : ℂ ↦ (f a + z ^ n, G z)) (𝓝 0) := by
  classical
  let P (n : ℕ) : Prop := ∃ G : ℂ → ℂ, 0 < n ∧ AnalyticAt ℂ G 0 ∧ G 0 = g a ∧
    Filter.map (fun z ↦ (f z, g z)) (𝓝 a) =
    Filter.map (fun z : ℂ ↦ (f a + z ^ n, G z)) (𝓝 0)
  have hex : ∃ n, P n := exists_power_image_filter hf hg hnc
  let n := Nat.find hex
  obtain ⟨G, hn, hG, hG0, hMap⟩ : P n := Nat.find_spec hex
  have hRigid (ζ : ℂ) (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1)
      (hζ : (fun z ↦ G (ζ * z)) =ᶠ[𝓝 0] G) : False := by
    let k := orderOf ζ
    have hk : 0 < k := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζn⟩).orderOf_pos
    have hk1 : 1 < k := lt_of_le_of_ne hk (Ne.symm (mt orderOf_eq_one_iff.mp hζ1))
    obtain ⟨l, hkl⟩ : k ∣ n := orderOf_dvd_of_pow_eq_one hζn
    have hl : 0 < l := by
      by_contra h
      simp [hkl, Nat.eq_zero_of_not_pos h] at hn
    have hlt : l < n := by
      rw [hkl]
      nlinarith
    have hK (ξ : ℂ) (hξ : ξ ^ k = 1) : (fun z ↦ G (ξ * z)) =ᶠ[𝓝 0] G := by
      let : NeZero k := ⟨hk.ne'⟩
      obtain ⟨m, _, rfl⟩ := (IsPrimitiveRoot.orderOf ζ).eq_pow_of_pow_eq_one hξ
      exact germ_eq_mul_pow hζ m
    obtain ⟨H, hH, hH0, hEq⟩ := exists_analytic_factor_pow hG hk hK
    apply Nat.find_min hex hlt
    refine ⟨H, hl, hH, hH0.trans hG0, ?_⟩
    rw [map_pow_pair_expand (f a) H l hk, ← hkl, hMap]
    exact Filter.map_congr (hEq.mono fun z hz ↦ by simp [hz])
  obtain ⟨U, hU, hInj⟩ := exists_injOn_power_pair hG (f a) hn hRigid
  exact ⟨n, G, U, hn, hG, hG0, hU, hInj, hMap⟩

private theorem analyticAt_of_power_eq {f L : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f a) (hL : ContinuousAt L a) (hL0 : L a ≠ 0) (hn : 0 < n)
    (hEq : (fun z ↦ L z ^ n) =ᶠ[𝓝 a] f) : AnalyticAt ℂ L a := by
  let p : ℂ → ℂ := fun z ↦ z ^ n
  have hp : AnalyticAt ℂ p (L a) := analyticAt_id.pow n
  have hd : deriv p (L a) ≠ 0 := by
    rw [(hasDerivAt_pow n (L a)).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hL0)
  let R := hp.hasStrictDerivAt.localInverse _ _ _ hd
  have hEq₀ : p (L a) = f a := hEq.eq_of_nhds
  have hR : AnalyticAt ℂ R (f a) := hEq₀ ▸ hp.analyticAt_localInverse hd
  have hLeft : ∀ᶠ z in 𝓝 (L a), R (p z) = z :=
    hp.hasStrictDerivAt.eventually_left_inverse hd
  apply (hR.comp hf).congr
  filter_upwards [hEq, hL.tendsto.eventually hLeft] with z hz hz'
  change R (f z) = L z
  rw [← hz]
  exact hz'

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/Schoenflies/InitialPair.lean
private theorem continuousOn_invFunOn_compact {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  classical
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨f '' (F ∩ s), (hs.inter_left hF).image_of_continuousOn (hf.mono inter_subset_right)
    |>.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxF, hxs⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hinj.leftInvOn_invFunOn hxs]; exact hxF, ⟨x, hxs, rfl⟩⟩

/-- An analytic pair whose image germ lies in a locally injective power
parametrization has a holomorphic lift through that parametrization. -/
theorem exists_analytic_lift_of_image_filter_le {f g G : ℂ → ℂ} {a c : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (hG : AnalyticAt ℂ G 0)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hc : f a = c) (hcenter : g a = G 0)
    {n : ℕ} (hn : 0 < n) {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (hinj : Set.InjOn (fun z : ℂ ↦ (c + z ^ n, G z)) U)
    (himg : Filter.map (fun z ↦ (f z, g z)) (𝓝 a) ≤
      Filter.map (fun z : ℂ ↦ (c + z ^ n, G z)) (𝓝 0)) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L a ∧ L a = 0 ∧
      (fun z ↦ (c + L z ^ n, G (L z))) =ᶠ[𝓝 a] (fun z ↦ (f z, g z)) := by
  classical
  let p : ℂ → ℂ × ℂ := fun z ↦ (f z, g z)
  let q : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, G z)
  have hNear₀ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U ∧ AnalyticAt ℂ G z :=
    Eventually.and hU hG.eventually_analyticAt
  obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hNear₀
  let D := Metric.closedBall (0 : ℂ) r
  have hD₀ : 0 ∈ D := Metric.mem_closedBall_self hr.le
  have hDinj : InjOn q D := hinj.mono (fun _ hz ↦ (hD hz).1)
  have hDcont : ContinuousOn q D :=
    (continuous_const.add (continuous_id.pow n)).continuousOn.prodMk (fun z hz ↦
      (hD hz).2.continuousAt.continuousWithinAt)
  let I := Function.invFunOn q D
  let L := I ∘ p
  have hInv : ContinuousOn I (q '' D) :=
    continuousOn_invFunOn_compact (isCompact_closedBall _ _) hDcont hDinj
  have hEvt : ∀ᶠ z in 𝓝 a, p z ∈ q '' D :=
    himg (Filter.image_mem_map (Metric.closedBall_mem_nhds _ hr))
  have hEq : (q ∘ L) =ᶠ[𝓝 a] p :=
    hEvt.mono fun _ hz ↦ (surjOn_image q D).rightInvOn_invFunOn hz
  have h0 : L a = 0 := by
    have hPa : p a = q 0 := by simp [p, q, hc, hcenter, zero_pow hn.ne']
    exact (congrArg I hPa).trans (hDinj.leftInvOn_invFunOn hD₀)
  have hCont (z : ℂ) (hfz : AnalyticAt ℂ f z) (hgz : AnalyticAt ℂ g z)
      (hz : ∀ᶠ y in 𝓝 z, p y ∈ q '' D) : ContinuousAt L z :=
    (hInv _ hz.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(hfz.continuousAt.prodMk hgz.continuousAt).tendsto, hz⟩)
  refine ⟨L, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ (hCont a hf hg hEvt), h0, hEq⟩
  have hNe := (hf.eventually_eq_or_eventually_ne (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ f a) a))
    |>.resolve_left hnc
  have hNear : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      (∀ᶠ y in 𝓝 z, p y ∈ q '' D) ∧ (q ∘ L) =ᶠ[𝓝 z] p :=
    hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
      ((Eventually.eventually_nhds hEvt).and (Eventually.eventually_nhds hEq)))
  filter_upwards [nhdsWithin_le_nhds hNear, hNe] with z hz hz'
  have hPow : (fun y ↦ L y ^ n) =ᶠ[𝓝 z] (fun y ↦ f y - c) := by
    filter_upwards [hz.2.2.2] with y hy
    exact eq_sub_of_add_eq' (congrArg Prod.fst hy)
  have hLz : L z ≠ 0 := by
    intro h
    have he := hPow.eq_of_nhds
    rw [h, zero_pow hn.ne'] at he
    exact hz' ((sub_eq_zero.mp he.symm).trans hc.symm)
  exact (analyticAt_of_power_eq (hz.1.sub analyticAt_const)
    (hCont z hz.1 hz.2.1 hz.2.2.1) hLz hn hPow).differentiableAt

private theorem eventually_map_nhds_eq_of_analyticAt_nonconstant {L : ℂ → ℂ} {a : ℂ}
    (hL : AnalyticAt ℂ L a) (hnc : ¬ ∀ᶠ z in 𝓝 a, L z = L a) :
    ∀ᶠ z in 𝓝 a, Filter.map L (𝓝 z) = 𝓝 (L z) := by
  obtain ⟨r, hr, hA⟩ := Metric.eventually_nhds_iff.mp hL.eventually_analyticAt
  have hb : AnalyticOnNhd ℂ L (Metric.ball a r) := fun z hz ↦ hA (Metric.mem_ball.mp hz)
  filter_upwards [Metric.ball_mem_nhds a hr] with z hz
  apply map_nhds_analyticAt (hb z hz)
  intro h
  have he := hb.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ : ℂ ↦ L z) (fun _ _ ↦ analyticAt_const) (convex_ball a r).isPreconnected hz h
  apply hnc
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  exact (he ht).trans (he (Metric.mem_ball_self hr)).symm

private theorem eventually_factor_germ {f g G L : ℂ → ℂ} {a c : ℂ} {n : ℕ}
    (hL : AnalyticAt ℂ L a) (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (hEq : (fun z ↦ (c + L z ^ n, G (L z))) =ᶠ[𝓝 a] (fun z ↦ (f z, g z))) :
    let q : ℂ → ℂ × ℂ := fun z ↦ (c + z ^ n, G z)
    let p : ℂ → ℂ × ℂ := fun z ↦ (f z, g z)
    ∀ᶠ z in 𝓝 a, (p z, Filter.map p (𝓝 z)) = (q (L z), Filter.map q (𝓝 (L z))) := by
  dsimp only
  have hLnc : ¬ ∀ᶠ z in 𝓝 a, L z = L a := by
    intro h
    apply hnc
    have hFa := congrArg Prod.fst hEq.eq_of_nhds
    filter_upwards [hEq, h] with z hz hz'
    exact (congrArg Prod.fst hz).symm.trans (by simpa only [hz'] using hFa)
  filter_upwards [Eventually.eventually_nhds hEq,
    eventually_map_nhds_eq_of_analyticAt_nonconstant hL hLnc] with z hz hM
  refine Prod.ext (EventuallyEq.eq_of_nhds hz).symm ?_
  calc
    _ = Filter.map ((fun t : ℂ ↦ (c + t ^ n, G t)) ∘ L) (𝓝 z) :=
      Filter.map_congr (EventuallyEq.symm hz)
    _ = _ := by rw [← Filter.map_map, hM]

/-- When two analytic parametrizations define the same local image, points of
one branch close to the common center are represented arbitrarily close to the
other parametrization's center with the same image germ at those points. -/
theorem eventually_parameter_lift_of_image_filters_eq
    {f g h k : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hh : AnalyticAt ℂ h b) (hk : AnalyticAt ℂ k b)
    (hf' : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hh' : ¬ ∀ᶠ z in 𝓝 b, h z = h b)
    (hfst : f a = h b) (hsnd : g a = k b)
    (hMap : Filter.map (fun z ↦ (f z, g z)) (𝓝 a) =
      Filter.map (fun z ↦ (h z, k z)) (𝓝 b)) {V : Set ℂ} (hV : V ∈ 𝓝 a) :
    ∀ᶠ z in 𝓝 b, ∃ t ∈ V, (f t, g t) = (h z, k z) ∧
      Filter.map (fun w ↦ (f w, g w)) (𝓝 t) = Filter.map (fun w ↦ (h w, k w)) (𝓝 z) := by
  obtain ⟨n, G, U, hn, hG, hG0, hU, hInj, hP⟩ := exists_injective_power_image_filter hf hg hf'
  have hQ := hMap.symm.trans hP
  obtain ⟨L, hL, hL₀, hLEq⟩ :=
    exists_analytic_lift_of_image_filter_le hf hg hG hf' rfl hG0.symm hn hU hInj hP.le
  obtain ⟨K, hK, hK₀, hKEq⟩ :=
    exists_analytic_lift_of_image_filter_le hh hk hG hh' hfst.symm
      (hsnd.symm.trans hG0.symm) hn hU hInj hQ.le
  have hLnc : ¬ ∀ᶠ z in 𝓝 a, L z = L a := by
    intro h
    apply hf'
    have hFa := congrArg Prod.fst hLEq.eq_of_nhds
    filter_upwards [hLEq, h] with z hz hz'
    exact (congrArg Prod.fst hz).symm.trans (by simpa only [hz'] using hFa)
  have hLmap : Filter.map L (𝓝 a) = 𝓝 0 := by
    rw [map_nhds_analyticAt hL hLnc, hL₀]
  let W : Set ℂ := {t ∈ V | ((f t, g t), Filter.map (fun w ↦ (f w, g w)) (𝓝 t)) =
    ((f a + L t ^ n, G (L t)), Filter.map (fun w : ℂ ↦ (f a + w ^ n, G w)) (𝓝 (L t)))}
  have hW : W ∈ 𝓝 a := Eventually.and hV (eventually_factor_germ hL hf' hLEq)
  have hWimg : L '' W ∈ 𝓝 0 := hLmap ▸ Filter.image_mem_map hW
  have hKT : Tendsto K (𝓝 b) (𝓝 0) := by
    have ht := hK.continuousAt.tendsto
    rwa [hK₀] at ht
  filter_upwards [hKT.eventually hWimg, eventually_factor_germ hK hh' hKEq] with z hz hz'
  obtain ⟨t, ht, hEq⟩ := hz
  change t ∈ V ∧ _ at ht
  have hSame : ((f t, g t), Filter.map (fun w ↦ (f w, g w)) (𝓝 t)) =
      ((h z, k z), Filter.map (fun w ↦ (h w, k w)) (𝓝 z)) := by
    rw [ht.2, hEq]
    exact hz'.symm
  exact ⟨t, ht.1, congrArg Prod.fst hSame, congrArg Prod.snd hSame⟩

end AnalyticImageGerms

section ForwardSaturation

open Function Set Topology TopologicalSpace

section ForwardImageGerms

variable {D Y : Type*} [TopologicalSpace D]

/-- A point of the forward saturation records its ambient value together with
the filter of local images of neighborhoods under a stage parametrization. -/
def ForwardImageGerm (Φ : ℕ → D → Y) :=
  {p : Y × Filter Y // ∃ n a, (Φ n a, Filter.map (Φ n) (𝓝 a)) = p}

namespace ForwardImageGerm

variable (Φ : ℕ → D → Y)

/-- The germ represented by a stage and a parameter on that stage. -/
def stage (n : ℕ) (a : D) : ForwardImageGerm Φ :=
  ⟨(Φ n a, Filter.map (Φ n) (𝓝 a)), n, a, rfl⟩

/-- The ambient value of an image germ. -/
def center (x : ForwardImageGerm Φ) : Y := x.1.1

/-- A local image with its center deleted. -/
def punctured (x : ForwardImageGerm Φ) : Filter Y := x.1.2 ⊓ 𝓟 {center Φ x}ᶜ

theorem stage_jointly_surjective (x : ForwardImageGerm Φ) :
    ∃ n a, stage Φ n a = x := by
  obtain ⟨n, a, h⟩ := x.2
  exact ⟨n, a, Subtype.ext h⟩

/-- The final topology for all the stage parametrizations. -/
instance : TopologicalSpace (ForwardImageGerm Φ) :=
  ⨆ n, TopologicalSpace.coinduced (stage Φ n) ‹TopologicalSpace D›

theorem isOpen_iff {s : Set (ForwardImageGerm Φ)} :
    IsOpen s ↔ ∀ n, IsOpen (stage Φ n ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : ForwardImageGerm Φ → Z} :
    Continuous f ↔ ∀ n, Continuous (f ∘ stage Φ n) := by
  change Continuous[⨆ n, TopologicalSpace.coinduced (stage Φ n) ‹TopologicalSpace D›, _] f ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

theorem continuous_stage (n : ℕ) : Continuous (stage Φ n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

theorem continuous_center [TopologicalSpace Y] (hΦ : ∀ n, Continuous (Φ n)) :
    Continuous (center Φ) := (continuous_iff Φ).mpr hΦ

/-- Compatibility of nearby representatives makes the stage parametrizations
open in the final topology. -/
theorem isOpenMap_stage
    (hLift : ∀ ⦃m n a b⦄, stage Φ m a = stage Φ n b →
      ∀ V ∈ 𝓝 a, ∀ᶠ z in 𝓝 b, ∃ t ∈ V, stage Φ m t = stage Φ n z)
    (m : ℕ) : IsOpenMap (stage Φ m) := by
  intro V hV
  apply (isOpen_iff Φ).mpr
  intro n
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  obtain ⟨a, ha, hEq⟩ := hb
  exact hLift hEq V (hV.mem_nhds ha)

theorem connectedSpace_of_stage_intersections [ConnectedSpace D]
    (hMeet : ∀ n, (range (stage Φ n) ∩ range (stage Φ (n + 1))).Nonempty) :
    ConnectedSpace (ForwardImageGerm Φ) := by
  have hConnected := IsConnected.iUnion_of_chain
    (fun n ↦ isConnected_range (continuous_stage Φ n)) hMeet
  rw [show (⋃ n, range (stage Φ n)) = univ from
    eq_univ_of_forall fun x ↦ by
      obtain ⟨n, a, h⟩ := stage_jointly_surjective Φ x
      exact mem_iUnion.mpr ⟨n, a, h⟩] at hConnected
  exact connectedSpace_iff_univ.mpr hConnected

/-- Application of the ambient map to centers and filters advances by one
stage. -/
def advance (T : Y → Y) (hΦ : ∀ n, Φ (n + 1) = T ∘ Φ n)
    (x : ForwardImageGerm Φ) : ForwardImageGerm Φ :=
  ⟨(T (center Φ x), Filter.map T x.1.2), by
    obtain ⟨n, a, rfl⟩ := stage_jointly_surjective Φ x
    refine ⟨n + 1, a, ?_⟩
    rw [hΦ, ← Filter.map_map]
    rfl⟩

theorem advance_stage (T : Y → Y) (hΦ : ∀ n, Φ (n + 1) = T ∘ Φ n) (n : ℕ) (a : D) :
    advance Φ T hΦ (stage Φ n a) = stage Φ (n + 1) a := by
  apply Subtype.ext
  change (T (Φ n a), Filter.map T (Filter.map (Φ n) (𝓝 a))) =
    (Φ (n + 1) a, Filter.map (Φ (n + 1)) (𝓝 a))
  rw [hΦ, Filter.map_map]
  rfl

theorem continuous_advance (T : Y → Y) (hΦ : ∀ n, Φ (n + 1) = T ∘ Φ n) :
    Continuous (advance Φ T hΦ) := by
  refine (continuous_iff Φ).mpr fun n ↦ ?_
  simpa only [Function.comp_def, advance_stage] using continuous_stage Φ (n + 1)

theorem t2Space_of_separated_branches [TopologicalSpace Y] [T2Space Y]
    (hΦ : ∀ n, Continuous (Φ n)) (hOpen : ∀ n, IsOpenMap (stage Φ n))
    (hIsol : ∀ n a, ∀ᶠ z in 𝓝 a, Φ n z = Φ n a → z = a)
    (hSep : ∀ ⦃x y : ForwardImageGerm Φ⦄, x ≠ y → center Φ x = center Φ y →
      Disjoint (punctured Φ x) (punctured Φ y)) : T2Space (ForwardImageGerm Φ) := by
  refine t2Space_iff_disjoint_nhds.mpr fun x y hne ↦ ?_
  by_cases hCenter : center Φ x = center Φ y
  · obtain ⟨m, a, rfl⟩ := stage_jointly_surjective Φ x
    obtain ⟨n, b, rfl⟩ := stage_jointly_surjective Φ y
    obtain ⟨S, hS, R, hR, hDis⟩ := Filter.disjoint_iff.mp (hSep hne hCenter)
    have hmem (j : ℕ) (c : D) {E : Set Y} (hE : E ∈ punctured Φ (stage Φ j c)) :
        ∀ᶠ z in 𝓝 c, Φ j z ≠ Φ j c → Φ j z ∈ E := by
      change E ∈ Filter.map (Φ j) (𝓝 c) ⊓ 𝓟 ({Φ j c}ᶜ : Set Y) at hE
      filter_upwards [Filter.mem_map'.mp (Filter.mem_inf_principal.mp hE)] with z hz hne
      exact hz (by simpa using hne)
    have hs := hmem m a hS
    have ht := hmem n b hR
    let V : Set D := {z | (Φ m z = Φ m a → z = a) ∧ (Φ m z ≠ Φ m a → Φ m z ∈ S)}
    let W : Set D := {z | (Φ n z = Φ n b → z = b) ∧ (Φ n z ≠ Φ n b → Φ n z ∈ R)}
    have hV : V ∈ 𝓝 a := (hIsol m a).and hs
    have hW : W ∈ 𝓝 b := (hIsol n b).and ht
    refine Filter.disjoint_iff.mpr ⟨stage Φ m '' V, (hOpen m).image_mem_nhds hV,
      stage Φ n '' W, (hOpen n).image_mem_nhds hW, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨t, htV, rfl⟩ ⟨u, huW, he⟩
    have he' : Φ n u = Φ m t := congrArg (center Φ) he
    by_cases hta : Φ m t = Φ m a
    · have hub : Φ n u = Φ n b := he'.trans (hta.trans hCenter)
      exact hne (htV.1 hta ▸ huW.1 hub ▸ he.symm)
    · have hub : Φ n u ≠ Φ n b := fun h ↦ hta (he'.symm.trans (h.trans hCenter.symm))
      exact Set.disjoint_left.mp hDis (htV.2 hta) (he' ▸ huW.2 hub)
  · have hc := continuous_center Φ hΦ
    obtain ⟨S, hS, R, hR, hDis⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hCenter)
    exact Filter.disjoint_iff.mpr ⟨_, hc.continuousAt (x := x) hS,
      _, hc.continuousAt (x := y) hR, hDis.preimage (center Φ)⟩

theorem finite_fiber_advance [TopologicalSpace Y] [T2Space Y]
    {T : Y → Y} {N : ℕ} (hN : ∀ y : Y, (T ⁻¹' {y}).encard ≤ (↑N : ℕ∞))
    (hΦ : ∀ n, Φ (n + 1) = T ∘ Φ n) (hC : ∀ n, Continuous (Φ n))
    (hSep : ∀ ⦃x y : ForwardImageGerm Φ⦄, x ≠ y → center Φ x = center Φ y →
      Disjoint (punctured Φ x) (punctured Φ y))
    (w : ForwardImageGerm Φ) (hw : (punctured Φ w).NeBot) :
    ((advance Φ T hΦ) ⁻¹' {w}).Finite := by
  let Y₀ := ((advance Φ T hΦ) ⁻¹' {w})
  have hEq (x : Y₀) : advance Φ T hΦ x.val = w := x.property
  have hLim (x : Y₀) : x.val.val.2 ≤ 𝓝 (center Φ x.val) := by
    obtain ⟨n, a, ha⟩ := stage_jointly_surjective Φ x.val
    rw [← ha]
    exact (hC n).continuousAt
  have hP (x : Y₀) : T (center Φ x.val) = center Φ w := congrArg (center Φ) (hEq x)
  have hMap (x : Y₀) : Filter.map T x.val.val.2 = w.val.2 :=
    congrArg (fun x : ForwardImageGerm Φ ↦ x.val.2) (hEq x)
  have : Finite Y₀ := finite_of_punctured_image_filter_fiber hN hw hLim hP hMap
    (fun _ _ hne he ↦ hSep (Subtype.val_injective.ne hne) he)
  exact Set.toFinite _

end ForwardImageGerm

end ForwardImageGerms

section AnalyticStageCoordinates

open Set Function Topology

variable {Y : Type*} [TopologicalSpace Y]

private theorem map_chart_symm_of_mem {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph Y E) {F : Filter Y} (hF : e.source ∈ F) :
    Filter.map e.symm (Filter.map e F) = F := by
  rw [Filter.map_map]
  have he : e.symm ∘ e =ᶠ[F] id := Filter.Eventually.mono hF fun x hx ↦ e.left_inv hx
  rw [Filter.map_congr he, Filter.map_id]

private theorem map_chart_puncture {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph Y E) {F : Filter Y} {w : Y}
    (hw : w ∈ e.source) (hF : e.source ∈ F) :
    Filter.map e (F ⊓ 𝓟 ({w}ᶜ : Set Y)) =
      Filter.map e F ⊓ 𝓟 ({e w}ᶜ : Set E) := by
  rw [← Filter.map_inf_principal_preimage]
  congr 1
  apply Filter.ext
  intro S
  rw [Filter.mem_inf_principal, Filter.mem_inf_principal]
  apply Filter.eventually_congr
  filter_upwards [hF] with z hz
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff,
    e.injOn.eq_iff hz hw]

variable {V : Set ℂ} (hV : IsOpen V) (Ψ : ℕ → ℂ → Y)

private abbrev restrictStages (V : Set ℂ) (Ψ : ℕ → ℂ → Y) : ℕ → V → Y :=
  fun n z ↦ Ψ n z

/-- Local ambient coordinates for stage germs with nonconstant first projection. -/
def AnalyticStageFamily (V : Set ℂ) (Ψ : ℕ → ℂ → Y) : Prop :=
  (∀ (n : ℕ) (a : ℂ), a ∈ V → ContinuousAt (Ψ n) a) ∧
  ∀ w : Y, ∃ e : OpenPartialHomeomorph Y (ℂ × ℂ), w ∈ e.source ∧
    ∀ n a, a ∈ V → Ψ n a ∈ e.source →
      AnalyticAt ℂ (fun z ↦ (e (Ψ n z)).1) a ∧
      AnalyticAt ℂ (fun z ↦ (e (Ψ n z)).2) a ∧
      ¬ ∀ᶠ z in 𝓝 a, (e (Ψ n z)).1 = (e (Ψ n a)).1

omit [TopologicalSpace Y] in
include hV in
private theorem map_stage_nhds (n : ℕ) (a : V) :
    Filter.map ((restrictStages V Ψ) n) (𝓝 a) = Filter.map (Ψ n) (𝓝 (a : ℂ)) := by
  change Filter.map ((Ψ n) ∘ Subtype.val) (𝓝 a) = _
  rw [← Filter.map_map, hV.isOpenEmbedding_subtypeVal.map_nhds_eq]

omit [TopologicalSpace Y] in
include hV in
private theorem stage_eq_iff (m n : ℕ) (a b : V) :
    ForwardImageGerm.stage (restrictStages V Ψ) m a = ForwardImageGerm.stage (restrictStages V Ψ) n b ↔
      Ψ m a = Ψ n b ∧ Filter.map (Ψ m) (𝓝 (a : ℂ)) = Filter.map (Ψ n) (𝓝 (b : ℂ)) := by
  calc
    _ ↔ (ForwardImageGerm.stage (restrictStages V Ψ) m a).val = (ForwardImageGerm.stage (restrictStages V Ψ) n b).val :=
      ⟨congrArg Subtype.val, Subtype.ext⟩
    _ ↔ _ := by
      change (Ψ m a, Filter.map ((restrictStages V Ψ) m) (𝓝 a)) = (Ψ n b, Filter.map ((restrictStages V Ψ) n) (𝓝 b)) ↔ _
      rw [Prod.ext_iff, map_stage_nhds hV Ψ, map_stage_nhds hV Ψ]

theorem AnalyticStageFamily.continuous_stage_maps (hA : AnalyticStageFamily V Ψ) (n : ℕ) :
    Continuous ((restrictStages V Ψ) n) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (hA.1 n a a.property).comp continuous_subtype_val.continuousAt

include hV in
theorem AnalyticStageFamily.isOpenMap_stage (hA : AnalyticStageFamily V Ψ) (m : ℕ) :
    IsOpenMap (ForwardImageGerm.stage (restrictStages V Ψ) m) := by
  apply ForwardImageGerm.isOpenMap_stage (restrictStages V Ψ)
  intro i j a b hEq U hU
  obtain ⟨he, hM⟩ := (stage_eq_iff hV Ψ i j a b).mp hEq
  obtain ⟨e, ha, hE⟩ := hA.2 (Ψ i a)
  have hb : Ψ j b ∈ e.source := he ▸ ha
  obtain ⟨hf, hg, hf'⟩ := hE i a a.property ha
  obtain ⟨hh, hk, hh'⟩ := hE j b b.property hb
  have he' := congrArg (fun w ↦ e w) he
  have hM' := congrArg (Filter.map e) hM
  rw [Filter.map_map, Filter.map_map] at hM'
  let W : Set ℂ := Subtype.val '' U ∩ (Ψ i) ⁻¹' e.source
  have hW : W ∈ 𝓝 (a : ℂ) := by
    refine inter_mem ?_ ((hA.1 i a a.property).eventually_mem (e.open_source.mem_nhds ha))
    exact hV.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hU
  have hLift := eventually_parameter_lift_of_image_filters_eq hf hg hh hk hf' hh'
    (congrArg Prod.fst he') (congrArg Prod.snd he') hM' hW
  have hB : ∀ᶠ z in 𝓝 (b : ℂ), Ψ j z ∈ e.source :=
    (hA.1 j b b.property).eventually_mem (e.open_source.mem_nhds hb)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hLift,
    continuous_subtype_val.continuousAt.eventually hB] with z hz hz'
  obtain ⟨_, ⟨⟨t, htU, rfl⟩, ht⟩, hVal, hS⟩ := hz
  refine ⟨t, htU, (stage_eq_iff hV Ψ i j t z).mpr ⟨e.injOn ht hz' hVal, ?_⟩⟩
  have hSource (n : ℕ) (u : V) (hu : Ψ n u ∈ e.source) :
      e.source ∈ Filter.map (Ψ n) (𝓝 (u : ℂ)) :=
    (hA.1 n u u.property).eventually_mem (e.open_source.mem_nhds hu)
  have hF := congrArg (Filter.map e.symm) hS
  change Filter.map e.symm (Filter.map (e ∘ Ψ i) (𝓝 (t : ℂ))) =
    Filter.map e.symm (Filter.map (e ∘ Ψ j) (𝓝 (z : ℂ))) at hF
  rw [← Filter.map_map, ← Filter.map_map,
    map_chart_symm_of_mem e (hSource i t ht), map_chart_symm_of_mem e (hSource j z hz')] at hF
  exact hF

private theorem AnalyticStageFamily.eventually_ne_center (hA : AnalyticStageFamily V Ψ)
    (n : ℕ) (a : V) : ∀ᶠ z in 𝓝[≠] (a : ℂ), Ψ n z ≠ Ψ n a := by
  obtain ⟨e, ha, hE⟩ := hA.2 (Ψ n a)
  obtain ⟨hf, _, hf'⟩ := hE n a a.property ha
  refine ((hf.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hf').mono ?_
  exact fun _ hne he ↦ hne (congrArg (fun w ↦ (e w).1) he)

theorem AnalyticStageFamily.isolated_center (hA : AnalyticStageFamily V Ψ) (n : ℕ) (a : V) :
    ∀ᶠ z in 𝓝 a, (restrictStages V Ψ) n z = (restrictStages V Ψ) n a → z = a := by
  have hEvt := eventually_nhdsWithin_iff.mp (hA.eventually_ne_center Ψ n a)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hEvt] with z hz he
  exact Subtype.ext (by_contra fun hne ↦ hz hne he)

include hV in
theorem AnalyticStageFamily.punctured_neBot (hA : AnalyticStageFamily V Ψ)
    (x : ForwardImageGerm (restrictStages V Ψ)) : (ForwardImageGerm.punctured (restrictStages V Ψ) x).NeBot := by
  obtain ⟨n, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective (restrictStages V Ψ) x
  change (Filter.map ((restrictStages V Ψ) n) (𝓝 a) ⊓ 𝓟 ({Ψ n a}ᶜ : Set Y)).NeBot
  rw [map_stage_nhds hV Ψ]
  have hEvt := hA.eventually_ne_center Ψ n a
  have hle : Filter.map (Ψ n) (𝓝[≠] (a : ℂ)) ≤
      Filter.map (Ψ n) (𝓝 (a : ℂ)) ⊓ 𝓟 ({Ψ n a}ᶜ : Set Y) :=
    le_inf (Filter.map_mono nhdsWithin_le_nhds) (Filter.le_principal_iff.mpr hEvt)
  exact (show (Filter.map (Ψ n) (𝓝[≠] (a : ℂ))).NeBot from inferInstance).mono hle

include hV in
theorem AnalyticStageFamily.disjoint_punctured (hA : AnalyticStageFamily V Ψ)
    {x y : ForwardImageGerm (restrictStages V Ψ)} (hne : x ≠ y)
    (hCenter : ForwardImageGerm.center (restrictStages V Ψ) x = ForwardImageGerm.center (restrictStages V Ψ) y) :
    Disjoint (ForwardImageGerm.punctured (restrictStages V Ψ) x) (ForwardImageGerm.punctured (restrictStages V Ψ) y) := by
  obtain ⟨i, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective (restrictStages V Ψ) x
  obtain ⟨j, b, rfl⟩ := ForwardImageGerm.stage_jointly_surjective (restrictStages V Ψ) y
  change Ψ i a = Ψ j b at hCenter
  obtain ⟨e, ha, hE⟩ := hA.2 (Ψ i a)
  have hb : Ψ j b ∈ e.source := hCenter ▸ ha
  obtain ⟨hf, hg, hf'⟩ := hE i a a.property ha
  obtain ⟨hh, hk, hh'⟩ := hE j b b.property hb
  have he := congrArg (fun w ↦ e w) hCenter
  have hSource (n : ℕ) (u : V) (hu : Ψ n u ∈ e.source) :
      e.source ∈ Filter.map (Ψ n) (𝓝 (u : ℂ)) :=
    (hA.1 n u u.property).eventually_mem (e.open_source.mem_nhds hu)
  obtain hMap | hDis := analytic_image_filters_eq_or_disjoint hf hg hh hk hf' hh'
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  · exfalso
    apply hne
    refine (stage_eq_iff hV Ψ i j a b).mpr ⟨hCenter, ?_⟩
    have hF := congrArg (Filter.map e.symm) hMap
    change Filter.map e.symm (Filter.map (e ∘ Ψ i) (𝓝 (a : ℂ))) =
      Filter.map e.symm (Filter.map (e ∘ Ψ j) (𝓝 (b : ℂ))) at hF
    rw [← Filter.map_map, ← Filter.map_map,
      map_chart_symm_of_mem e (hSource i a ha), map_chart_symm_of_mem e (hSource j b hb)] at hF
    exact hF
  · apply Filter.disjoint_of_map (f := e)
    change Disjoint (Filter.map e (Filter.map ((restrictStages V Ψ) i) (𝓝 a) ⊓ 𝓟 ({Ψ i a}ᶜ : Set Y)))
      (Filter.map e (Filter.map ((restrictStages V Ψ) j) (𝓝 b) ⊓ 𝓟 ({Ψ j b}ᶜ : Set Y)))
    rw [map_stage_nhds hV Ψ i a, map_stage_nhds hV Ψ j b,
      map_chart_puncture e ha (hSource i a ha), map_chart_puncture e hb (hSource j b hb),
      Filter.map_map, Filter.map_map, ← he]
    exact hDis

include hV in
theorem AnalyticStageFamily.t2Space [T2Space Y] (hA : AnalyticStageFamily V Ψ) :
    T2Space (ForwardImageGerm (restrictStages V Ψ)) :=
  ForwardImageGerm.t2Space_of_separated_branches (restrictStages V Ψ) (hA.continuous_stage_maps Ψ)
    (hA.isOpenMap_stage hV Ψ) (hA.isolated_center Ψ) (fun _ _ ↦ hA.disjoint_punctured hV Ψ)

include hV in
/-- A stage germ has an open normalization chart in any available analytic
ambient chart. Its first projection in those coordinates is a power. -/
theorem AnalyticStageFamily.exists_normalization_chart_in (hA : AnalyticStageFamily V Ψ)
    (j : ℕ) (a : V) (e : OpenPartialHomeomorph Y (ℂ × ℂ)) (ha : Ψ j a ∈ e.source)
    (hLocal : AnalyticAt ℂ (fun z ↦ (e (Ψ j z)).1) (a : ℂ) ∧
      AnalyticAt ℂ (fun z ↦ (e (Ψ j z)).2) (a : ℂ) ∧
      ¬ ∀ᶠ z in 𝓝 (a : ℂ), (e (Ψ j z)).1 = (e (Ψ j a)).1) :
    ∃ (K : Set ℂ) (c : ℂ) (n : ℕ) (G : ℂ → ℂ),
      IsOpen K ∧ 0 < n ∧ AnalyticOnNhd ℂ G K ∧
      ∃ (z₀ : K) (ξ : K → ForwardImageGerm (restrictStages V Ψ)), (z₀ : ℂ) = 0 ∧
        IsOpenEmbedding ξ ∧ ξ z₀ = ForwardImageGerm.stage (restrictStages V Ψ) j a ∧ ∀ z : K,
          ForwardImageGerm.center (restrictStages V Ψ) (ξ z) ∈ e.source ∧
          e (ForwardImageGerm.center (restrictStages V Ψ) (ξ z)) = (c + (z : ℂ) ^ n, G z) := by
  classical
  let f : ℂ → ℂ := fun t ↦ (e (Ψ j t)).1
  let g : ℂ → ℂ := fun t ↦ (e (Ψ j t)).2
  obtain ⟨hf, hg, hf'⟩ : AnalyticAt ℂ f a ∧ AnalyticAt ℂ g a ∧
      ¬ ∀ᶠ t in 𝓝 (a : ℂ), f t = f a := hLocal
  obtain ⟨n, G, U, hn, hG, h0, hU, hInj, hMap⟩ := exists_injective_power_image_filter hf hg hf'
  let q : ℂ → ℂ × ℂ := fun t ↦ (f a + t ^ n, G t)
  obtain ⟨L, hL, hL₀, hLEq⟩ :=
    exists_analytic_lift_of_image_filter_le hf hg hG hf' rfl h0.symm hn hU hInj hMap.le
  have hLnc : ¬ ∀ᶠ z in 𝓝 (a : ℂ), L z = L a := by
    intro h
    apply hf'
    have hFa := congrArg Prod.fst hLEq.eq_of_nhds
    filter_upwards [hLEq, h] with z hz hz'
    exact (congrArg Prod.fst hz).symm.trans (by simpa only [hz'] using hFa)
  let B (t : ℂ) : Prop := (e (Ψ j t), Filter.map (e ∘ Ψ j) (𝓝 t)) =
    (q (L t), Filter.map q (𝓝 (L t)))
  have hB : ∀ᶠ t in 𝓝 (a : ℂ), B t := eventually_factor_germ hL hf' hLEq
  have hLmap := eventually_map_nhds_eq_of_analyticAt_nonconstant hL hLnc
  have hT : Tendsto L (𝓝 (a : ℂ)) (𝓝 0) := by
    have ht := hL.continuousAt.tendsto
    rwa [hL₀] at ht
  have hES : ∀ᶠ t in 𝓝 (a : ℂ), Ψ j t ∈ e.source :=
    (hA.1 j a a.property).eventually_mem (e.open_source.mem_nhds ha)
  let W₀ : Set ℂ := {t | t ∈ V ∧ Ψ j t ∈ e.source ∧ L t ∈ U ∧
    AnalyticAt ℂ G (L t) ∧ AnalyticAt ℂ L t ∧ Filter.map L (𝓝 t) = 𝓝 (L t) ∧ B t}
  have hW₀ : W₀ ∈ 𝓝 (a : ℂ) := Eventually.and (hV.mem_nhds a.property) (hES.and
    ((hT.eventually hU).and ((hT.eventually hG.eventually_analyticAt).and
      (hL.eventually_analyticAt.and (hLmap.and hB)))))
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp hW₀
  let Lu : W → ℂ := fun t ↦ L t
  have hLu : IsOpenMap Lu := by
    intro S hS
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t, htS, rfl⟩
    have ht : Filter.map L (𝓝 (t : ℂ)) = 𝓝 (Lu t) := (hW t.property).2.2.2.2.2.1
    have ht' : Filter.map Lu (𝓝 t) = 𝓝 (Lu t) := by
      change Filter.map (L ∘ Subtype.val) (𝓝 t) = _
      rw [← Filter.map_map, hWo.isOpenEmbedding_subtypeVal.map_nhds_eq, ht]
    exact ht' ▸ Filter.image_mem_map (hS.mem_nhds htS)
  let K : Set ℂ := Set.range Lu
  have hKo : IsOpen K := hLu.isOpen_range
  let π : W → K := fun t ↦ ⟨Lu t, t, rfl⟩
  have hπS : Surjective π := by
    rintro ⟨z, t, rfl⟩
    exact ⟨t, rfl⟩
  have hLC : Continuous Lu := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hW t.property).2.2.2.2.1.continuousAt.comp continuous_subtype_val.continuousAt
  have hπC : Continuous π := hLC.subtype_mk _
  have hπO : IsOpenMap π := hLu.subtype_mk _
  let inc : W → V := fun t ↦ ⟨t, (hW t.property).1⟩
  have hIncC : Continuous inc := continuous_subtype_val.subtype_mk _
  have hIncO : IsOpenMap inc := hWo.isOpenEmbedding_subtypeVal.isOpenMap.subtype_mk _
  let s : W → ForwardImageGerm (restrictStages V Ψ) := ForwardImageGerm.stage (restrictStages V Ψ) j ∘ inc
  have hS : Continuous s := (ForwardImageGerm.continuous_stage (restrictStages V Ψ) j).comp hIncC
  have hSO : IsOpenMap s := (hA.isOpenMap_stage hV Ψ j).comp hIncO
  have hB₁ (t : W) : e (Ψ j t) = q (Lu t) := congrArg Prod.fst (hW t.property).2.2.2.2.2.2
  have hB₂ (t : W) : Filter.map (e ∘ Ψ j) (𝓝 (t : ℂ)) = Filter.map q (𝓝 (Lu t)) :=
    congrArg Prod.snd (hW t.property).2.2.2.2.2.2
  have hES' (t : W) : Ψ j t ∈ e.source := (hW t.property).2.1
  have hESf (t : W) : e.source ∈ Filter.map (Ψ j) (𝓝 (t : ℂ)) :=
    (hA.1 j t (hW t.property).1).eventually_mem (e.open_source.mem_nhds (hES' t))
  have hSame (t u : W) (he : Lu t = Lu u) : s t = s u := by
    apply (stage_eq_iff hV Ψ j j (inc t) (inc u)).mpr
    refine ⟨e.injOn (hES' t) (hES' u) ((hB₁ t).trans (he ▸ (hB₁ u).symm)), ?_⟩
    have hEq := congrArg (Filter.map e.symm) ((hB₂ t).trans (he ▸ (hB₂ u).symm))
    rw [← Filter.map_map, ← Filter.map_map,
      map_chart_symm_of_mem e (hESf t), map_chart_symm_of_mem e (hESf u)] at hEq
    exact hEq
  let η : K → W := Function.surjInv hπS
  have hη : Function.RightInverse η π := Function.rightInverse_surjInv hπS
  let ξ : K → ForwardImageGerm (restrictStages V Ψ) := s ∘ η
  have hComp : ξ ∘ π = s := by
    funext t
    exact hSame _ t (congrArg Subtype.val (hη (π t)))
  have hOQ : IsOpenQuotientMap π := ⟨hπS, hπC, hπO⟩
  have hξC : Continuous ξ := hOQ.continuous_comp_iff.mp (hComp.symm ▸ hS)
  have hξO : IsOpenMap ξ := IsOpenMap.of_comp hπC hπS (hComp.symm ▸ hSO)
  have hcoord (z : K) : e (ForwardImageGerm.center (restrictStages V Ψ) (ξ z)) = q z := by
    change e (Ψ j (η z)) = q z
    rw [hB₁, show Lu (η z) = z from congrArg Subtype.val (hη z)]
  have hInjξ : Injective ξ := by
    intro z w hz
    have hw (v : K) : (v : ℂ) ∈ U := by
      obtain ⟨t, ht⟩ := v.property
      exact ht ▸ (hW t.property).2.2.1
    apply Subtype.ext (hInj (hw z) (hw w) ?_)
    change q z = q w
    rw [← hcoord, ← hcoord, hz]
  let t₀ : W := ⟨a, haW⟩
  refine ⟨K, f a, n, G, hKo, hn, ?_, π t₀, ξ, hL₀,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hξC hInjξ hξO,
    congrFun hComp t₀, fun z ↦ ⟨hES' _, hcoord z⟩⟩
  rintro z ⟨t, rfl⟩
  exact (hW t.property).2.2.2.1

end AnalyticStageCoordinates

end ForwardSaturation

section SphereCharts

open Filter Function Set Topology Polynomial OnePoint

namespace SphereCoordinates

noncomputable section

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Instances/OnePoint/Basic.lean
section Charts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The **affine chart** of the projective line `OnePoint 𝕜`: it reads a finite point `z` as `z`,
and is defined on the complement of `∞`, with target all of `𝕜`. Its inverse is the inclusion
`𝕜 → OnePoint 𝕜` (`OnePoint.affineChart_symm_apply`). -/
def affineChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜 where
  toFun x := x.elim 0 id
  invFun z := z
  source := {(∞ : OnePoint 𝕜)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := coe_ne_infty z
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => rfl
  right_inv' _ _ := rfl
  open_source := isClosed_infty.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine isClosed_infty.isOpen_compl.continuousOn_iff.2 fun x hx ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => exact continuousAt_coe.2 continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn

@[simp]
theorem affineChart_source : (affineChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜).source =
    {(∞ : OnePoint 𝕜)}ᶜ :=
  (rfl)

@[simp]
theorem affineChart_target : (affineChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜).target = univ :=
  (rfl)

@[simp]
theorem affineChart_coe (z : 𝕜) : affineChart (z : OnePoint 𝕜) = z :=
  (rfl)

@[simp]
theorem affineChart_infty : affineChart (∞ : OnePoint 𝕜) = 0 :=
  (rfl)

@[simp]
theorem affineChart_symm_apply (z : 𝕜) : affineChart.symm z = (z : OnePoint 𝕜) :=
  (rfl)

/-- A point of the projective line other than `∞` is the inclusion of its affine coordinate. -/
theorem coe_affineChart_of_ne_infty {x : OnePoint 𝕜} (hx : x ≠ (∞ : OnePoint 𝕜)) :
    ((affineChart x : 𝕜) : OnePoint 𝕜) = x :=
  (affineChart_symm_apply _).symm.trans (affineChart.left_inv (by rwa [affineChart_source]))

/-! ### The inverted chart -/

variable [ProperSpace 𝕜]

open scoped Classical in
/-- The **inverted chart** of the projective line `OnePoint 𝕜`: it reads a point `z` as `z⁻¹` and
`∞` as `0`, and is defined on the complement of `0`, with target all of `𝕜`. Its inverse sends
`0` to `∞` and `w ≠ 0` to `w⁻¹` (`OnePoint.invChart_symm_zero` and
`OnePoint.invChart_symm_of_ne_zero`). -/
def invChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜 where
  toFun x := x.elim 0 (·⁻¹)
  invFun w := if w = 0 then ∞ else ((w⁻¹ : 𝕜) : OnePoint 𝕜)
  source := {((0 : 𝕜) : OnePoint 𝕜)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    split_ifs with hw
    · exact infty_ne_coe 0
    · exact fun h ↦ inv_ne_zero hw (coe_injective h)
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (congrArg _ h)
      simp [hz]
  right_inv' w _ := by
    by_cases hw : w = 0 <;> simp [hw]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine isOpen_compl_singleton.continuousOn_iff.2 fun x hx ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      -- Near `∞` the chart is `z ↦ z⁻¹` on the complements of compact, that is bounded, sets.
      refine continuousAt_infty'.2 ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe z =>
      have hz : z ≠ 0 := fun h ↦ hx (congrArg _ h)
      exact continuousAt_coe.2 (continuousAt_inv₀ hz)
  continuousOn_invFun := by
    refine continuousOn_univ.2 (continuous_iff_continuousAt.2 fun w ↦ ?_)
    rcases eq_or_ne w 0 with rfl | hw
    · -- Near `0` the inverse is `w ↦ w⁻¹`, which tends to infinity.
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      simp only [↓reduceIte]
      have h : Tendsto (fun v : 𝕜 ↦ ((v⁻¹ : 𝕜) : OnePoint 𝕜)) (𝓝[≠] 0)
          (𝓝 (∞ : OnePoint 𝕜)) := by
        refine tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine h.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ ?_)
      simp [show v ≠ 0 from hv]
    · refine (continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv
      simp [hv]

@[simp]
theorem invChart_source :
    (invChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜).source = {((0 : 𝕜) : OnePoint 𝕜)}ᶜ :=
  (rfl)

@[simp]
theorem invChart_target : (invChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜).target = univ :=
  (rfl)

@[simp]
theorem invChart_coe (z : 𝕜) : invChart (z : OnePoint 𝕜) = z⁻¹ :=
  (rfl)

@[simp]
theorem invChart_infty : invChart (∞ : OnePoint 𝕜) = 0 :=
  (rfl)

@[simp]
theorem invChart_symm_zero : invChart.symm (0 : 𝕜) = (∞ : OnePoint 𝕜) := by
  simp [invChart]

@[simp]
theorem invChart_symm_of_ne_zero {w : 𝕜} (hw : w ≠ 0) :
    invChart.symm w = ((w⁻¹ : 𝕜) : OnePoint 𝕜) := by
  simp [invChart, hw]

/-- At every point of the projective line, the inverted chart reads the reciprocal of the affine
chart, with the convention `0⁻¹ = 0` at `0` and at `∞`. -/
theorem inv_invChart (x : OnePoint 𝕜) : (invChart x)⁻¹ = affineChart x := by
  induction x using OnePoint.rec <;> simp

/-- The transition map from the inverted chart to the affine chart is `w ↦ w⁻¹`, on all of `𝕜`:
both sides send `0` to `0`. -/
theorem affineChart_comp_invChart_symm :
    (affineChart : OpenPartialHomeomorph (OnePoint 𝕜) 𝕜) ∘ invChart.symm = fun w ↦ w⁻¹ := by
  funext w
  rw [Function.comp_apply, ← inv_invChart, invChart.right_inv (by simp)]


end Charts

/-- The finite and reciprocal charts of the Riemann sphere. -/
def chart (b : Bool) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  Bool.rec affineChart invChart b

@[simp] theorem chart_target (b : Bool) : (chart b).target = Set.univ := by
  cases b <;> rfl

theorem exists_chart_mem_source (w : OnePoint ℂ) : ∃ b, w ∈ (chart b).source := by
  induction w using OnePoint.rec with
  | infty => exact ⟨true, OnePoint.infty_ne_coe 0⟩
  | coe z => exact ⟨false, OnePoint.coe_ne_infty z⟩

private def chartPolynomial (b : Bool) (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  Bool.rec P (P.reflect d) b

private theorem eval_reflect {P : ℂ[X]} {d : ℕ} (hP : P.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) : (P.reflect d).eval z = P.eval z⁻¹ * z ^ d := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d P hP
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at he
  rw [← he, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), mul_one]

private theorem eval_reflect_zero (P : ℂ[X]) (d : ℕ) :
    (P.reflect d).eval 0 = P.coeff d := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero]

private theorem evalRat_coeff_ne_zero {P Q : ℂ[X]}
    (hd : 0 < max P.natDegree Q.natDegree) :
    P.coeff (max P.natDegree Q.natDegree) ≠ 0 ∨ Q.coeff (max P.natDegree Q.natDegree) ≠ 0 := by
  by_cases h : Q.natDegree ≤ P.natDegree
  · left
    rw [max_eq_left h, ← Polynomial.leadingCoeff]
    have hP : P ≠ 0 := by
      intro hP
      rw [max_eq_left h, hP, natDegree_zero] at hd
      exact (Nat.lt_irrefl _) hd
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  · right
    have hle : P.natDegree ≤ Q.natDegree := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right hle, ← Polynomial.leadingCoeff]
    have hQ : Q ≠ 0 := by
      intro hQ
      rw [max_eq_right hle, hQ, natDegree_zero] at hd
      exact (Nat.lt_irrefl _) hd
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ

private theorem chartPolynomial_no_common_zero {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (b : Bool) (z : ℂ) :
    let d := max P.natDegree Q.natDegree
    (chartPolynomial b d P).eval z ≠ 0 ∨ (chartPolynomial b d Q).eval z ≠ 0 := by
  dsimp only
  have hz (w : ℂ) : P.eval w ≠ 0 ∨ Q.eval w ≠ 0 := by
    obtain ⟨A, B, h⟩ := hC
    by_contra h'
    push Not at h'
    have he := congrArg (Polynomial.eval w) h
    simp [h'.1, h'.2] at he
  cases b
  · exact hz z
  · by_cases h : z = 0
    · subst z
      change (P.reflect _).eval 0 ≠ 0 ∨ (Q.reflect _).eval 0 ≠ 0
      rw [eval_reflect_zero, eval_reflect_zero]
      exact evalRat_coeff_ne_zero hd
    · change (P.reflect _).eval z ≠ 0 ∨ (Q.reflect _).eval z ≠ 0
      rw [eval_reflect (le_max_left _ _) h, eval_reflect (le_max_right _ _) h]
      exact (hz z⁻¹).imp (fun hp ↦ mul_ne_zero hp (pow_ne_zero _ h))
        (fun hq ↦ mul_ne_zero hq (pow_ne_zero _ h))

private def sphereValue (a b : ℂ) : OnePoint ℂ :=
  if b = 0 then (∞ : OnePoint ℂ) else ((a / b : ℂ) : OnePoint ℂ)

private theorem evalRat_eq_sphereValue_finite (P Q : ℂ[X]) (z : ℂ) :
    evalRat P Q (OnePoint.some z) = sphereValue (P.eval z) (Q.eval z) := rfl

private theorem evalRat_infty_eq_sphereValue {P Q : ℂ[X]}
    (hd : 0 < max P.natDegree Q.natDegree) :
    let d := max P.natDegree Q.natDegree
    evalRat P Q none = sphereValue (P.coeff d) (Q.coeff d) := by
  dsimp only
  by_cases h : Q.natDegree < P.natDegree
  · rw [max_eq_left h.le, Polynomial.coeff_eq_zero_of_natDegree_lt h]
    change (if Q.natDegree < P.natDegree then none else _) = _
    simp [h, sphereValue]
    rfl
  · have hle : P.natDegree ≤ Q.natDegree := le_of_not_gt h
    have hQ : Q ≠ 0 := by
      intro hQ
      rw [max_eq_right hle, hQ, Polynomial.natDegree_zero] at hd
      exact (Nat.lt_irrefl _) hd
    have hq : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    rw [max_eq_right hle, ← Polynomial.leadingCoeff]
    rcases hle.eq_or_lt with he | he
    · change (if Q.natDegree < P.natDegree then none else _) = _
      rw [← he, ← Polynomial.leadingCoeff]
      simp [sphereValue, hq]; rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt he]
      change (if Q.natDegree < P.natDegree then none else _) = _
      simp [sphereValue, h, ne_of_lt he, hq]; rfl

theorem evalRat_in_chart {P Q : ℂ[X]}
    (hd : 0 < max P.natDegree Q.natDegree) (b : Bool) (z : ℂ) :
    let d := max P.natDegree Q.natDegree
    evalRat P Q ((chart b).symm z) =
      sphereValue ((chartPolynomial b d P).eval z) ((chartPolynomial b d Q).eval z) := by
  dsimp only
  cases b
  · exact rfl
  · by_cases hz : z = 0
    · subst z
      change evalRat P Q (invChart.symm (0 : ℂ)) =
        sphereValue ((P.reflect _).eval 0) ((Q.reflect _).eval 0)
      rw [invChart_symm_zero, eval_reflect_zero, eval_reflect_zero]
      exact evalRat_infty_eq_sphereValue hd
    · change evalRat P Q (invChart.symm z) =
        sphereValue ((P.reflect _).eval z) ((Q.reflect _).eval z)
      rw [invChart_symm_of_ne_zero hz, evalRat_eq_sphereValue_finite,
        eval_reflect (le_max_left _ _) hz, eval_reflect (le_max_right _ _) hz]
      have hp : z ^ max P.natDegree Q.natDegree ≠ 0 := pow_ne_zero _ hz
      by_cases hq : Q.eval z⁻¹ = 0
      · simp [sphereValue, hq]
      · simp [sphereValue, mul_ne_zero hq hp, hq, mul_div_mul_right _ _ hp]

private theorem sphereValue_mem_chart_false (a b : ℂ) :
    sphereValue a b ∈ (chart false).source ↔ b ≠ 0 := by
  by_cases h : b = 0 <;> simp [chart, sphereValue, h]

private theorem sphereValue_mem_chart_true {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    sphereValue a b ∈ (chart true).source ↔ a ≠ 0 := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not_intro hb)
    simp [chart, sphereValue, hb, ha]
  · simp [chart, sphereValue, hb, div_eq_zero_iff]

private theorem sphereValue_eq_chart_false_symm {a b : ℂ} (h : b ≠ 0) :
    sphereValue a b = (chart false).symm (a / b) := by
  simp [chart, sphereValue, h]

private theorem sphereValue_eq_chart_true_symm {a b : ℂ} (h : a ≠ 0) :
    sphereValue a b = (chart true).symm (b / a) := by
  by_cases hb : b = 0
  · simp [chart, sphereValue, hb]
  · have he : b / a ≠ 0 := div_ne_zero hb h
    simp [chart, sphereValue, hb, he, inv_div]

/-- In any valid source and target chart, the rational map is locally a quotient
of polynomials whose denominator is nonzero. -/
theorem evalRat_locally_in_charts {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) {b c : Bool} {z : ℂ}
    (hc : evalRat P Q ((chart b).symm z) ∈ (chart c).source) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (fun w ↦ evalRat P Q ((chart b).symm w)) =ᶠ[𝓝 z] (fun w ↦ (chart c).symm (g w)) := by
  let d := max P.natDegree Q.natDegree
  let A := chartPolynomial b d P
  let B := chartPolynomial b d Q
  have hEq (w : ℂ) : evalRat P Q ((chart b).symm w) = sphereValue (A.eval w) (B.eval w) :=
    evalRat_in_chart hd b w
  rw [hEq] at hc
  cases c
  · have hz : B.eval z ≠ 0 := (sphereValue_mem_chart_false _ _).mp hc
    refine ⟨fun w ↦ A.eval w / B.eval w,
      (A.differentiable.analyticAt _).div (B.differentiable.analyticAt _) hz, ?_⟩
    filter_upwards [B.continuous.continuousAt.eventually_ne hz] with w hw
    exact (hEq w).trans (sphereValue_eq_chart_false_symm hw)
  · have hz : A.eval z ≠ 0 := (sphereValue_mem_chart_true (chartPolynomial_no_common_zero hC hd b z)).mp hc
    refine ⟨fun w ↦ B.eval w / A.eval w,
      (B.differentiable.analyticAt _).div (A.differentiable.analyticAt _) hz, ?_⟩
    filter_upwards [A.continuous.continuousAt.eventually_ne hz] with w hw
    exact (hEq w).trans (sphereValue_eq_chart_true_symm hw)

theorem continuous_evalRat {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) : Continuous (evalRat P Q) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨b, hw⟩ := exists_chart_mem_source w
  obtain ⟨c, hc⟩ := exists_chart_mem_source (evalRat P Q w)
  let e := chart b
  let E := chart c
  have hOut : evalRat P Q ((chart b).symm (e w)) ∈ (chart c).source := by
    change evalRat P Q (e.symm (e w)) ∈ (chart c).source
    rwa [e.left_inv hw]
  obtain ⟨g, hg, he⟩ := evalRat_locally_in_charts hC hd hOut
  have hcon : ContinuousAt (E.symm ∘ g) (e w) :=
    (E.symm.continuousAt (by simp [E])).comp hg.continuousAt
  have hcon' : ContinuousAt (evalRat P Q ∘ e.symm) (e w) := hcon.congr he.symm
  apply (hcon'.comp (e.continuousAt hw)).congr
  filter_upwards [e.open_source.mem_nhds hw] with z hz
  exact congrArg (evalRat P Q) (e.left_inv hz)

theorem analyticAt_evalRat_between_charts {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) {b c : Bool} {z : ℂ}
    (hc : evalRat P Q ((chart b).symm z) ∈ (chart c).source) :
    AnalyticAt ℂ ((chart c) ∘ evalRat P Q ∘ (chart b).symm) z := by
  obtain ⟨g, hg, he⟩ := evalRat_locally_in_charts hC hd hc
  apply hg.congr
  filter_upwards [he] with w hw
  change g w = (chart c) (evalRat P Q ((chart b).symm w))
  rw [hw, (chart c).right_inv (by simp)]

/-- A complex-valued parameter map into the sphere is analytic in both of the
finite and reciprocal charts wherever their sources contain its value. -/
def AnalyticToSphereAt (F : ℂ → OnePoint ℂ) (z : ℂ) : Prop :=
  ContinuousAt F z ∧ ∀ b, F z ∈ (chart b).source →
    AnalyticAt ℂ (fun w ↦ chart b (F w)) z

theorem analyticToSphereAt_some {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticToSphereAt (OnePoint.some ∘ g) z := by
  refine ⟨OnePoint.continuous_coe.continuousAt.comp hg.continuousAt, ?_⟩
  intro b hb
  cases b
  · exact hg
  · have hgz : g z ≠ 0 := by
      intro h
      exact hb (show (OnePoint.some (g z) : OnePoint ℂ) ∈
        {OnePoint.some (0 : ℂ)} from by rw [h]; exact Set.mem_singleton _)
    exact hg.inv hgz

theorem AnalyticToSphereAt.comp_evalRat {F : ℂ → OnePoint ℂ} {z : ℂ} {P Q : ℂ[X]}
    (hF : AnalyticToSphereAt F z) (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) :
    AnalyticToSphereAt (evalRat P Q ∘ F) z := by
  refine ⟨(continuous_evalRat hC hd).continuousAt.comp hF.1, ?_⟩
  intro c hc
  obtain ⟨b, hb⟩ := exists_chart_mem_source (F z)
  let e := chart b
  let E := chart c
  have hOut : evalRat P Q ((chart b).symm (e (F z))) ∈ (chart c).source := by
    change evalRat P Q (e.symm (e (F z))) ∈ (chart c).source
    rwa [e.left_inv hb]
  obtain ⟨g, hg, he⟩ := evalRat_locally_in_charts hC hd hOut
  have hgf : AnalyticAt ℂ (g ∘ fun w ↦ e (F w)) z :=
    hg.comp (f := fun w ↦ e (F w)) (hF.2 b hb)
  apply hgf.congr
  have hT : Tendsto (fun w ↦ e (F w)) (𝓝 z) (𝓝 (e (F z))) :=
    (hF.2 b hb).continuousAt.tendsto
  filter_upwards [hT.eventually he, hF.1.eventually_mem (e.open_source.mem_nhds hb)]
    with w hw hw'
  change evalRat P Q (e.symm (e (F w))) = E.symm (g (e (F w))) at hw
  change g (e (F w)) = E (evalRat P Q (F w))
  rw [e.left_inv hw'] at hw
  rw [hw, E.right_inv (by simp [E])]

theorem analyticToSphereAt_evalRat_iterate {F : ℂ → OnePoint ℂ} {z : ℂ} {P Q : ℂ[X]}
    (hF : AnalyticToSphereAt F z) (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (n : ℕ) :
    AnalyticToSphereAt ((evalRat P Q)^[n] ∘ F) z := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    simpa only [Function.iterate_succ', Function.comp_assoc] using ih.comp_evalRat hC hd

end

end SphereCoordinates

end SphereCharts

section SchwarzStages

open Set Function Polynomial Topology SphereCoordinates
open scoped ENNReal

variable {P Q : ℂ[X]} {S : ℂ → ℂ} {V : Set ℂ}

private theorem finite_fiber_iterate {X : Type*} {F : X → X}
    (hF : ∀ y, (F ⁻¹' {y}).Finite) (n : ℕ) (y : X) : ((F^[n]) ⁻¹' {y}).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact ih.preimage' (fun w _ ↦ hF w)

private theorem not_eventually_eq_of_finite_fiber {X : Type*} {F : ℂ → X} {a : ℂ}
    (hF : (F ⁻¹' {F a}).Finite) : ¬ ∀ᶠ z in 𝓝 a, F z = F a := by
  intro h
  let E := F ⁻¹' {F a} \ {a}
  have hE : IsClosed E := (hF.subset Set.sdiff_subset).isClosed
  have ha : a ∈ Eᶜ := by simp [E]
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have he : ∀ᶠ _z in 𝓝[≠] a, False := by
    filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds (hE.isOpen_compl.mem_nhds ha), hne]
      with z hz hz' hza
    exact hz' ⟨hz, hza⟩
  exact (show (𝓝[≠] a : Filter ℂ).NeBot from inferInstance).ne (Filter.empty_mem_iff_bot.mp he)

private theorem conj_isCoprime (hC : IsCoprime P Q) :
    IsCoprime (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) :=
  hC.map (Polynomial.mapRingHom (starRingEnd ℂ))

private theorem conj_natDegree (P : ℂ[X]) : (P.map (starRingEnd ℂ)).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (show Injective (starRingEnd ℂ) from Function.LeftInverse.injective starRingEnd_self_apply) P

theorem evalRat_map_conj (P Q : ℂ[X]) (w : OnePoint ℂ) :
    evalRat (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) (OnePoint.map (starRingEnd ℂ) w) =
      OnePoint.map (starRingEnd ℂ) (evalRat P Q w) := by
  let c := starRingEnd ℂ
  have hi : Injective c := Function.LeftInverse.injective starRingEnd_self_apply
  induction w using OnePoint.rec with
  | infty =>
    change (if (Q.map c).natDegree < (P.map c).natDegree then none
      else if (P.map c).natDegree = (Q.map c).natDegree
      then Option.some ((P.map c).leadingCoeff / (Q.map c).leadingCoeff) else Option.some 0) =
      Option.map c (if Q.natDegree < P.natDegree then none
      else if P.natDegree = Q.natDegree then Option.some (P.leadingCoeff / Q.leadingCoeff)
      else Option.some 0)
    rw [conj_natDegree, conj_natDegree, Polynomial.leadingCoeff_map_of_injective hi,
      Polynomial.leadingCoeff_map_of_injective hi]
    split_ifs <;> simp [map_div₀]
  | coe z =>
    change (if (Q.map c).eval (c z) = 0 then none
      else Option.some ((P.map c).eval (c z) / (Q.map c).eval (c z))) =
      Option.map c (if Q.eval z = 0 then none else Option.some (P.eval z / Q.eval z))
    rw [Polynomial.eval_map_apply, Polynomial.eval_map_apply]
    by_cases hz : Q.eval z = 0
    · simp [hz]
    · rw [if_neg ((map_ne_zero c).mpr hz), if_neg hz]
      simp [map_div₀]

/-- Forward Schwarz graph in the product of two Riemann spheres. -/
noncomputable def schwarzGraphStage (P Q : ℂ[X]) (S : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    OnePoint ℂ × OnePoint ℂ :=
  ((evalRat P Q)^[n] (OnePoint.some z),
    (evalRat (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)))^[n] (OnePoint.some (S z)))

/-- Product dynamics for the Schwarz graph. -/
noncomputable def schwarzGraphMap (P Q : ℂ[X]) (w : OnePoint ℂ × OnePoint ℂ) :
    OnePoint ℂ × OnePoint ℂ :=
  (evalRat P Q w.1, evalRat (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) w.2)

/-- The ambient Schwarz reflection interchanges and conjugates the two factors. -/
def schwarzGraphReflection (w : OnePoint ℂ × OnePoint ℂ) : OnePoint ℂ × OnePoint ℂ :=
  (OnePoint.map (starRingEnd ℂ) w.2, OnePoint.map (starRingEnd ℂ) w.1)

theorem schwarzGraphReflection_commute (P Q : ℂ[X]) :
    Function.Commute schwarzGraphReflection (schwarzGraphMap P Q) := by
  intro z
  refine Prod.ext ?_ (evalRat_map_conj P Q z.1).symm
  change OnePoint.map (starRingEnd ℂ)
    (evalRat (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) z.2) =
    evalRat P Q (OnePoint.map (starRingEnd ℂ) z.2)
  have hm (A : ℂ[X]) : (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
    ext n
    simp only [Polynomial.coeff_map, starRingEnd_self_apply]
  rw [← evalRat_map_conj, hm, hm]

theorem schwarzGraphStage_succ (P Q : ℂ[X]) (S : ℂ → ℂ) (n : ℕ) :
    schwarzGraphStage P Q S (n + 1) = schwarzGraphMap P Q ∘ schwarzGraphStage P Q S n := by
  funext z
  simp only [schwarzGraphStage, schwarzGraphMap, Function.comp_apply, Function.iterate_succ_apply']

private theorem schwarzGraph_analytic_stages_with_charts (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hS : AnalyticOnNhd ℂ S V) :
    (∀ (n : ℕ) (a : ℂ), a ∈ V → ContinuousAt (schwarzGraphStage P Q S n) a) ∧
    ∀ w : OnePoint ℂ × OnePoint ℂ, ∃ b c : Bool,
      w ∈ ((chart b).prod (chart c)).source ∧
      ∀ n a, a ∈ V → schwarzGraphStage P Q S n a ∈ ((chart b).prod (chart c)).source →
        AnalyticAt ℂ (fun z ↦ (((chart b).prod (chart c)) (schwarzGraphStage P Q S n z)).1) a ∧
        AnalyticAt ℂ (fun z ↦ (((chart b).prod (chart c)) (schwarzGraphStage P Q S n z)).2) a ∧
        ¬ ∀ᶠ z in 𝓝 a, (((chart b).prod (chart c)) (schwarzGraphStage P Q S n z)).1 =
          (((chart b).prod (chart c)) (schwarzGraphStage P Q S n a)).1 := by
  have h₁ (n : ℕ) (a : ℂ) :
      AnalyticToSphereAt (fun z ↦ (schwarzGraphStage P Q S n z).1) a :=
    analyticToSphereAt_evalRat_iterate (analyticToSphereAt_some analyticAt_id) hC hd n
  have hd' : 0 < max (P.map (starRingEnd ℂ)).natDegree (Q.map (starRingEnd ℂ)).natDegree := by
    simpa only [conj_natDegree] using hd
  have h₂ (n : ℕ) (a : ℂ) (ha : a ∈ V) :
      AnalyticToSphereAt (fun z ↦ (schwarzGraphStage P Q S n z).2) a :=
    analyticToSphereAt_evalRat_iterate (analyticToSphereAt_some (hS _ ha)) (conj_isCoprime hC) hd' n
  refine ⟨fun n a ha ↦ (h₁ n a).1.prodMk (h₂ n a ha).1, ?_⟩
  intro w
  obtain ⟨b, hb⟩ := exists_chart_mem_source w.1
  obtain ⟨c, hc⟩ := exists_chart_mem_source w.2
  refine ⟨b, c, ⟨hb, hc⟩, ?_⟩
  intro n a ha hSource
  obtain ⟨hx, hy⟩ := hSource
  refine ⟨(h₁ n a).2 b hx, (h₂ n a ha).2 c hy, ?_⟩
  let F : ℂ → OnePoint ℂ := fun z ↦ (schwarzGraphStage P Q S n z).1
  have hF : (F ⁻¹' {F a}).Finite := by
    change (OnePoint.some ⁻¹' ((evalRat P Q)^[n] ⁻¹' {F a})).Finite
    exact Set.Finite.preimage OnePoint.coe_injective.injOn
      (finite_fiber_iterate (evalRat_finite_fiber hC hd) n (F a))
  intro he
  apply not_eventually_eq_of_finite_fiber hF
  have hE : ∀ᶠ z in 𝓝 a, F z ∈ (chart b).source :=
    (h₁ n a).1.eventually_mem ((chart b).open_source.mem_nhds hx)
  filter_upwards [he, hE] with z hz hz'
  exact (chart b).injOn hz' hx hz

theorem schwarzGraph_analytic_stages (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hS : AnalyticOnNhd ℂ S V) : AnalyticStageFamily V (schwarzGraphStage P Q S) := by
  obtain ⟨hC', hCharts⟩ := schwarzGraph_analytic_stages_with_charts hC hd hS
  refine ⟨hC', fun w ↦ ?_⟩
  obtain ⟨b, c, hw, hA⟩ := hCharts w
  exact ⟨(chart b).prod (chart c), hw, hA⟩

/-- Normalization charts for the Schwarz graph can use the finite and reciprocal
coordinates in each factor of the ambient product. -/
theorem schwarzGraph_exists_normalization_chart (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (x : ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S))) :
    ∃ (b₁ b₂ : Bool) (K : Set ℂ) (c : ℂ) (n : ℕ) (G : ℂ → ℂ),
      IsOpen K ∧ 0 < n ∧ AnalyticOnNhd ℂ G K ∧
      ∃ (z₀ : K) (ξ : K → ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S))),
        (z₀ : ℂ) = 0 ∧ IsOpenEmbedding ξ ∧ ξ z₀ = x ∧ ∀ z : K,
          let y := ForwardImageGerm.center (restrictStages V (schwarzGraphStage P Q S)) (ξ z)
          y ∈ ((chart b₁).prod (chart b₂)).source ∧
            ((chart b₁).prod (chart b₂)) y = (c + (z : ℂ) ^ n, G z) := by
  obtain ⟨j, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective
    (restrictStages V (schwarzGraphStage P Q S)) x
  let Ψ := schwarzGraphStage P Q S
  obtain ⟨b₁, b₂, ha, hLocal⟩ := (schwarzGraph_analytic_stages_with_charts hC hd hS).2 (Ψ j a)
  obtain ⟨K, c, n, G, hK, hn, hG, z₀, ξ, hz₀, hξ, he, hCoord⟩ :=
    (schwarzGraph_analytic_stages hC hd hS).exists_normalization_chart_in hV Ψ j a
      ((chart b₁).prod (chart b₂)) ha (hLocal j a a.property ha)
  exact ⟨b₁, b₂, K, c, n, G, hK, hn, hG, z₀, ξ, hz₀, hξ, he, hCoord⟩

/-- The endomorphism of the Schwarz graph saturation induced by the product dynamics. -/
noncomputable def schwarzGraphAdvance (V : Set ℂ) (P Q : ℂ[X]) (S : ℂ → ℂ) :
    ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S)) →
      ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S)) :=
  ForwardImageGerm.advance (restrictStages V (schwarzGraphStage P Q S)) (schwarzGraphMap P Q)
    (fun n ↦ congrArg (fun g : ℂ → OnePoint ℂ × OnePoint ℂ ↦ fun z : V ↦ g z)
      (schwarzGraphStage_succ P Q S n))

theorem continuous_schwarzGraphAdvance : Continuous (schwarzGraphAdvance V P Q S) :=
  ForwardImageGerm.continuous_advance _ _ _

theorem schwarzGraphAdvance_semiconj_first :
    Function.Semiconj
      (fun x ↦ (ForwardImageGerm.center (restrictStages V (schwarzGraphStage P Q S)) x).1)
      (schwarzGraphAdvance V P Q S) (evalRat P Q) :=
  fun _ ↦ rfl

/-- The Schwarz graph advance has finite fibers for every reduced rational map of positive degree. -/
theorem schwarzGraph_advance_finite_fiber (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (w : ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S))) :
    ((schwarzGraphAdvance V P Q S) ⁻¹' {w}).Finite := by
  unfold schwarzGraphAdvance
  have hA := schwarzGraph_analytic_stages hC hd hS
  have hd' : 0 < max (P.map (starRingEnd ℂ)).natDegree (Q.map (starRingEnd ℂ)).natDegree := by
    simpa only [conj_natDegree] using hd
  exact ForwardImageGerm.finite_fiber_advance _
    (evalRat_prod_fiber_encard_le hC (conj_isCoprime hC) hd hd') _
    (hA.continuous_stage_maps (schwarzGraphStage P Q S))
    (fun _ _ ↦ hA.disjoint_punctured hV (schwarzGraphStage P Q S)) w
    (hA.punctured_neBot hV (schwarzGraphStage P Q S) w)

/-- Over the invariant oval the advance in the saturation agrees with the
original rational map on the initial Schwarz graph. -/
theorem schwarzGraph_advance_on_trace {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' Set.range γ) (OnePoint.some '' Set.range γ))
    (hV : IsOpen V) (hTrace : Set.range γ ⊆ V) (hS : AnalyticOnNhd ℂ S V)
    (hSΓ : ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) (t : ℝ) :
    let x : V := ⟨γ t, hTrace (Set.mem_range_self t)⟩
    let y : V := ⟨P.eval (γ t) / Q.eval (γ t),
      hTrace (evalRat_mapsTo_some hmap _ (Set.mem_range_self t)).2⟩
    schwarzGraphAdvance V P Q S
      (ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0 x) =
      ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0 y := by
  let p := γ t
  let F : ℂ → ℂ := fun z ↦ P.eval z / Q.eval z
  let x : V := ⟨p, hTrace (Set.mem_range_self t)⟩
  let y : V := ⟨F p, hTrace (evalRat_mapsTo_some hmap _ (Set.mem_range_self t)).2⟩
  change schwarzGraphAdvance V P Q S
      (ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0 x) =
      ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0 y
  rw [schwarzGraphAdvance, ForwardImageGerm.advance_stage]
  apply (stage_eq_iff hV (schwarzGraphStage P Q S) 1 0 x y).mpr
  have hQ : Q.eval p ≠ 0 := (evalRat_mapsTo_some hmap _ (Set.mem_range_self t)).1
  have hQ' : (Q.map (starRingEnd ℂ)).eval (S p) ≠ 0 := by
    rw [hSΓ _ (Set.mem_range_self t), Polynomial.eval_map_apply]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hQ
  have hQe : ∀ᶠ z in 𝓝 p, Q.eval z ≠ 0 := Q.continuous.continuousAt.eventually_ne hQ
  have hQe' : ∀ᶠ z in 𝓝 p, (Q.map (starRingEnd ℂ)).eval (S z) ≠ 0 :=
    ((Q.map (starRingEnd ℂ)).continuous.continuousAt.comp (hS _ x.property).continuousAt).eventually_ne hQ'
  have hS' := schwarzFunction_eventually_semiconj hγ hmap (hS.mono hTrace) hSΓ t
  have he : schwarzGraphStage P Q S 1 =ᶠ[𝓝 p] schwarzGraphStage P Q S 0 ∘ F := by
    filter_upwards [hQe, hQe', hS'] with z hz hz' hSz
    change ((if Q.eval z = 0 then none else Option.some (P.eval z / Q.eval z)),
      (if (Q.map (starRingEnd ℂ)).eval (S z) = 0 then none
        else Option.some ((P.map (starRingEnd ℂ)).eval (S z) / (Q.map (starRingEnd ℂ)).eval (S z)))) =
      (Option.some (F z), Option.some (S (F z)))
    rw [if_neg hz, if_neg hz', show S (F z) =
      (P.map (starRingEnd ℂ)).eval (S z) / (Q.map (starRingEnd ℂ)).eval (S z) from hSz]
  have hFAnalytic : AnalyticAt ℂ F p :=
    (P.differentiable.analyticAt _).div (Q.differentiable.analyticAt _) hQ
  have hFnonconstant : ¬ ∀ᶠ z in 𝓝 p, F z = F p := by
    intro h
    let D : ℂ → OnePoint ℂ := evalRat P Q ∘ OnePoint.some
    have hD : (D ⁻¹' {D p}).Finite := by
      change (OnePoint.some ⁻¹' (evalRat P Q ⁻¹' {D p})).Finite
      exact Set.Finite.preimage OnePoint.coe_injective.injOn (evalRat_finite_fiber hC hd (D p))
    apply not_eventually_eq_of_finite_fiber hD
    filter_upwards [h, hQe] with z hz hz'
    change (if Q.eval z = 0 then none else Option.some (F z)) =
      (if Q.eval p = 0 then none else Option.some (F p))
    rw [if_neg hz', if_neg hQ, hz]
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [Filter.map_congr he, ← Filter.map_map, map_nhds_analyticAt hFAnalytic hFnonconstant]

end SchwarzStages

section FurtherNormalization

open Set Function Topology Polynomial SphereCoordinates

/-- A continuous local root of an analytic function is analytic even at a point
where the root vanishes. -/
theorem analyticAt_of_continuous_power_factor {f L : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f a) (hn : 0 < n)
    (hL : ∀ᶠ z in 𝓝 a, ContinuousAt L z)
    (hEq : (fun z ↦ L z ^ n) =ᶠ[𝓝 a] f) : AnalyticAt ℂ L a := by
  by_cases h₀ : L a = 0
  · rcases hf.eventually_eq_zero_or_eventually_ne_zero with hF | hF
    · apply (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) a).congr
      filter_upwards [hEq, hF] with z hz hz'
      exact ((pow_eq_zero_iff hn.ne').mp (hz.trans hz')).symm
    · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        _ hL.self_of_nhds
      filter_upwards [nhdsWithin_le_nhds hL, nhdsWithin_le_nhds hf.eventually_analyticAt,
        nhdsWithin_le_nhds (Eventually.eventually_nhds hEq), hF] with z hLz hAz hP hNonzero
      have hz : L z ≠ 0 := by
        intro he
        exact hNonzero ((EventuallyEq.eq_of_nhds hP).symm.trans (by simp [he, zero_pow hn.ne']))
      exact (analyticAt_of_power_eq hAz hLz hz hn hP).differentiableAt
  · exact analyticAt_of_power_eq hf hL.self_of_nhds h₀ hn hEq

theorem SphereCoordinates.analyticAt_chart_transition {b c : Bool} {z : ℂ}
    (hz : (chart b).symm z ∈ (chart c).source) :
    AnalyticAt ℂ ((chart c) ∘ (chart b).symm) z := by
  cases b <;> cases c
  · exact analyticAt_id
  · have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hz (by rfl)
    exact analyticAt_id.inv hz0
  · have hz0 : z ≠ 0 := by
      intro h
      subst z
      change invChart.symm (0 : ℂ) ∈ affineChart.source at hz
      rw [invChart_symm_zero] at hz
      exact hz rfl
    change AnalyticAt ℂ ((affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∘ invChart.symm) z
    rw [affineChart_comp_invChart_symm]
    exact analyticAt_id.inv hz0
  · exact analyticAt_id.congr (Eventually.of_forall fun w ↦
      ((chart true).right_inv (by simp : w ∈ (chart true).target)).symm)

theorem exists_partialChart_of_openEmbedding {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {K : Set E} (hK : IsOpen K) (z₀ : K) {ξ : K → X} (hξ : IsOpenEmbedding ξ) :
    ∃ e : OpenPartialHomeomorph X E, e.target = K ∧ ξ z₀ ∈ e.source ∧
      ∀ z : K, e.symm (z : E) = ξ z := by
  let : Nonempty K := ⟨z₀⟩
  let e₀ := hξ.toOpenPartialHomeomorph ξ
  let incl := hK.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : K → E)
  let e := e₀.symm.trans incl
  have he : e.target = K := by
    rw [show e = e₀.symm.trans incl from rfl, OpenPartialHomeomorph.trans_target]
    have h₀ : e₀.symm.target = univ := hξ.toOpenPartialHomeomorph_source ξ
    have hι : incl.target = Set.range (Subtype.val : K → E) :=
      hK.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _
    rw [h₀, preimage_univ, inter_univ, hι]
    exact Subtype.range_coe
  have hInv (z : K) : e.symm (z : E) = ξ z := by
    change e₀ (incl.symm (z : E)) = ξ z
    rw [hK.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (Subtype.val : K → E)]
    rfl
  refine ⟨e, he, ?_, hInv⟩
  rw [← hInv z₀]
  exact e.map_target (he.symm ▸ z₀.property)

/-- In normalization coordinates a continuous map whose first projection is
a holomorphic semiconjugacy is analytic, including at a branch point. The
identity map gives the analytic transition between compatible ambient charts. -/
theorem analyticAt_normalization_map {X : Type*} [TopologicalSpace X]
    {π : X → OnePoint ℂ} {A : X → X} {F : OnePoint ℂ → OnePoint ℂ}
    (hA : Continuous A) (hSemiconj : Function.Semiconj π A F)
    (e₁ e₂ : OpenPartialHomeomorph X ℂ) {b₁ b₂ : Bool} {c₁ c₂ : ℂ} {m n : ℕ}
    (hn : 0 < n)
    (h₁ : ∀ w ∈ e₁.target, π (e₁.symm w) ∈ (chart b₁).source ∧
      chart b₁ (π (e₁.symm w)) = c₁ + w ^ m)
    (h₂ : ∀ w ∈ e₂.target, chart b₂ (π (e₂.symm w)) = c₂ + w ^ n)
    {z : ℂ} (hz : z ∈ e₁.target) (hOut : A (e₁.symm z) ∈ e₂.source)
    (hF : AnalyticAt ℂ (chart b₂ ∘ F ∘ (chart b₁).symm) (c₁ + z ^ m)) :
    AnalyticAt ℂ (e₂ ∘ A ∘ e₁.symm) z := by
  let L : ℂ → ℂ := e₂ ∘ A ∘ e₁.symm
  let g : ℂ → ℂ := chart b₂ ∘ F ∘ (chart b₁).symm
  have hg : AnalyticAt ℂ (fun w ↦ g (c₁ + w ^ m) - c₂) z :=
    (hF.comp (f := fun w : ℂ ↦ c₁ + w ^ m) (analyticAt_const.add (analyticAt_id.pow m))).sub
      analyticAt_const
  have hB (w : ℂ) (hw : w ∈ e₁.target) : ContinuousAt (A ∘ e₁.symm) w :=
    hA.continuousAt.comp (e₁.symm.continuousAt hw)
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ e₁.target ∧ A (e₁.symm w) ∈ e₂.source :=
    Eventually.and (e₁.open_target.mem_nhds hz)
      ((hB z hz).eventually_mem (e₂.open_source.mem_nhds hOut))
  have hLc : ∀ᶠ w in 𝓝 z, ContinuousAt L w := by
    filter_upwards [hNear] with w hw
    have h' : ContinuousAt ((e₂ : X → ℂ) ∘ (A ∘ e₁.symm)) w :=
      ContinuousAt.comp (e₂.continuousAt (x := A (e₁.symm w)) hw.2) (hB w hw.1)
    exact h'
  change AnalyticAt ℂ L z
  apply analyticAt_of_continuous_power_factor hg hn hLc
  filter_upwards [hNear] with w hw
  have hLeft : (chart b₁).symm (c₁ + w ^ m) = π (e₁.symm w) := by
    rw [← (h₁ w hw.1).2, (chart b₁).left_inv (h₁ w hw.1).1]
  have hRight := h₂ (L w) (e₂.map_source hw.2)
  change chart b₂ (π (e₂.symm (e₂ (A (e₁.symm w))))) = c₂ + L w ^ n at hRight
  rw [e₂.left_inv hw.2, hSemiconj] at hRight
  change L w ^ n = chart b₂ (F ((chart b₁).symm (c₁ + w ^ m))) - c₂
  rw [hLeft]
  exact eq_sub_of_add_eq' hRight.symm

theorem ForwardImageGerm.iterate_advance_stage {D Y : Type*} [TopologicalSpace D]
    {Φ : ℕ → D → Y} {T : Y → Y} (hΦ : ∀ n, Φ (n + 1) = T ∘ Φ n)
    (n k : ℕ) (a : D) :
    (ForwardImageGerm.advance Φ T hΦ)^[n] (ForwardImageGerm.stage Φ k a) =
      ForwardImageGerm.stage Φ (k + n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ForwardImageGerm.advance_stage]
    rfl

theorem schwarzGraph_saturation_connected {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}
    {γ : ℝ → ℂ} (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hmap : Set.MapsTo (evalRat P Q) (OnePoint.some '' Set.range γ) (OnePoint.some '' Set.range γ))
    (hV : IsOpen V) (hVconn : IsConnected V) (hTrace : Set.range γ ⊆ V)
    (hS : AnalyticOnNhd ℂ S V) (hSΓ : ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) :
    ConnectedSpace (ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S))) := by
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hVconn
  apply ForwardImageGerm.connectedSpace_of_stage_intersections
  intro n
  let Φ := restrictStages V (schwarzGraphStage P Q S)
  let A := schwarzGraphAdvance V P Q S
  let a : V := ⟨γ 0, hTrace (Set.mem_range_self 0)⟩
  let b : V := ⟨P.eval (γ 0) / Q.eval (γ 0),
    hTrace (evalRat_mapsTo_some hmap _ (Set.mem_range_self 0)).2⟩
  have he : ForwardImageGerm.stage Φ 1 a = ForwardImageGerm.stage Φ 0 b := by
    have h := schwarzGraph_advance_on_trace hC hd hγ hmap hV hTrace hS hSΓ 0
    change schwarzGraphAdvance V P Q S (ForwardImageGerm.stage Φ 0 a) =
      ForwardImageGerm.stage Φ 0 b at h
    rw [schwarzGraphAdvance, ForwardImageGerm.advance_stage] at h
    exact h
  have hs₁ : A^[n] (ForwardImageGerm.stage Φ 1 a) = ForwardImageGerm.stage Φ (n + 1) a := by
    unfold A schwarzGraphAdvance
    simpa [Nat.add_comm] using ForwardImageGerm.iterate_advance_stage _ n 1 a
  have hs₀ : A^[n] (ForwardImageGerm.stage Φ 0 b) = ForwardImageGerm.stage Φ n b := by
    unfold A schwarzGraphAdvance
    simpa using ForwardImageGerm.iterate_advance_stage _ n 0 b
  exact ⟨_, ⟨⟨b, rfl⟩, ⟨a, hs₁.symm.trans ((congrArg (A^[n]) he).trans hs₀)⟩⟩⟩

end FurtherNormalization

noncomputable section SchwarzGraphManifold

open Set Function Filter Topology Polynomial SphereCoordinates
open scoped Manifold ContDiff

variable {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}

/-- The normalization of the forward saturation of the initial Schwarz graph. -/
abbrev SchwarzGraphSurface (V : Set ℂ) (P Q : ℂ[X]) (S : ℂ → ℂ) :=
  ForwardImageGerm (restrictStages V (schwarzGraphStage P Q S))

/-- The two sphere coordinates of the center of a normalized branch. -/
noncomputable abbrev schwarzGraphProjection (V : Set ℂ) (P Q : ℂ[X]) (S : ℂ → ℂ) :
    SchwarzGraphSurface V P Q S → OnePoint ℂ × OnePoint ℂ :=
  ForwardImageGerm.center (restrictStages V (schwarzGraphStage P Q S))

theorem continuous_schwarzGraphProjection (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hS : AnalyticOnNhd ℂ S V) :
    Continuous (schwarzGraphProjection V P Q S) :=
  ForwardImageGerm.continuous_center _
    ((schwarzGraph_analytic_stages hC hd hS).continuous_stage_maps _)

private structure SchwarzGraphChart (V : Set ℂ) (P Q : ℂ[X]) (S : ℂ → ℂ)
    (x : SchwarzGraphSurface V P Q S) where
  coord : OpenPartialHomeomorph (SchwarzGraphSurface V P Q S) ℂ
  first : Bool
  second : Bool
  offset : ℂ
  exponent : ℕ
  branch : ℂ → ℂ
  mem_source : x ∈ coord.source
  exponent_pos : 0 < exponent
  analytic_branch : AnalyticOnNhd ℂ branch coord.target
  formula (z : ℂ) (hz : z ∈ coord.target) :
    let w := schwarzGraphProjection V P Q S (coord.symm z)
    w ∈ ((chart first).prod (chart second)).source ∧
      ((chart first).prod (chart second)) w = (offset + z ^ exponent, branch z)

private theorem SchwarzGraphChart.first_formula {x : SchwarzGraphSurface V P Q S}
    (d : SchwarzGraphChart V P Q S x) (z : ℂ) (hz : z ∈ d.coord.target) :
    (schwarzGraphProjection V P Q S (d.coord.symm z)).1 ∈ (chart d.first).source ∧
      chart d.first (schwarzGraphProjection V P Q S (d.coord.symm z)).1 =
        d.offset + z ^ d.exponent :=
  ⟨(d.formula z hz).1.1, (congrArg Prod.fst (d.formula z hz).2)⟩

private theorem SchwarzGraphChart.second_formula {x : SchwarzGraphSurface V P Q S}
    (d : SchwarzGraphChart V P Q S x) (z : ℂ) (hz : z ∈ d.coord.target) :
    (schwarzGraphProjection V P Q S (d.coord.symm z)).2 ∈ (chart d.second).source ∧
      chart d.second (schwarzGraphProjection V P Q S (d.coord.symm z)).2 = d.branch z :=
  ⟨(d.formula z hz).1.2, (congrArg Prod.snd (d.formula z hz).2)⟩

private theorem SchwarzGraphChart.first_mem_source {x : SchwarzGraphSurface V P Q S}
    (d : SchwarzGraphChart V P Q S x) {y : SchwarzGraphSurface V P Q S}
    (hy : y ∈ d.coord.source) :
    (schwarzGraphProjection V P Q S y).1 ∈ (chart d.first).source := by
  simpa only [d.coord.left_inv hy] using
    (d.first_formula (d.coord y) (d.coord.map_source hy)).1

private noncomputable def schwarzGraphChartAt (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (x : SchwarzGraphSurface V P Q S) : SchwarzGraphChart V P Q S x := by
  have hex : Nonempty (SchwarzGraphChart V P Q S x) := by
    obtain ⟨b₁, b₂, K, c, n, G, hK, hn, hG, z₀, ξ, _, hξ, he, hcoord⟩ :=
      schwarzGraph_exists_normalization_chart hC hd hV hS x
    obtain ⟨e, hTarget, hSource, hInv⟩ := exists_partialChart_of_openEmbedding hK z₀ hξ
    refine ⟨⟨e, b₁, b₂, c, n, G, he ▸ hSource, hn, hTarget ▸ hG, ?_⟩⟩
    intro z hz
    have hz' : z ∈ K := hTarget ▸ hz
    rw [hInv ⟨z, hz'⟩]
    exact hcoord ⟨z, hz'⟩
  exact Classical.choice hex

/-- The atlas given by primitive local parametrizations of the graph branches. -/
noncomputable abbrev schwarzGraphChartedSpace (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V) :
    ChartedSpace ℂ (SchwarzGraphSurface V P Q S) where
  atlas := range (fun x ↦ (schwarzGraphChartAt hC hd hV hS x).coord)
  chartAt x := (schwarzGraphChartAt hC hd hV hS x).coord
  mem_chart_source x := (schwarzGraphChartAt hC hd hV hS x).mem_source
  chart_mem_atlas x := mem_range_self x

/-- It suffices to check the ordinary holomorphic transition maps for a complex curve. -/
private theorem isManifold_complex_of_analyticAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X]
    (h : ∀ e e' : OpenPartialHomeomorph X ℂ, e ∈ atlas ℂ X → e' ∈ atlas ℂ X →
      ∀ z ∈ (e.symm.trans e').source, AnalyticAt ℂ (e' ∘ e.symm) z) :
    IsManifold 𝓘(ℂ) ω X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id, range_id, inter_univ, OpenPartialHomeomorph.coe_trans] using
    (show ContDiffOn ℂ ω (e' ∘ e.symm) (e.symm.trans e').source from
      fun z hz ↦ (h e e' he he' z hz).contDiffAt.contDiffWithinAt)

theorem schwarzGraphIsManifold (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V) :
    letI := schwarzGraphChartedSpace hC hd hV hS
    IsManifold 𝓘(ℂ) ω (SchwarzGraphSurface V P Q S) := by
  let := schwarzGraphChartedSpace hC hd hV hS
  apply isManifold_complex_of_analyticAt
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z hz
  let d₁ := schwarzGraphChartAt hC hd hV hS x
  let d₂ := schwarzGraphChartAt hC hd hV hS y
  change AnalyticAt ℂ (d₂.coord ∘ d₁.coord.symm) z
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨hz, hOut⟩ := hz
  change z ∈ d₁.coord.target at hz
  change d₁.coord.symm z ∈ d₂.coord.source at hOut
  apply analyticAt_normalization_map (π := fun w ↦ (schwarzGraphProjection V P Q S w).1)
    (A := id) (F := id) continuous_id
    (fun _ ↦ rfl) d₁.coord d₂.coord d₂.exponent_pos d₁.first_formula
    (fun w hw ↦ (d₂.first_formula w hw).2) hz hOut
  apply SphereCoordinates.analyticAt_chart_transition
  rw [← (d₁.first_formula z hz).2, (chart d₁.first).left_inv (d₁.first_formula z hz).1]
  exact d₂.first_mem_source hOut

private theorem contMDiffAt_of_analyticAt_chart {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    {f : X → Y} {x : X} (hc : ContinuousAt f x)
    (h : AnalyticAt ℂ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x := by
  refine contMDiffAt_iff.mpr ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_comp, comp_id] using h.contDiffAt.contDiffWithinAt

theorem contMDiff_schwarzGraphAdvance (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V) :
    letI := schwarzGraphChartedSpace hC hd hV hS
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (schwarzGraphAdvance V P Q S) := by
  let := schwarzGraphChartedSpace hC hd hV hS
  intro x
  let A := schwarzGraphAdvance V P Q S
  let d₁ := schwarzGraphChartAt hC hd hV hS x
  let d₂ := schwarzGraphChartAt hC hd hV hS (A x)
  apply contMDiffAt_of_analyticAt_chart continuous_schwarzGraphAdvance.continuousAt
  change AnalyticAt ℂ (d₂.coord ∘ A ∘ d₁.coord.symm) (d₁.coord x)
  have hz := d₁.coord.map_source d₁.mem_source
  apply analyticAt_normalization_map continuous_schwarzGraphAdvance
    schwarzGraphAdvance_semiconj_first d₁.coord d₂.coord d₂.exponent_pos d₁.first_formula
    (fun w hw ↦ (d₂.first_formula w hw).2) hz
  · rw [d₁.coord.left_inv d₁.mem_source]
    exact d₂.mem_source
  · rw [← (d₁.first_formula _ hz).2]
    apply SphereCoordinates.analyticAt_evalRat_between_charts hC hd
    rw [(chart d₁.first).left_inv (d₁.first_formula _ hz).1,
      d₁.coord.left_inv d₁.mem_source]
    exact d₂.first_mem_source d₂.mem_source

private noncomputable def SphereCoordinates.chartIndex (w : OnePoint ℂ) : Bool :=
  (exists_chart_mem_source w).choose

private theorem SphereCoordinates.mem_chartIndex_source (w : OnePoint ℂ) :
    w ∈ (chart (chartIndex w)).source :=
  (exists_chart_mem_source w).choose_spec

/-- The finite and reciprocal coordinates provide the complex atlas of the sphere. -/
noncomputable abbrev SphereCoordinates.chartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := range chart
  chartAt w := chart (chartIndex w)
  mem_chart_source := mem_chartIndex_source
  chart_mem_atlas w := mem_range_self (chartIndex w)

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem SphereCoordinates.isManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := by
  apply isManifold_complex_of_analyticAt
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩ z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  exact analyticAt_chart_transition hz.2

theorem SphereCoordinates.contMDiff_evalRat (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (evalRat P Q) := by
  intro x
  apply contMDiffAt_of_analyticAt_chart (SphereCoordinates.continuous_evalRat hC hd).continuousAt
  change AnalyticAt ℂ
    (chart (chartIndex (evalRat P Q x)) ∘ evalRat P Q ∘ (chart (chartIndex x)).symm)
    (chart (chartIndex x) x)
  apply analyticAt_evalRat_between_charts hC hd
  rw [(chart (chartIndex x)).left_inv (mem_chartIndex_source x)]
  exact mem_chartIndex_source _

private theorem analyticAt_sphere_of_chart_formula {f : ℂ → OnePoint ℂ} {g : ℂ → ℂ}
    {b c : Bool} {z : ℂ} (hg : AnalyticAt ℂ g z) (hc : f z ∈ (chart c).source)
    (he : ∀ᶠ w in 𝓝 z, f w ∈ (chart b).source ∧ chart b (f w) = g w) :
    AnalyticAt ℂ (fun w ↦ chart c (f w)) z := by
  have hf₀ := he.self_of_nhds
  have hInv (w : ℂ) (hw : f w ∈ (chart b).source ∧ chart b (f w) = g w) :
      (chart b).symm (g w) = f w := by
    rw [← hw.2, (chart b).left_inv hw.1]
  have ht : AnalyticAt ℂ (chart c ∘ (chart b).symm) (g z) :=
    analyticAt_chart_transition (by rw [hInv z hf₀]; exact hc)
  apply (ht.comp hg).congr
  filter_upwards [he] with w hw
  change chart c ((chart b).symm (g w)) = chart c (f w)
  rw [hInv w hw]

theorem contMDiff_schwarzGraphProjection_first (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V) :
    letI := schwarzGraphChartedSpace hC hd hV hS
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w ↦ (schwarzGraphProjection V P Q S w).1) := by
  let := schwarzGraphChartedSpace hC hd hV hS
  intro x
  let d := schwarzGraphChartAt hC hd hV hS x
  let π := fun w ↦ (schwarzGraphProjection V P Q S w).1
  apply contMDiffAt_of_analyticAt_chart (continuous_schwarzGraphProjection hC hd hS).fst.continuousAt
  change AnalyticAt ℂ (fun z ↦ chart (chartIndex (π x)) (π (d.coord.symm z))) (d.coord x)
  have hz := d.coord.map_source d.mem_source
  apply analyticAt_sphere_of_chart_formula (b := d.first)
    (g := fun z ↦ d.offset + z ^ d.exponent) (analyticAt_const.add (analyticAt_id.pow _))
  · rw [d.coord.left_inv d.mem_source]
    exact mem_chartIndex_source _
  · filter_upwards [d.coord.open_target.mem_nhds hz] with z hz'
    exact d.first_formula z hz'

theorem contMDiff_schwarzGraphProjection_second (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V) :
    letI := schwarzGraphChartedSpace hC hd hV hS
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w ↦ (schwarzGraphProjection V P Q S w).2) := by
  let := schwarzGraphChartedSpace hC hd hV hS
  intro x
  let d := schwarzGraphChartAt hC hd hV hS x
  let π := fun w ↦ (schwarzGraphProjection V P Q S w).2
  apply contMDiffAt_of_analyticAt_chart (continuous_schwarzGraphProjection hC hd hS).snd.continuousAt
  change AnalyticAt ℂ (fun z ↦ chart (chartIndex (π x)) (π (d.coord.symm z))) (d.coord x)
  have hz := d.coord.map_source d.mem_source
  apply analyticAt_sphere_of_chart_formula (b := d.second) (d.analytic_branch _ hz)
  · rw [d.coord.left_inv d.mem_source]
    exact mem_chartIndex_source _
  · filter_upwards [d.coord.open_target.mem_nhds hz] with z hz'
    exact d.second_formula z hz'

end SchwarzGraphManifold

section SchwarzGraphInvolution

open Set Function Filter Topology Polynomial SphereCoordinates
open scoped Manifold ContDiff

/-- An involutive Schwarz reflection is defined on a connected open
neighborhood of the entire trace. -/
theorem exists_schwarzReflection_neighborhood {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ) :
    ∃ (U : Set ℂ) (S : ℂ → ℂ) (r : U ≃ₜ U), IsOpen U ∧ IsConnected U ∧
      Set.range γ ⊆ U ∧ AnalyticOnNhd ℂ S U ∧
      (∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) ∧
      (∀ z : U, (r z : ℂ) = starRingEnd ℂ (S z)) ∧ Involutive r := by
  obtain ⟨V, S, hV, hΓ, hS, hEq⟩ := exists_schwarzFunction hγ
  let R : ℂ → ℂ := fun z ↦ starRingEnd ℂ (S z)
  let E : Set ℂ := {z | R (R z) = z}
  let O := V ∩ interior E
  let W := O ∩ R ⁻¹' O
  have hR (z : ℂ) (hz : z ∈ V) : ContinuousAt R z :=
    Complex.continuous_conj.continuousAt.comp (hS z hz).continuousAt
  have hFix (z : ℂ) (hz : z ∈ Set.range γ) : R z = z := by
    change starRingEnd ℂ (S z) = z
    rw [hEq z hz, starRingEnd_self_apply]
  have hO : IsOpen O := hV.inter isOpen_interior
  have hΓO : Set.range γ ⊆ O := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hΓ (mem_range_self t), mem_interior_iff_mem_nhds.mpr
      (schwarzFunction_eventually_involutive hγ (hS.mono hΓ) hEq t)⟩
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz ↦
    inter_mem (hO.mem_nhds hz.1) ((hR z hz.1.1) (hO.mem_nhds hz.2))
  have hΓW : Set.range γ ⊆ W := fun z hz ↦
    ⟨hΓO hz, show R z ∈ O by rw [hFix z hz]; exact hΓO hz⟩
  have hRR (z : ℂ) (hz : z ∈ W) : R (R z) = z :=
    show z ∈ E from interior_subset hz.1.2
  have hRW : MapsTo R W W := by
    intro z hz
    exact ⟨hz.2, show R (R z) ∈ O by rw [hRR z hz]; exact hz.1⟩
  let U := connectedComponentIn W (γ 0)
  have hp : γ 0 ∈ W := hΓW (mem_range_self 0)
  have hUV : U ⊆ V := fun _ hz ↦ (connectedComponentIn_subset W (γ 0) hz).1.1
  have hRU : MapsTo R U U := by
    have hc : ContinuousOn R W := fun z hz ↦ (hR z hz.1.1).continuousWithinAt
    intro z hz
    have hy := hc.image_connectedComponentIn_subset hp (mem_image_of_mem R hz)
    rw [hFix _ (mem_range_self 0)] at hy
    exact connectedComponentIn_mono (γ 0) (mapsTo_iff_image_subset.mp hRW) hy
  have hRc : Continuous (fun z : U ↦ (⟨R z, hRU z.property⟩ : U)) := by
    have hc : ContinuousOn R U := fun z hz ↦ (hR z (hUV hz)).continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  let r : U ≃ₜ U :=
    { toFun := fun z ↦ ⟨R z, hRU z.property⟩
      invFun := fun z ↦ ⟨R z, hRU z.property⟩
      left_inv := fun z ↦ Subtype.ext (hRR z (connectedComponentIn_subset W (γ 0) z.property))
      right_inv := fun z ↦ Subtype.ext (hRR z (connectedComponentIn_subset W (γ 0) z.property))
      continuous_toFun := hRc
      continuous_invFun := hRc }
  have hconn : IsConnected (Set.range γ) :=
    isConnected_range (continuousOn_univ.mp hγ.1.continuousOn)
  exact ⟨U, S, r, hW.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hp,
    hconn.isPreconnected.subset_connectedComponentIn (mem_range_self 0) hΓW,
    hS.mono hUV, hEq, fun _ ↦ rfl, r.left_inv⟩

variable {D Y : Type*} [TopologicalSpace D]

/-- An ambient symmetry covered by a homeomorphism of the parameter space
acts on the value and image filter of each stage germ. -/
def ForwardImageGerm.mapOfStageHomeomorph (Φ : ℕ → D → Y) (T : Y → Y) (r : D ≃ₜ D)
    (h : ∀ n, Semiconj (Φ n) r T) (x : ForwardImageGerm Φ) : ForwardImageGerm Φ :=
  ⟨(T (center Φ x), Filter.map T x.val.2), by
    obtain ⟨n, a, rfl⟩ := stage_jointly_surjective Φ x
    refine ⟨n, r a, Prod.ext (h n a) ?_⟩
    change Filter.map (Φ n) (𝓝 (r a)) = Filter.map T (Filter.map (Φ n) (𝓝 a))
    rw [← r.map_nhds_eq, Filter.map_map, Filter.map_map, (h n).comp_eq]⟩

theorem ForwardImageGerm.mapOfStageHomeomorph_stage (Φ : ℕ → D → Y) (T : Y → Y)
    (r : D ≃ₜ D) (h : ∀ n, Semiconj (Φ n) r T) (n : ℕ) (a : D) :
    mapOfStageHomeomorph Φ T r h (stage Φ n a) = stage Φ n (r a) := by
  apply Subtype.ext
  refine Prod.ext (h n a).symm ?_
  change Filter.map T (Filter.map (Φ n) (𝓝 a)) = Filter.map (Φ n) (𝓝 (r a))
  rw [← r.map_nhds_eq, Filter.map_map, Filter.map_map, (h n).comp_eq]

theorem ForwardImageGerm.continuous_mapOfStageHomeomorph (Φ : ℕ → D → Y) (T : Y → Y)
    (r : D ≃ₜ D) (h : ∀ n, Semiconj (Φ n) r T) :
    Continuous (mapOfStageHomeomorph Φ T r h) := by
  apply (continuous_iff Φ).mpr
  intro n
  simpa only [Function.comp_def, mapOfStageHomeomorph_stage] using
    (continuous_stage Φ n).comp r.continuous

variable {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}
variable (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r)

include hr hr₂ in
private theorem schwarzGraphStage_semiconj_reflection (n : ℕ) :
    Semiconj (restrictStages V (schwarzGraphStage P Q S) n) r schwarzGraphReflection := by
  intro a
  change schwarzGraphStage P Q S n (r a) = schwarzGraphReflection (schwarzGraphStage P Q S n a)
  induction n with
  | zero =>
    change (OnePoint.some (r a : ℂ), OnePoint.some (S (r a))) =
      (OnePoint.some (starRingEnd ℂ (S a)), OnePoint.some (starRingEnd ℂ a))
    have h := hr (r a)
    rw [hr₂ a] at h
    have hS : S (r a) = starRingEnd ℂ a := by
      simpa only [starRingEnd_self_apply] using (congrArg (starRingEnd ℂ) h).symm
    exact Prod.ext (congrArg OnePoint.some (hr a)) (congrArg OnePoint.some hS)
  | succ n ih =>
    rw [schwarzGraphStage_succ, comp_apply, comp_apply, ih, schwarzGraphReflection_commute]

/-- The Schwarz reflection lifts to the normalized forward saturation. -/
noncomputable def schwarzGraphLiftReflection (P Q : ℂ[X]) (r : V ≃ₜ V)
    (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r) :
    SchwarzGraphSurface V P Q S → SchwarzGraphSurface V P Q S :=
  ForwardImageGerm.mapOfStageHomeomorph _ schwarzGraphReflection r
    (schwarzGraphStage_semiconj_reflection r hr hr₂)

theorem continuous_schwarzGraphLiftReflection :
    Continuous (schwarzGraphLiftReflection P Q r hr hr₂) :=
  ForwardImageGerm.continuous_mapOfStageHomeomorph _ _ _ _

theorem schwarzGraphLiftReflection_involutive :
    Involutive (schwarzGraphLiftReflection P Q r hr hr₂) := by
  intro x
  obtain ⟨n, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective _ x
  rw [schwarzGraphLiftReflection, ForwardImageGerm.mapOfStageHomeomorph_stage,
    ForwardImageGerm.mapOfStageHomeomorph_stage, hr₂]

theorem schwarzGraphLiftReflection_commute :
    Function.Commute (schwarzGraphLiftReflection P Q r hr hr₂) (schwarzGraphAdvance V P Q S) := by
  intro x
  obtain ⟨n, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective _ x
  simp only [schwarzGraphLiftReflection, schwarzGraphAdvance,
    ForwardImageGerm.advance_stage, ForwardImageGerm.mapOfStageHomeomorph_stage]

theorem schwarzGraphLiftReflection_fixes_trace {γ : ℝ → ℂ}
    (hTrace : Set.range γ ⊆ V) (hEq : ∀ z ∈ Set.range γ, S z = starRingEnd ℂ z) (t : ℝ) :
    let a : V := ⟨γ t, hTrace (mem_range_self t)⟩
    let x := ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0 a
    schwarzGraphLiftReflection P Q r hr hr₂ x = x := by
  dsimp only
  rw [schwarzGraphLiftReflection, ForwardImageGerm.mapOfStageHomeomorph_stage]
  congr 1
  apply Subtype.ext
  rw [hr]
  change starRingEnd ℂ (S (γ t)) = γ t
  rw [hEq _ (mem_range_self t), starRingEnd_self_apply]

private theorem SphereCoordinates.chart_conj (b : Bool) (w : OnePoint ℂ) :
    chart b (OnePoint.map (starRingEnd ℂ) w) = starRingEnd ℂ (chart b w) := by
  cases b
  · induction w using OnePoint.rec with
    | infty => change (0 : ℂ) = starRingEnd ℂ 0; simp
    | coe z => rfl
  · induction w using OnePoint.rec with
    | infty => change (0 : ℂ) = starRingEnd ℂ 0; simp
    | coe z => exact (map_inv₀ (starRingEnd ℂ) z).symm

private theorem SphereCoordinates.conj_mem_chart_source_iff (b : Bool) (w : OnePoint ℂ) :
    OnePoint.map (starRingEnd ℂ) w ∈ (chart b).source ↔ w ∈ (chart b).source := by
  cases b
  · induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) ≠ OnePoint.infty ↔
        (z : OnePoint ℂ) ≠ OnePoint.infty
      simp
  · induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) ↔
        (z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)
      simp

/-- In every chart of the constructed atlas the lifted reflection is
antiholomorphic, including above critical points of the projection. -/
theorem analyticAt_schwarzGraphLiftReflection (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (x : SchwarzGraphSurface V P Q S) :
    letI := schwarzGraphChartedSpace hC hd hV hS
    let R := schwarzGraphLiftReflection P Q r hr hr₂
    AnalyticAt ℂ ((starRingEnd ℂ) ∘ chartAt ℂ (R x) ∘ R ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := by
  let R := schwarzGraphLiftReflection P Q r hr hr₂
  let d₁ := schwarzGraphChartAt hC hd hV hS x
  let d₂ := schwarzGraphChartAt hC hd hV hS (R x)
  let z := d₁.coord x
  let L : ℂ → ℂ := (starRingEnd ℂ) ∘ d₂.coord ∘ R ∘ d₁.coord.symm
  let f : ℂ → OnePoint ℂ := fun w ↦ (schwarzGraphProjection V P Q S (d₁.coord.symm w)).2
  have hz : z ∈ d₁.coord.target := d₁.coord.map_source d₁.mem_source
  have hx : d₁.coord.symm z = x := d₁.coord.left_inv d₁.mem_source
  have hR (w : ℂ) (hw : w ∈ d₁.coord.target) : ContinuousAt (R ∘ d₁.coord.symm) w :=
    (continuous_schwarzGraphLiftReflection (P := P) (Q := Q) r hr hr₂).continuousAt.comp
      (d₁.coord.symm.continuousAt hw)
  have hOut : R (d₁.coord.symm z) ∈ d₂.coord.source := hx.symm ▸ d₂.mem_source
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ d₁.coord.target ∧ R (d₁.coord.symm w) ∈ d₂.coord.source :=
    (d₁.coord.open_target.eventually_mem hz).and
      ((hR z hz).eventually_mem (d₂.coord.open_source.mem_nhds hOut))
  have hLc : ∀ᶠ w in 𝓝 z, ContinuousAt L w := by
    filter_upwards [hNear] with w hw
    have h' : ContinuousAt ((d₂.coord : SchwarzGraphSurface V P Q S → ℂ) ∘
        (R ∘ d₁.coord.symm)) w :=
      ContinuousAt.comp (d₂.coord.continuousAt (x := R (d₁.coord.symm w)) hw.2) (hR w hw.1)
    exact Complex.continuous_conj.continuousAt.comp h'
  have hFirst (w : ℂ) :
      (schwarzGraphProjection V P Q S (R (d₁.coord.symm w))).1 =
        OnePoint.map (starRingEnd ℂ) (f w) := rfl
  have hF : AnalyticAt ℂ (fun w ↦ chart d₂.first (f w)) z := by
    apply analyticAt_sphere_of_chart_formula (b := d₁.second) (d₁.analytic_branch _ hz)
    · apply (SphereCoordinates.conj_mem_chart_source_iff _ _).mp
      rw [← hFirst z]
      exact d₂.first_mem_source hOut
    · filter_upwards [d₁.coord.open_target.mem_nhds hz] with w hw
      exact d₁.second_formula w hw
  change AnalyticAt ℂ L z
  apply analyticAt_of_continuous_power_factor (hF.sub analyticAt_const) d₂.exponent_pos hLc
  filter_upwards [hNear] with w hw
  have he := (d₂.first_formula (d₂.coord (R (d₁.coord.symm w))) (d₂.coord.map_source hw.2)).2
  rw [d₂.coord.left_inv hw.2, hFirst w, SphereCoordinates.chart_conj] at he
  have he' := congrArg (starRingEnd ℂ) he
  rw [starRingEnd_self_apply, map_add, map_pow] at he'
  exact eq_sub_of_add_eq' he'.symm

end SchwarzGraphInvolution

section SchwarzGraphTrace

open Set Function Filter Topology Polynomial

variable {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}

/-- The initial lift of the parametrized oval. -/
noncomputable def schwarzGraphLiftCurve (P Q : ℂ[X]) (S : ℂ → ℂ)
    (hTrace : range γ ⊆ V) (t : ℝ) : SchwarzGraphSurface V P Q S :=
  ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0
    ⟨γ t, hTrace (mem_range_self _)⟩

theorem continuous_schwarzGraphLiftCurve (hγ : Continuous γ) (hTrace : range γ ⊆ V) :
    Continuous (schwarzGraphLiftCurve P Q S hTrace) :=
  (ForwardImageGerm.continuous_stage _ 0).comp (hγ.subtype_mk _)

theorem schwarzGraphLiftCurve_periodic (hγ : Periodic γ 1) (hTrace : range γ ⊆ V) :
    Periodic (schwarzGraphLiftCurve P Q S hTrace) 1 := by
  intro t
  exact congrArg (ForwardImageGerm.stage _ 0) (Subtype.ext (hγ t))

theorem schwarzGraphLiftCurve_injOn (hγ : InjOn γ (Ico 0 1)) (hTrace : range γ ⊆ V) :
    InjOn (schwarzGraphLiftCurve P Q S hTrace) (Ico 0 1) := by
  intro t ht u hu he
  exact hγ ht hu (OnePoint.coe_injective
    (congrArg (fun x ↦ (schwarzGraphProjection V P Q S x).1) he))

theorem isCompact_range_schwarzGraphLiftCurve (hγ : IsAnalyticJordanCurve γ)
    (hTrace : range γ ⊆ V) : IsCompact (range (schwarzGraphLiftCurve P Q S hTrace)) :=
  (schwarzGraphLiftCurve_periodic hγ.2.1 hTrace).compact_of_continuous one_ne_zero
    (continuous_schwarzGraphLiftCurve (continuousOn_univ.mp hγ.1.continuousOn) hTrace)

/-- The dynamics on the lifted oval is conjugate by the first projection
to the dynamics on the original oval. -/
theorem schwarzGraphAdvance_bijOn_liftedCurve
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z) :
    let C := range (schwarzGraphLiftCurve P Q S hTrace)
    BijOn (schwarzGraphAdvance V P Q S) C C := by
  let g := schwarzGraphLiftCurve P Q S hTrace
  let A := schwarzGraphAdvance V P Q S
  let π := fun x ↦ (schwarzGraphProjection V P Q S x).1
  let C := range g
  let D := OnePoint.some '' range γ
  have hπ : BijOn π C D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨γ t, mem_range_self t, rfl⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ hu
      have he : γ t = γ u := OnePoint.coe_injective hu
      exact congrArg (ForwardImageGerm.stage _ 0) (Subtype.ext he)
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨g t, mem_range_self t, rfl⟩
  have hA : MapsTo A C C := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := (evalRat_mapsTo_some hF.mapsTo _ (mem_range_self t)).2
    exact ⟨u, (congrArg (ForwardImageGerm.stage _ 0) (Subtype.ext hu)).trans
      (schwarzGraph_advance_on_trace hC hd hγ hF.mapsTo hV hTrace hS hEq t).symm⟩
  have hs : Semiconj π A (evalRat P Q) := schwarzGraphAdvance_semiconj_first
  refine ⟨hA, fun x hx y hy he ↦ hπ.injOn hx hy
    (hF.injOn (hπ.mapsTo hx) (hπ.mapsTo hy) ((hs x).symm.trans
      ((congrArg π he).trans (hs y)))), ?_⟩
  intro x hx
  obtain ⟨z, hz, hz'⟩ := hF.surjOn (hπ.mapsTo hx)
  obtain ⟨w, hw, hw'⟩ := hπ.surjOn hz
  exact ⟨w, hw, hπ.injOn (hA hw) hx ((hs w).trans (hw' ▸ hz'))⟩

/-- The first projection has a continuous local section at every point of the original oval. -/
theorem schwarzGraph_exists_local_section (hV : IsOpen V) (hTrace : range γ ⊆ V) (t : ℝ) :
    ∃ lift : ℂ → SchwarzGraphSurface V P Q S,
      lift (γ t) = schwarzGraphLiftCurve P Q S hTrace t ∧ ContinuousAt lift (γ t) ∧
      ∀ᶠ z in 𝓝 (γ t), (schwarzGraphProjection V P Q S (lift z)).1 = OnePoint.some z := by
  let Φ := restrictStages V (schwarzGraphStage P Q S)
  let a : V := ⟨γ t, hTrace (mem_range_self t)⟩
  let f := ForwardImageGerm.stage Φ 0
  let lift : ℂ → SchwarzGraphSurface V P Q S := Subtype.val.extend f (fun _ ↦ f a)
  have hEq (z : V) : lift z = f z := Subtype.val_injective.extend_apply f _ z
  refine ⟨lift, hEq a, ?_, ?_⟩
  · apply (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := a)).mp
    have he : lift ∘ Subtype.val = f := funext hEq
    rw [he]
    exact (ForwardImageGerm.continuous_stage Φ 0).continuousAt
  · filter_upwards [hV.mem_nhds a.property] with z hz
    rw [show lift z = f ⟨z, hz⟩ from hEq ⟨z, hz⟩]
    rfl

end SchwarzGraphTrace

section EntireAffine

open Asymptotics Bornology Filter Function Metric Polynomial Set Topology

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Complex/Liouville.lean#L174
private theorem exists_eq_polynomial_eval_of_isBigO_pow {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval := by
  induction n generalizing f with
  | zero =>
    have hb : f =O[cocompact ℂ] (1 : ℂ → ℝ) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine hg.trans <| isBigO_of_le _ fun _ ↦ ?_
      simp
    obtain ⟨c, rfl⟩ := hf.exists_eq_const_of_bounded
      (hf.continuous.isBounded_range_iff_isBigO.mpr hb)
    exact ⟨C c, by simp, by ext; simp⟩
  | succ n ih =>
    have h : (f · - f 0) =O[cobounded ℂ] (· ^ (n + 1)) := by
      refine hg.sub <| (isBigO_const_one ℂ (f 0) _).trans ?_
      simpa using isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le (n + 1))
    have key : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      refine ((isBigO_refl (·⁻¹) _).mul h).congr' ?_ ?_
      all_goals
        filter_upwards [eventually_ne_cobounded (0 : ℂ)]
        grind [dslope_of_ne, slope_def_field]
    have hds : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)).mpr hf.differentiableOn)
    obtain ⟨q, hqn, hq⟩ := ih hds key
    refine ⟨X * q + C (f 0), ?_, ?_⟩
    · grw [natDegree_add_C, natDegree_mul_le, natDegree_X_le, hqn, add_comm]
    · ext z
      grind [sub_smul_dslope f 0 z, smul_eq_mul, eval_add, eval_mul, eval_X, eval_C]

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/InjectiveEntireIsAffine.lean#L98
private theorem bigO_pow_of_meromorphic_inv {f : ℂ → ℂ}
    (hm : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∃ n : ℕ, f =O[cobounded ℂ] (fun z : ℂ => z ^ n) := by
  obtain ⟨n, hn⟩ := hm
  let g (w : ℂ) := (w - 0) ^ n • f w⁻¹
  have hg : ContinuousAt g 0 := hn.continuousAt
  let K : ℝ := ‖g 0‖ + 1
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ < K :=
    hg.norm.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hnonzero : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.mp hz
  refine ⟨n, IsBigO.of_bound K ?_⟩
  filter_upwards [hinv.eventually hnear, hnonzero] with z hb hz
  change ‖(z⁻¹ - 0) ^ n • f ((z⁻¹)⁻¹)‖ < K at hb
  rw [sub_zero, inv_inv, smul_eq_mul, norm_mul, inv_pow, norm_inv] at hb
  have hp : 0 < ‖z ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ hz)
  calc
    ‖f z‖ = ‖z ^ n‖ * (‖z ^ n‖⁻¹ * ‖f z‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ ‖z ^ n‖ * K := mul_le_mul_of_nonneg_left hb.le hp.le
    _ = K * ‖z ^ n‖ := mul_comm _ _

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/InjectiveEntireIsAffine.lean#L122
private theorem natDegree_le_one_of_injective_eval (p : ℂ[X])
    (hi : Function.Injective p.eval) : p.natDegree ≤ 1 := by
  by_contra! hlarge
  have hder_ne : p.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, p.derivative.eval a ≠ 0 := by
    by_contra! h
    apply hder_ne
    apply Polynomial.funext
    intro x
    rw [eval_zero]
    exact h x
  let q := p - C (p.eval a)
  have hqdeg : q.natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hqex : q.natDegree - 1 ≠ 0 := by omega
  have hcard : q.roots.card = q.natDegree := (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  have hr : q.roots = Multiset.replicate q.natDegree a := by
    refine Multiset.eq_replicate.mpr ⟨hcard, fun b hb => hi ?_⟩
    exact (Polynomial.mem_roots_sub_C'.mp hb).2
  have hrepr : q = C q.leadingCoeff * (X - C a) ^ q.natDegree := by
    simpa only [hr, Multiset.map_replicate, Multiset.prod_replicate] using
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have heval := congrArg (fun r : ℂ[X] => r.derivative.eval a) hrepr
  apply ha
  calc
    p.derivative.eval a = q.derivative.eval a := by simp [q]
    _ = 0 := by
      rw [heval]
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hqex]

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/CasoratiWeierstrass.lean#L30
theorem casoratiWeierstrass
    {c : ℂ} {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball c r \ {c}))
    (hess : ¬ MeromorphicAt f c) :
    Dense (f '' (Metric.ball c r \ {c})) := by
  by_contra hnd
  obtain ⟨w, hw⟩ : ∃ w, w ∉ closure (f '' (Metric.ball c r \ {c})) := by
    by_contra hcon
    push Not at hcon
    exact hnd hcon
  have hfar : ∃ ε > 0, ∀ b ∈ f '' (Metric.ball c r \ {c}), ε ≤ dist w b := by
    by_contra hcon
    push Not at hcon
    rw [Metric.mem_closure_iff] at hw
    exact hw hcon
  obtain ⟨ε, hε, hball⟩ := hfar
  have hnorm_le : ∀ z ∈ Metric.ball c r \ {c}, ε ≤ ‖f z - w‖ := by
    intro z hz
    have hmem : f z ∈ f '' (Metric.ball c r \ {c}) := ⟨z, hz, rfl⟩
    have hle : ε ≤ dist w (f z) := hball _ hmem
    rw [dist_eq_norm, norm_sub_rev] at hle
    exact hle
  have hne : ∀ z ∈ Metric.ball c r \ {c}, f z - w ≠ 0 := by
    intro z hz
    have hpos : 0 < ‖f z - w‖ := lt_of_lt_of_le hε (hnorm_le z hz)
    exact norm_ne_zero_iff.mp (ne_of_gt hpos)
  have hsub : DifferentiableOn ℂ (fun z => f z - w) (Metric.ball c r \ {c}) :=
    hf.sub_const w
  have hginv : DifferentiableOn ℂ ((fun z => f z - w)⁻¹) (Metric.ball c r \ {c}) :=
    hsub.inv hne
  have hbdd : BddAbove (norm ∘ ((fun z => f z - w)⁻¹) '' (Metric.ball c r \ {c})) := by
    refine ⟨ε⁻¹, ?_⟩
    rw [mem_upperBounds]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    change ‖(f z - w)⁻¹‖ ≤ ε⁻¹
    rw [norm_inv, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hε (hnorm_le z hz)
  have hG : DifferentiableOn ℂ
      (Function.update ((fun z => f z - w)⁻¹) c
        (limUnder (𝓝[≠] c) ((fun z => f z - w)⁻¹)))
      (Metric.ball c r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds c hr) hginv hbdd
  have hGan : AnalyticAt ℂ (Function.update ((fun z => f z - w)⁻¹) c
      (limUnder (𝓝[≠] c) ((fun z => f z - w)⁻¹))) c :=
    hG.analyticAt (Metric.ball_mem_nhds c hr)
  have hGmer : MeromorphicAt (Function.update ((fun z => f z - w)⁻¹) c
      (limUnder (𝓝[≠] c) ((fun z => f z - w)⁻¹))) c :=
    hGan.meromorphicAt
  have hGinv : MeromorphicAt ((Function.update ((fun z => f z - w)⁻¹) c
      (limUnder (𝓝[≠] c) ((fun z => f z - w)⁻¹)))⁻¹) c :=
    hGmer.inv
  have hcongr : (Function.update ((fun z => f z - w)⁻¹) c
      (limUnder (𝓝[≠] c) ((fun z => f z - w)⁻¹)))⁻¹ =ᶠ[𝓝[≠] c] (fun z => f z - w) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ c := by simpa using hz
    rw [Pi.inv_apply, Function.update_of_ne hzne _ _]
    change ((f z - w)⁻¹)⁻¹ = f z - w
    exact inv_inv _
  have hsubmer : MeromorphicAt (fun z => f z - w) c :=
    (MeromorphicAt.meromorphicAt_congr hcongr).mp hGinv
  have hfmer : MeromorphicAt f c := by
    have hconst : MeromorphicAt (fun _ : ℂ => w) c := MeromorphicAt.const w c
    have hadd := hsubmer.add hconst
    have heq : (fun z => f z - w) + (fun _ : ℂ => w) = f := by
      funext z
      simp [Pi.add_apply, sub_add_cancel]
    rwa [heq] at hadd
  exact hess hfmer

/-- Casorati–Weierstrass and Baire category rule out an essential puncture
for a holomorphic function with finite fibers. -/
theorem meromorphicAt_of_finite_fibers_punctured {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r \ {c}))
    (hFin : ∀ y, ((ball c r \ {c}) ∩ f ⁻¹' {y}).Finite) :
    MeromorphicAt f c := by
  by_contra hEss
  let R : ℕ → ℝ := fun n ↦ min r (1 / ((n : ℝ) + 1))
  let U : ℕ → Set ℂ := fun n ↦ ball c (R n) \ {c}
  have hR (n : ℕ) : 0 < R n := lt_min hr (by positivity)
  have hU (n : ℕ) : IsOpen (U n) := isOpen_ball.sdiff isClosed_singleton
  have hSub (n : ℕ) : U n ⊆ ball c r \ {c} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hA {z : ℂ} (hz : z ∈ ball c r \ {c}) : AnalyticAt ℂ f z :=
    hf.analyticAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  have hNon {z : ℂ} (hz : z ∈ ball c r \ {c}) :
      ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
    intro he
    have hNear : ((ball c r \ {c}) ∩ f ⁻¹' {f z}) ∈ 𝓝 z :=
      inter_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz) he
    exact (infinite_of_mem_nhds z hNear) (hFin (f z))
  have hOpen (n : ℕ) : IsOpen (f '' U n) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    rw [← map_nhds_analyticAt (hA (hSub n hz)) (hNon (hSub n hz))]
    exact Filter.mem_map.mpr (mem_of_superset ((hU n).mem_nhds hz)
      (fun w hw ↦ mem_image_of_mem f hw))
  have hDense (n : ℕ) : Dense (f '' U n) :=
    casoratiWeierstrass (hR n) (hf.mono (hSub n)) hEss
  obtain ⟨y, hy⟩ := (dense_iInter_of_isOpen_nat hOpen hDense).nonempty
  let E := (ball c r \ {c}) ∩ f ⁻¹' {y}
  have hc : c ∈ Eᶜ := by simp [E]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hFin y).isClosed.isOpen_compl.mem_nhds hc)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨z, hz, he⟩ := mem_iInter.mp hy n
  exact hball (ball_subset_ball ((min_le_right _ _).trans hn.le) hz.1) ⟨hSub n hz, he⟩

private theorem exists_eq_polynomial_eval_of_finite_fibers {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hFin : ∀ y, (f ⁻¹' {y}).Finite) :
    ∃ p : Polynomial ℂ, f = p.eval := by
  have hMer : MeromorphicAt (fun z ↦ f z⁻¹) 0 := by
    refine meromorphicAt_of_finite_fibers_punctured zero_lt_one ?_ fun y ↦ ?_
    · exact hf.differentiableOn.comp
        (differentiableOn_id.inv (fun z hz ↦ show z ≠ 0 from hz.2)) (mapsTo_univ _ _)
    · exact ((hFin y).preimage inv_injective.injOn).subset inter_subset_right
  obtain ⟨n, hn⟩ := bigO_pow_of_meromorphic_inv hMer
  obtain ⟨p, _, he⟩ := exists_eq_polynomial_eval_of_isBigO_pow hf hn
  exact ⟨p, he⟩

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/InjectiveEntireIsAffine.lean#L158
theorem exists_affine_of_differentiable_injective
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hinj : Function.Injective f) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, f z = a * z + b := by
  obtain ⟨p, hp⟩ := exists_eq_polynomial_eval_of_finite_fibers hf
    (fun y ↦ (finite_singleton y).preimage hinj.injOn)
  rw [hp] at hinj ⊢
  have hform := Polynomial.eq_X_add_C_of_natDegree_le_one
    (natDegree_le_one_of_injective_eval p hinj)
  have hcoef : p.coeff 1 ≠ 0 := by
    intro hz
    have hconst : p = C (p.coeff 0) := hform.trans (by simp [hz])
    exact zero_ne_one (hinj (show p.eval 0 = p.eval 1 by rw [hconst, eval_C, eval_C]))
  refine ⟨p.coeff 1, p.coeff 0, hcoef, fun z => ?_⟩
  simpa only [eval_add, eval_mul, eval_X, eval_C] using
    congrArg (Polynomial.eval z) hform

end EntireAffine

section SchwarzGraphPlane

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff

private theorem analyticAt_map_to_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : ℂ → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (z : ℂ) :
    AnalyticAt ℂ (chartAt ℂ (f z) ∘ f) z := by
  apply ContDiffAt.analyticAt
  have hd := (contMDiffAt_iff.mp (hf z)).2
  simpa [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, contDiffWithinAt_univ] using hd

private theorem not_injOn_Ico_of_periodic_real {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Periodic f 1) : ¬ InjOn f (Ico 0 1) := by
  intro h
  have hne : f 0 ≠ f (1 / 2) := fun he ↦ by
    have hh := h (by norm_num : (0 : ℝ) ∈ Ico 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) he
    norm_num at hh
  wlog hlt : f 0 < f (1 / 2) generalizing f with IH
  · have hrev : f (1 / 2) < f 0 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    apply IH (f := fun t ↦ -f t) hc.neg
    · intro t
      exact congrArg Neg.neg (hp t)
    · intro t ht u hu he
      exact h ht hu (neg_injective he)
    · exact ne_of_lt (neg_lt_neg hrev)
    · exact neg_lt_neg hrev
  have hp₀ : f 1 = f 0 := by simpa only [zero_add] using hp 0
  let a := (f 0 + f (1 / 2)) / 2
  have ha₀ : f 0 < a := by dsimp [a]; linarith
  have ha₁ : a < f (1 / 2) := by dsimp [a]; linarith
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hc.continuousOn (show a ∈ Ioo (f 0) (f (1 / 2)) from ⟨ha₀, ha₁⟩)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hc.continuousOn (show a ∈ Ioo (f 1) (f (1 / 2)) from ⟨hp₀.symm ▸ ha₀, ha₁⟩)
  have hst := h ⟨hs.1.le, hs.2.trans (by norm_num)⟩
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2⟩ (hs'.trans ht'.symm)
  exact (ne_of_lt (hs.2.trans ht.1)) hst

private theorem not_fixed_affine_conjugate_curve {g : ℝ → ℂ}
    (hc : Continuous g) (hp : Periodic g 1) (hi : InjOn g (Ico 0 1))
    {a b : ℂ} (ha : a ≠ 0) (he : ∀ t, starRingEnd ℂ (g t) = a * g t + b) : False := by
  let u := g 0
  let v := g (1 / 2) - u
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hh := hi (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) (by norm_num : (0 : ℝ) ∈ Ico 0 1) h
    norm_num at hh
  let k : ℝ → ℂ := fun t ↦ (g t - u) / v
  have hsub (t : ℝ) : starRingEnd ℂ (g t - u) = a * (g t - u) := by
    simp only [map_sub, u, he]
    ring
  have hReal (t : ℝ) : ((k t).re : ℂ) = k t := Complex.conj_eq_iff_re.mp (by
    change starRingEnd ℂ ((g t - u) / v) = _
    rw [map_div₀, hsub t, show starRingEnd ℂ v = a * v from hsub (1 / 2)]
    exact mul_div_mul_left _ _ ha)
  have hc' : Continuous fun t ↦ (k t).re :=
    Complex.continuous_re.comp ((hc.sub continuous_const).div_const _)
  have hp' : Periodic (fun t ↦ (k t).re) 1 := by
    intro t
    simp only [k, hp t]
  apply not_injOn_Ico_of_periodic_real hc' hp'
  intro s hs t ht hst
  apply hi hs ht
  change (k s).re = (k t).re at hst
  have hk : k s = k t := by rw [← hReal s, ← hReal t, hst]
  exact sub_left_inj.mp ((div_left_inj' hv).mp hk)

end SchwarzGraphPlane

section NonexpandingCover

open Set Function Filter Topology
open scoped Manifold ContDiff

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Compact/Cover.lean#L95
private theorem exists_compact_lift_of_open_surjection {E X : Type*}
    [TopologicalSpace E] [WeaklyLocallyCompactSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hc : Continuous p) (ho : IsOpenMap p) (hp : Surjective p)
    {C : Set X} (hC : IsCompact C) : ∃ K : Set E, IsCompact K ∧ p '' K = C := by
  classical
  choose e he using hp
  choose L hK hN using fun x ↦ exists_compact_mem_nhds (e x)
  have hCover : C ⊆ ⋃ x, p '' interior (L x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, e x, mem_interior_iff_mem_nhds.mpr (hN x), he x⟩
  obtain ⟨J, hJ⟩ := hC.elim_finite_subcover (fun x ↦ p '' interior (L x))
    (fun x ↦ ho _ isOpen_interior) hCover
  let K := (⋃ x ∈ J, L x) ∩ p ⁻¹' C
  refine ⟨K, (J.isCompact_biUnion fun x _ ↦ hK x).inter_right (hC.isClosed.preimage hc), ?_⟩
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro x hx
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp (hJ hx)
    exact ⟨z, ⟨mem_iUnion₂.mpr ⟨i, hi, interior_subset hz⟩, hx⟩, rfl⟩

/-- A nonexpanding lift through a cover with transitive isometric deck
transformations permits uniform control of all iterates above a compact invariant set. -/
theorem inFatouSet_of_nonexpanding_cover {E X : Type*}
    [MetricSpace E] [WeaklyLocallyCompactSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : IsCoveringMap p) (hSurj : Surjective p)
    (hDeck : ∀ x y, p x = p y → ∃ D : E → E, Isometry D ∧ p ∘ D = p ∧ D x = y)
    {F : OnePoint ℂ → OnePoint ℂ} {A : X → X} {B : E → E} {π : X → OnePoint ℂ}
    {C : Set X} (hC : IsCompact C) (hAC : MapsTo A C C)
    (hB : LipschitzWith 1 B) (hBA : Semiconj p B A)
    (hπ : Continuous π) (hπC : MapsTo π C (range OnePoint.some))
    (hA : Semiconj π A F)
    {z₀ : ℂ} {s : ℂ → X} (hz₀ : s z₀ ∈ C) (hs : ContinuousAt s z₀)
    (hsec : ∀ᶠ z in 𝓝 z₀, π (s z) = OnePoint.some z) :
    InFatouSet F (OnePoint.some z₀) := by
  obtain ⟨K, hK, hKC⟩ := exists_compact_lift_of_open_surjection hp.continuous hp.isOpenMap hSurj hC
  obtain ⟨a, ha⟩ := hSurj (s z₀)
  obtain ⟨e, he, heq⟩ := hp.isLocalHomeomorph a
  have has : s z₀ ∈ e.target := by rw [← ha, heq]; exact e.map_source he
  let lift := e.symm ∘ s
  have hNear : ∀ᶠ z in 𝓝 z₀, s z ∈ e.target :=
    hs.eventually_mem (e.open_target.mem_nhds has)
  have hLift : ∀ᶠ z in 𝓝 z₀, p (lift z) = s z := by
    filter_upwards [hNear] with z hz
    rw [show lift z = e.symm (s z) from rfl, heq, e.right_inv hz]
  have hLp : ContinuousAt lift z₀ := (e.symm.continuousAt has).comp hs
  refine inFatouSet_of_nonexpanding_lifts hK (hπ.comp hp.continuous) ?_ hLp ?_ fun n ↦ ?_
  · intro x hx
    exact hπC (hKC ▸ mem_image_of_mem p hx)
  · filter_upwards [hLift, hsec] with z hz hz'
    simpa only [comp_apply, hz] using hz'
  · have hAt : p (B^[n] (lift z₀)) ∈ C := by
      rw [hBA.iterate_right n, hLift.self_of_nhds]
      exact hAC.iterate n hz₀
    obtain ⟨w, hw, hw'⟩ := hKC.symm ▸ hAt
    obtain ⟨D, hD, hDp, hDw⟩ := hDeck _ _ hw'.symm
    refine ⟨D ∘ B^[n], by simpa using hD.lipschitz.comp (hB.iterate n), ?_, ?_⟩
    · intro y
      simp only [comp_apply]
      rw [show p (D (B^[n] y)) = p (B^[n] y) from congrFun hDp _,
        hBA.iterate_right n, hA.iterate_right n]
    · change D (B^[n] (lift z₀)) ∈ K
      rw [hDw]
      exact hw

end NonexpandingCover

end OMA.S_mo_116040

noncomputable section

open Complex Filter Function Set Topology
open scoped Manifold

namespace TauCeti

open IsManifold

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {f : X → Y} {x : X}

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Complex/Chart.lean#L261
/-- A map that is holomorphic near `x` has an analytic representative in any charts of the
maximal atlases at `x` and `f x`. -/
theorem analyticAt_chart_comp_comp_symm {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 Y) (hx : x ∈ e.source) (hfx : f x ∈ e'.source)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    AnalyticAt ℂ (fun z ↦ e' (f (e.symm z))) (e x) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hcont : Tendsto (fun z ↦ f (e.symm z)) (𝓝 (e x)) (𝓝 (f x)) :=
    hf.self_of_nhds.continuousAt.tendsto.comp (e.tendsto_symm hx)
  filter_upwards [e.open_target.mem_nhds (e.map_source hx), (e.tendsto_symm hx).eventually hf,
    hcont.eventually (e'.open_source.mem_nhds hfx)] with z hz hfz hfz'
  have := ((mdifferentiableWithinAt_iff_of_mem_maximalAtlas he he' (e.map_target hz) hfz').1
    (mdifferentiableWithinAt_univ.2 hfz)).2
  simpa [mfld_simps, differentiableWithinAt_univ, Function.comp_def, e.right_inv hz] using this

/-- A function to a complete complex normed space that is holomorphic near `x` has an analytic
representative in the preferred chart at `x`. -/
theorem analyticAt_comp_chartAt_symm [IsManifold 𝓘(ℂ) 1 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : X → E} (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) g y) :
    AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    let e := chartAt ℂ x
    have hx : x ∈ e.source := mem_chart_source ℂ x
    filter_upwards [e.open_target.mem_nhds (e.map_source hx), (e.tendsto_symm hx).eventually hg]
      with z hz hgz
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hgz.comp z (hs.mdifferentiableAt one_ne_zero))


end TauCeti

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Complex/RiemannSurface/IdentityTheorem.lean#L50
namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-- A map holomorphic near `x` which is not constant near `x` is not constant near any point
close to `x`: its chart representative is analytic on a disc about the coordinate of `x`, and
constancy of the representative near one point of the disc would spread to the whole disc. -/
theorem eventually_not_eventuallyConst {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) (hne : ¬ EventuallyConst f (𝓝 x)) :
    ∀ᶠ x' in 𝓝 x, ¬ EventuallyConst f (𝓝 x') := by
  set c := chartAt ℂ x
  set c' := chartAt ℂ (f x)
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hFa : AnalyticAt ℂ (fun z ↦ c' (f (c.symm z))) (c x) :=
    analyticAt_chart_comp_comp_symm (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas (f x)) hcx hc'fx hf
  obtain ⟨r, hr, hFr⟩ := Metric.eventually_nhds_iff.1 hFa.eventually_analyticAt
  have hFB : AnalyticOnNhd ℂ (fun z ↦ c' (f (c.symm z))) (Metric.ball (c x) r) := fun z hz ↦
    hFr (Metric.mem_ball.1 hz)
  have hball : Metric.ball (c x) r ∈ 𝓝 (c x) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  filter_upwards [(c.continuousAt hcx).eventually hball, c.open_source.mem_nhds hcx] with x' hx'B
    hx'c hcon
  -- The representative is constant near `c x'`, hence on the whole disc, hence near `c x`.
  have hFc : EventuallyConst (fun z ↦ c' (f (c.symm z))) (𝓝 (c x')) :=
    (hcon.comp_tendsto (c.tendsto_symm hx'c)).comp c'
  obtain ⟨d, hd⟩ := hFc.eventuallyEq_const
  have hFx : EventuallyConst (fun z ↦ c' (f (c.symm z))) (𝓝 (c x)) :=
    eventuallyConst_iff_exists_eventuallyEq.2 ⟨d,
      (hFB.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const Metric.isPreconnected_ball hx'B
        hd).eventuallyEq_of_mem hball⟩
  -- `f` agrees near `x` with `c'.symm ∘ (c' ∘ f ∘ c.symm) ∘ c`, so it is constant near `x`.
  refine hne (((hFx.comp_tendsto (c.continuousAt hcx)).comp c'.symm).congr ?_)
  filter_upwards [c.open_source.mem_nhds hcx,
    hf.self_of_nhds.continuousAt.eventually (c'.open_source.mem_nhds hc'fx)] with y hy hy'
  simp [c.left_inv hy, c'.left_inv hy']

/-- **The identity theorem for Riemann surfaces.** A holomorphic map on a connected Riemann
surface which is constant near one point is constant. -/
theorem apply_eq_of_eventuallyConst [PreconnectedSpace X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {x : X} (hx : EventuallyConst f (𝓝 x)) (x' : X) : f x' = f x := by
  have : Nonempty Y := ⟨f x⟩
  -- The set of points near which `f` is constant is clopen and contains `x`.
  have hclopen : IsClopen {z | EventuallyConst f (𝓝 z)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_),
      isOpen_iff_mem_nhds.2 fun z hz ↦ ?_⟩
    · exact eventually_not_eventuallyConst (.of_forall fun y ↦ hf y) hz
    · obtain ⟨d, hd⟩ := EventuallyConst.eventuallyEq_const hz
      exact (Filter.Eventually.eventually_nhds hd).mono fun z' hz' ↦
        eventuallyConst_iff_exists_eventuallyEq.2 ⟨d, hz'⟩
  have huniv : {z | EventuallyConst f (𝓝 z)} = univ := hclopen.eq_univ ⟨x, hx⟩
  -- So `f` is constant near every point, hence locally constant, hence constant.
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun z ↦ by
    have hz : EventuallyConst f (𝓝 z) := eq_univ_iff_forall.1 huniv z
    obtain ⟨d, hd⟩ := hz.eventuallyEq_const
    exact hd.mono fun y hy ↦ hy.trans hd.eq_of_nhds.symm
  exact hloc.apply_eq_of_preconnectedSpace x' x

/-- A holomorphic map on a connected Riemann surface which takes two distinct values is constant
near no point. -/
theorem not_eventuallyConst_of_ne [PreconnectedSpace X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {x₁ x₂ : X} (h : f x₁ ≠ f x₂) (x : X) : ¬ EventuallyConst f (𝓝 x) := fun hx ↦
  h ((apply_eq_of_eventuallyConst hf hx x₁).trans (apply_eq_of_eventuallyConst hf hx x₂).symm)

end TauCeti.RiemannSurface

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A nonconstant holomorphic function on a connected surface has discrete fibers. -/
theorem eventually_apply_ne_of_ne_const [PreconnectedSpace X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {w : ℂ} (hn : f ≠ fun _ ↦ w) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ w := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have ha := TauCeti.analyticAt_comp_chartAt_symm (x := x) (.of_forall hf)
  rcases ha.eventually_eq_or_eventually_ne (g := fun _ ↦ w) analyticAt_const with he | he
  · have he' : f =ᶠ[𝓝 x] fun _ ↦ w := by
      filter_upwards [(c.continuousAt hx).tendsto.eventually he, c.open_source.mem_nhds hx]
        with y hy hyc
      change f (c.symm (c y)) = w at hy
      simpa [c.left_inv hyc] using hy
    have hn' := RiemannSurface.apply_eq_of_eventuallyConst hf
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨w, he'⟩)
    exact (hn (funext fun y ↦ (hn' y).trans he'.eq_of_nhds)).elim
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(c.continuousAt hx).tendsto.eventually (eventually_nhdsWithin_iff.mp he),
      c.open_source.mem_nhds hx] with y hy hyc
    intro hyne
    have hcy : c y ≠ c x := fun h ↦ hyne (c.injOn hyc hx h)
    have hny := hy hcy
    change f (c.symm (c y)) ≠ w at hny
    simpa [c.left_inv hyc] using hny

end TauCeti.RiemannSurface

end

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Metric Set Topology
open scoped Manifold ContDiff

/-- An isolated point of a fiber has arbitrarily small neighborhoods whose boundary images
stay a positive distance from the value at that point. -/
private theorem exists_observable_neighborhood {E : Type*} [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] {φ : E → ℂ} (hφ : Continuous φ)
    {x : E} (hIso : ∀ᶠ y in 𝓝[≠] x, φ y ≠ φ x)
    {W : Set E} (hW : W ∈ 𝓝 x) :
    ∃ (U : Set E) (η : ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ 0 < η ∧
      (∀ y ∈ frontier U, η ≤ dist (φ y) (φ x)) := by
  obtain ⟨V, hV, hv, hVx⟩ := mem_nhds_iff.mp (inter_mem hW (eventually_nhdsWithin_iff.mp hIso))
  obtain ⟨L, hL, hxL, hLV⟩ := exists_compact_subset hv hVx
  let U := interior L
  have hFr : frontier U ⊆ L :=
    frontier_subset_closure.trans (closure_minimal interior_subset hL.isClosed)
  have hφx : φ x ∈ (φ '' frontier U)ᶜ := by
    rintro ⟨y, hy, he⟩
    have hne : y ≠ x := fun h ↦ hy.2
      (by rw [h, isOpen_interior.interior_eq]; exact hxL)
    exact (hV (hLV (hFr hy))).2 (by simpa using hne) he
  obtain ⟨η, hη, hBall⟩ := Metric.isOpen_iff.mp
    ((hL.of_isClosed_subset isClosed_frontier hFr).image hφ).isClosed.isOpen_compl _ hφx
  exact ⟨U, η, isOpen_interior, hxL, fun y hy ↦ (hV (hLV (interior_subset hy))).1,
    hη, fun y hy ↦ le_of_not_gt fun h ↦ hBall (mem_ball.mpr h) ⟨y, hy, rfl⟩⟩

/-- Under compact control of the center values, a bounded holomorphic function with
discrete fibers controls the images of one neighborhood under all holomorphic lifts. -/
theorem eventually_observable_lifts_close {E : Type*} [TopologicalSpace E] [T2Space E]
    [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E] [PreconnectedSpace E]
    {φ : E → ℂ} (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hφB : ∀ y, ‖φ y‖ ≤ 1) (hφNonconst : ∃ x y, φ x ≠ φ y)
    {B : ℕ → E → E} (hB : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B n))
    {a : E} {K : Set E} (hK : IsCompact K) (hBK : ∀ n, B n a ∈ K)
    {π : E → OnePoint ℂ} (hπ : Continuous π) (hπK : MapsTo π K (range OnePoint.some))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 a, ∀ n, chordalDist (π (B n a)) (π (B n y)) < ε := by
  let := ChartedSpace.locallyCompactSpace ℂ E
  classical
  have hN (x : K) : ∃ (U : Set E) (η : ℝ) (w : ℂ),
      IsOpen U ∧ x.val ∈ U ∧ MapsTo π U (OnePoint.some '' ball w (ε / 4)) ∧
      0 < η ∧ ∀ y ∈ frontier U, η ≤ dist (φ y) (φ x) := by
    obtain ⟨w, hw⟩ := hπK x.property
    have hO : IsOpen (OnePoint.some '' ball w (ε / 4)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hW : π ⁻¹' (OnePoint.some '' ball w (ε / 4)) ∈ 𝓝 x.val :=
      (hO.preimage hπ).mem_nhds ⟨w, mem_ball_self (by positivity), hw⟩
    have hIso := TauCeti.RiemannSurface.eventually_apply_ne_of_ne_const hφ
      (w := φ x) (fun e ↦ by
        obtain ⟨p, q, hpq⟩ := hφNonconst
        exact hpq ((congrFun e p).trans (congrFun e q).symm)) x.val
    obtain ⟨U, η, hU, hxU, hUW, hη, hFr⟩ := exists_observable_neighborhood hφ.continuous hIso hW
    exact ⟨U, η, w, hU, hxU, hUW, hη, hFr⟩
  choose U η w hU hxU hπU hη hFr using hN
  let N (x : K) := U x ∩ φ ⁻¹' ball (φ x) (η x / 2)
  have hCover : K ⊆ ⋃ x, N x := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩, mem_ball_self (half_pos (hη ⟨x, hx⟩))⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover N
    (fun x ↦ (hU x).inter (isOpen_ball.preimage hφ.continuous)) hCover
  let e := chartAt ℂ a
  have hae : a ∈ e.source := mem_chart_source ℂ a
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hae)
  let G (n : ℕ) := φ ∘ B n ∘ e.symm
  have hD (n : ℕ) : DifferentiableOn ℂ (G n) (ball (e a) r) := fun z hz ↦
    (mdifferentiableAt_iff_differentiableAt.mp
      (((hφ.comp (hB n)) (e.symm z)).comp z
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) (hrE hz)))).differentiableWithinAt
  have hGB (n : ℕ) : MapsTo (G n) (ball (e a) r) (closedBall (G n (e a)) 2) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by dsimp [G]; linarith [hφB (B n (e.symm z)), hφB (B n (e.symm (e a)))])
  let δ (i : K) := min r (η i / 2 / (2 / r))
  have hδ (i : K) : 0 < δ i := lt_min hr (div_pos (half_pos (hη i)) (div_pos two_pos hr))
  have hNear : ∀ᶠ y in 𝓝 a, ∀ i ∈ J, e y ∈ ball (e a) (δ i) :=
    (J.finite_toSet.eventually_all).mpr fun i _ ↦
      (e.continuousAt hae).eventually_mem (ball_mem_nhds _ (hδ i))
  filter_upwards [hNear, e.open_source.mem_nhds hae] with y hy hye
  intro n
  obtain ⟨i, hi, hNi⟩ := mem_iUnion₂.mp (hJ (hBK n))
  let D := ball (e a) (δ i)
  have hDE : D ⊆ e.target := (ball_subset_ball (min_le_left _ _)).trans hrE
  let T := (B n ∘ e.symm) '' D
  have hT : IsPreconnected T := isPreconnected_ball.image _ ((hB n).continuous.comp_continuousOn
    (e.continuousOn_symm.mono hDE))
  have haT : B n a ∈ T := ⟨e a, mem_ball_self (hδ i), by simp [e.left_inv hae]⟩
  have hyT : B n y ∈ T := ⟨e y, hy i hi, by simp [e.left_inv hye]⟩
  have hTU : T ⊆ U i := by
    apply hT.subset_of_closure_inter_subset (hU i) ⟨B n a, haT, hNi.1⟩
    rintro b ⟨hb, z, hz, rfl⟩
    by_contra hOut
    have hbFr : (B n ∘ e.symm) z ∈ frontier (U i) := by
      exact ⟨hb, (hU i).interior_eq.symm ▸ hOut⟩
    have hDist := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hD n) (hGB n)
      (ball_subset_ball (min_le_left _ _) hz)
    change dist (φ (B n (e.symm z))) (φ (B n (e.symm (e a)))) ≤ 2 / r * _ at hDist
    rw [e.left_inv hae] at hDist
    have hsmall : 2 / r * dist z (e a) < η i / 2 :=
      (lt_div_iff₀' (by positivity : 0 < 2 / r)).mp
        ((mem_ball.mp hz).trans_le (min_le_right _ _))
    have hLower := (hFr i _ hbFr).trans (dist_triangle _ (φ (B n a)) _)
    have hUpper := add_lt_add (hDist.trans_lt hsmall) (mem_ball.mp hNi.2)
    simp only [comp_apply] at hLower
    linarith
  obtain ⟨u, hu, heu⟩ := hπU i hNi.1
  obtain ⟨v, hv, hev⟩ := hπU i (hTU hyT)
  rw [← heu, ← hev]
  have hDist : dist u v < ε / 2 := by
    calc
      dist u v ≤ dist u (w i) + dist v (w i) := by rw [dist_comm v]; exact dist_triangle _ _ _
      _ < ε / 2 := by linarith [mem_ball.mp hu, mem_ball.mp hv]
  exact (chordalDist_some_le _ _).trans_lt (by rw [dist_comm, dist_eq_norm] at hDist; linarith)

end

noncomputable section BoundedPlaneSchwarzGraph

open Set Function Filter Topology Metric Polynomial
open scoped Manifold ContDiff

private theorem contMDiff_of_lift_localDiffeomorph {M N X : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] [ChartedSpace ℂ X]
    {p : N → X} (hp : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p)
    {f : M → N} (hf : Continuous f) {g : M → X} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g)
    (he : p ∘ f = g) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  let h := hp (f x)
  have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h.localInverse (g x) := by
    rw [← congrFun he x]
    exact h.localInverse_contMDiffAt
  apply (hh.comp x (hg x)).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (x := x).eventually_mem
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with y hy
  have hy' := h.localInverse_left_inv hy
  change f y = h.localInverse (g y)
  rw [← congrFun he y]
  exact hy'.symm

/-- A nonconstant bounded holomorphic function on the universal cover is enough
to force equicontinuity on the invariant oval. -/
theorem inFatouSet_schwarzGraph_of_bounded_holomorphic_cover
    {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace ℂ E]
    [IsManifold 𝓘(ℂ) ω E] [SimplyConnectedSpace E]
    {φ : E → ℂ} (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hφB : ∀ y, ‖φ y‖ ≤ 1) (hφNonconst : ∃ x y, φ x ≠ φ y)
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (p : E → SchwarzGraphSurface V P Q S) (hp : IsCoveringMap p) (hSurj : Surjective p)
    (hLocal : letI := schwarzGraphChartedSpace hC hd hV hS
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) (t : ℝ) :
    InFatouSet (evalRat P Q) (OnePoint.some (γ t)) := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ E
  let := ChartedSpace.locallyCompactSpace ℂ E
  let : IsManifold 𝓘(ℂ) 1 E := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω from by simp)
  let := schwarzGraphChartedSpace hC hd hV hS
  let : T2Space (SchwarzGraphSurface V P Q S) :=
    (schwarzGraph_analytic_stages hC hd hS).t2Space hV _
  let A := schwarzGraphAdvance V P Q S
  let c := schwarzGraphLiftCurve P Q S hTrace
  let π := fun x ↦ (schwarzGraphProjection V P Q S x).1
  have hAd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω A := contMDiff_schwarzGraphAdvance hC hd hV hS
  have hAC : MapsTo A (range c) (range c) :=
    (schwarzGraphAdvance_bijOn_liftedCurve hC hd hγ hF hV hS hTrace hEq).mapsTo
  have hProj := schwarzGraphAdvance_semiconj_first (V := V) (P := P) (Q := Q) (S := S)
  have hπ : Continuous π := (continuous_schwarzGraphProjection hC hd hS).fst
  obtain ⟨K, hK, hKC⟩ := exists_compact_lift_of_open_surjection hp.continuous hp.isOpenMap hSurj
    (isCompact_range_schwarzGraphLiftCurve hγ hTrace)
  obtain ⟨s, hs, hscont, hsproj⟩ := schwarzGraph_exists_local_section
    (P := P) (Q := Q) (S := S) hV hTrace t
  obtain ⟨a, ha⟩ := hSurj (s (γ t))
  obtain ⟨e, he, heq⟩ := hp.isLocalHomeomorph a
  have has : s (γ t) ∈ e.target := by rw [← ha, heq]; exact e.map_source he
  let lift := e.symm ∘ s
  have hAt : lift (γ t) = a := by
    change e.symm (s (γ t)) = a
    rw [← ha, heq, e.left_inv he]
  have hNear : ∀ᶠ z in 𝓝 (γ t), p (lift z) = s z := by
    filter_upwards [hscont.eventually_mem (e.open_target.mem_nhds has)] with z hz
    rw [show lift z = e.symm (s z) from rfl, heq, e.right_inv hz]
  have hLp : ContinuousAt lift (γ t) := (e.symm.continuousAt has).comp hscont
  have hLifts (n : ℕ) : ∃ B : C(E, E), p ∘ B = A^[n] ∘ p ∧ B a ∈ K := by
    have haC : p a ∈ range c := ⟨t, hs.symm.trans ha.symm⟩
    have haN : A^[n] (p a) ∈ range c := hAC.iterate n haC
    obtain ⟨b, hb, hbp⟩ := hKC.symm ▸ haN
    obtain ⟨B, ⟨hBa, hBp⟩, _⟩ := hp.existsUnique_continuousMap_lifts
      ⟨A^[n] ∘ p, (hAd.iterate n).continuous.comp hp.continuous⟩ a b hbp
    exact ⟨B, hBp, hBa.symm ▸ hb⟩
  choose B hBp hBa using hLifts
  have hBD (n : ℕ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (B n) :=
    contMDiff_of_lift_localDiffeomorph hLocal (B n).continuous
      ((hAd.iterate n).comp hLocal.contMDiff) (hBp n)
  have hπK : MapsTo (π ∘ p) K (range OnePoint.some) := by
    intro x hx
    obtain ⟨u, hu⟩ := hKC ▸ mem_image_of_mem p hx
    exact ⟨γ u, by change OnePoint.some (γ u) = π (p x); rw [← hu]; rfl⟩
  have hΦ (n : ℕ) (y : E) : π (p (B n y)) = (evalRat P Q)^[n] (π (p y)) :=
    (congrArg π (congrFun (hBp n) y)).trans (hProj.iterate_right n (p y))
  have hSec : ∀ᶠ z in 𝓝 (γ t), π (p (lift z)) = OnePoint.some z := by
    filter_upwards [hNear, hsproj] with z hz hz'
    exact (congrArg π hz).trans hz'
  intro ε hε
  have hBound := eventually_observable_lifts_close hφ hφB hφNonconst
    (fun n ↦ (hBD n).mdifferentiable (by simp)) hK hBa (hπ.comp hp.continuous) hπK hε
  have hSmall := hLp.tendsto.eventually (hAt.symm ▸ hBound)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp (hSec.and hSmall)
  obtain ⟨δ, hδ, hLocalBall⟩ := chordal_ball_subset_some (γ t) hr
  refine ⟨δ, hδ, fun w hw n ↦ ?_⟩
  obtain ⟨z, rfl, hz⟩ := hLocalBall w hw
  obtain ⟨hzval, hdist⟩ := hBall (y := z) (by simpa [dist_eq_norm] using hz)
  rw [← hSec.self_of_nhds, ← hzval, ← hΦ n (lift (γ t)), ← hΦ n (lift z)]
  exact hdist n

end BoundedPlaneSchwarzGraph

section CircleTrace

open Set Function Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-390620.lean#L756
private theorem range_eq_norm_level_of_periodic {g : ℝ → ℂ} (hc : Continuous g)
    (hp : Periodic g 1) (hi : InjOn g (Ico 0 1)) {r : ℝ} (hr : 0 < r)
    (hNorm : ∀ t, ‖g t‖ = r) : range g = {z | ‖z‖ = r} := by
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact hNorm t
  · intro a ha
    by_contra hMiss
    have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hr)
    let v (t : ℝ) : Circle :=
      ⟨-(g t / a), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_neg, norm_div, hNorm t, show ‖a‖ = r from ha, div_self hr.ne'])⟩
    have hsl (t : ℝ) : (v t : ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff_arg.mpr
      refine ⟨?_, Circle.coe_ne_zero _⟩
      intro h
      have hv : v t = -1 := by
        rw [← Circle.exp_arg (v t), h]
        apply Circle.ext
        rw [Circle.coe_exp, Complex.exp_pi_mul_I]
        rfl
      have hval : -(g t / a) = (-1 : ℂ) := congrArg (fun w : Circle ↦ (w : ℂ)) hv
      exact hMiss ⟨t, (div_eq_one_iff_eq ha0).mp (neg_injective hval)⟩
    let k : ℝ → ℝ := fun t ↦ (v t : ℂ).arg
    have hkc : Continuous k := continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (hsl t)).comp (f := fun u ↦ (v u : ℂ))
        ((hc.div_const a).neg.continuousAt)
    have hkp : Periodic k 1 := by
      intro t
      change Complex.arg (-(g (t + 1) / a)) = Complex.arg (-(g t / a))
      rw [hp t]
    apply not_injOn_Ico_of_periodic_real hkc hkp
    intro s hs t ht he
    apply hi hs ht
    have h := congrArg (fun w : Circle ↦ (w : ℂ)) (Circle.injective_arg he)
    exact (div_left_inj' ha0).mp (neg_injective h)

end CircleTrace

noncomputable section TorusCover

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

/-- An entire lift of a holomorphic endomorphism of a compact translation
quotient of the plane is affine. -/
private theorem exists_affine_of_compact_translation_quotient {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] (L : AddSubgroup ℂ) [DiscreteTopology L]
    {p : ℂ → X} (hp : Continuous p) (ho : IsOpenMap p) (hs : Surjective p)
    (hFiber : ∀ z w, p z = p w ↔ z - w ∈ L) {B : ℂ → ℂ} (hB : Differentiable ℂ B)
    {A : X → X} (hBA : Semiconj p B A) :
    ∃ a b : ℂ, ∀ z, B z = a * z + b := by
  have hd (ℓ : L) (z : ℂ) : B (z + ℓ) - B z ∈ L := by
    apply (hFiber _ _).mp
    have hz : p (z + ℓ) = p z := (hFiber _ _).mpr (by simp)
    rw [hBA, hBA, hz]
  have hper (ℓ : L) : Periodic (deriv B) (ℓ : ℂ) := by
    let H : ℂ → L := fun z ↦ ⟨B (z + ℓ) - B z, hd ℓ z⟩
    have hH : Continuous H :=
      ((hB.continuous.comp (continuous_id.add continuous_const)).sub hB.continuous).subtype_mk _
    have hEq (z : ℂ) : H z = H 0 :=
      (isPreconnected_range hH).subsingleton (mem_range_self z) (mem_range_self 0)
    have hE : (fun z ↦ B (z + ℓ)) = fun z ↦ B z + (H 0 : ℂ) := by
      funext z
      have h : B (z + ℓ) - B z = (H 0 : ℂ) := congrArg Subtype.val (hEq z)
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    intro z
    have h₁ := (hB (z + ℓ)).hasDerivAt.comp z ((hasDerivAt_id z).add_const (ℓ : ℂ))
    have h₂ := ((hB z).hasDerivAt.add_const (H 0 : ℂ))
    have h₁' : deriv (fun z ↦ B (z + ℓ)) z = deriv B (z + ℓ) := by
      simpa [Function.comp_def] using h₁.deriv
    rw [← h₁', hE, h₂.deriv]
  obtain ⟨K, hK, hImage⟩ := exists_compact_lift_of_open_surjection hp ho hs
    (isCompact_univ (X := X))
  have hBD : Differentiable ℂ (deriv B) := fun z ↦ (hB.analyticAt z).deriv.differentiableAt
  have hR : range (deriv B) ⊆ deriv B '' K := by
    rintro _ ⟨z, rfl⟩
    have hz : p z ∈ p '' K := by rw [hImage]; exact mem_univ _
    obtain ⟨w, hw, hw'⟩ := hz
    let ℓ : L := ⟨z - w, (hFiber _ _).mp hw'.symm⟩
    refine ⟨w, hw, ?_⟩
    have h := hper ℓ w
    change deriv B (w + (z - w)) = deriv B w at h
    simpa [add_comm w] using h.symm
  obtain ⟨a, ha⟩ := hBD.exists_const_forall_eq_of_bounded
    ((hK.image hBD.continuous).isBounded.subset hR)
  let G : ℂ → ℂ := fun z ↦ B z - a * z
  have hGDeriv (z : ℂ) : HasDerivAt G 0 z := by
    have h := (hB z).hasDerivAt.sub ((hasDerivAt_id z).const_mul a)
    change HasDerivAt (B - fun y : ℂ ↦ a * y) 0 z
    simpa only [ha z, mul_one, sub_self, id_eq] using h
  refine ⟨a, G 0, fun z ↦ ?_⟩
  have h := is_const_of_deriv_eq_zero (fun z ↦ (hGDeriv z).differentiableAt)
    (fun z ↦ (hGDeriv z).deriv) z 0
  change B z - a * z = G 0 at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end TorusCover

noncomputable section PlaneCover

open Set Function Filter Topology
open scoped Manifold ContDiff

private theorem exists_translation_deck_of_plane_cover {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {p : ℂ → X} (hp : IsCoveringMap p)
    (hLocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p)
    {x y : ℂ} (he : p x = p y) : ∀ z, p (z + (y - x)) = p z := by
  obtain ⟨D, ⟨hDx, hDp⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y he.symm
  obtain ⟨R, ⟨hRy, hRp⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ y x he
  obtain ⟨U, _, hU⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x x rfl
  have hd₁ := hU (R.comp D) ⟨by simp only [ContinuousMap.comp_apply, hDx, hRy],
    funext fun z ↦ (congrFun hRp (D z)).trans (congrFun hDp z)⟩
  have hd₂ := hU (ContinuousMap.id ℂ) ⟨rfl, rfl⟩
  have hInv : LeftInverse R D := fun z ↦ congrArg (fun f : C(ℂ, ℂ) ↦ f z) (hd₁.trans hd₂.symm)
  have hDD : Differentiable ℂ D := fun z ↦
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiff_of_lift_localDiffeomorph hLocal D.continuous hLocal.contMDiff hDp z)).differentiableAt
      (by simp)
  obtain ⟨a, b, _, hAffine⟩ := exists_affine_of_differentiable_injective D hDD hInv.injective
  have ha : a = 1 := by
    by_contra hne
    let w := b / (1 - a)
    have hfix : D w = w := by
      have h : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (show a ≠ 1 from hne))
      rw [hAffine]
      dsimp [w]
      field_simp
      ring
    obtain ⟨E, _, hE⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ w w rfl
    have hh := (hE D ⟨hfix, hDp⟩).trans (hE (ContinuousMap.id ℂ) ⟨rfl, rfl⟩).symm
    have h0 : D 0 = 0 := congrArg (fun f : C(ℂ, ℂ) ↦ f 0) hh
    have h1 : D 1 = 1 := congrArg (fun f : C(ℂ, ℂ) ↦ f 1) hh
    have hb : b = 0 := by simpa only [hAffine, mul_zero, zero_add] using h0
    exact hne (by simpa only [hAffine, mul_one, hb, add_zero] using h1)
  have hb : b = y - x := by
    rw [hAffine, ha, one_mul] at hDx
    linear_combination hDx
  intro z
  have hz : D z = z + (y - x) := by rw [hAffine, ha, one_mul, hb]
  exact (congrArg p hz.symm).trans (congrFun hDp z)

/-- A holomorphic covering with simply connected source ℂ has discrete
translation fibers. The group is the fiber above the origin. -/
theorem exists_discrete_translation_fibers_of_plane_cover {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {p : ℂ → X} (hp : IsCoveringMap p)
    (hLocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) :
    ∃ L : AddSubgroup ℂ, DiscreteTopology L ∧ ∀ z w, p z = p w ↔ z - w ∈ L := by
  let L : AddSubgroup ℂ :=
    { carrier := {u | ∀ z, p (z + u) = p z}
      zero_mem' := fun z ↦ by rw [add_zero]
      add_mem' := fun {x y} hx hy z ↦ by
        change p (z + (x + y)) = p z
        rw [← add_assoc, hy (z + x), hx z]
      neg_mem' := fun {x} hx z ↦ by
        change p (z + -x) = p z
        simpa using (hx (z + -x)).symm }
  have hFiber (z w : ℂ) : p z = p w ↔ z - w ∈ L := by
    constructor
    · intro he
      exact exists_translation_deck_of_plane_cover hp hLocal he.symm
    · intro h
      have h' := h w
      change p (w + (z - w)) = p w at h'
      simpa [add_comm w] using h'
  refine ⟨L, discreteTopology_iff_isOpen_singleton_zero.mpr ?_, hFiber⟩
  obtain ⟨e, h0, he⟩ := hp.isLocalHomeomorph (0 : ℂ)
  have hs : ({0} : Set L) = Subtype.val ⁻¹' e.source := by
    ext z
    constructor
    · rintro hz
      rw [mem_singleton_iff.mp hz]
      exact h0
    · intro hz
      have h : p (z : ℂ) = p 0 := (hFiber _ _).mpr (by simp)
      rw [he] at h
      exact mem_singleton_iff.mpr (Subtype.ext (e.injOn hz h0 h))
  rw [hs]
  exact e.open_source.preimage continuous_subtype_val

end PlaneCover

noncomputable section

open Filter Function Metric Polynomial Set Topology
open scoped ContDiff Manifold

private theorem analyticAt_conj_of_plane_lift {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : ℂ → X} (hp : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) {T : X → X}
    (hAnti : ∀ x, AnalyticAt ℂ
      ((starRingEnd ℂ) ∘ chartAt ℂ (T x) ∘ T ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    {R : ℂ → ℂ} (hR : Continuous R) (hLift : Semiconj p R T) (z : ℂ) :
    AnalyticAt ℂ ((starRingEnd ℂ) ∘ R) z := by
  let c := chartAt ℂ (p z)
  let d := chartAt ℂ (p (R z))
  let k := hp (R z)
  let conj := starRingEnd ℂ
  let g := (conj : ℂ → ℂ) ∘ d ∘ T ∘ c.symm
  have hc : p z ∈ c.source := mem_chart_source ℂ _
  have hd : p (R z) ∈ d.source := mem_chart_source ℂ _
  have hIn : AnalyticAt ℂ (c ∘ p) z := analyticAt_map_to_chart hp.contMDiff z
  have hMid : AnalyticAt ℂ g (c (p z)) := by
    simpa only [g, d, hLift z] using hAnti (p z)
  have hOut : AnalyticAt ℂ (k.localInverse ∘ d.symm) (d (p (R z))) := by
    apply ContDiffAt.analyticAt
    have h := (contMDiffAt_iff.mp k.localInverse_contMDiffAt).2
    simpa [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, contDiffWithinAt_univ, d] using h
  have hValue : g (c (p z)) = conj (d (p (R z))) := by
    simp only [g, comp_apply, c.left_inv hc, hLift z]
  have hConj : AnalyticAt ℂ ((conj : ℂ → ℂ) ∘ (k.localInverse ∘ d.symm) ∘ conj)
      (g (c (p z))) := by
    rw [hValue]
    exact analyticAt_conj_comp_conj hOut
  have hInMid : AnalyticAt ℂ (g ∘ (c ∘ p)) z := hMid.comp (f := c ∘ p) hIn
  apply (hConj.comp (f := g ∘ (c ∘ p)) hInMid).congr
  filter_upwards [hp.contMDiff.continuous.continuousAt.eventually_mem (c.open_source.mem_nhds hc),
      (hp.contMDiff.continuous.comp hR).continuousAt.eventually_mem (d.open_source.mem_nhds hd),
      hR.continuousAt.eventually_mem (k.localInverse.open_target.mem_nhds k.localInverse_mem_target)]
    with w hw hdw hkw
  change p (R w) ∈ d.source at hdw
  simp only [g, comp_apply, c.left_inv hw, conj, starRingEnd_self_apply, ← hLift w,
    d.left_inv hdw, k.localInverse_left_inv hkw]

private theorem translate_difference_constant {X : Type*} [TopologicalSpace X]
    {p : ℂ → X} {L : AddSubgroup ℂ} [DiscreteTopology L]
    (hFiber : ∀ z w, p z = p w ↔ z - w ∈ L) {A : X → X} {B : ℂ → ℂ}
    (hB : Continuous B) (hBA : Semiconj p B A) {d : ℂ} (hd : d ∈ L) :
    ∀ z, B (z + d) - B z = B d - B 0 := by
  have h (z : ℂ) : B (z + d) - B z ∈ L := by
    apply (hFiber _ _).mp
    rw [hBA, hBA, (hFiber (z + d) z).mpr (by simpa using hd)]
  let F (z : ℂ) : L := ⟨B (z + d) - B z, h z⟩
  have hFc : Continuous F :=
    ((hB.comp (continuous_id.add continuous_const)).sub hB).subtype_mk _
  intro z
  have he := (isPreconnected_range hFc).subsingleton (mem_range_self z) (mem_range_self 0)
  simpa only [F, zero_add] using congrArg Subtype.val he

/-- A lift of the fixed oval to the plane fills a straight line. The line
parametrized by one turn of the lifted oval has period one. -/
private theorem plane_cover_line_over_oval {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : ℂ → X} (hp : IsCoveringMap p) (hSurj : Surjective p)
    (hLocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) {T : C(X, X)} (hT : Involutive T)
    (hAnti : ∀ x, AnalyticAt ℂ
      ((starRingEnd ℂ) ∘ chartAt ℂ (T x) ∘ T ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    {c : C(ℝ, X)} (hc : Periodic c 1) (hcInj : InjOn c (Ico 0 1)) (hFix : ∀ t, T (c t) = c t)
    {L : AddSubgroup ℂ} [DiscreteTopology L]
    (hFiber : ∀ z w, p z = p w ↔ z - w ∈ L) :
    ∃ (R : C(ℂ, ℂ)) (x d : ℂ), Semiconj p R T ∧ d ∈ L ∧ d ≠ 0 ∧
      let line : ℝ → ℂ := fun t ↦ x + (t : ℂ) * d
      (∀ z, R z = z ↔ z ∈ range line) ∧ range (p ∘ line) = range c ∧
        InjOn (p ∘ line) (Ico 0 1) := by
  obtain ⟨x, hx⟩ := hSurj (c 0)
  obtain ⟨α, ⟨hα₀, hαp⟩, hαUnique⟩ := hp.existsUnique_continuousMap_lifts c 0 x hx
  have hα (t : ℝ) : p (α t) = c t := congrFun hαp t
  obtain ⟨R, ⟨hRx, hRp⟩, hRU⟩ := hp.existsUnique_continuousMap_lifts
    (T.comp ⟨p, hp.continuous⟩) x x (by simp [hx, hFix])
  have hRT : Semiconj p R T := congrFun hRp
  have hRα : R.comp α = α := by
    apply hαUnique
    exact ⟨by simp [hα₀, hRx], funext fun t ↦ (hRT (α t)).trans (by rw [hα, hFix])⟩
  have hFixα (t : ℝ) : R (α t) = α t := congrArg (fun f : C(ℝ, ℂ) ↦ f t) hRα
  obtain ⟨U, _, hU⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x x rfl
  have hRR : R.comp R = ContinuousMap.id ℂ := by
    refine (hU _ ⟨by simp [hRx], ?_⟩).trans (hU _ ⟨rfl, rfl⟩).symm
    funext z
    exact (hRT _).trans ((congrArg T (hRT z)).trans (hT (p z)))
  have hRi : Injective R :=
    (show Involutive R from fun z ↦ congrArg (fun f : C(ℂ, ℂ) ↦ f z) hRR).injective
  let conj := starRingEnd ℂ
  obtain ⟨a, b, ha, hAff⟩ := exists_affine_of_differentiable_injective (conj ∘ R)
    (fun z ↦ (analyticAt_conj_of_plane_lift hLocal hAnti R.continuous hRT z).differentiableAt)
    ((starRingEnd_self_apply (R := ℂ) |> Involutive.injective).comp hRi)
  have hConj (t : ℝ) : conj (α t) = a * α t + b := by simpa [hFixα t] using hAff (α t)
  let d := α 1 - α 0
  have hd (t : ℝ) : α (t + 1) - α t ∈ L :=
    (hFiber _ _).mp (by rw [hα, hα, hc])
  let D (t : ℝ) : L := ⟨α (t + 1) - α t, hd t⟩
  have hDc : Continuous D :=
    ((α.continuous.comp (continuous_id.add continuous_const)).sub α.continuous).subtype_mk _
  have hShift (t : ℝ) : α (t + 1) = α t + d := by
    have he := (isPreconnected_range hDc).subsingleton (mem_range_self t) (mem_range_self 0)
    have h := congrArg Subtype.val he
    simp only [D, zero_add] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hd0 : d ≠ 0 := by
    intro he
    exact not_fixed_affine_conjugate_curve α.continuous
      (fun t ↦ by rw [hShift, he, add_zero])
      (fun s hs t ht heq ↦ hcInj hs ht (by rw [← hα s, ← hα t, heq])) ha hConj
  have hCx : conj x = a * x + b := by simpa [hα₀] using hConj 0
  have hCd : conj d = a * d := by simp only [d, map_sub, hConj]; ring
  let line (t : ℝ) := x + (t : ℂ) * d
  let coord (z : ℂ) := ((z - x) / d).re
  have hLine (z : ℂ) : R z = z ↔ z ∈ range line := by
    constructor
    · intro hz
      have hCz : conj z = a * z + b := by simpa [hz] using hAff z
      have hcQ : conj ((z - x) / d) = (z - x) / d := by
        rw [map_div₀, map_sub, hCz, hCx, hCd, add_sub_add_right_eq_sub,
          ← mul_sub, mul_div_mul_left _ _ ha]
      refine ⟨coord z, ?_⟩
      change x + ((coord z : ℝ) : ℂ) * d = z
      rw [show (coord z : ℂ) = (z - x) / d from Complex.conj_eq_iff_re.mp hcQ,
        div_mul_cancel₀ _ hd0]
      abel
    · rintro ⟨t, rfl⟩
      apply (starRingEnd_self_apply (R := ℂ) |> Involutive.injective)
      change (conj ∘ R) (line t) = conj (line t)
      rw [hAff]
      have hReal : conj (t : ℂ) = t := Complex.conj_ofReal t
      simp only [line, map_add, map_mul, hReal, hCx, hCd]
      ring
  let β (t : ℝ) := coord (α t)
  have hβc : Continuous β :=
    Complex.continuous_re.comp ((α.continuous.sub continuous_const).div_const _)
  have hβ (t : ℝ) : line (β t) = α t := by
    obtain ⟨s, hs⟩ := (hLine _).mp (hFixα t)
    have hcoord (r : ℝ) : coord (line r) = r := by
      simp [coord, line, hd0]
    change line (coord (α t)) = α t
    rw [← hs, hcoord]
  have hβ₀ : β 0 = 0 := by simp [β, coord, hα₀]
  have hβ₁ : β 1 = 1 := by simpa [β, coord, hα₀, d] using congrArg Complex.re (div_self hd0)
  have hPeriod : Periodic (p ∘ line) 1 := by
    intro t
    apply (hFiber _ _).mpr
    convert hd 0 using 1
    simp only [line, Complex.ofReal_add, Complex.ofReal_one, zero_add, d]
    ring
  have hI : Icc (0 : ℝ) 1 ⊆ β '' Icc 0 1 := by
    simpa [hβ₀, hβ₁] using (intermediate_value_Icc zero_le_one hβc.continuousOn)
  refine ⟨R, x, d, hRT, by simpa [d] using hd 0, hd0, hLine, ?_, ?_⟩
  · apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, _, hs⟩ := hI (show Int.fract t ∈ Icc (0 : ℝ) 1 from
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
      refine ⟨s, ?_⟩
      have he := hPeriod.zsmul (⌊t⌋ : ℤ) (Int.fract t)
      rw [zsmul_eq_mul, mul_one, Int.fract_add_floor] at he
      change p (line t) = p (line (Int.fract t)) at he
      rw [← hs, hβ, hα] at he
      exact he.symm
    · rintro _ ⟨t, rfl⟩
      exact ⟨β t, (congrArg p (hβ t)).trans (hα t)⟩
  · intro s hs t ht he
    obtain ⟨u, hu, hus⟩ := hI ⟨hs.1, hs.2.le⟩
    obtain ⟨v, hv, hvt⟩ := hI ⟨ht.1, ht.2.le⟩
    have hu' : u ∈ Ico 0 1 := ⟨hu.1, lt_of_le_of_ne hu.2 (fun h ↦ hs.2.ne (by rw [← hus, h, hβ₁]))⟩
    have hv' : v ∈ Ico 0 1 := ⟨hv.1, lt_of_le_of_ne hv.2 (fun h ↦ ht.2.ne (by rw [← hvt, h, hβ₁]))⟩
    have huv : c u = c v := by
      change p (line s) = p (line t) at he
      rwa [← hus, ← hvt, hβ, hβ, hα, hα] at he
    exact hus.symm.trans ((congrArg β (hcInj hu' hv' huv)).trans hvt)

private theorem affine_of_finite_fibers_and_translation {B : ℂ → ℂ}
    (hB : Differentiable ℂ B) (hFin : ∀ y, (B ⁻¹' {y}).Finite)
    {d e : ℂ} (hd : d ≠ 0) (hShift : ∀ z, B (z + d) = B z + e) :
    ∃ a b : ℂ, ∀ z, B z = a * z + b := by
  obtain ⟨P, hP⟩ := exists_eq_polynomial_eval_of_finite_fibers hB hFin
  let Q := P - (C (e / d) * X + C (B 0))
  have hMult (m : ℕ) : B ((m : ℂ) * d) = B 0 + (m : ℂ) * e := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hShift, ih, add_mul, one_mul, add_assoc]
  have hRoots : range (fun m : ℕ ↦ (m : ℂ) * d) ⊆ {z | Q.IsRoot z} := by
    rintro z ⟨m, rfl⟩
    change Q.eval ((m : ℂ) * d) = 0
    simp only [Q, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_eq_zero]
    rw [← congrFun hP ((m : ℂ) * d), hMult]
    rw [mul_left_comm (e / d), div_mul_cancel₀ _ hd, add_comm]
  have hQ : Q = 0 := by
    by_contra hn
    have hInj : Injective (fun m : ℕ ↦ (m : ℂ) * d) :=
      (mul_left_injective₀ hd).comp Nat.cast_injective
    exact (infinite_range_of_injective hInj) ((Q.finite_setOfPred_isRoot hn).subset hRoots)
  refine ⟨e / d, B 0, fun z ↦ ?_⟩
  rw [hP, sub_eq_zero.mp hQ]
  simp

/-- An affine lift that preserves a line lying over the invariant oval
cannot expand that line, because the induced map is injective on the oval. -/
private theorem norm_le_one_of_affine_lift_over_oval {X : Type*}
    {p : ℂ → X} {A : X → X} {B : ℂ → ℂ} (hBA : Semiconj p B A)
    {L : AddSubgroup ℂ} (hFiber : ∀ z w, p z = p w ↔ z - w ∈ L)
    {x d a b : ℂ} (hd : d ∈ L) (hd0 : d ≠ 0)
    (hAffine : ∀ z, B z = a * z + b) :
    let line : ℝ → ℂ := fun t ↦ x + (t : ℂ) * d
    MapsTo B (range line) (range line) → InjOn (p ∘ line) (Ico 0 1) →
    InjOn A (range (p ∘ line)) → ‖a‖ ≤ 1 := by
  intro line hB hInj hA
  obtain ⟨s, hs⟩ := hB (mem_range_self 0)
  obtain ⟨t, ht⟩ := hB (mem_range_self 1)
  have hDiff (r : ℝ) : B (line r) - B (line 0) = (a * (r : ℂ)) * d := by
    simp only [line, hAffine, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  have haEq : a = ((t - s : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hd0
    have he := hDiff 1
    rw [← hs, ← ht, Complex.ofReal_one, mul_one] at he
    rw [← he]
    simp only [line, Complex.ofReal_sub]
    ring
  have haReal : (a.re : ℂ) = a := by rw [haEq, Complex.ofReal_re]
  by_contra! hNorm
  have hAbs : 1 < |a.re| := by rwa [← haReal, Complex.norm_real, Real.norm_eq_abs] at hNorm
  let r := |a.re|⁻¹
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans hAbs), inv_lt_one_of_one_lt₀ hAbs⟩
  have he : a * (r : ℂ) = 1 ∨ a * (r : ℂ) = -1 := by
    have hn : a.re ≠ 0 := fun h ↦ by norm_num [h] at hAbs
    rw [← haReal, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_neg]
    by_cases h : 0 ≤ a.re
    · left
      exact congrArg Complex.ofReal (by simp [r, abs_of_nonneg h, hn])
    · right
      apply congrArg Complex.ofReal
      dsimp [r]
      rw [abs_of_neg (lt_of_not_ge h), inv_neg, mul_neg, mul_inv_cancel₀ hn]
  have hBAEq : p (B (line r)) = p (B (line 0)) := by
    apply (hFiber _ _).mpr
    rcases he with he | he <;> simp [hDiff, he, hd, L.neg_mem hd]
  have hEq : p (line r) = p (line 0) :=
    hA (mem_range_self r) (mem_range_self 0) ((hBA _).symm.trans (hBAEq.trans (hBA _)))
  exact hr.1.ne' (hInj ⟨hr.1.le, hr.2⟩ (by norm_num) hEq)

private theorem affine_of_plane_lift_over_oval {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : ℂ → X} (hp : Continuous p) (hpo : IsOpenMap p) (hps : Surjective p)
    {A : X → X} {B : ℂ → ℂ} (hBD : Differentiable ℂ B) (hBA : Semiconj p B A)
    (hAFin : ∀ y, (A ⁻¹' {y}).Finite)
    {L : AddSubgroup ℂ} [DiscreteTopology L] (hFiber : ∀ z w, p z = p w ↔ z - w ∈ L)
    {x d : ℂ} (hd : d ∈ L) (hd0 : d ≠ 0) :
    let line : ℝ → ℂ := fun t ↦ x + (t : ℂ) * d
    MapsTo B (range line) (range line) → InjOn (p ∘ line) (Ico 0 1) →
    InjOn A (range (p ∘ line)) → ∃ a b : ℂ, ‖a‖ ≤ 1 ∧ ∀ z, B z = a * z + b := by
  intro line hBLine hLineInj hAInj
  have hShift {v : ℂ} (hv : v ∈ L) (z : ℂ) : B (z + v) = B z + (B v - B 0) :=
    (sub_eq_iff_eq_add.mp (translate_difference_constant hFiber hBD.continuous hBA hv z)).trans (add_comm _ _)
  have hAffine : ∃ a b : ℂ, ∀ z, B z = a * z + b := by
    by_cases hL : Submodule.span ℝ (L : Set ℂ) = ⊤
    swap
    · let ψ : L →+ ℂ :=
        { toFun := fun v ↦ B v - B 0
          map_zero' := by simp
          map_add' := fun u v ↦ by
            change B ((u : ℂ) + (v : ℂ)) - B 0 = (B u - B 0) + (B v - B 0)
            rw [hShift v.property]
            abel }
      have hψd : ψ ⟨d, hd⟩ ≠ 0 := by
        intro he
        have hPer : Periodic B d := fun z ↦ by
          rw [hShift hd, show B d - B 0 = 0 from he, add_zero]
        let realTrace (t : ℝ) := ((B (line t) - x) / d).re
        have hTrace (t : ℝ) : line (realTrace t) = B (line t) := by
          obtain ⟨s, hs⟩ := hBLine (mem_range_self t)
          have h : realTrace t = s := by simp [realTrace, ← hs, line, hd0]
          rw [h, hs]
        have hCont : Continuous realTrace := by
          apply Complex.continuous_re.comp
          exact ((hBD.continuous.comp (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).div_const _
        have hPeriodic : Periodic realTrace 1 := by
          intro t
          have hEq : line (t + 1) = line t + d := by
            simp only [line, Complex.ofReal_add, Complex.ofReal_one]
            ring
          simp only [realTrace, hEq, hPer (line t)]
        refine not_injOn_Ico_of_periodic_real hCont hPeriodic fun s hs t ht heq ↦ ?_
        apply hLineInj hs ht
        apply hAInj (mem_range_self s) (mem_range_self t)
        change A (p (line s)) = A (p (line t))
        rw [← hBA (line s), ← hBA (line t), ← hTrace s, ← hTrace t, heq]
      have hψ : ∀ v : L, ψ v = 0 → v = 0 := by
        have hSub : Submodule.span ℝ ({d} : Set ℂ) ≤ Submodule.span ℝ (L : Set ℂ) :=
          Submodule.span_mono (singleton_subset_iff.mpr hd)
        have hRank := Submodule.finrank_lt hL
        rw [Complex.finrank_real_complex] at hRank
        have hSpan := Submodule.eq_of_le_of_finrank_le hSub (by
          rw [finrank_span_singleton hd0]; omega)
        intro v hv
        have hvSpan : (v : ℂ) ∈ Submodule.span ℝ ({d} : Set ℂ) :=
          hSpan.symm ▸ Submodule.subset_span v.property
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hvSpan
        change (r : ℂ) * d = (v : ℂ) at hr
        have hFrac : Int.fract r = 0 := by
          apply hLineInj ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩ (by norm_num)
          apply (hFiber _ _).mpr
          have he : line (Int.fract r) - line 0 = (v : ℂ) - ⌊r⌋ • d := by
            simp only [line, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast,
              Complex.ofReal_zero, zero_mul, add_zero, zsmul_eq_mul, sub_mul, hr]
            ring
          exact he.symm ▸ L.sub_mem v.property (L.zsmul_mem hd _)
        have hV : v = ⌊r⌋ • (⟨d, hd⟩ : L) := by
          apply Subtype.ext
          have hFloor := Int.fract_add_floor r
          rw [hFrac, zero_add] at hFloor
          rw [← hFloor, Complex.ofReal_intCast] at hr
          change (v : ℂ) = ⌊r⌋ • d
          rw [zsmul_eq_mul]
          exact hr.symm
        rw [hV, map_zsmul, zsmul_eq_mul, mul_eq_zero] at hv
        simp only [hV, Int.cast_eq_zero.mp (hv.resolve_right hψd), zero_smul]
      have hFin (y : ℂ) : (B ⁻¹' {y}).Finite := by
        refine Set.Finite.of_finite_fibers (f := p) ((hAFin (p y)).subset ?_) (fun w _ ↦ ?_)
        · rintro _ ⟨z, hz, rfl⟩
          change B z = y at hz
          change A (p z) = p y
          rw [← hBA, hz]
        · apply Set.Subsingleton.finite
          rintro z ⟨hz, hzw⟩ u ⟨hu, huw⟩
          change B z = y at hz
          change B u = y at hu
          have hzu : z - u ∈ L := (hFiber z u).mp (hzw.trans huw.symm)
          have he := hShift hzu u
          rw [add_comm u, sub_add_cancel, hz, hu] at he
          have he₀ : B (z - u) - B 0 = 0 := by linear_combination -he
          exact sub_eq_zero.mp (congrArg Subtype.val (hψ ⟨z - u, hzu⟩ he₀))
      exact affine_of_finite_fibers_and_translation hBD hFin hd0 (hShift hd)
    · let L' := L.toIntSubmodule
      let : DiscreteTopology L' := ‹DiscreteTopology L›
      let : IsZLattice ℝ L' := ⟨hL⟩
      have hCompact := IsZLattice.isCompact_range_of_periodic L' p hp
        (fun z w hw ↦ (hFiber (z + w) z).mpr (by simpa using (show w ∈ L from hw)))
      let : CompactSpace X := ⟨by rwa [hps.range_eq] at hCompact⟩
      exact exists_affine_of_compact_translation_quotient L hp hpo hps hFiber hBD hBA
  obtain ⟨a, b, hab⟩ := hAffine
  exact ⟨a, b, norm_le_one_of_affine_lift_over_oval hBA hFiber hd hd0 hab hBLine hLineInj hAInj, hab⟩


/-- All points of the invariant oval are Fatou points whenever its
normalization admits a holomorphic universal covering from the plane. -/
theorem inFatouSet_schwarzGraph_of_plane_cover
    {V : Set ℂ} {P Q : Polynomial ℂ} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r)
    (p : ℂ → SchwarzGraphSurface V P Q S) (hp : IsCoveringMap p) (hSurj : Surjective p)
    (hLocal : letI := schwarzGraphChartedSpace hC (show 0 < _ by omega) hV hS
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) (t : ℝ) :
    InFatouSet (evalRat P Q) (OnePoint.some (γ t)) := by
  have hd' : 0 < max P.natDegree Q.natDegree := by omega
  let X := SchwarzGraphSurface V P Q S
  let : ChartedSpace ℂ X := schwarzGraphChartedSpace hC hd' hV hS
  let : T2Space X := (schwarzGraph_analytic_stages hC hd' hS).t2Space hV _
  let c : C(ℝ, X) := ⟨schwarzGraphLiftCurve P Q S hTrace,
    continuous_schwarzGraphLiftCurve (continuousOn_univ.mp hγ.1.continuousOn) hTrace⟩
  let T : C(X, X) := ⟨schwarzGraphLiftReflection P Q r hr hr₂,
    continuous_schwarzGraphLiftReflection r hr hr₂⟩
  let A : C(X, X) := ⟨schwarzGraphAdvance V P Q S, continuous_schwarzGraphAdvance⟩
  have hAd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω A := contMDiff_schwarzGraphAdvance hC hd' hV hS
  have hAC : BijOn A (range c) (range c) :=
    schwarzGraphAdvance_bijOn_liftedCurve hC hd' hγ hF hV hS hTrace hEq
  have hFix (u : ℝ) : T (c u) = c u :=
    schwarzGraphLiftReflection_fixes_trace r hr hr₂ hTrace hEq u
  obtain ⟨L, hLD, hFiber⟩ := exists_discrete_translation_fibers_of_plane_cover hp hLocal
  let : DiscreteTopology L := hLD
  obtain ⟨R, x, d, hRT, hdL, hd0, hLine, hRange, hInj⟩ :=
    plane_cover_line_over_oval hp hSurj hLocal (T := T) (c := c)
      (schwarzGraphLiftReflection_involutive r hr hr₂)
      (analyticAt_schwarzGraphLiftReflection r hr hr₂ hC hd' hV hS)
      (schwarzGraphLiftCurve_periodic hγ.2.1 hTrace)
      (schwarzGraphLiftCurve_injOn hγ.2.2.1 hTrace) hFix hFiber
  let line : C(ℝ, ℂ) := ⟨fun u ↦ x + (u : ℂ) * d,
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)⟩
  change range (p ∘ line) = range c at hRange
  have hLine0 : line 0 = x := by simp [line]
  have hx : p x ∈ range c := hRange ▸ ⟨0, congrArg p hLine0⟩
  obtain ⟨s, hs⟩ : A (p x) ∈ range (p ∘ line) := hRange.symm ▸ hAC.mapsTo hx
  obtain ⟨B, ⟨hBx, hBp⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (A.comp ⟨p, hp.continuous⟩) x (line s) hs
  have hBA : Semiconj p B A := congrFun hBp
  have hBD : Differentiable ℂ B := fun z ↦
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiff_of_lift_localDiffeomorph hLocal B.continuous
        (hAd.comp hLocal.contMDiff) hBp z)).differentiableAt (by simp)
  have hBLine : MapsTo B (range line) (range line) := by
    let D := B.comp line
    let F := (A.comp ⟨p, hp.continuous⟩).comp line
    obtain ⟨E, _, hE⟩ := hp.existsUnique_continuousMap_lifts F 0 (line s)
      (by change p (line s) = A (p (line 0)); rw [hLine0]; exact hs)
    have hD₀ : D 0 = line s := by change B (line 0) = line s; rw [hLine0, hBx]
    have hD : D = E := hE D ⟨hD₀, funext fun u ↦ hBA (line u)⟩
    have hRD : R.comp D = E := by
      refine hE _ ⟨?_, ?_⟩
      · change R (D 0) = line s
        rw [hD₀]
        exact (hLine _).mpr (mem_range_self s)
      · funext u
        change p (R (B (line u))) = A (p (line u))
        rw [hRT, hBA]
        obtain ⟨v, hv⟩ := hAC.mapsTo (hRange ▸ mem_range_self u)
        exact hv ▸ hFix v
    rintro z ⟨u, rfl⟩
    apply (hLine _).mp
    exact congrArg (fun f : C(ℝ, ℂ) ↦ f u) (hRD.trans hD.symm)
  obtain ⟨a, b, ha, hab⟩ :=
    affine_of_plane_lift_over_oval hp.continuous hp.isOpenMap hSurj hBD hBA
      (schwarzGraph_advance_finite_fiber hC hd' hV hS) hFiber hdL hd0
      hBLine hInj (hRange.symm ▸ hAC.injOn)
  have hLip : LipschitzWith 1 B := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [hab x, hab y, NNReal.coe_one, one_mul, dist_add_right, dist_eq_norm, ← mul_sub,
      norm_mul, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  have hDeck (x y : ℂ) (he : p x = p y) :
      ∃ D : ℂ → ℂ, Isometry D ∧ p ∘ D = p ∧ D x = y := by
    refine ⟨fun z ↦ z + (y - x), isometry_add_right _, ?_, ?_⟩
    · funext z
      change p (z + (y - x)) = p z
      exact (hFiber _ _).mpr (by simpa using (hFiber y x).mp he.symm)
    · change x + (y - x) = y
      rw [add_comm, sub_add_cancel]
  obtain ⟨s, hs, hscont, hsproj⟩ := schwarzGraph_exists_local_section
    (P := P) (Q := Q) (S := S) hV hTrace t
  refine inFatouSet_of_nonexpanding_cover hp hSurj hDeck
    (isCompact_range_schwarzGraphLiftCurve hγ hTrace) hAC.mapsTo hLip hBA
    (continuous_schwarzGraphProjection hC hd' hS).fst ?_ schwarzGraphAdvance_semiconj_first
    ?_ hscont hsproj
  · rintro _ ⟨v, rfl⟩
    exact ⟨γ v, rfl⟩
  · exact ⟨t, hs.symm⟩

end

end OMA.S_mo_116040

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Topology/Covering/UniversalCover.lean
namespace OMA.S_mo_116040

open Topology
universe u

variable {X : Type u} [TopologicalSpace X]

def ManifoldUniversalCover (x₀ : X) : Type _ :=
  Σ y : X, Path.Homotopic.Quotient x₀ y

namespace ManifoldUniversalCover

def IsGoodSet (U : Set X) : Prop :=
  IsOpen U ∧ IsPathConnected U ∧
    ∀ {y z : X} (η δ : Path y z), (∀ t, η t ∈ U) → (∀ t, δ t ∈ U) → Path.Homotopic η δ

private def HasGoodBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (y : X) (V : Set X), IsOpen V → y ∈ V → ∃ U : Set X, y ∈ U ∧ U ⊆ V ∧ IsGoodSet U

def proj {x₀ : X} : ManifoldUniversalCover x₀ → X :=
  Sigma.fst

def basepoint (x₀ : X) : ManifoldUniversalCover x₀ :=
  ⟨x₀, Path.Homotopic.Quotient.refl x₀⟩

noncomputable def extend {x₀ : X} (e : ManifoldUniversalCover x₀) {z : X} (η : Path e.1 z) :
    ManifoldUniversalCover x₀ :=
  ⟨z, e.2.trans (Path.Homotopic.Quotient.mk η)⟩

def sheet {x₀ : X} (e : ManifoldUniversalCover x₀) (U : Set X) : Set (ManifoldUniversalCover x₀) :=
  {e' | ∃ η : Path e.1 e'.1, (∀ t, η t ∈ U) ∧ e' = extend e η}

def sheetFamily {x₀ : X} : Set (Set (ManifoldUniversalCover x₀)) :=
  {S | ∃ (e : ManifoldUniversalCover x₀) (U : Set X), IsGoodSet U ∧ proj e ∈ U ∧ S = sheet e U}

instance instTopologicalSpace {x₀ : X} : TopologicalSpace (ManifoldUniversalCover x₀) :=
  TopologicalSpace.generateFrom sheetFamily

theorem isOpen_sheet {x₀ : X} {e : ManifoldUniversalCover x₀} {U : Set X} (hU : IsGoodSet U)
    (he : proj e ∈ U) : IsOpen (sheet e U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨e, U, hU, he, rfl⟩

private theorem extend_trans {x₀ : X}
    (e : ManifoldUniversalCover x₀) {y z : X} (η : Path e.1 y) (ξ : Path y z) :
    extend (extend e η) ξ = extend e (η.trans ξ) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change ((e.2.trans (Path.Homotopic.Quotient.mk η)).trans
      (Path.Homotopic.Quotient.mk ξ)) =
    e.2.trans (Path.Homotopic.Quotient.mk (η.trans ξ))
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]

private theorem extend_congr {x₀ : X} (e : ManifoldUniversalCover x₀) {z : X} {η δ : Path e.1 z}
    (h : Path.Homotopic η δ) : extend e η = extend e δ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change e.2.trans (Path.Homotopic.Quotient.mk η) =
    e.2.trans (Path.Homotopic.Quotient.mk δ)
  rw [Path.Homotopic.Quotient.eq.mpr h]

private theorem mem_sheet_self {x₀ : X}
    (e : ManifoldUniversalCover x₀) (U : Set X) (he : e.1 ∈ U) :
    e ∈ sheet e U := by
  refine ⟨Path.refl e.1, fun t => ?_, ?_⟩
  · simpa using he
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change e.2 = e.2.trans (Path.Homotopic.Quotient.refl e.1)
    exact (Path.Homotopic.Quotient.trans_refl e.2).symm

private theorem fst_mem_of_mem_sheet {x₀ : X}
    {e e' : ManifoldUniversalCover x₀} {U : Set X} (h : e' ∈ sheet e U) :
    e'.1 ∈ U := by
  obtain ⟨η, hη, heq⟩ := h
  simpa [extend] using hη 1

private theorem sheet_mono {x₀ : X}
    (e : ManifoldUniversalCover x₀) {U V : Set X} (h : U ⊆ V) :
    sheet e U ⊆ sheet e V := by
  rintro e' ⟨η, hη, heq⟩
  exact ⟨η, fun t => h (hη t), heq⟩

private theorem trans_mem {x y z : X} {U : Set X} {η : Path x y} {ξ : Path y z}
    (hη : ∀ t, η t ∈ U) (hξ : ∀ t, ξ t ∈ U) : ∀ t, (η.trans ξ) t ∈ U := by
  intro t
  rw [Path.trans_apply]
  split_ifs with h
  · exact hη _
  · exact hξ _

private theorem sheet_subset_of_mem {x₀ : X}
    {e e' : ManifoldUniversalCover x₀} {U : Set X} (h : e' ∈ sheet e U) :
    sheet e' U ⊆ sheet e U := by
  obtain ⟨η, hη, heq⟩ := h
  rintro e'' ⟨ξ, hξ, heq''⟩
  refine ⟨η.trans ξ, trans_mem hη hξ, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  obtain ⟨-, hsnd''⟩ := Sigma.ext_iff.mp heq''
  obtain ⟨-, hsnd⟩ := Sigma.ext_iff.mp heq
  have s₁ : e''.2 = e'.2.trans (Path.Homotopic.Quotient.mk ξ) :=
    eq_of_heq hsnd''
  have s₂ : e'.2 = e.2.trans (Path.Homotopic.Quotient.mk η) :=
    eq_of_heq hsnd
  change e''.2 = e.2.trans (Path.Homotopic.Quotient.mk (η.trans ξ))
  rw [s₁, s₂, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]

private theorem eq_of_cast_eq {x₀ : X}
    {a b : ManifoldUniversalCover x₀} (h : a.1 = b.1)
    (h₂ : a.2.cast rfl h.symm = b.2) : a = b := by
  refine Sigma.ext h ?_
  have hcast : a.2.cast rfl h.symm ≍ a.2 :=
    Path.Homotopic.Quotient.cast_heq rfl h.symm
  have hb : a.2.cast rfl h.symm ≍ b.2 := heq_of_eq h₂
  exact hcast.symm.trans hb

private theorem mem_sheet_symm {x₀ : X}
    {e e' : ManifoldUniversalCover x₀} {U : Set X} (h : e' ∈ sheet e U) :
    e ∈ sheet e' U := by
  obtain ⟨η, hη, heq⟩ := h
  refine ⟨η.symm, fun t => hη _, ?_⟩
  obtain ⟨-, hsnd⟩ := Sigma.ext_iff.mp heq
  have s₂ : e'.2 = e.2.trans (Path.Homotopic.Quotient.mk η) := eq_of_heq hsnd
  refine eq_of_cast_eq (a := e) (b := extend e' η.symm) rfl ?_
  change e.2.cast rfl rfl =
    (extend e' η.symm).2
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  change e.2 = e'.2.trans (Path.Homotopic.Quotient.mk η.symm)
  rw [s₂, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  have hhom : Path.Homotopic (η.trans η.symm) (Path.refl e.1) :=
    Path.Homotopic.trans_symm η
  rw [Path.Homotopic.Quotient.eq.mpr hhom]
  exact (Path.Homotopic.Quotient.trans_refl e.2).symm

private noncomputable def sectionPath {x₀ : X} {U : Set X} (hU : IsGoodSet U)
    {e : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (z : U) : Path e.1 z.1 :=
  Classical.choose (hU.2.1.joinedIn e.1 he z.1 z.2)

private theorem sectionPath_mem {x₀ : X} {U : Set X} (hU : IsGoodSet U) {e : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (z : U) (t : unitInterval) :
    sectionPath hU he z t ∈ U :=
  Classical.choose_spec (hU.2.1.joinedIn e.1 he z.1 z.2) t

private noncomputable def localSection {x₀ : X} {U : Set X} (hU : IsGoodSet U)
    {e : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (z : U) : ManifoldUniversalCover x₀ :=
  extend e (sectionPath hU he z)

private theorem localSection_fst {x₀ : X} {U : Set X} (hU : IsGoodSet U) {e : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (z : U) : (localSection hU he z).1 = z.1 :=
  rfl

private theorem localSection_mem_sheet {x₀ : X} {U : Set X} (hU : IsGoodSet U)
    {e : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (z : U) : localSection hU he z ∈ sheet e U :=
  ⟨sectionPath hU he z, sectionPath_mem hU he z, rfl⟩

private theorem localSection_eq_of_mem_sheet {x₀ : X} {U : Set X} (hU : IsGoodSet U)
    {e s : ManifoldUniversalCover x₀}
    (he : e.1 ∈ U) (hs : s ∈ sheet e U) :
    localSection hU he ⟨s.1, fst_mem_of_mem_sheet hs⟩ = s := by
  have hsU : s.1 ∈ U := fst_mem_of_mem_sheet hs
  obtain ⟨η, hη, heq⟩ := hs
  have hhom : Path.Homotopic
      (sectionPath hU he ⟨s.1, hsU⟩) η :=
    hU.2.2 _ η (sectionPath_mem hU he _) hη
  have h1 : localSection hU he ⟨s.1, hsU⟩ =
      extend e η :=
    extend_congr e hhom
  rw [h1, ← heq]

private theorem eq_of_mem_sheet_of_fst_eq {x₀ : X} {U : Set X} (hU : IsGoodSet U)
    (e : ManifoldUniversalCover x₀)
    (he : e.1 ∈ U) {a b : ManifoldUniversalCover x₀}
    (ha : a ∈ sheet e U) (hb : b ∈ sheet e U)
    (hab : a.1 = b.1) : a = b := by
  have hsa := localSection_eq_of_mem_sheet hU he ha
  have hsb := localSection_eq_of_mem_sheet hU he hb
  have hsub : (⟨a.1, fst_mem_of_mem_sheet ha⟩ : U) =
      ⟨b.1, fst_mem_of_mem_sheet hb⟩ := Subtype.ext hab
  calc a = localSection hU he ⟨a.1, fst_mem_of_mem_sheet ha⟩ :=
        hsa.symm
    _ = localSection hU he ⟨b.1, fst_mem_of_mem_sheet hb⟩ :=
        congrArg _ hsub
    _ = b := hsb

private theorem isTopologicalBasis_sheet {x₀ : X}
    (hgood : HasGoodBasis X) :
    TopologicalSpace.IsTopologicalBasis (sheetFamily (x₀ := x₀)) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro S₁ ⟨e₁, U₁, hU₁, he₁, rfl⟩ S₂ ⟨e₂, U₂, hU₂, he₂, rfl⟩ e he
    obtain ⟨he₁e, he₂e⟩ := he
    have hUVopen : IsOpen (U₁ ∩ U₂) := hU₁.1.inter hU₂.1
    obtain ⟨W, heW, hWsub, hW⟩ := hgood e.1 (U₁ ∩ U₂) hUVopen
      ⟨fst_mem_of_mem_sheet he₁e, fst_mem_of_mem_sheet he₂e⟩
    refine ⟨sheet e W, ⟨e, W, hW, heW, rfl⟩,
      mem_sheet_self e W heW, ?_⟩
    refine Set.subset_inter ?_ ?_
    · exact (sheet_mono e (fun z hz => (hWsub hz).1)).trans
        (sheet_subset_of_mem he₁e)
    · exact (sheet_mono e (fun z hz => (hWsub hz).2)).trans
        (sheet_subset_of_mem he₂e)
  · rw [Set.sUnion_eq_univ_iff]
    intro e
    obtain ⟨U, heU, -, hU⟩ := hgood e.1 Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨sheet e U, ⟨e, U, hU, heU, rfl⟩,
      mem_sheet_self e U heU⟩

private theorem continuous_localSection {x₀ : X}
    (hgood : HasGoodBasis X) {U : Set X}
    (hU : IsGoodSet U) {e : ManifoldUniversalCover x₀} (he : e.1 ∈ U) :
    Continuous (localSection hU he) := by
  rw [continuous_generateFrom_iff]
  rintro S ⟨a, V, hV, haV, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzV : z.1 ∈ U ∩ V :=
    ⟨z.2, fst_mem_of_mem_sheet hz⟩
  obtain ⟨W, hzW, hWsub, hW⟩ := hgood z.1 (U ∩ V) (hU.1.inter hV.1) hzV
  have hNopen : IsOpen ((Subtype.val : U → X) ⁻¹' W) :=
    hW.1.preimage continuous_subtype_val
  apply Filter.mem_of_superset (hNopen.mem_nhds hzW)
  intro z' hz'
  have hstep : localSection hU he z' ∈
      sheet (localSection hU he z) W := by
    obtain ⟨ξ, hξ⟩ := hW.2.1.joinedIn z.1 hzW z'.1 hz'
    refine ⟨ξ, hξ, ?_⟩
    have hξU : ∀ t, ξ t ∈ U := fun t => (hWsub (hξ t)).1
    have hhom : Path.Homotopic
        ((sectionPath hU he z).trans ξ)
          (sectionPath hU he z') :=
      hU.2.2 _ _
        (trans_mem (sectionPath_mem hU he z) hξU)
        (sectionPath_mem hU he z')
    calc localSection hU he z'
        = extend e ((sectionPath hU he z).trans ξ) :=
          extend_congr e hhom.symm
      _ = extend (localSection hU he z) ξ :=
          (extend_trans e _ ξ).symm
  have hstepV : localSection hU he z' ∈
      sheet (localSection hU he z) V :=
    sheet_mono _ (fun _ hw => (hWsub hw).2) hstep
  exact sheet_subset_of_mem hz hstepV

private theorem continuous_proj_aux {x₀ : X}
    (hgood : HasGoodBasis X) :
    Continuous (proj (x₀ := x₀)) := by
  rw [continuous_def]
  intro V hV
  rw [(isTopologicalBasis_sheet hgood).isOpen_iff]
  intro e he
  obtain ⟨U, heU, hUV, hU⟩ := hgood e.1 V hV he
  exact ⟨sheet e U, ⟨e, U, hU, heU, rfl⟩,
    mem_sheet_self e U heU,
    fun e' he' => hUV (fst_mem_of_mem_sheet he')⟩

theorem proj_surjective {x₀ : X}
    [PathConnectedSpace X] :
    Function.Surjective (proj (x₀ := x₀)) := by
  intro y
  exact ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩, rfl⟩

private theorem isCoveringMap_proj_aux {x₀ : X}
    (hgood : HasGoodBasis X) :
    IsCoveringMap (proj (x₀ := x₀)) := by
  intro y
  obtain ⟨U, hyU, -, hU⟩ := hgood y Set.univ isOpen_univ (Set.mem_univ y)
  have hcont : Continuous (proj (x₀ := x₀)) :=
    continuous_proj_aux hgood
  have hdisc : DiscreteTopology (proj (x₀ := x₀) ⁻¹' {y}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have haU : a.1.1 ∈ U := by
      have hay : a.1.1 = y := a.2
      rw [hay]; exact hyU
    have hsing : ({a} : Set (proj (x₀ := x₀) ⁻¹' {y})) =
        Subtype.val ⁻¹' (sheet a.1 U) := by
      ext ⟨b, hb⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · intro h
        have hb1 : b = a.1 := congrArg Subtype.val h
        rw [hb1]
        exact mem_sheet_self a.1 U haU
      · intro h
        apply Subtype.ext
        have hby : b.1 = y := hb
        have hay : a.1.1 = y := a.2
        exact eq_of_mem_sheet_of_fst_eq hU a.1 haU h
          (mem_sheet_self a.1 U haU) (hby.trans hay.symm)
    rw [hsing]
    exact (isOpen_sheet hU haU).preimage continuous_subtype_val
  let ptOf : (proj (x₀ := x₀) ⁻¹' U) →
      (proj (x₀ := x₀) ⁻¹' {y}) :=
    fun e => ⟨localSection hU e.2 ⟨y, hyU⟩,
      Set.mem_singleton_iff.mpr (localSection_fst hU e.2 ⟨y, hyU⟩)⟩
  have hptOf_mem : ∀ e : proj (x₀ := x₀) ⁻¹' U,
      (ptOf e).1 ∈ sheet e.1 U :=
    fun e => localSection_mem_sheet hU e.2 ⟨y, hyU⟩
  have hptOf_eq_iff : ∀ (e : proj (x₀ := x₀) ⁻¹' U)
      (a : proj (x₀ := x₀) ⁻¹' {y}),
      ptOf e = a ↔ e.1 ∈ sheet a.1 U := by
    intro e a
    have haU : a.1.1 ∈ U := by
      have hay : a.1.1 = y := a.2
      rw [hay]; exact hyU
    constructor
    · intro h
      have hmem : (ptOf e).1 ∈ sheet e.1 U := hptOf_mem e
      have hval : (ptOf e).1 = a.1 := congrArg Subtype.val h
      rw [hval] at hmem
      exact mem_sheet_symm hmem
    · intro h
      apply Subtype.ext
      have hptmem : (ptOf e).1 ∈ sheet a.1 U :=
        sheet_subset_of_mem h (hptOf_mem e)
      have hpty : (ptOf e).1.1 = y := (ptOf e).2
      have hay : a.1.1 = y := a.2
      exact eq_of_mem_sheet_of_fst_eq hU a.1 haU hptmem
        (mem_sheet_self a.1 U haU) (hpty.trans hay.symm)
  have hptOf_cont : Continuous ptOf := by
    have hloc : IsLocallyConstant ptOf :=
      IsLocallyConstant.iff_isOpen_fiber.mpr fun a => by
        have haU : a.1.1 ∈ U := by
          have hay : a.1.1 = y := a.2
          rw [hay]; exact hyU
        have hpre : ptOf ⁻¹' {a} =
            Subtype.val ⁻¹' (sheet a.1 U) := by
          ext e
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact hptOf_eq_iff e a
        rw [hpre]
        exact (isOpen_sheet hU haU).preimage continuous_subtype_val
    exact hloc.continuous
  have hfiberU : ∀ a : proj (x₀ := x₀) ⁻¹' {y}, a.1.1 ∈ U := by
    intro a
    have hay : a.1.1 = y := a.2
    rw [hay]; exact hyU
  have hsection_ptOf : ∀ e : proj (x₀ := x₀) ⁻¹' U,
      localSection hU (hfiberU (ptOf e)) ⟨e.1.1, e.2⟩ = e.1 := by
    intro e
    have hptU : (ptOf e).1.1 ∈ U := hfiberU (ptOf e)
    have h1 : localSection hU hptU ⟨e.1.1, e.2⟩ ∈
        sheet (ptOf e).1 U :=
      localSection_mem_sheet hU hptU ⟨e.1.1, e.2⟩
    have h2 : e.1 ∈ sheet (ptOf e).1 U :=
      mem_sheet_symm (hptOf_mem e)
    exact eq_of_mem_sheet_of_fst_eq hU (ptOf e).1 hptU h1 h2 rfl
  have hptOf_section : ∀ (a : proj (x₀ := x₀) ⁻¹' {y}) (z : U),
      ptOf ⟨localSection hU (hfiberU a) z,
        by change (localSection hU (hfiberU a) z).1 ∈ U
           exact (localSection_fst hU (hfiberU a) z).symm ▸ z.2⟩ = a := by
    intro a z
    rw [hptOf_eq_iff]
    exact localSection_mem_sheet hU (hfiberU a) z
  refine ⟨hdisc, U, hyU, hU.1, hU.1.preimage hcont, ?_, ?_⟩
  · refine { toFun := ?_
             invFun := ?_
             left_inv := ?_
             right_inv := ?_
             continuous_toFun := ?_
             continuous_invFun := ?_ }
    · exact fun e => Prod.mk (⟨e.1.1, e.2⟩ : U) (ptOf e)
    · exact fun p => ⟨localSection hU (hfiberU p.2) p.1, by
        change (localSection hU (hfiberU p.2) p.1).1 ∈ U
        exact (localSection_fst hU (hfiberU p.2) p.1).symm ▸ p.1.2⟩
    · exact fun e => Subtype.ext (hsection_ptOf e)
    · rintro ⟨z, a⟩
      apply Prod.ext
      · apply Subtype.ext
        change (localSection hU (hfiberU a) z).1 = z.1
        exact localSection_fst hU _ z
      · exact hptOf_section a z
    · exact Continuous.prodMk
        (Continuous.subtype_mk (hcont.comp continuous_subtype_val) _) hptOf_cont
    · rw [continuous_prod_of_discrete_right]
      intro a
      exact Continuous.subtype_mk
        (continuous_localSection hgood hU (hfiberU a)) _
  · intro e
    rfl

private theorem quot_cast_trans {a a' b c : X} (h : a' = a) (A : Path.Homotopic.Quotient a b)
    (B : Path.Homotopic.Quotient b c) : (A.cast h rfl).trans B = (A.trans B).cast h rfl := by
  subst h
  simp [Path.Homotopic.Quotient.cast_rfl_rfl]

private def initialSeg {y z : X} (γ : Path y z) (t : unitInterval) : Path y (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

private theorem mk_initialSeg_trans {y z : X} (γ : Path y z) (a b : unitInterval) :
    (Path.Homotopic.Quotient.mk (initialSeg γ a)).trans
        (Path.Homotopic.Quotient.mk (γ.subpath a b)) =
      Path.Homotopic.Quotient.mk (initialSeg γ b) := by
  simp only [initialSeg, Path.Homotopic.Quotient.mk_cast, quot_cast_trans]
  congr 1
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath γ 0 a b⟩

private noncomputable def lift {x₀ : X}
    (e : ManifoldUniversalCover x₀) {z : X} (γ : Path e.1 z) :
    unitInterval → ManifoldUniversalCover x₀ :=
  fun t => extend e (initialSeg γ t)

private theorem lift_zero {x₀ : X}
    (e : ManifoldUniversalCover x₀) {z : X} (γ : Path e.1 z) :
    lift e γ 0 = e := by
  obtain ⟨ey, q⟩ := e
  induction q using Path.Homotopic.Quotient.ind with
  | mk α =>
    apply eq_of_cast_eq γ.source'
    change ((Path.Homotopic.Quotient.mk α).trans
        (Path.Homotopic.Quotient.mk (initialSeg γ 0))).cast
        rfl γ.source'.symm = Path.Homotopic.Quotient.mk α
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast]
    apply Path.Homotopic.Quotient.eq.mpr
    have hcast : (α.trans (initialSeg γ 0)).cast rfl γ.source'.symm =
        α.trans ((initialSeg γ 0).cast rfl γ.source'.symm) := by
      apply Path.ext
      funext s
      rfl
    rw [hcast]
    have hprefl : (initialSeg γ 0).cast rfl γ.source'.symm =
        Path.refl ey := by
      ext s
      simp [initialSeg, Path.subpath_self]
    rw [hprefl]
    exact Path.Homotopic.trans_refl α

private theorem lift_one {x₀ : X}
    (e : ManifoldUniversalCover x₀) {z : X} (γ : Path e.1 z) :
    lift e γ 1 = extend e γ := by
  obtain ⟨ey, q⟩ := e
  induction q using Path.Homotopic.Quotient.ind with
  | mk α =>
    apply eq_of_cast_eq γ.target'
    change ((Path.Homotopic.Quotient.mk α).trans
        (Path.Homotopic.Quotient.mk (initialSeg γ 1))).cast
        rfl γ.target'.symm =
      (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk γ)
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast]
    apply Path.Homotopic.Quotient.eq.mpr
    have hcast : (α.trans (initialSeg γ 1)).cast rfl γ.target'.symm =
        α.trans ((initialSeg γ 1).cast rfl γ.target'.symm) := by
      apply Path.ext
      funext s
      rfl
    rw [hcast]
    have hprefl : (initialSeg γ 1).cast rfl γ.target'.symm = γ := by
      ext s
      simp [initialSeg, Path.subpath_zero_one]
    rw [hprefl]

private theorem continuous_lift {x₀ : X}
    (hgood : HasGoodBasis X)
    (e : ManifoldUniversalCover x₀) {z : X} (γ : Path e.1 z) :
    Continuous (lift e γ) := by
  rw [continuous_generateFrom_iff]
  rintro S ⟨c, V, hV, hcV, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  have hγt₀ : γ t₀ ∈ V := fst_mem_of_mem_sheet ht₀
  obtain ⟨W, hγW, hWV, hW⟩ := hgood (γ t₀) V hV.1 hγt₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hW.1.preimage γ.continuous) t₀ hγW
  apply Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hε)
  intro t ht
  have hsegW : ∀ s, γ.subpath t₀ t s ∈ W := by
    intro s
    obtain ⟨u, hu, hγu⟩ : γ.subpath t₀ t s ∈ γ '' Set.uIcc t₀ t := by
      rw [← Path.range_subpath]
      exact Set.mem_range_self s
    rw [← hγu]
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht ⊢
    rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (t₀ : ℝ) ≤ u := h1
      have h2' : (u : ℝ) ≤ t := h2
      constructor <;> linarith [ht.1, ht.2]
    · have h1' : (t : ℝ) ≤ u := h1
      have h2' : (u : ℝ) ≤ t₀ := h2
      constructor <;> linarith [ht.1, ht.2]
  have hmemSheet : lift e γ t ∈ sheet (lift e γ t₀) W := by
    refine ⟨γ.subpath t₀ t, hsegW, Sigma.ext rfl (heq_of_eq ?_)⟩
    change e.2.trans (Path.Homotopic.Quotient.mk (initialSeg γ t)) =
      (e.2.trans (Path.Homotopic.Quotient.mk (initialSeg γ t₀))).trans
        (Path.Homotopic.Quotient.mk (γ.subpath t₀ t))
    rw [Path.Homotopic.Quotient.trans_assoc, mk_initialSeg_trans]
  have hmemV : lift e γ t ∈
      sheet (lift e γ t₀) V :=
    sheet_mono _ hWV hmemSheet
  exact sheet_subset_of_mem ht₀ hmemV

private noncomputable def liftPath {x₀ : X}
    (hgood : HasGoodBasis X)
    (e : ManifoldUniversalCover x₀) {z : X} (γ : Path e.1 z) :
    Path e (extend e γ) where
  toFun := lift e γ
  continuous_toFun := continuous_lift hgood e γ
  source' := lift_zero e γ
  target' := lift_one e γ

private theorem joined_basepoint {x₀ : X}
    (hgood : HasGoodBasis X) (e : ManifoldUniversalCover x₀) :
    Joined (basepoint x₀) e := by
  obtain ⟨y, q⟩ := e
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have htarget : extend (basepoint x₀) γ =
        ⟨y, Path.Homotopic.Quotient.mk γ⟩ := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (Path.Homotopic.Quotient.refl x₀).trans
          (Path.Homotopic.Quotient.mk γ) =
        Path.Homotopic.Quotient.mk γ
      exact Path.Homotopic.Quotient.refl_trans _
    exact ⟨(liftPath hgood (basepoint x₀) γ).cast rfl htarget.symm⟩

private theorem pathConnectedSpace_aux {x₀ : X} (hgood : HasGoodBasis X) :
    PathConnectedSpace (ManifoldUniversalCover x₀) := by
  refine ⟨⟨basepoint x₀⟩, fun a b => ?_⟩
  obtain ⟨pa⟩ := joined_basepoint hgood a
  obtain ⟨pb⟩ := joined_basepoint hgood b
  exact ⟨pa.symm.trans pb⟩

private theorem snd_eq_of_path {x₀ : X}
    (hgood : HasGoodBasis X)
    {a b : ManifoldUniversalCover x₀} (δ : Path a b) :
    b.2 = a.2.trans (Path.Homotopic.Quotient.mk
      (δ.map (continuous_proj_aux hgood))) := by
  set γ := δ.map (continuous_proj_aux hgood) with hγdef
  have hcomp : proj ∘ (⇑δ) =
      proj ∘ (lift a γ) := by
    funext t
    simp only [Function.comp_apply]
    show proj (δ t) = proj (lift a γ t)
    rfl
  have hfun : (⇑δ : unitInterval → ManifoldUniversalCover x₀) = lift a γ :=
    (isCoveringMap_proj_aux hgood).eq_of_comp_eq
      δ.continuous (continuous_lift hgood a γ) hcomp 0
      (by exact δ.source'.trans (lift_zero a γ).symm)
  have hb : b = extend a γ := by
    calc b = δ 1 := δ.target'.symm
      _ = lift a γ 1 := congrFun hfun 1
      _ = extend a γ := lift_one a γ
  obtain ⟨-, hsnd⟩ := Sigma.ext_iff.mp hb
  have hsnd' : b.2 = (extend a γ).2 := eq_of_heq hsnd
  exact hsnd'

private theorem quot_eq_refl_of_eq_trans {a b : X} (A : Path.Homotopic.Quotient a b)
    (E : Path.Homotopic.Quotient b b) (h : A = A.trans E) : E = Path.Homotopic.Quotient.refl b := by
  have h' := congrArg (fun q ↦ A.symm.trans q) h
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h'
  exact h'.symm

private theorem loop_homotopic_refl {x₀ : X}
    (hgood : HasGoodBasis X)
    (e : ManifoldUniversalCover x₀) (δ : Path e e) :
    Path.Homotopic δ (Path.refl e) := by
  have hcont : Continuous (proj (x₀ := x₀)) :=
    continuous_proj_aux hgood
  set γ := δ.map hcont with hγdef
  have hinv : e.2 = e.2.trans (Path.Homotopic.Quotient.mk γ) :=
    snd_eq_of_path hgood δ
  have hmk : Path.Homotopic.Quotient.mk γ =
      Path.Homotopic.Quotient.refl e.1 := by
    exact quot_eq_refl_of_eq_trans _ _ hinv
  have hγnull : Path.Homotopic γ (Path.refl e.1) :=
    Path.Homotopic.Quotient.eq.mp hmk
  obtain ⟨H⟩ := hγnull
  have hcompH :
      (⟨proj, hcont⟩ : C(ManifoldUniversalCover x₀, X)).comp δ.toContinuousMap =
        γ.toContinuousMap := rfl
  have hrefl :
      (⟨proj, hcont⟩ : C(ManifoldUniversalCover x₀, X)).comp
          (Path.refl e).toContinuousMap =
        (Path.refl e.1).toContinuousMap := rfl
  have he : ∃ a ∈ ({0, 1} : Set unitInterval),
      δ.toContinuousMap a = (Path.refl e).toContinuousMap a :=
    ⟨0, by simp, δ.source'⟩
  have hiff := (isCoveringMap_proj_aux hgood).homotopicRel_iff_comp
    (f₀ := δ.toContinuousMap) (f₁ := (Path.refl e).toContinuousMap)
    (S := ({0, 1} : Set unitInterval)) he
  obtain ⟨H2⟩ := hiff.mpr ⟨by rwa [hcompH, hrefl]⟩
  exact ⟨H2⟩

private theorem simplyConnectedSpace_aux {x₀ : X} (hgood : HasGoodBasis X) :
    SimplyConnectedSpace (ManifoldUniversalCover x₀) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨pathConnectedSpace_aux hgood, fun e δ => ?_⟩
  exact loop_homotopic_refl hgood e δ

private theorem hasGoodBasis_of_chartedSpace (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] (M : Type u) [TopologicalSpace M] [ChartedSpace H M] :
    HasGoodBasis M := by
  intro m V hV hmV
  set e := chartAt H m with he_def
  have hm_src : m ∈ e.source := mem_chart_source _ m
  have hAopen : IsOpen (V ∩ e.source) := hV.inter e.open_source
  have hmA : m ∈ V ∩ e.source := ⟨hmV, hm_src⟩
  have himgopen : IsOpen (e '' (V ∩ e.source)) :=
    e.isOpen_image_of_subset_source hAopen Set.inter_subset_right
  have hmimg : e m ∈ e '' (V ∩ e.source) := ⟨m, hmA, rfl⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp himgopen (e m) hmimg
  have hball_target : Metric.ball (e m) r ⊆ e.target := by
    refine hrsub.trans ?_
    rintro w ⟨a, ha, rfl⟩
    exact e.map_source ha.2
  let U : Set M := e.symm '' Metric.ball (e m) r
  have hU_source : U ⊆ e.source := by
    rintro x ⟨w, hw, rfl⟩
    exact e.map_target (hball_target hw)
  have hU_open : IsOpen U :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_target
  have hmU : m ∈ U := ⟨e m, Metric.mem_ball_self hrpos, e.left_inv hm_src⟩
  have hU_sub_V : U ⊆ V := by
    rintro x ⟨w, hw, rfl⟩
    obtain ⟨a, ha, haw⟩ := hrsub hw
    have : e.symm w = a := by rw [← haw]; exact e.left_inv ha.2
    rw [this]
    exact ha.1
  have hU_path : IsPathConnected U := by
    have hball : IsPathConnected (Metric.ball (e m) r) :=
      (convex_ball (e m) r).isPathConnected ⟨e m, Metric.mem_ball_self hrpos⟩
    exact hball.image' (e.symm.continuousOn.mono hball_target)
  refine ⟨U, hmU, hU_sub_V, hU_open, hU_path, ?_⟩
  intro a b η δ hη hδ
  have hηcont : Continuous fun t => e (η t) :=
    e.continuousOn.comp_continuous η.continuous (fun t => hU_source (hη t))
  have hδcont : Continuous fun t => e (δ t) :=
    e.continuousOn.comp_continuous δ.continuous (fun t => hU_source (hδ t))
  let ηe : Path (e a) (e b) :=
    { toFun := fun t => e (η t)
      continuous_toFun := hηcont
      source' := by rw [η.source]
      target' := by rw [η.target] }
  let δe : Path (e a) (e b) :=
    { toFun := fun t => e (δ t)
      continuous_toFun := hδcont
      source' := by rw [δ.source]
      target' := by rw [δ.target] }
  have hηe_apply : ∀ t, ηe t = e (η t) := fun t => rfl
  have hδe_apply : ∀ t, δe t = e (δ t) := fun t => rfl
  have hηball : ∀ t, ηe t ∈ Metric.ball (e m) r := by
    intro t
    obtain ⟨w, hw, hwx⟩ := hη t
    have h1 : e (η t) = w := by rw [← hwx]; exact e.right_inv (hball_target hw)
    rw [hηe_apply, h1]; exact hw
  have hδball : ∀ t, δe t ∈ Metric.ball (e m) r := by
    intro t
    obtain ⟨w, hw, hwx⟩ := hδ t
    have h1 : e (δ t) = w := by rw [← hwx]; exact e.right_inv (hball_target hw)
    rw [hδe_apply, h1]; exact hw
  let F : unitInterval × unitInterval → M := fun p =>
    e.symm ((1 - (p.1 : ℝ)) • ηe p.2 + (p.1 : ℝ) • δe p.2)
  have hcombo_ball : ∀ p : unitInterval × unitInterval,
      (1 - (p.1 : ℝ)) • ηe p.2 + (p.1 : ℝ) • δe p.2 ∈ Metric.ball (e m) r := by
    intro p
    exact (convex_ball (e m) r) (hηball p.2) (hδball p.2)
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
  have hcombo_cont : Continuous fun p : unitInterval × unitInterval =>
      (1 - (p.1 : ℝ)) • ηe p.2 + (p.1 : ℝ) • δe p.2 := by fun_prop
  have hF_cont : Continuous F :=
    e.symm.continuousOn.comp_continuous hcombo_cont (fun p => hball_target (hcombo_ball p))
  refine ⟨{ toFun := F
            continuous_toFun := hF_cont
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro s
    change e.symm ((1 - ((0 : unitInterval) : ℝ)) • ηe s + ((0 : unitInterval) : ℝ) • δe s) = η s
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]; simp only [sub_zero]
    rw [zero_smul, add_zero, one_smul]
    change e.symm (e (η s)) = η s
    exact e.left_inv (hU_source (hη s))
  · intro s
    change e.symm ((1 - ((1 : unitInterval) : ℝ)) • ηe s + ((1 : unitInterval) : ℝ) • δe s) = δ s
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]; simp only [sub_self]
    rw [zero_smul, zero_add, one_smul]
    change e.symm (e (δ s)) = δ s
    exact e.left_inv (hU_source (hδ s))
  · intro t s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · change e.symm ((1 - (t : ℝ)) • ηe 0 + (t : ℝ) • δe 0) = η 0
      have hη0 : ηe 0 = e a := ηe.source
      have hδ0 : δe 0 = e a := δe.source
      rw [hη0, hδ0, ← add_smul, sub_add_cancel, one_smul]
      change e.symm (e a) = η 0
      have ha_src : a ∈ e.source := hU_source (by rw [← η.source]; exact hη 0)
      rw [η.source]
      exact e.left_inv ha_src
    · change e.symm ((1 - (t : ℝ)) • ηe 1 + (t : ℝ) • δe 1) = η 1
      have hη1 : ηe 1 = e b := ηe.target
      have hδ1 : δe 1 = e b := δe.target
      rw [hη1, hδ1, ← add_smul, sub_add_cancel, one_smul]
      change e.symm (e b) = η 1
      have hb_src : b ∈ e.source := hU_source (by rw [← η.target]; exact hη 1)
      rw [η.target]
      exact e.left_inv hb_src

end ManifoldUniversalCover


end OMA.S_mo_116040

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/SmoothCoveringMap.lean
namespace IsLocalHomeomorph

open Set Filter Topology
open scoped Manifold ContDiff

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace ℂ M]
  {π : X → M}

noncomputable abbrev pullbackChartedSpace (hπ : IsLocalHomeomorph π) : ChartedSpace ℂ X where
  atlas := {e | ∃ x, e = (hπ.localInverseAt x).symm ≫ₕ chartAt ℂ (π x)}
  chartAt x := (hπ.localInverseAt x).symm ≫ₕ chartAt ℂ (π x)
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨hπ.self_mem_localInverseAt_target, ?_⟩
    rw [mem_preimage, hπ.localInverseAt_symm]
    exact mem_chart_source ℂ (π x)
  chart_mem_atlas x := ⟨x, rfl⟩

theorem isManifold_pullbackChartedSpace [IsManifold 𝓘(ℂ) ω M] (hπ : IsLocalHomeomorph π) :
    letI := hπ.pullbackChartedSpace
    IsManifold 𝓘(ℂ) ω X := by
  let _ := hπ.pullbackChartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  set a := (hπ.localInverseAt x).symm
  set b := (hπ.localInverseAt y).symm
  set φ := chartAt ℂ (π x)
  set ψ := chartAt ℂ (π y)
  have ha : ⇑a = π := hπ.localInverseAt_symm x
  have hb : ⇑b = π := hπ.localInverseAt_symm y
  let I := 𝓘(ℂ)
  have hbase : ContDiffOn ℂ ω (I ∘ (φ.symm ≫ₕ ψ) ∘ I.symm)
      (I.symm ⁻¹' (φ.symm ≫ₕ ψ).source ∩ range I) :=
    ((contDiffGroupoid ω I).compatible (chart_mem_atlas ℂ (π x))
      (chart_mem_atlas ℂ (π y))).1
  -- on its domain, a change of chart of `X` equals the change of chart of `M` below it
  have key : ∀ w ∈ ((a ≫ₕ φ).symm ≫ₕ (b ≫ₕ ψ)).source,
      ((a ≫ₕ φ).symm ≫ₕ (b ≫ₕ ψ)) w = (φ.symm ≫ₕ ψ) w ∧ w ∈ (φ.symm ≫ₕ ψ).source := by
    intro w hw
    simp only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hw
    obtain ⟨⟨hwφ, hwa⟩, -, hwψ⟩ := hw
    have hba : b (a.symm (φ.symm w)) = φ.symm w := by
      rw [hb, ← ha]; exact a.right_inv hwa
    rw [hba] at hwψ
    refine ⟨?_, ?_⟩
    · simp only [OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, Function.comp_apply, hba]
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨hwφ, hwψ⟩
  refine hbase.congr_mono (fun w hw ↦ ?_) (fun w hw ↦ ⟨(key _ hw.1).2, hw.2⟩)
  change ((a ≫ₕ φ).symm ≫ₕ (b ≫ₕ ψ)) w = (φ.symm ≫ₕ ψ) w
  exact (key w hw.1).1

theorem isLocalDiffeomorph_pullbackChartedSpace [IsManifold 𝓘(ℂ) ω M] (hπ : IsLocalHomeomorph π) :
    letI := hπ.pullbackChartedSpace
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π := by
  let _ := hπ.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) ω X := hπ.isManifold_pullbackChartedSpace
  -- smoothness of `π`: locally `π = φ⁻¹ ∘ (chart of X)` for a chart `φ` of `M`
  have hsmooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π := by
    intro z
    set c := chartAt ℂ z
    have hc : c = (hπ.localInverseAt z).symm ≫ₕ chartAt ℂ (π z) := rfl
    have hz : z ∈ c.source := mem_chart_source ℂ z
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c z := (contMDiffOn_chart z hz).contMDiffAt
      (c.open_source.mem_nhds hz)
    have hcz : c z ∈ (chartAt ℂ (π z)).target := by
      rw [hc, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (chartAt ℂ (π z)).map_source (by
        rw [hπ.localInverseAt_symm]; exact mem_chart_source ℂ (π z))
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ (π z)).symm (c z) :=
      (contMDiffOn_chart_symm (c z) hcz).contMDiffAt
        ((chartAt ℂ (π z)).open_target.mem_nhds hcz)
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hz] with w hw
    rw [hc, OpenPartialHomeomorph.trans_source] at hw
    simp only [Function.comp_apply, hc, OpenPartialHomeomorph.coe_trans]
    rw [hπ.localInverseAt_symm] at hw ⊢
    exact ((chartAt ℂ (π z)).left_inv hw.2).symm
  intro x
  set e := hπ.localInverseAt x
  -- smoothness of the local inverse: locally it is `c⁻¹ ∘ φ` for charts `c` of `X`, `φ` of `M`
  have hinv : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source := by
    intro q hq
    set z := e q
    have hπz : π z = q := hπ.apply_localInverseAt_of_mem hq
    set c := chartAt ℂ z
    have hc : c = (hπ.localInverseAt z).symm ≫ₕ chartAt ℂ (π z) := rfl
    have hq' : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q) q :=
      (contMDiffOn_chart q hq').contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hq')
    have hzc : z ∈ c.source := mem_chart_source ℂ z
    have hcz : c z = chartAt ℂ q q := by
      rw [hc, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hπ.localInverseAt_symm, hπz]
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c.symm (chartAt ℂ q q) := by
      rw [← hcz]
      exact (contMDiffOn_chart_symm (c z) (c.map_source hzc)).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hzc))
    refine (h2.comp q h1).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · -- the two local inverses agree near `q`
      have hez : e q ∈ (hπ.localInverseAt z).target := hπ.self_mem_localInverseAt_target
      have hcont : ContinuousAt e q := e.continuousOn.continuousAt (e.open_source.mem_nhds hq)
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds
        ((hπ.localInverseAt z).open_target.mem_nhds hez)),
        nhdsWithin_le_nhds (e.open_source.mem_nhds hq),
        nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds hq')] with w hw hws hwq
      have hπw : π (e w) = w := hπ.apply_localInverseAt_of_mem hws
      simp only [Function.comp_apply, hc, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, hπz]
      rw [(chartAt ℂ q).left_inv hwq]
      have hr := (hπ.localInverseAt z).right_inv hw
      rw [hπ.localInverseAt_symm, hπw] at hr
      exact hr.symm
    · simp only [Function.comp_apply, hc, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.symm_symm, hπz]
      rw [(chartAt ℂ q).left_inv hq']
      calc e q = z := rfl
        _ = hπ.localInverseAt z (π z) := (hπ.localInverseAt_apply_self).symm
        _ = hπ.localInverseAt z q := by rw [hπz]
  let Φ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) X M ω :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
        rw [hπ.localInverseAt_symm]
        exact hsmooth.contMDiffOn
      contMDiffOn_invFun := hinv }
  have hΦ : (Φ : X → M) = π := hπ.localInverseAt_symm x
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (I := 𝓘(ℂ)) (J := 𝓘(ℂ)) (M := X) (N := M) (n := ω)
    Φ (x := x) hπ.self_mem_localInverseAt_target
  rwa [hΦ] at h


end IsLocalHomeomorph

namespace OMA.S_mo_116040

open Set Function Topology Polynomial
open scoped Manifold ContDiff

private theorem t2Space_of_covering_complex {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X}
    (hp : IsCoveringMap p) : T2Space E := by
  constructor
  intro x y hxy
  by_cases h : p x = p y
  · exact hp.isSeparatedMap x y h hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation h
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous,
      hx, hy, hUV.preimage p⟩

/-- A connected complex curve admits a simply connected holomorphic covering surface. -/
theorem exists_holomorphic_universal_cover (X : Type) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
    [ConnectedSpace X] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : ChartedSpace ℂ E) (p : E → X),
      SimplyConnectedSpace E ∧ T2Space E ∧ IsManifold 𝓘(ℂ) ω E ∧
        IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀ : X := Classical.arbitrary X
  let p : ManifoldUniversalCover x₀ → X := ManifoldUniversalCover.proj
  have hGood := ManifoldUniversalCover.hasGoodBasis_of_chartedSpace ℂ X
  have hCover : IsCoveringMap p := ManifoldUniversalCover.isCoveringMap_proj_aux hGood
  let : SimplyConnectedSpace (ManifoldUniversalCover x₀) :=
    ManifoldUniversalCover.simplyConnectedSpace_aux hGood
  let hChart := hCover.isLocalHomeomorph.pullbackChartedSpace
  exact ⟨_, inferInstance, hChart, p, inferInstance, t2Space_of_covering_complex hCover,
    hCover.isLocalHomeomorph.isManifold_pullbackChartedSpace, hCover,
    ManifoldUniversalCover.proj_surjective, hCover.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace⟩

noncomputable section

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- A simply connected complex curve is spherical, planar, or supports a bounded
nonconstant holomorphic function. -/
def ComplexCurveUniformization : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [ChartedSpace ℂ E] [T2Space E]
    [IsManifold 𝓘(ℂ) ω E] [SimplyConnectedSpace E],
    Nonempty (E ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) ∨
    Nonempty (E ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∨
    ∃ φ : E → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧
      (∀ y, ‖φ y‖ ≤ 1) ∧ ∃ x y, φ x ≠ φ y

/-- Under uniformization, a Julia point on the invariant oval forces the
Schwarz graph surface to admit a holomorphic covering from the sphere. -/
theorem schwarzGraph_sphere_cover_of_julia (hUnif : ComplexCurveUniformization)
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hVconn : IsConnected V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r)
    (t : ℝ) (hJulia : InJuliaSet (evalRat P Q) (OnePoint.some (γ t))) :
    let := schwarzGraphChartedSpace hC (show 0 < _ by omega) hV hS
    SimplyConnectedSpace (OnePoint ℂ) ∧
    ∃ p : OnePoint ℂ → SchwarzGraphSurface V P Q S,
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p := by
  have hd' : 0 < max P.natDegree Q.natDegree := by omega
  let := schwarzGraphChartedSpace hC hd' hV hS
  have hStages := schwarzGraph_analytic_stages hC hd' hS
  let : T2Space (SchwarzGraphSurface V P Q S) := hStages.t2Space hV _
  let : ConnectedSpace (SchwarzGraphSurface V P Q S) :=
    schwarzGraph_saturation_connected hC hd' hγ hF.mapsTo hV hVconn hTrace hS hEq
  let : IsManifold 𝓘(ℂ) ω (SchwarzGraphSurface V P Q S) := schwarzGraphIsManifold hC hd' hV hS
  obtain ⟨E, hTop, hChart, p, hsc, ht2, hman, hp, hsurj, hlocal⟩ :=
    exists_holomorphic_universal_cover (SchwarzGraphSurface V P Q S)
  let := hTop
  let := hChart
  let := hsc
  let := ht2
  let := hman
  have transport {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
      (e : E ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) :
      IsCoveringMap (p ∘ e.symm) ∧ Surjective (p ∘ e.symm) ∧
        IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ e.symm) :=
    ⟨hp.comp_homeomorph e.symm.toHomeomorph, hsurj.comp e.symm.surjective,
      fun x ↦ IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ)) (P := SchwarzGraphSurface V P Q S)
        (e.symm.isLocalDiffeomorph x) (hlocal (e.symm x))⟩
  rcases hUnif E with h | h | h
  · obtain ⟨e⟩ := h
    exact ⟨e.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace,
      p ∘ e.symm, transport e⟩
  · obtain ⟨e⟩ := h
    obtain ⟨hcov, hsur, hloc⟩ := transport e
    exact False.elim (hJulia (inFatouSet_schwarzGraph_of_plane_cover
      hC hd hγ hF hV hS hTrace hEq r hr hr₂ _ hcov hsur hloc t))
  · obtain ⟨φ, hφ, hφB, hφNonconst⟩ := h
    exact False.elim (hJulia (inFatouSet_schwarzGraph_of_bounded_holomorphic_cover
      hφ hφB hφNonconst hC hd' hγ hF hV hS hTrace hEq p hp hsurj hlocal t))


end

end OMA.S_mo_116040

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.R1.lean#L2176
namespace OMA.S_mo_116040.GaloisMeromorphic

open Set Filter Function Bornology Polynomial
open scoped Topology Polynomial

theorem affine_divisor_finite {f : ℂ → ℂ} (hf : Meromorphic f)
    (hi : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    (MeromorphicOn.divisor f univ).support.Finite := by
  let g : ℂ → ℂ := f ∘ Inv.inv
  have hg : Meromorphic g := by
    intro w
    by_cases hw : w = 0
    · subst w
      exact hi
    · exact (hf w⁻¹).comp_analyticAt (analyticAt_inv hw)
  let D := MeromorphicOn.divisor f univ
  let E := MeromorphicOn.divisor g univ
  have zero_near : ∀ᶠ w in 𝓝[≠] (0 : ℂ), E w = 0 := by
    have eq := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp E.eq_zero_codiscreteWithin 0 (mem_univ _)
    simpa only [compl_univ, union_empty, Pi.zero_apply, Filter.Eventually] using eq
  have invord (w : ℂ) (hw : w ≠ 0) : E w = D w⁻¹ := by
    rw [show E w = _ from (meromorphicOn_univ.2 hg).divisor_apply (mem_univ w),
      show D w⁻¹ = _ from (meromorphicOn_univ.2 hf).divisor_apply (mem_univ w⁻¹)]
    exact congrArg WithTop.untop₀ (meromorphicOrderAt_comp_of_deriv_ne_zero (f := f)
      (analyticAt_inv hw) (by simpa [deriv_inv] using hw))
  have away : ∀ᶠ z in cocompact ℂ, D z = 0 := by
    have h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), D w⁻¹ = 0 := by
      filter_upwards [zero_near, self_mem_nhdsWithin] with w h hw
      exact (invord w hw).symm.trans h
    rw [← Metric.cobounded_eq_cocompact]
    simpa only [inv_inv] using tendsto_inv₀_cobounded'.eventually h
  obtain ⟨K, hK, cover⟩ := mem_cocompact'.mp away
  exact (Function.locallyFinsupp.locallyFiniteSupport D |>.finite_inter_support_of_isCompact hK).subset
    fun z hz => ⟨cover hz, hz⟩

/-- Meromorphy in the reciprocal coordinate implies ordinary continuity outside a compact set. -/
theorem exterior_continuity {f : ℂ → ℂ} (hi : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∀ᶠ z in cocompact ℂ, ContinuousAt f z := by
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually hi.eventually_analyticAt,
    (Bornology.le_cofinite ℂ) (eventually_cofinite_ne (0 : ℂ))] with z hz hn
  simpa [Function.comp_def] using hz.continuousAt.comp (continuousAt_inv₀ hn)

/-- Agreement off a closed discrete subset extends to agreement off a finite subset when
both functions are continuous outside some compact set. -/
theorem cofinite_of_codiscrete {f g : ℂ → ℂ} (h : f =ᶠ[codiscreteWithin univ] g)
    (hf : ∀ᶠ z in cocompact ℂ, ContinuousAt f z) (hg : ∀ᶠ z in cocompact ℂ, ContinuousAt g z) :
    f =ᶠ[cofinite] g := by
  let E := {z | f z = g z}
  have he : E ∈ codiscreteWithin univ := h
  have exterior : E ∈ cocompact ℂ := by
    filter_upwards [hf, hg] with z h₁ h₂
    have atz : f =ᶠ[𝓝[≠] z] g := by
      change E ∈ 𝓝[≠] z
      simpa only [compl_univ, union_empty] using (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp he z (mem_univ z))
    exact tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left nhdsWithin_le_nhds)
      (h₂.tendsto.mono_left nhdsWithin_le_nhds) atz
  obtain ⟨K, hK, hKE⟩ := Filter.mem_cocompact.mp exterior
  have fin := hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ K) he)
  change Eᶜ.Finite
  exact fin.subset (fun z hz => ⟨by by_contra hh; exact hz (hKE hh), hz⟩)

/-- A quotient of polynomial evaluations agrees with one rational-function
evaluation away from the finitely many roots of its denominators. -/
theorem quotient_ratfunc (P Q : Polynomial ℂ) (hq : Q≠0) :
    ∃ r : RatFunc ℂ, ∀ᶠ z : ℂ in cofinite, P.eval z/Q.eval z=RatFunc.eval (RingHom.id ℂ) z r := by
  let r : RatFunc ℂ := algebraMap (Polynomial ℂ) _ P / algebraMap (Polynomial ℂ) _ Q
  have eq : r.num*Q=P*r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl
  have nonzeros (p : Polynomial ℂ) (p0 : p≠0) : ∀ᶠ z : ℂ in cofinite, p.eval z≠0 := by
    exact (p.finite_setOfPred_isRoot p0).compl_mem_cofinite
  refine ⟨r,?_⟩
  filter_upwards [nonzeros Q hq, nonzeros r.denom r.denom_ne_zero] with z Qz Dz
  have eqz := congrArg (fun p : Polynomial ℂ => p.eval z) eq
  simp only [eval_mul] at eqz
  change P.eval z / Q.eval z=r.num.eval z/r.denom.eval z
  exact (div_eq_div_iff Qz Dz).2 eqz.symm

/-- Clearing the finite pole divisor gives an entire numerator of polynomial growth. -/
theorem sphere_rational {f : ℂ → ℂ} (hf : Meromorphic f)
    (hi : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∃ r : RatFunc ℂ, f =ᶠ[cofinite] fun z => RatFunc.eval (RingHom.id ℂ) z r := by
  classical
  let D := MeromorphicOn.divisor f univ
  have hD : D.support.Finite := affine_divisor_finite hf hi
  let n (z : ℂ) : ℕ := (-D z).toNat
  let Q : ℂ[X] := ∏ z ∈ hD.toFinset, (X - C z) ^ n z
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ ↦ pow_ne_zero _ (X_sub_C_ne_zero z)
  have hEval : Q.eval = fun x ↦ ∏ z ∈ hD.toFinset, (x - z) ^ n z := by
    funext x
    simp [Q, eval_prod, eval_pow]
  let F := fun x ↦ Q.eval x * f x
  have hQan (x : ℂ) : AnalyticAt ℂ Q.eval x :=
    (show Differentiable ℂ Q.eval from fun z ↦ (Q.hasDerivAt z).differentiableAt).analyticAt x
  have hF : MeromorphicOn F univ := fun x _ ↦ (hQan x).meromorphicAt.mul (hf x)
  have hOrd (x : ℂ) : 0 ≤ meromorphicOrderAt F x := by
    change 0 ≤ meromorphicOrderAt (fun z ↦ Q.eval z * f z) x
    rw [fun_meromorphicOrderAt_mul (hQan x).meromorphicAt (hf x)]
    by_cases hn : 0 ≤ meromorphicOrderAt f x
    · exact add_nonneg (hQan x).meromorphicOrderAt_nonneg hn
    have hn' := lt_of_not_ge hn
    have ht : meromorphicOrderAt f x ≠ ⊤ := ne_top_of_lt hn'
    have hDx : D x = (meromorphicOrderAt f x).untop₀ :=
      (meromorphicOn_univ.mpr hf).divisor_apply (mem_univ x)
    have he : meromorphicOrderAt f x = (D x : WithTop ℤ) := by
      rw [hDx, WithTop.coe_untop₀_of_ne_top ht]
    have hd : D x < 0 := WithTop.coe_lt_zero.mp (he ▸ hn')
    have hx : x ∈ hD.toFinset := hD.mem_toFinset.mpr (mem_support.mpr hd.ne)
    have hSum : (n x : WithTop ℤ) ≤ meromorphicOrderAt Q.eval x := by
      rw [hEval, meromorphicOrderAt_fun_prod (fun z _ ↦ by fun_prop)]
      have hc : meromorphicOrderAt (fun w : ℂ ↦ (w - x) ^ n x) x = n x := by
        rw [fun_meromorphicOrderAt_pow (by fun_prop), meromorphicOrderAt_id_sub_const, mul_one]
      rw [← hc]
      exact Finset.single_le_sum (fun z _ ↦ (show AnalyticAt ℂ (fun w : ℂ ↦ (w - z) ^ n z) x by
        fun_prop).meromorphicOrderAt_nonneg) hx
    refine le_trans ?_ (add_le_add_left hSum _)
    rw [he, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_nonneg]
    have : (n x : ℤ) = -D x := Int.toNat_of_nonneg (by omega)
    omega
  let G := toMeromorphicNFOn F univ
  have hG (x : ℂ) : AnalyticAt ℂ G x := by
    have hNF := (meromorphicNFOn_toMeromorphicNFOn F univ) (mem_univ x)
    exact hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp
      ((meromorphicOrderAt_toMeromorphicNFOn hF (mem_univ x)).symm ▸ hOrd x)
  have hEq : F =ᶠ[cofinite] G := cofinite_of_codiscrete (toMeromorphicNFOn_eqOn_codiscrete hF)
    ((exterior_continuity hi).mono fun x hx ↦ (hQan x).continuousAt.mul hx)
    (.of_forall fun x ↦ (hG x).continuousAt)
  have hMQ : MeromorphicAt (fun w : ℂ ↦ Q.eval w⁻¹) 0 := by
    change MeromorphicAt (Q.eval ∘ Inv.inv) 0
    rw [hEval]
    exact MeromorphicAt.fun_prod fun z _ ↦ by fun_prop
  have hI : MeromorphicAt (fun w : ℂ ↦ G w⁻¹) 0 :=
    (hMQ.mul hi).congr (hEq.comp_tendsto (tendsto_inv₀_nhdsNE_zero.mono_right (Bornology.le_cofinite ℂ)))
  obtain ⟨m, hm⟩ := bigO_pow_of_meromorphic_inv hI
  obtain ⟨P, _, hP⟩ := exists_eq_polynomial_eval_of_isBigO_pow (fun x ↦ (hG x).differentiableAt) hm
  obtain ⟨r, hr⟩ := quotient_ratfunc P Q hQ
  refine ⟨r, ?_⟩
  filter_upwards [hEq, hr, (Q.finite_setOfPred_isRoot hQ).compl_mem_cofinite] with x hx hrx hqx
  change Q.eval x * f x = G x at hx
  rw [hP] at hx
  exact ((eq_div_iff hqx).mpr (by simpa [mul_comm] using hx)).trans hrx

end OMA.S_mo_116040.GaloisMeromorphic

namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Topology Polynomial OnePoint IsManifold SphereCoordinates
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold

private theorem analyticAt_sphere_in_coordinates {F : OnePoint ℂ → OnePoint ℂ}
    {b : Bool} {x : ℂ} (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F ((chart b).symm x)) (c : Bool)
    (hx : F ((chart b).symm x) ∈ (chart c).source) :
    AnalyticAt ℂ (fun z ↦ chart c (F ((chart b).symm z))) x := by
  have hmax (i : Bool) : chart i ∈ maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
    subset_maximalAtlas (show chart i ∈ range chart from mem_range_self i)
  have hc := contMDiffAt_of_mem_maximalAtlas (hmax c) hx
  have hb := contMDiffAt_symm_of_mem_maximalAtlas (hmax b) (x := x)
    (by rw [chart_target]; exact mem_univ _)
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp x (hF.comp x hb))).analyticAt

theorem contMDiffOn_sphere_eqOn_of_eventuallyEq {U : Set (OnePoint ℂ)} {H K : (OnePoint ℂ) → (OnePoint ℂ)}
    (hOpen : IsOpen U) (hU : IsPreconnected U)
    (hH : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω H U) (hK : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω K U)
    {x : (OnePoint ℂ)} (hx : x ∈ U) (he : H =ᶠ[𝓝 x] K) : EqOn H K U := by
  let A : Set (OnePoint ℂ) := {z | H =ᶠ[𝓝 z] K}
  have hClosed : closure A ∩ U ⊆ A := by
    rintro p ⟨hpA, hpU⟩
    have hPH := (hH p hpU).contMDiffAt (hOpen.mem_nhds hpU)
    have hPK := (hK p hpU).contMDiffAt (hOpen.mem_nhds hpU)
    have hc : H p = K p := by
      by_contra hn
      have hN := (hPH.continuousAt.ne_iff_eventually_ne hPK.continuousAt).mp hn
      obtain ⟨z, hz, hza⟩ := mem_closure_iff_nhds.mp hpA _ hN
      exact hz ((show H =ᶠ[𝓝 z] K from hza).eq_of_nhds)
    obtain ⟨b, hb⟩ := exists_chart_mem_source p
    obtain ⟨c, hh⟩ := exists_chart_mem_source (H p)
    let a := chart b
    let e := chart c
    have hk : K p ∈ e.source := hc ▸ hh
    have hAna (F : OnePoint ℂ → OnePoint ℂ) (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F p)
        (hFe : F p ∈ e.source) : AnalyticAt ℂ (fun z ↦ e (F (a.symm z))) (a p) :=
      analyticAt_sphere_in_coordinates (by rwa [a.left_inv hb]) c (by rwa [a.left_inv hb])
    have hBase : ∀ᶠ z in 𝓝 p, z ∈ a.source := a.open_source.mem_nhds hb
    have hpT := (a.continuousAt hb).tendsto
    rcases (hAna H hPH hh).eventually_eq_or_eventually_ne (hAna K hPK hk) with hEq | hNe
    · change H =ᶠ[𝓝 p] K
      filter_upwards [hpT.eventually hEq, hBase,
        hPH.continuousAt.eventually_mem (e.open_source.mem_nhds hh),
        hPK.continuousAt.eventually_mem (e.open_source.mem_nhds hk)] with z hz hza hzH hzK
      change e (H (a.symm (a z))) = e (K (a.symm (a z))) at hz
      rw [a.left_inv hza] at hz
      exact e.injOn hzH hzK hz
    · by_contra hpA'
      have ht : Tendsto a (𝓝[≠] p) (𝓝[≠] a p) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hpT.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hBase] with z hz hza
        exact fun h ↦ hz (a.injOn hza hb h)
      have hN : ∀ᶠ z in 𝓝[≠] p, H z ≠ K z := by
        filter_upwards [ht.eventually hNe, nhdsWithin_le_nhds hBase] with z hz hza
        change e (H (a.symm (a z))) ≠ e (K (a.symm (a z))) at hz
        rw [a.left_inv hza] at hz
        exact fun h ↦ hz (congrArg e h)
      have hAvoid : ∀ᶠ z in 𝓝 p, z ∉ A := by
        filter_upwards [eventually_nhdsWithin_iff.mp hN] with z hz hzA
        by_cases hpz : z = p
        · exact hpA' (hpz ▸ hzA)
        · exact hz hpz ((show H =ᶠ[𝓝 z] K from hzA).eq_of_nhds)
      obtain ⟨z, hz, hzA⟩ := mem_closure_iff_nhds.mp hpA _ hAvoid
      exact hz hzA
  have hSub : U ⊆ A := hU.subset_of_closure_inter_subset
    isOpen_setOfPred_eventually_nhds ⟨x, hx, he⟩ hClosed
  exact fun z hz ↦ (show H =ᶠ[𝓝 z] K from hSub hz).eq_of_nhds

private theorem meromorphicAt_affine_sphere_in_coordinates {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (b : Bool) (x : ℂ) :
    MeromorphicAt (fun z ↦ affineChart (F ((chart b).symm z))) x := by
  by_cases hx : F ((chart b).symm x) = OnePoint.infty
  · have h := analyticAt_sphere_in_coordinates (hF _) true (by rw [hx]; exact infty_ne_coe 0)
    refine h.meromorphicAt.inv.congr (.of_forall fun w ↦ ?_)
    exact inv_invChart (F ((chart b).symm w))
  · exact (analyticAt_sphere_in_coordinates (hF _) false hx).meromorphicAt

private theorem evalRat_eq_const_of_degrees_zero {P Q : ℂ[X]}
    (hP : P.natDegree = 0) (hQ : Q.natDegree = 0) (hQ0 : Q ≠ 0) :
    evalRat P Q = fun _ ↦ OnePoint.some (P.coeff 0 / Q.coeff 0) := by
  have hq : Q.coeff 0 ≠ 0 := by
    intro h
    exact hQ0 (by rw [eq_C_of_natDegree_eq_zero hQ, h, C_0])
  funext x
  cases x with
  | infty =>
    change (if Q.natDegree < P.natDegree then OnePoint.infty else
      if P.natDegree = Q.natDegree then OnePoint.some (P.leadingCoeff / Q.leadingCoeff)
      else OnePoint.some 0) = _
    simp [hP, hQ, leadingCoeff]
  | coe x =>
    change (if Q.eval x = 0 then OnePoint.infty else
      OnePoint.some (P.eval x / Q.eval x)) = _
    have hp' : P.eval x = P.coeff 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hP]
      exact eval_C
    have hq' : Q.eval x = Q.coeff 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hQ]
      exact eval_C
    simp [hp', hq', hq]

/-- A nonconstant holomorphic sphere map is evaluation of a coprime
polynomial pair. -/
theorem exists_polynomials_of_holomorphic_sphere {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hNonconstant : ∃ a b, F a ≠ F b) :
    ∃ P Q : ℂ[X], IsCoprime P Q ∧ 0 < max P.natDegree Q.natDegree ∧ F = evalRat P Q := by
  let f : ℂ → ℂ := fun z ↦ affineChart (F (OnePoint.some z))
  have hf : Meromorphic f := meromorphicAt_affine_sphere_in_coordinates hF false
  have hi : MeromorphicAt (fun z ↦ f z⁻¹) 0 :=
    (meromorphicAt_affine_sphere_in_coordinates hF true 0).congr <| by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      change affineChart (F (invChart.symm z)) = affineChart (F (OnePoint.some z⁻¹))
      rw [invChart_symm_of_ne_zero hz0]
  obtain ⟨r, hr⟩ := GaloisMeromorphic.sphere_rational hf hi
  have hP : ∀ᶠ z : ℂ in cofinite, r.denom.eval z ≠ 0 :=
    (r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite
  have hCont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (evalRat r.num r.denom) := by
    by_cases h : 0 < max r.num.natDegree r.denom.natDegree
    · exact SphereCoordinates.contMDiff_evalRat r.isCoprime_num_denom h
    · have hp : r.num.natDegree = 0 := by omega
      have hq : r.denom.natDegree = 0 := by omega
      rw [evalRat_eq_const_of_degrees_zero hp hq r.denom_ne_zero]
      exact contMDiff_const
  have hFinite : ∃ z : ℂ, F (OnePoint.some z) ≠ OnePoint.infty := by
    by_contra! h
    have he : F = fun _ ↦ OnePoint.infty :=
      OnePoint.denseRange_coe.equalizer hF.continuous continuous_const (funext h)
    obtain ⟨a, b, hab⟩ := hNonconstant
    exact hab (by rw [he])
  obtain ⟨z, hz⟩ := hFinite
  have hE : F =ᶠ[𝓝 (OnePoint.some z)] evalRat r.num r.denom := by
    rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq z]
    change (F ∘ OnePoint.some) =ᶠ[𝓝 z] (evalRat r.num r.denom ∘ OnePoint.some)
    have hAffineCont : Continuous (F ∘ OnePoint.some) := hF.continuous.comp continuous_coe
    apply (hAffineCont.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hCont.continuous.comp continuous_coe).continuousAt).mp
    have hNear : ∀ᶠ w in 𝓝[≠] z, F (OnePoint.some w) ≠ OnePoint.infty :=
      nhdsWithin_le_nhds (hAffineCont.continuousAt.eventually
        (isClosed_infty.isOpen_compl.mem_nhds hz))
    filter_upwards [hr.filter_mono (nhdsNE_le_cofinite z),
      hP.filter_mono (nhdsNE_le_cofinite z), hNear] with w hw hq hfin
    change F (OnePoint.some w) = (if r.denom.eval w = 0 then OnePoint.infty else
      OnePoint.some (r.num.eval w / r.denom.eval w))
    rw [← coe_affineChart_of_ne_infty hfin, if_neg hq]
    exact congrArg OnePoint.some hw
  have hGlobal : F = evalRat r.num r.denom := funext fun w ↦
    contMDiffOn_sphere_eqOn_of_eventuallyEq isOpen_univ isPreconnected_univ
      hF.contMDiffOn hCont.contMDiffOn (mem_univ _) hE (mem_univ w)
  refine ⟨r.num, r.denom, r.isCoprime_num_denom, ?_, hGlobal⟩
  by_contra! h
  have hp : r.num.natDegree = 0 := by omega
  have hq : r.denom.natDegree = 0 := by omega
  obtain ⟨a, b, hab⟩ := hNonconstant
  apply hab
  rw [hGlobal, evalRat_eq_const_of_degrees_zero hp hq r.denom_ne_zero]

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Topology Polynomial OnePoint
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- A nonconstant rational map of the sphere has a fixed point. -/
theorem exists_fixedPoint_evalRat {P Q : ℂ[X]} (hC : IsCoprime P Q) (hQ : Q ≠ 0) :
    ∃ z, evalRat P Q z = z := by
  by_cases h : Q.natDegree < P.natDegree
  · exact ⟨OnePoint.infty, by
      change (if Q.natDegree < P.natDegree then OnePoint.infty else _) = _
      rw [if_pos h]⟩
  have hd : P.natDegree < (X * Q).natDegree := by rw [natDegree_X_mul hQ]; omega
  have hD : ((X * Q) - P).degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne
    rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_mul hQ]
    exact Nat.succ_ne_zero _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((X * Q) - P) hD
  have hRoot : z * Q.eval z = P.eval z := by
    have := hz
    change ((X * Q) - P).eval z = 0 at this
    simpa only [eval_sub, eval_mul, eval_X, sub_eq_zero] using this
  have hq : Q.eval z ≠ 0 := by
    intro he
    have hP : P.eval z = 0 := by simpa only [he, mul_zero] using hRoot.symm
    obtain ⟨A, B, hAB⟩ := hC
    have heq := congrArg (fun p : ℂ[X] ↦ p.eval z) hAB
    simp [hP, he] at heq
  refine ⟨OnePoint.some z, ?_⟩
  change (if Q.eval z = 0 then OnePoint.infty else OnePoint.some (P.eval z / Q.eval z)) =
    OnePoint.some z
  rw [if_neg hq, ← hRoot, mul_div_cancel_right₀ _ hq]

private theorem exists_fixedPoint_holomorphic_sphere {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) : ∃ z, F z = z := by
  by_cases h : ∃ a b, F a ≠ F b
  · obtain ⟨P, Q, hC, hd, rfl⟩ := exists_polynomials_of_holomorphic_sphere hF h
    by_cases hQ : Q = 0
    · subst Q
      exact ⟨OnePoint.infty, by
        have hP : 0 < P.natDegree := by simpa using hd
        change (if (0 : ℂ[X]).natDegree < P.natDegree then OnePoint.infty else _) = _
        rw [if_pos (by simpa using hP)]⟩
    · exact exists_fixedPoint_evalRat hC hQ
  · push Not at h
    exact ⟨F OnePoint.infty, h _ _⟩

/-- A holomorphic spherical cover from a simply connected sphere is injective:
each deck transformation has a fixed point, hence is the identity. -/
theorem injective_of_holomorphic_spherical_cover {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [SimplyConnectedSpace (OnePoint ℂ)] {p : OnePoint ℂ → X}
    (hp : IsCoveringMap p) (hLocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) : Injective p := by
  let : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  intro x y he
  obtain ⟨D, ⟨hDx, hDp⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y he.symm
  have hD : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D :=
    contMDiff_of_lift_localDiffeomorph hLocal D.continuous hLocal.contMDiff hDp
  obtain ⟨z, hz⟩ := exists_fixedPoint_holomorphic_sphere hD
  have hId : (D : OnePoint ℂ → OnePoint ℂ) = id :=
    hp.eq_of_comp_eq D.continuous continuous_id hDp z hz
  exact (congrFun hId x).symm.trans hDx

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

private theorem projection_nhds_determines_schwarzGraph_point
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    {x y : SchwarzGraphSurface V P Q S}
    (hCenter : schwarzGraphProjection V P Q S x = schwarzGraphProjection V P Q S y)
    (hFilter : map (schwarzGraphProjection V P Q S) (𝓝 x) =
      map (schwarzGraphProjection V P Q S) (𝓝 y)) : x = y := by
  let Φ := restrictStages V (schwarzGraphStage P Q S)
  have hOpen := (schwarzGraph_analytic_stages hC hd hS).isOpenMap_stage hV (schwarzGraphStage P Q S)
  have hAt (w : SchwarzGraphSurface V P Q S) :
      map (schwarzGraphProjection V P Q S) (𝓝 w) = w.val.2 := by
    obtain ⟨n, a, rfl⟩ := ForwardImageGerm.stage_jointly_surjective Φ w
    rw [← (hOpen n).map_nhds_eq (ForwardImageGerm.continuous_stage Φ n).continuousAt, map_map]
    rfl
  apply Subtype.ext
  exact Prod.ext hCenter ((hAt x).symm.trans (hFilter.trans (hAt y)))

/-- The two normalized projections have no common noninjective open continuous right factor. -/
theorem injective_of_open_factor_schwarzGraphProjection
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    {Y : Type*} [TopologicalSpace Y] {g : SchwarzGraphSurface V P Q S → Y}
    {h : Y → OnePoint ℂ × OnePoint ℂ} (hg : Continuous g) (hOpen : IsOpenMap g)
    (he : schwarzGraphProjection V P Q S = h ∘ g) : Injective g := by
  intro x y hxy
  apply projection_nhds_determines_schwarzGraph_point hC hd hV hS
  · rw [he, comp_apply, comp_apply, hxy]
  · rw [he, ← map_map, ← map_map, hOpen.map_nhds_eq hg.continuousAt,
      hOpen.map_nhds_eq hg.continuousAt, hxy]

/-- Uniformization and the two Fatou exclusions force the Schwarz graph of an
invariant oval meeting the Julia set to be biholomorphic to the sphere. -/
theorem schwarzGraph_sphere_model_of_julia (hUnif : ComplexCurveUniformization)
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hVconn : IsConnected V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r)
    (t : ℝ) (hJulia : InJuliaSet (evalRat P Q) (OnePoint.some (γ t))) :
    let := schwarzGraphChartedSpace hC (show 0 < _ by omega) hV hS
    Nonempty (OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ SchwarzGraphSurface V P Q S) := by
  have hd' : 0 < max P.natDegree Q.natDegree := by omega
  let := schwarzGraphChartedSpace hC hd' hV hS
  obtain ⟨hsc, p, hp, hsurj, hlocal⟩ :=
    schwarzGraph_sphere_cover_of_julia hUnif hC hd hγ hF hV hVconn hS hTrace hEq r hr hr₂ t hJulia
  let : SimplyConnectedSpace (OnePoint ℂ) := hsc
  exact ⟨hlocal.diffeomorphOfBijective ⟨injective_of_holomorphic_spherical_cover hp hlocal, hsurj⟩⟩

/-- In a spherical model, the Schwarz graph has rational projections and rational advance. -/
theorem schwarzGraph_rational_model
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ)
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    : let := schwarzGraphChartedSpace hC hd hV hS
    ∀ (e : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ SchwarzGraphSurface V P Q S),
    ∃ (P₁ Q₁ P₂ Q₂ P₃ Q₃ : ℂ[X]),
      IsCoprime P₁ Q₁ ∧ IsCoprime P₂ Q₂ ∧ IsCoprime P₃ Q₃ ∧
      0 < max P₁.natDegree Q₁.natDegree ∧ 0 < max P₂.natDegree Q₂.natDegree ∧
      0 < max P₃.natDegree Q₃.natDegree ∧
      (fun z ↦ (schwarzGraphProjection V P Q S (e z)).1) = evalRat P₁ Q₁ ∧
      (fun z ↦ (schwarzGraphProjection V P Q S (e z)).2) = evalRat P₂ Q₂ ∧
      (fun z ↦ e.symm (schwarzGraphAdvance V P Q S (e z))) = evalRat P₃ Q₃ := by
  intro hChart e
  let π := schwarzGraphProjection V P Q S
  let A := schwarzGraphAdvance V P Q S
  let c := schwarzGraphLiftCurve P Q S hTrace
  have hπ₁ (t : ℝ) : (π (c t)).1 = OnePoint.some (γ t) := rfl
  have hπ₂ (t : ℝ) : (π (c t)).2 = OnePoint.some (starRingEnd ℂ (γ t)) := by
    change OnePoint.some (S (γ t)) = _
    rw [hEq _ (mem_range_self t)]
  have hγne : γ 0 ≠ γ (1 / 2) := fun h ↦ by
    have h' := hγ.2.2.1 (show 0 ∈ Ico (0 : ℝ) 1 by norm_num)
      (show 1 / 2 ∈ Ico (0 : ℝ) 1 by norm_num) h
    norm_num at h'
  let u := e.symm (c 0)
  let v := e.symm (c (1 / 2))
  have he₁ : e u = c 0 := e.apply_symm_apply _
  have he₂ : e v = c (1 / 2) := e.apply_symm_apply _
  have hnc₁ : (π (e u)).1 ≠ (π (e v)).1 := by
    rw [he₁, he₂, hπ₁, hπ₁]
    exact fun h ↦ hγne (OnePoint.coe_injective h)
  have hnc₂ : (π (e u)).2 ≠ (π (e v)).2 := by
    rw [he₁, he₂, hπ₂, hπ₂]
    exact fun h ↦ hγne ((show Injective (starRingEnd ℂ) from
      Function.LeftInverse.injective starRingEnd_self_apply) (OnePoint.coe_injective h))
  have hncA : e.symm (A (e u)) ≠ e.symm (A (e v)) := by
    intro h
    have heq := e.symm.injective h
    rw [he₁, he₂] at heq
    have h' := (schwarzGraphAdvance_bijOn_liftedCurve hC hd hγ hF hV hS hTrace hEq).injOn
      (mem_range_self 0) (mem_range_self (1 / 2)) heq
    apply hnc₁
    rw [he₁, he₂]
    exact congrArg (fun z ↦ (π z).1) h'
  obtain ⟨P₁, Q₁, h₁, hd₁, he₁'⟩ := exists_polynomials_of_holomorphic_sphere
    ((contMDiff_schwarzGraphProjection_first hC hd hV hS).comp e.contMDiff) ⟨u, v, hnc₁⟩
  obtain ⟨P₂, Q₂, h₂, hd₂, he₂'⟩ := exists_polynomials_of_holomorphic_sphere
    ((contMDiff_schwarzGraphProjection_second hC hd hV hS).comp e.contMDiff) ⟨u, v, hnc₂⟩
  obtain ⟨P₃, Q₃, h₃, hd₃, he₃'⟩ := exists_polynomials_of_holomorphic_sphere
    (e.symm.contMDiff.comp ((contMDiff_schwarzGraphAdvance hC hd hV hS).comp e.contMDiff))
    ⟨u, v, hncA⟩
  exact ⟨P₁, Q₁, P₂, Q₂, P₃, Q₃, h₁, h₂, h₃, hd₁, hd₂, hd₃, he₁', he₂', he₃'⟩

end

end OMA.S_mo_116040

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/UnimodularLevelCurves/BlaschkeQuotient.lean
open scoped IntermediateField

namespace RatFunc

variable {K : Type*} [Field K]

/-- The algebraic degree of a rational function `r : RatFunc K`, defined as the maximum of the
degrees of its reduced numerator and denominator. -/
noncomputable def ratDegree (r : RatFunc K) : ℕ :=
  max r.num.natDegree r.denom.natDegree

/-- Definitional unfolding of `RatFunc.ratDegree`. -/
theorem ratDegree_def (r : RatFunc K) :
    ratDegree r = max r.num.natDegree r.denom.natDegree := rfl

/-- Every constant rational function has degree `0`. -/
@[simp]
theorem ratDegree_C (c : K) : ratDegree (RatFunc.C c) = 0 := by simp [ratDegree]

/-- The indeterminate `RatFunc.X` has degree `1`. -/
@[simp]
theorem ratDegree_X : ratDegree (RatFunc.X : RatFunc K) = 1 := by simp [ratDegree]

/-- A rational function has degree `0` if and only if it is constant. -/
theorem ratDegree_eq_zero_iff (r : RatFunc K) :
    ratDegree r = 0 ↔ ∃ c : K, r = RatFunc.C c := by
  rw [ratDegree_def, Nat.max_eq_zero_iff, ← RatFunc.eq_C_iff]

/-- For any non-constant rational function `r`, its algebraic degree equals the field extension
degree `[K(X) : K(r)]`. -/
theorem ratDegree_eq_finrank (r : RatFunc K) :
    ratDegree r = Module.finrank K⟮r⟯ (RatFunc K) := (RatFunc.finrank_eq_max_natDegree r).symm

/-- Substitution (composition) of rational functions `r ∘ q := r.num(q) / r.denom(q)`. -/
noncomputable def ratComp (r q : RatFunc K) : RatFunc K :=
  Polynomial.aeval q r.num / Polynomial.aeval q r.denom

/-- Definitional unfolding of `RatFunc.ratComp`. -/
theorem ratComp_def (r q : RatFunc K) :
    ratComp r q = Polynomial.aeval q r.num / Polynomial.aeval q r.denom := rfl

/-- Composing a constant rational function on the left with any rational function returns that
constant. -/
@[simp]
theorem ratComp_C (c : K) (q : RatFunc K) : ratComp (RatFunc.C c) q = RatFunc.C c := by
  simp [ratComp]

/-- When `q` is non-constant (`ratDegree q ≠ 0`), left composition `r ↦ ratComp r q` agrees with
the canonical `K`-algebra embedding `RatFunc K ≃ₐ[K] K⟮q⟯`. -/
theorem ratComp_eq_algEquivOfTranscendental (r : RatFunc K) {q : RatFunc K}
    (hq : ratDegree q ≠ 0) :
    ratComp r q =
      (algEquivOfTranscendental q
        (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq)) r : RatFunc K) := by
  rw [ratComp_def, algEquivOfTranscendental_apply]

/-- The `K`-algebra endomorphism `r ↦ ratComp r q` for a non-constant `q : RatFunc K`. -/
private noncomputable def ratCompAlgHom {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    RatFunc K →ₐ[K] RatFunc K :=
  (IntermediateField.val K⟮q⟯).comp
    (algEquivOfTranscendental q
      (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq))).toAlgHom

private lemma ratCompAlgHom_apply {q : RatFunc K} (hq : ratDegree q ≠ 0) (r : RatFunc K) :
    ratCompAlgHom hq r = ratComp r q :=
  (ratComp_eq_algEquivOfTranscendental r hq).symm

/-- Multiplicativity of algebraic degree under rational composition with a non-constant inner
function `q`. -/
theorem ratDegree_ratComp_eq_mul (r : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratDegree (ratComp r q) = ratDegree r * ratDegree q := by
  by_cases hr : ratDegree r = 0
  · obtain ⟨c, rfl⟩ := (ratDegree_eq_zero_iff r).mp hr
    rw [ratComp_C, hr, zero_mul]
  · let e : RatFunc K ≃ₐ[K] K⟮q⟯ :=
      algEquivOfTranscendental q (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq))
    have he_apply : ∀ u : RatFunc K, (e u : RatFunc K) = ratComp u q :=
      fun u ↦ (ratComp_eq_algEquivOfTranscendental u hq).symm
    have hmem : ratComp r q ∈ K⟮q⟯ := he_apply r ▸ (e r).2
    have hle : K⟮ratComp r q⟯ ≤ K⟮q⟯ := IntermediateField.adjoin_simple_le_iff.mpr hmem
    let _ : Algebra K⟮ratComp r q⟯ K⟮q⟯ := (IntermediateField.inclusion hle).toAlgebra
    have htower : IsScalarTower K⟮ratComp r q⟯ K⟮q⟯ (RatFunc K) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hfin_top :
        Module.finrank K⟮ratComp r q⟯ K⟮q⟯ * Module.finrank K⟮q⟯ (RatFunc K) =
          Module.finrank K⟮ratComp r q⟯ (RatFunc K) :=
      Module.finrank_mul_finrank K⟮ratComp r q⟯ K⟮q⟯ (RatFunc K)
    have hmap_eq : IntermediateField.map (ratCompAlgHom hq) K⟮r⟯ = K⟮ratComp r q⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, ratCompAlgHom_apply]
    let φ : K⟮r⟯ ≃ₐ[K] K⟮ratComp r q⟯ :=
      (IntermediateField.equivMap (K⟮r⟯) (ratCompAlgHom hq)).trans
        (IntermediateField.equivOfEq hmap_eq)
    have hφ_apply : ∀ c : K⟮r⟯, (φ c : RatFunc K) = (e (c : RatFunc K) : RatFunc K) := fun c ↦ by
      simp [φ, he_apply, ratCompAlgHom_apply]
    have hsmul : ∀ (c : K⟮r⟯) (x : RatFunc K), e (c • x) = φ c • e x := fun c x ↦ by
      apply Subtype.ext
      change (e ((c : RatFunc K) * x) : RatFunc K) = (φ c : RatFunc K) * (e x : RatFunc K)
      rw [map_mul, Subsemiring.coe_mul, hφ_apply]
    let _ : FiniteDimensional K⟮r⟯ (RatFunc K) :=
      FiniteDimensional.of_finrank_pos (by rw [← ratDegree_eq_finrank r]; omega)
    let b := Module.finBasis K⟮r⟯ (RatFunc K)
    have hli : LinearIndependent K⟮ratComp r q⟯ (fun i ↦ e (b i)) := by
      refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
      have hsum' : ∑ j ∈ s, φ.symm (g j) • b j = 0 := e.injective <| by
        rw [map_zero, map_sum]
        simpa [hsmul] using hsum
      exact φ.symm.injective (by
        rw [map_zero]
        exact linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ φ.symm (g j)) hsum' i hi)
    have hsp : ⊤ ≤ Submodule.span K⟮ratComp r q⟯ (Set.range fun i ↦ e (b i)) := fun y _ ↦ by
      have hy : y = ∑ i, φ (b.repr (e.symm y) i) • e (b i) := by
        have hmap := congrArg e (b.sum_repr (e.symm y))
        rw [e.apply_symm_apply, map_sum] at hmap
        simpa [hsmul] using hmap.symm
      rw [hy]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrel : Module.finrank K⟮r⟯ (RatFunc K) = Module.finrank K⟮ratComp r q⟯ K⟮q⟯ := by
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
    rw [ratDegree_eq_finrank (ratComp r q), ratDegree_eq_finrank r, ratDegree_eq_finrank q,
      ← hfin_top, hrel]


end RatFunc

namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Topology Polynomial
open scoped IntermediateField

/-- Agreement of rational-function evaluations off a finite set gives equality in the field. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/InverseGalois.inverse_galois_problem.variants.complex_rational_functions.R1.lean#L2396
private theorem ratFunc_eq_of_cofinite_eval {r s : RatFunc ℂ}
    (h : (fun z => RatFunc.eval (RingHom.id ℂ) z r) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id ℂ) z s)) : r = s := by
  let p := r.num * s.denom - s.num * r.denom
  have nonzeros (q : ℂ[X]) (hq : q ≠ 0) : ∀ᶠ z : ℂ in cofinite, q.eval z ≠ 0 :=
    (q.finite_setOfPred_isRoot hq).compl_mem_cofinite
  have zero : p = 0 := by
    by_contra hp
    obtain ⟨z, good⟩ := (nonzeros p hp |>.and ((nonzeros r.denom r.denom_ne_zero).and
      ((nonzeros s.denom s.denom_ne_zero).and h))).exists
    rcases good with ⟨np, nr, ns, e⟩
    change r.num.eval z / r.denom.eval z = s.num.eval z / s.denom.eval z at e
    apply np
    simpa only [p, eval_sub, eval_mul, sub_eq_zero] using (div_eq_div_iff nr ns).mp e
  exact ((RatFunc.num_mul_eq_mul_denom_iff s.denom_ne_zero).mp (sub_eq_zero.mp zero)).trans
    (RatFunc.num_div_denom s)

abbrev evalRatFuncSphere (r : RatFunc ℂ) : OnePoint ℂ → OnePoint ℂ :=
  evalRat r.num r.denom

private theorem cofinite_eval_polynomialFraction {P Q : ℂ[X]} (hQ : Q ≠ 0) :
    (fun z ↦ RatFunc.eval (RingHom.id ℂ) z (polynomialFraction P Q)) =ᶠ[cofinite]
      fun z ↦ P.eval z / Q.eval z := by
  let r := polynomialFraction P Q
  have hEq : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  filter_upwards [(Q.finite_setOfPred_isRoot hQ).compl_mem_cofinite,
    (r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite] with z hq hr
  change r.num.eval z / r.denom.eval z = P.eval z / Q.eval z
  have he := congrArg (fun p : ℂ[X] ↦ p.eval z) hEq
  exact (div_eq_div_iff hr hq).mpr (by simpa only [eval_mul] using he)

private theorem eq_of_cofinite_sphere_eval {F G : OnePoint ℂ → OnePoint ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (h : (fun z : ℂ ↦ F (OnePoint.some z)) =ᶠ[cofinite] fun z ↦ G (OnePoint.some z)) :
    F = G := by
  apply OnePoint.denseRange_coe.equalizer hF hG
  funext z
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hF.comp OnePoint.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.comp OnePoint.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h.filter_mono (nhdsNE_le_cofinite z))

private theorem continuous_evalRatFuncSphere (r : RatFunc ℂ) : Continuous (evalRatFuncSphere r) := by
  by_cases hd : 0 < RatFunc.ratDegree r
  · exact SphereCoordinates.continuous_evalRat r.isCoprime_num_denom hd
  · have hP : r.num.natDegree = 0 := by
      rw [RatFunc.ratDegree_def] at hd
      omega
    have hQ : r.denom.natDegree = 0 := by
      rw [RatFunc.ratDegree_def] at hd
      omega
    change Continuous (evalRat r.num r.denom)
    rw [evalRat_eq_const_of_degrees_zero hP hQ r.denom_ne_zero]
    exact continuous_const

private theorem evalRat_eq_evalRatFuncSphere {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hQ : Q ≠ 0) :
    evalRat P Q = evalRatFuncSphere (polynomialFraction P Q) := by
  apply eq_of_cofinite_sphere_eval (SphereCoordinates.continuous_evalRat hC hd)
    (continuous_evalRatFuncSphere _)
  let r := polynomialFraction P Q
  filter_upwards [cofinite_eval_polynomialFraction (P := P) hQ,
    (Q.finite_setOfPred_isRoot hQ).compl_mem_cofinite,
    (r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite] with z he hq hr
  change (if Q.eval z = 0 then OnePoint.infty else OnePoint.some (P.eval z / Q.eval z)) =
    (if r.denom.eval z = 0 then OnePoint.infty else OnePoint.some (r.num.eval z / r.denom.eval z))
  rw [if_neg (show Q.eval z ≠ 0 from hq), if_neg (show r.denom.eval z ≠ 0 from hr)]
  exact congrArg OnePoint.some he.symm

private theorem injective_evalRatFuncSphere : Injective evalRatFuncSphere := by
  intro r s h
  apply ratFunc_eq_of_cofinite_eval
  filter_upwards [(r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite,
    (s.denom.finite_setOfPred_isRoot s.denom_ne_zero).compl_mem_cofinite] with z hr hs
  have he := congrFun h (OnePoint.some z)
  change (if r.denom.eval z = 0 then OnePoint.infty else OnePoint.some (r.num.eval z / r.denom.eval z)) =
    (if s.denom.eval z = 0 then OnePoint.infty else OnePoint.some (s.num.eval z / s.denom.eval z)) at he
  rw [if_neg (show r.denom.eval z ≠ 0 from hr), if_neg (show s.denom.eval z ≠ 0 from hs)] at he
  exact OnePoint.coe_injective he

private theorem polynomialFraction_denom_ne_zero {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) : Q ≠ 0 := by
  intro hQ
  subst Q
  have hu := isCoprime_zero_right.mp hC
  simp [natDegree_eq_zero_of_isUnit hu] at hd

private theorem cofinite_preimage_evalRatFunc {r : RatFunc ℂ} (hr : RatFunc.ratDegree r ≠ 0)
    {B : Set ℂ} (hB : B.Finite) :
    {z : ℂ | RatFunc.eval (RingHom.id ℂ) z r ∈ B}.Finite := by
  let Z := {z : ℂ | r.denom.eval z = 0}
  have hZ : Z.Finite := r.denom.finite_setOfPred_isRoot r.denom_ne_zero
  have hF (y : ℂ) :
      {z : ℂ | evalRatFuncSphere r (OnePoint.some z) = OnePoint.some y}.Finite := by
    exact (evalRat_finite_fiber r.isCoprime_num_denom (Nat.pos_of_ne_zero hr)
      (OnePoint.some y)).preimage OnePoint.coe_injective.injOn
  refine (hZ.union (hB.biUnion (fun y _ ↦ hF y))).subset ?_
  intro z hz
  by_cases hz' : r.denom.eval z = 0
  · exact Or.inl hz'
  · refine Or.inr (mem_iUnion₂.mpr ⟨_, hz, ?_⟩)
    change (if r.denom.eval z = 0 then OnePoint.infty else
      OnePoint.some (r.num.eval z / r.denom.eval z)) = _
    rw [if_neg hz']
    rfl

/-- Spherical evaluation respects rational composition with a nonconstant inner map. -/
private theorem evalRatFuncSphere_ratComp (r q : RatFunc ℂ) (hq : RatFunc.ratDegree q ≠ 0) :
    evalRatFuncSphere (RatFunc.ratComp r q) = evalRatFuncSphere r ∘ evalRatFuncSphere q := by
  let d := max r.num.natDegree r.denom.natDegree
  let A := MvPolynomial.aeval ![q.num, q.denom] (r.num.homogenize d)
  let B := MvPolynomial.aeval ![q.num, q.denom] (r.denom.homogenize d)
  have he : polynomialFraction A B = RatFunc.ratComp r q := by
    rw [show RatFunc.ratComp r q =
      aeval q r.num / aeval q r.denom from rfl, polynomialFraction_homogenize q.denom_ne_zero]
    simp only [polynomialFraction, RatFunc.num_div_denom]
  have hqP : ∀ᶠ z : ℂ in cofinite, q.denom.eval z ≠ 0 :=
    (q.denom.finite_setOfPred_isRoot q.denom_ne_zero).compl_mem_cofinite
  have hrP : ∀ᶠ z : ℂ in cofinite, r.denom.eval (q.num.eval z / q.denom.eval z) ≠ 0 :=
    (cofinite_preimage_evalRatFunc hq
      (r.denom.finite_setOfPred_isRoot r.denom_ne_zero)).compl_mem_cofinite
  have hB (z : ℂ) (hQ : q.denom.eval z ≠ 0)
      (hR : r.denom.eval (q.num.eval z / q.denom.eval z) ≠ 0) : B.eval z ≠ 0 := by
    change (MvPolynomial.aeval ![q.num, q.denom] (r.denom.homogenize d)).eval z ≠ 0
    rw [eval_homogenize_fraction (le_max_right _ _) hQ]
    exact mul_ne_zero hR (pow_ne_zero _ hQ)
  have hB0 : B ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := (hqP.and hrP).exists
    intro h
    exact hB z hz hz' (by simp [h])
  apply eq_of_cofinite_sphere_eval (continuous_evalRatFuncSphere _)
    ((continuous_evalRatFuncSphere _).comp (continuous_evalRatFuncSphere _))
  have hs : ∀ᶠ z : ℂ in cofinite, (RatFunc.ratComp r q).denom.eval z ≠ 0 :=
    ((RatFunc.ratComp r q).denom.finite_setOfPred_isRoot
      (RatFunc.ratComp r q).denom_ne_zero).compl_mem_cofinite
  filter_upwards [hqP, hrP, hs, cofinite_eval_polynomialFraction (P := A) hB0]
    with z hzq hzr hzs hv
  change (if (RatFunc.ratComp r q).denom.eval z = 0 then OnePoint.infty else
    OnePoint.some ((RatFunc.ratComp r q).num.eval z / (RatFunc.ratComp r q).denom.eval z)) =
    evalRatFuncSphere r (if q.denom.eval z = 0 then OnePoint.infty else
      OnePoint.some (q.num.eval z / q.denom.eval z))
  rw [if_neg hzs, if_neg hzq]
  change OnePoint.some ((RatFunc.ratComp r q).num.eval z / (RatFunc.ratComp r q).denom.eval z) =
    (if r.denom.eval (q.num.eval z / q.denom.eval z) = 0 then OnePoint.infty else
      OnePoint.some (r.num.eval (q.num.eval z / q.denom.eval z) /
        r.denom.eval (q.num.eval z / q.denom.eval z)))
  rw [if_neg hzr]
  apply congrArg OnePoint.some
  rw [he] at hv
  rw [show (RatFunc.ratComp r q).num.eval z / (RatFunc.ratComp r q).denom.eval z =
    A.eval z / B.eval z from hv]
  dsimp only [A, B]
  rw [eval_homogenize_fraction (le_max_left _ _) hzq,
    eval_homogenize_fraction (le_max_right _ _) hzq,
    mul_div_mul_right _ _ (pow_ne_zero _ hzq)]

/-- Nonconstant rational semiconjugate maps of the sphere have equal degree. -/
theorem evalRat_natDegree_eq_of_semiconj {P Q R T H K : ℂ[X]}
    (hPQ : IsCoprime P Q) (hdPQ : 0 < max P.natDegree Q.natDegree)
    (hRT : IsCoprime R T) (hdRT : 0 < max R.natDegree T.natDegree)
    (hHK : IsCoprime H K) (hdHK : 0 < max H.natDegree K.natDegree)
    (h : Semiconj (evalRat H K) (evalRat P Q) (evalRat R T)) :
    max P.natDegree Q.natDegree = max R.natDegree T.natDegree := by
  let a := polynomialFraction P Q
  let b := polynomialFraction R T
  let c := polynomialFraction H K
  have hQ := polynomialFraction_denom_ne_zero hPQ hdPQ
  have hT := polynomialFraction_denom_ne_zero hRT hdRT
  have hK := polynomialFraction_denom_ne_zero hHK hdHK
  have ha : RatFunc.ratDegree a = max P.natDegree Q.natDegree := polynomialFraction_degree hPQ hQ
  have hb : RatFunc.ratDegree b = max R.natDegree T.natDegree := polynomialFraction_degree hRT hT
  have hc : RatFunc.ratDegree c = max H.natDegree K.natDegree := polynomialFraction_degree hHK hK
  have hAc : RatFunc.ratComp c a = RatFunc.ratComp b c := by
    apply injective_evalRatFuncSphere
    rw [evalRatFuncSphere_ratComp c a (by omega : RatFunc.ratDegree a ≠ 0),
      evalRatFuncSphere_ratComp b c (by omega : RatFunc.ratDegree c ≠ 0)]
    dsimp only [a, b, c]
    rw [← evalRat_eq_evalRatFuncSphere hPQ hdPQ hQ,
      ← evalRat_eq_evalRatFuncSphere hRT hdRT hT, ← evalRat_eq_evalRatFuncSphere hHK hdHK hK]
    exact funext h
  have he := congrArg RatFunc.ratDegree hAc
  rw [RatFunc.ratDegree_ratComp_eq_mul _ (by omega : RatFunc.ratDegree a ≠ 0),
    RatFunc.ratDegree_ratComp_eq_mul _ (by omega : RatFunc.ratDegree c ≠ 0), mul_comm
      (RatFunc.ratDegree b) (RatFunc.ratDegree c)] at he
  exact ha.symm.trans ((Nat.eq_of_mul_eq_mul_left (by omega) he).trans hb)

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Topology Polynomial SphereCoordinates
open scoped Manifold ContDiff IntermediateField

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- A nonconstant rational map of the sphere is an open map. -/
theorem isOpenMap_evalRat {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) : IsOpenMap (evalRat P Q) := by
  let F := evalRat P Q
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  obtain ⟨b, hb⟩ := exists_chart_mem_source x
  obtain ⟨c, hc⟩ := exists_chart_mem_source (F x)
  let e := chart b
  let k := chart c
  let g : ℂ → ℂ := k ∘ F ∘ e.symm
  have he : e.symm (e x) = x := e.left_inv hb
  have ha : AnalyticAt ℂ g (e x) := analyticAt_evalRat_between_charts hC hd (b := b) (c := c) (z := e x)
    (by change F (e.symm (e x)) ∈ k.source; rw [he]; exact hc)
  have hc' : Continuous F := SphereCoordinates.continuous_evalRat hC hd
  have htarget : ∀ᶠ z in 𝓝 (e x), F (e.symm z) ∈ k.source :=
    (hc'.continuousAt.tendsto.comp (e.tendsto_symm hb)).eventually (k.open_source.mem_nhds hc)
  have hnc : ¬ ∀ᶠ z in 𝓝 (e x), g z = g (e x) := by
    intro hz
    let H : ℂ → OnePoint ℂ := F ∘ e.symm
    have hFiber : (H ⁻¹' {H (e x)}).Finite := by
      change (e.symm ⁻¹' (F ⁻¹' {H (e x)})).Finite
      have hinj : Injective e.symm := by
        rw [← injOn_univ, ← chart_target b, ← OpenPartialHomeomorph.symm_source]
        exact e.symm.injOn
      exact (evalRat_finite_fiber hC hd (H (e x))).preimage hinj.injOn
    apply not_eventually_eq_of_finite_fiber hFiber
    filter_upwards [hz, htarget] with z hz' htz
    exact k.injOn htz (by change F (e.symm (e x)) ∈ _; rw [he]; exact hc) hz'
  have hg := map_nhds_analyticAt ha hnc
  have hval : g (e x) = k (F x) := by simp only [g, comp_apply, he]
  have hLoc : k.symm ∘ g =ᶠ[𝓝 (e x)] F ∘ e.symm := by
    filter_upwards [htarget] with z hz
    exact k.left_inv hz
  change 𝓝 (F x) ≤ map F (𝓝 x)
  rw [← e.symm_map_nhds_eq hb, Filter.map_map, ← Filter.map_congr hLoc,
    ← Filter.map_map, hg, hval, k.symm_map_nhds_eq hc]

/-- Every nonconstant rational map of the sphere is surjective. -/
theorem surjective_evalRat {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) : Surjective (evalRat P Q) := by
  have hOpen := (isOpenMap_evalRat hC hd).isOpen_range
  have hClosed := (isCompact_range (SphereCoordinates.continuous_evalRat hC hd)).isClosed
  exact range_eq_univ.mp (IsClopen.eq_univ ⟨hClosed, hOpen⟩ (range_nonempty _))

private theorem exists_analytic_inverse_of_analytic_homeomorph_sphere
    (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := by
  intro x
  let y := e.symm x
  let b := SphereCoordinates.chartIndex y
  let c := SphereCoordinates.chartIndex x
  let E := chart b
  let K := chart c
  have hb : y ∈ E.source := SphereCoordinates.mem_chartIndex_source y
  have hc : x ∈ K.source := SphereCoordinates.mem_chartIndex_source x
  have hy : e y = x := e.apply_symm_apply x
  let g : ℂ → ℂ := K ∘ e ∘ E.symm
  let L : ℂ → ℂ := E ∘ e.symm ∘ K.symm
  have hEa : E.symm (E y) = y := E.left_inv hb
  have hKa : K.symm (K x) = x := K.left_inv hc
  have hGa : g (E y) = K x := by simp only [g, comp_apply, hEa, hy]
  have hLa : L (K x) = E y := by simp only [L, comp_apply, hKa, y]
  have hG : AnalyticAt ℂ g (E y) := analyticAt_sphere_in_coordinates (he _) c
    (by change e (E.symm (E y)) ∈ K.source; rw [hEa, hy]; exact hc)
  have hnear : ∀ᶠ w in 𝓝 (E y), e (E.symm w) ∈ K.source := by
    have ht := e.continuous.continuousAt.tendsto.comp (E.tendsto_symm hb)
    rw [hy] at ht
    exact ht.eventually (K.open_source.mem_nhds hc)
  have hGnc : ¬ ∀ᶠ w in 𝓝 (E y), g w = g (E y) := by
    have hFinite : ((fun w : ℂ ↦ w) ⁻¹' {E y}).Finite := by simp
    intro h
    apply not_eventually_eq_of_finite_fiber hFinite
    filter_upwards [h, hnear] with w hw hw'
    have hq : e (E.symm w) = x := K.injOn hw' hc (hw.trans hGa)
    have h : E.symm w = y := e.injective (hq.trans hy.symm)
    have hwT : w ∈ E.target := by rw [chart_target]; exact mem_univ _
    exact (E.right_inv hwT).symm.trans (congrArg E h)
  obtain ⟨n, u, hn, hu, hu0, hu', hform⟩ := exists_local_power_coordinate hG hGnc
  have hLnear : ∀ᶠ w in 𝓝 (K x), e.symm (K.symm w) ∈ E.source :=
    (e.symm.continuous.continuousAt.tendsto.comp (K.tendsto_symm hc)).eventually
      (E.open_source.mem_nhds hb)
  have hLc : ∀ᶠ w in 𝓝 (K x), ContinuousAt L w := by
    filter_upwards [hLnear] with w hw
    have hwK : w ∈ K.target := by rw [chart_target]; exact mem_univ _
    have hcomp : ContinuousAt (e.symm ∘ K.symm) w :=
      (e.symm.continuous.continuousAt (x := K.symm w)).comp (K.symm.continuousAt hwK)
    have hE : ContinuousAt E ((e.symm ∘ K.symm) w) := E.continuousAt hw
    exact hE.comp hcomp
  have hEq : g ∘ L =ᶠ[𝓝 (K x)] id := by
    filter_upwards [hLnear] with w hw
    change K (e (E.symm (E (e.symm (K.symm w))))) = w
    have hwK : w ∈ K.target := by rw [chart_target]; exact mem_univ _
    rw [E.left_inv hw, e.apply_symm_apply, K.right_inv hwK]
  have hU : AnalyticAt ℂ (u ∘ L) (K x) := by
    apply analyticAt_of_continuous_power_factor (f := fun w : ℂ ↦ w - K x)
      (analyticAt_id.sub analyticAt_const) hn
    · have hTU := hLc.self_of_nhds.tendsto
      rw [hLa] at hTU
      filter_upwards [hLc, hTU.eventually hu.eventually_analyticAt] with w hw ha
      exact ha.continuousAt.comp hw
    · have hTU := hLc.self_of_nhds.tendsto
      rw [hLa] at hTU
      filter_upwards [hTU.eventually hform, hEq] with w h₁ h₂
      change u (L w) ^ n = w - K x
      change g (L w) = w at h₂
      rw [hGa, h₂] at h₁
      exact eq_sub_of_add_eq' h₁.symm
  let U := hu.hasStrictDerivAt.localInverse _ _ _ hu'
  have hUa : AnalyticAt ℂ U (u (E y)) := hu.analyticAt_localInverse hu'
  have heq : U ∘ u =ᶠ[𝓝 (E y)] id := hu.hasStrictDerivAt.eventually_left_inverse hu'
  have hTU := hLc.self_of_nhds.tendsto
  rw [hLa] at hTU
  have hL : AnalyticAt ℂ L (K x) := by
    have hUa' : AnalyticAt ℂ U ((u ∘ L) (K x)) := by
      simpa only [Function.comp_apply, hLa] using hUa
    exact (hUa'.comp hU).congr (hTU.eventually heq)
  exact contMDiffAt_of_analyticAt_chart e.symm.continuous.continuousAt hL

private theorem evalRatFuncSphere_X :
    evalRatFuncSphere (RatFunc.X : RatFunc ℂ) = id := by
  funext z
  cases z with
  | infty =>
    change evalRat (RatFunc.X : RatFunc ℂ).num (RatFunc.X : RatFunc ℂ).denom OnePoint.infty = _
    simp [RatFunc.num_X, RatFunc.denom_X, evalRat, id]
    rfl
  | coe x =>
    change evalRat (RatFunc.X : RatFunc ℂ).num (RatFunc.X : RatFunc ℂ).denom (OnePoint.some x) = _
    simp [RatFunc.num_X, RatFunc.denom_X, evalRat, id]
    rfl

private theorem eval_ne_zero_of_isCoprime {P Q : ℂ[X]} (hC : IsCoprime P Q) {z : ℂ}
    (hP : P.eval z = 0) : Q.eval z ≠ 0 := by
  intro hQ
  obtain ⟨A, B, h⟩ := hC
  have he := congrArg (Polynomial.eval z) h
  simp only [eval_add, eval_mul, hP, hQ, mul_zero, add_zero, eval_one] at he
  exact zero_ne_one he

private theorem wronskian_ne_zero_of_coprime {P Q : ℂ[X]} (hC : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) :
    P.derivative * Q - P * Q.derivative ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  by_cases hp : P.natDegree = 0
  · have hq : Q.natDegree ≠ 0 := by omega
    have hz : Q.derivative ≠ 0 := derivative_ne_zero.mpr hq
    have hh : Q ∣ Q.derivative := hC.symm.dvd_of_dvd_mul_left
      (he ▸ dvd_mul_left Q P.derivative)
    exact (not_le_of_gt (natDegree_derivative_lt hq)) (natDegree_le_of_dvd hh hz)
  · have hz : P.derivative ≠ 0 := derivative_ne_zero.mpr hp
    have hh : P ∣ P.derivative := hC.dvd_of_dvd_mul_right
      (he.symm ▸ dvd_mul_right P Q.derivative)
    exact (not_le_of_gt (natDegree_derivative_lt hp)) (natDegree_le_of_dvd hh hz)

private theorem separable_complex_of_no_common_root {p : ℂ[X]}
    (h : ∀ z, p.IsRoot z → ¬ p.derivative.IsRoot z) : p.Separable := by
  classical
  rw [separable_def, ← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_degree_eq_zero]
  by_contra hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  exact h z (hz.dvd (EuclideanDomain.gcd_dvd_left _ _)) (hz.dvd (EuclideanDomain.gcd_dvd_right _ _))

/-- For a target value, the polynomial cutting out the finite preimages. -/
def sphereFiberPolynomial (g : RatFunc ℂ) : OnePoint ℂ → ℂ[X]
  | OnePoint.infty => g.denom
  | OnePoint.some y => g.num - C y * g.denom

/-- The local degree of a rational map from the multiplicities in a
projective fiber. The multiplicity at infinity is the degree deficit. -/
def sphereLocalDegree (g : RatFunc ℂ) (z : OnePoint ℂ) : ℕ :=
  let p := sphereFiberPolynomial g (evalRatFuncSphere g z)
  match z with
  | OnePoint.infty => RatFunc.ratDegree g - p.natDegree
  | OnePoint.some x => p.rootMultiplicity x

def sphereWronskian (g : RatFunc ℂ) : ℂ[X] :=
  g.num.derivative * g.denom - g.num * g.denom.derivative

private theorem wronskian_sub_constant_multiple (P Q : ℂ[X]) (c : ℂ) :
    (P - C c * Q).derivative * Q - (P - C c * Q) * Q.derivative =
      P.derivative * Q - P * Q.derivative := by
  rw [derivative_sub, derivative_C_mul]
  ring

theorem sphereWronskian_ne_zero {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) :
    sphereWronskian g ≠ 0 :=
  wronskian_ne_zero_of_coprime g.isCoprime_num_denom hg

theorem sphereFiberPolynomial_ne_zero {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (y : OnePoint ℂ) : sphereFiberPolynomial g y ≠ 0 := by
  cases y with
  | infty => exact g.denom_ne_zero
  | coe y =>
    intro h
    change g.num - C y * g.denom = 0 at h
    apply sphereWronskian_ne_zero hg
    rw [sphereWronskian, ← wronskian_sub_constant_multiple _ _ y, h]
    simp

theorem isRoot_sphereFiberPolynomial_iff (g : RatFunc ℂ) (x : ℂ) (y : OnePoint ℂ) :
    (sphereFiberPolynomial g y).IsRoot x ↔ evalRatFuncSphere g (OnePoint.some x) = y := by
  cases y with
  | infty =>
    change g.denom.eval x = 0 ↔
      (if g.denom.eval x = 0 then OnePoint.infty else
        OnePoint.some (g.num.eval x / g.denom.eval x)) = OnePoint.infty
    split_ifs with h <;> simp_all
  | coe y =>
    change (g.num - C y * g.denom).eval x = 0 ↔
      (if g.denom.eval x = 0 then OnePoint.infty else
        OnePoint.some (g.num.eval x / g.denom.eval x)) = OnePoint.some y
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero]
    by_cases hQ : g.denom.eval x = 0
    · rw [if_pos hQ, hQ, mul_zero]
      exact ⟨fun hp ↦ (eval_ne_zero_of_isCoprime g.isCoprime_num_denom hp hQ).elim,
        fun hn ↦ (OnePoint.infty_ne_coe _ hn).elim⟩
    · rw [if_neg hQ]
      exact ⟨fun h ↦ congrArg OnePoint.some ((div_eq_iff hQ).mpr h),
        fun h ↦ (div_eq_iff hQ).mp (OnePoint.coe_injective h)⟩

private theorem rootMultiplicity_wronskian_of_isRoot {P Q : ℂ[X]} {x : ℂ}
    (hP : P ≠ 0) (hx : P.IsRoot x) (hQ : Q.eval x ≠ 0) :
    (P.derivative * Q - P * Q.derivative).rootMultiplicity x = P.rootMultiplicity x - 1 := by
  obtain ⟨A, hA, hAdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x
  have hk : 0 < P.rootMultiplicity x := (rootMultiplicity_pos hP).mpr hx
  let k := P.rootMultiplicity x - 1
  let L := (X - C x : ℂ[X])
  have hPk : P = L ^ (k + 1) * A := by
    rw [show k + 1 = P.rootMultiplicity x by dsimp only [k]; omega]
    exact hA
  let B := (C ((k : ℂ) + 1) * A + L * A.derivative) * Q - L * A * Q.derivative
  have hB : B.eval x ≠ 0 := by
    have hA0 : A.eval x ≠ 0 := fun h ↦ hAdvd (dvd_iff_isRoot.mpr h)
    have hK : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    simp [B, L, hA0, hQ, hK]
  have hB' : B ≠ 0 := fun h ↦ hB (by simp [h])
  have hW : P.derivative * Q - P * Q.derivative = B * L ^ k := by
    rw [hPk, derivative_mul, derivative_pow_succ, show L.derivative = 1 by simp [L],
      mul_one, pow_succ]
    dsimp only [B]
    ring
  rw [hW]
  change (B * (X - C x) ^ k).rootMultiplicity x = k
  rw [rootMultiplicity_mul_X_sub_C_pow hB', rootMultiplicity_eq_zero hB, zero_add]

/-- In affine coordinates, ramification multiplicity is the order of the
Wronskian, including at poles. -/
theorem sphereLocalDegree_some_sub_one {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (x : ℂ) : sphereLocalDegree g (OnePoint.some x) - 1 = (sphereWronskian g).rootMultiplicity x := by
  let P := g.num
  let Q := g.denom
  by_cases hQ : Q.eval x = 0
  · have hP : P.eval x ≠ 0 := eval_ne_zero_of_isCoprime g.isCoprime_num_denom.symm hQ
    have he : evalRatFuncSphere g (OnePoint.some x) = OnePoint.infty :=
      (isRoot_sphereFiberPolynomial_iff g x OnePoint.infty).mp hQ
    change (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some x))).rootMultiplicity x - 1 =
      (P.derivative * Q - P * Q.derivative).rootMultiplicity x
    rw [he]
    change Q.rootMultiplicity x - 1 = (P.derivative * Q - P * Q.derivative).rootMultiplicity x
    rw [show P.derivative * Q - P * Q.derivative = -(Q.derivative * P - Q * P.derivative) by ring]
    classical
    rw [← count_roots (a := x) (-(Q.derivative * P - Q * P.derivative)), roots_neg, count_roots]
    exact (rootMultiplicity_wronskian_of_isRoot g.denom_ne_zero hQ hP).symm
  · let y := P.eval x / Q.eval x
    let S := P - C y * Q
    have he : evalRatFuncSphere g (OnePoint.some x) = OnePoint.some y := if_neg hQ
    have hS : S ≠ 0 := sphereFiberPolynomial_ne_zero hg (OnePoint.some y)
    have hx : S.IsRoot x := (isRoot_sphereFiberPolynomial_iff g x (OnePoint.some y)).mpr he
    change (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some x))).rootMultiplicity x - 1 =
      (P.derivative * Q - P * Q.derivative).rootMultiplicity x
    rw [he, ← wronskian_sub_constant_multiple P Q y]
    exact (rootMultiplicity_wronskian_of_isRoot hS hx hQ).symm

/-- Every affine fiber polynomial has degree at most the map's degree. -/
theorem sphereFiberPolynomial_natDegree_le (g : RatFunc ℂ) (y : OnePoint ℂ) :
    (sphereFiberPolynomial g y).natDegree ≤ RatFunc.ratDegree g := by
  cases y with
  | infty => exact le_max_right _ _
  | coe y =>
    exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le y g.denom))

private theorem sphereRatFunc_num_ne_zero {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) :
    g.num ≠ 0 := by
  apply RatFunc.num_ne_zero
  intro h
  rw [h, ← map_zero (RatFunc.C : ℂ →+* RatFunc ℂ), RatFunc.ratDegree_C] at hg
  omega

/-- A fiber contains infinity exactly when its polynomial loses degree. -/
theorem sphereFiberPolynomial_natDegree_lt_iff {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (y : OnePoint ℂ) :
    (sphereFiberPolynomial g y).natDegree < RatFunc.ratDegree g ↔
      evalRatFuncSphere g OnePoint.infty = y := by
  let d := RatFunc.ratDegree g
  let p := sphereFiberPolynomial g y
  have hDegree : p.natDegree < d ↔ p.coeff d = 0 := by
    refine ⟨coeff_eq_zero_of_natDegree_lt, fun h ↦ lt_of_le_of_ne (sphereFiberPolynomial_natDegree_le g y) ?_⟩
    intro he
    have h' : p.coeff p.natDegree = 0 := by rwa [he]
    exact (leadingCoeff_ne_zero.mpr (sphereFiberPolynomial_ne_zero hg y)) h'
  change p.natDegree < d ↔ evalRat g.num g.denom Option.none = y
  rw [hDegree, SphereCoordinates.evalRat_infty_eq_sphereValue hg]
  have hTop : g.num.coeff d ≠ 0 ∨ g.denom.coeff d ≠ 0 :=
    SphereCoordinates.evalRat_coeff_ne_zero hg
  cases y with
  | infty =>
    change g.denom.coeff d = 0 ↔ SphereCoordinates.sphereValue (g.num.coeff d) (g.denom.coeff d) = _
    simp [SphereCoordinates.sphereValue]
  | coe y =>
    change (g.num - C y * g.denom).coeff d = 0 ↔
      SphereCoordinates.sphereValue (g.num.coeff d) (g.denom.coeff d) = OnePoint.some y
    rw [coeff_sub, coeff_C_mul, sub_eq_zero]
    by_cases hQ : g.denom.coeff d = 0
    · simp [SphereCoordinates.sphereValue, hQ, hTop.resolve_right (fun h ↦ h hQ)]
    · have h : g.num.coeff d / g.denom.coeff d = y ↔ g.num.coeff d = y * g.denom.coeff d :=
        div_eq_iff hQ
      simpa [SphereCoordinates.sphereValue, hQ] using h.symm

theorem sphereLocalDegree_pos {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (z : OnePoint ℂ) : 0 < sphereLocalDegree g z := by
  cases z with
  | infty =>
    exact Nat.sub_pos_of_lt ((sphereFiberPolynomial_natDegree_lt_iff hg _).mpr rfl)
  | coe x =>
    exact (rootMultiplicity_pos (sphereFiberPolynomial_ne_zero hg _)).mpr
      ((isRoot_sphereFiberPolynomial_iff g x _).mpr rfl)

private theorem exists_regular_affine_fiber {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {A : Type*} [Infinite A] {j : A → ℂ} (hj : Injective j) :
    ∃ y : A, let p := sphereFiberPolynomial g (OnePoint.some (j y))
      p.natDegree = RatFunc.ratDegree g ∧ p.Separable ∧
      evalRatFuncSphere g OnePoint.infty ≠ OnePoint.some (j y) := by
  let F := evalRatFuncSphere g
  let k := OnePoint.some ∘ j
  let B := insert (F OnePoint.infty) ((F ∘ OnePoint.some) '' {z | (sphereWronskian g).IsRoot z})
  have hB : B.Finite := (((sphereWronskian g).finite_setOfPred_isRoot
    (sphereWronskian_ne_zero hg)).image _).insert _
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (infinite_range_of_injective (OnePoint.coe_injective.comp hj)).exists_notMem_finite hB
  let p := sphereFiberPolynomial g (k y)
  have hInf : F OnePoint.infty ≠ k y := by
    intro h
    apply hy
    change k y ∈ B
    rw [← h]
    exact mem_insert _ _
  have hDeg : p.natDegree = RatFunc.ratDegree g :=
    (sphereFiberPolynomial_natDegree_le g _).antisymm
      (not_lt.mp ((sphereFiberPolynomial_natDegree_lt_iff hg _).not.mpr hInf))
  refine ⟨y, hDeg, separable_complex_of_no_common_root fun z hz hd ↦ ?_, hInf⟩
  apply hy
  refine mem_insert_of_mem _ ⟨z, ?_, (isRoot_sphereFiberPolynomial_iff g z _).mp hz⟩
  change (sphereWronskian g).eval z = 0
  rw [sphereWronskian, ← wronskian_sub_constant_multiple _ _ (j y)]
  change (p.derivative * g.denom - p * g.denom.derivative).eval z = 0
  simp [show p.eval z = 0 from hz, show p.derivative.eval z = 0 from hd]

/-- An injective nonconstant rational map has degree one. -/
theorem ratDegree_eq_one_of_injective_sphere (r : RatFunc ℂ)
    (hd : RatFunc.ratDegree r ≠ 0) (hi : Injective (evalRatFuncSphere r)) :
    RatFunc.ratDegree r = 1 := by
  classical
  have hp := Nat.pos_of_ne_zero hd
  obtain ⟨y, hDeg, hSep, _⟩ := exists_regular_affine_fiber hp (j := id) injective_id
  let p := sphereFiberPolynomial r (OnePoint.some y)
  change p.natDegree = RatFunc.ratDegree r at hDeg
  change p.Separable at hSep
  have hRoots : p.roots.toFinset.card ≤ 1 := by
    apply Finset.card_le_one_iff_subsingleton.mpr
    intro z hz w hw
    have h (x : ℂ) (hx : x ∈ p.roots.toFinset) : evalRatFuncSphere r (OnePoint.some x) = OnePoint.some y :=
      (isRoot_sphereFiberPolynomial_iff r x _).mp
        ((mem_roots (sphereFiberPolynomial_ne_zero hp _)).mp (Multiset.mem_toFinset.mp hx))
    exact OnePoint.coe_injective (hi ((h z hz).trans (h w hw).symm))
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hDeg] at hRoots
  omega


end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Topology Polynomial
open scoped Manifold ContDiff IntermediateField

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

private theorem isOpenMap_evalRatFuncSphere {r : RatFunc ℂ} (hr : RatFunc.ratDegree r ≠ 0) :
    IsOpenMap (evalRatFuncSphere r) :=
  isOpenMap_evalRat r.isCoprime_num_denom (Nat.pos_of_ne_zero hr)

/-- The two rational projections of the spherical Schwarz graph generate the
whole rational function field. -/
theorem adjoin_schwarzGraph_projections_eq_top
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (e : OnePoint ℂ ≃ₜ SchwarzGraphSurface V P Q S)
    (u v : RatFunc ℂ) (hu : RatFunc.ratDegree u ≠ 0)
    (h₁ : (fun z ↦ (schwarzGraphProjection V P Q S (e z)).1) = evalRatFuncSphere u)
    (h₂ : (fun z ↦ (schwarzGraphProjection V P Q S (e z)).2) = evalRatFuncSphere v) :
    ℂ⟮u, v⟯ = ⊤ := by
  let L := ℂ⟮u, v⟯
  have huL : u ∈ L := IntermediateField.mem_adjoin_pair_left ℂ u v
  have hvL : v ∈ L := IntermediateField.mem_adjoin_pair_right ℂ u v
  have hL : L ≠ ⊥ := by
    intro h
    have hu' : u ∈ (⊥ : IntermediateField ℂ (RatFunc ℂ)) := h ▸ huL
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hu'
    exact hu ((RatFunc.ratDegree_eq_zero_iff u).mpr ⟨a, by
      simpa only [RatFunc.algebraMap_eq_C] using ha.symm⟩)
  let w := RatFunc.Luroth.generator L
  have hW : L = ℂ⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hw : RatFunc.ratDegree w ≠ 0 := by
    intro h
    exact RatFunc.Luroth.generator_ne_C hL ((RatFunc.ratDegree_eq_zero_iff w).mp h)
  let u₀ := (RatFunc.Luroth.algEquiv hL).symm ⟨u, huL⟩
  let v₀ := (RatFunc.Luroth.algEquiv hL).symm ⟨v, hvL⟩
  have hu₀ : RatFunc.ratComp u₀ w = u := by
    have he := congrArg Subtype.val ((RatFunc.Luroth.algEquiv hL).apply_symm_apply ⟨u, huL⟩)
    rw [RatFunc.Luroth.algEquiv_apply] at he
    exact he
  have hv₀ : RatFunc.ratComp v₀ w = v := by
    have he := congrArg Subtype.val ((RatFunc.Luroth.algEquiv hL).apply_symm_apply ⟨v, hvL⟩)
    rw [RatFunc.Luroth.algEquiv_apply] at he
    exact he
  have hp₁ : evalRatFuncSphere u = evalRatFuncSphere u₀ ∘ evalRatFuncSphere w :=
    hu₀ ▸ evalRatFuncSphere_ratComp u₀ w hw
  have hp₂ : evalRatFuncSphere v = evalRatFuncSphere v₀ ∘ evalRatFuncSphere w :=
    hv₀ ▸ evalRatFuncSphere_ratComp v₀ w hw
  let g := evalRatFuncSphere w ∘ e.symm
  let h := fun z ↦ (evalRatFuncSphere u₀ z, evalRatFuncSphere v₀ z)
  have heq : schwarzGraphProjection V P Q S = h ∘ g := by
    funext x
    have he := e.apply_symm_apply x
    refine Prod.ext ?_ ?_
    · change (schwarzGraphProjection V P Q S x).1 = (evalRatFuncSphere u₀ ∘ evalRatFuncSphere w) (e.symm x)
      rw [← hp₁, ← h₁]
      exact congrArg (fun y ↦ (schwarzGraphProjection V P Q S y).1) he.symm
    · change (schwarzGraphProjection V P Q S x).2 = (evalRatFuncSphere v₀ ∘ evalRatFuncSphere w) (e.symm x)
      rw [← hp₂, ← h₂]
      exact congrArg (fun y ↦ (schwarzGraphProjection V P Q S y).2) he.symm
  have hi : Injective g := injective_of_open_factor_schwarzGraphProjection hC hd hV hS
    ((continuous_evalRatFuncSphere w).comp e.symm.continuous)
    ((isOpenMap_evalRatFuncSphere hw).comp e.symm.isOpenMap) heq
  have hi' : Injective (evalRatFuncSphere w) := by
    intro x y hxy
    apply e.injective
    apply hi
    simpa only [g, comp_apply, e.symm_apply_apply] using hxy
  have hw' := ratDegree_eq_one_of_injective_sphere w hw hi'
  exact hW.trans (IntermediateField.finrank_eq_one_iff_eq_top.mp
    ((RatFunc.ratDegree_eq_finrank w).symm.trans hw'))

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Topology Polynomial SphereCoordinates
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

private theorem analyticAt_between_manifold_charts
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) {x : X}
    {a : OpenPartialHomeomorph X ℂ} {b : OpenPartialHomeomorph Y ℂ}
    (ha : a ∈ atlas ℂ X) (hb : b ∈ atlas ℂ Y)
    (hx : x ∈ a.source) (hfx : f x ∈ b.source) :
    AnalyticAt ℂ (b ∘ f ∘ a.symm) (a x) := by
  have ha' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω a.symm (a x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha) (a.map_source hx)
  have hb' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω b (f x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hb) hfx
  have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (f ∘ a.symm) (a x) := (hf _).comp _ ha'
  have he : f (a.symm (a x)) = f x := congrArg f (a.left_inv hx)
  rw [← he] at hb'
  have hab : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (b ∘ f ∘ a.symm) (a x) :=
    hb'.comp (a x) hh
  exact (contMDiffAt_iff_contDiffAt.mp hab).analyticAt

/-- Antiholomorphic symmetry becomes a holomorphic map of spheres after
postcomposing by the standard conjugation on the sphere. -/
theorem contMDiff_conj_sphere_model {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {R : X → X} (hR : Continuous R)
    (hAnti : ∀ x, AnalyticAt ℂ
      ((starRingEnd ℂ) ∘ chartAt ℂ (R x) ∘ R ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) X ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (OnePoint.map (starRingEnd ℂ) ∘ e.symm ∘ R ∘ e) := by
  let : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold
  let σ := OnePoint.map (starRingEnd ℂ)
  let F := σ ∘ e.symm ∘ R ∘ e
  have hσ : Continuous σ := by
    have heq : σ = Complex.conjCLE.toHomeomorph.onePointCongr := by
      funext z
      cases z <;> rfl
    rw [heq]
    exact Complex.conjCLE.toHomeomorph.onePointCongr.continuous
  have hFc : Continuous F := hσ.comp (e.symm.contMDiff.continuous.comp (hR.comp e.contMDiff.continuous))
  intro p
  let x := e p
  let y := R x
  let a := chartAt ℂ p
  let b := chartAt ℂ x
  let c := chartAt ℂ y
  let k := SphereCoordinates.chart (SphereCoordinates.chartIndex (F p))
  have hap : p ∈ a.source := mem_chart_source ℂ p
  have hbx : x ∈ b.source := mem_chart_source ℂ x
  have hcy : y ∈ c.source := mem_chart_source ℂ y
  have hk : F p ∈ k.source := SphereCoordinates.mem_chartIndex_source (F p)
  have hk' : e.symm y ∈ k.source := by
    apply (SphereCoordinates.conj_mem_chart_source_iff _ _).mp
    exact hk
  let f := b ∘ e ∘ a.symm
  let g := (starRingEnd ℂ) ∘ c ∘ R ∘ b.symm
  let H := k ∘ e.symm ∘ c.symm
  have hf : AnalyticAt ℂ f (a p) :=
    analyticAt_between_manifold_charts e.contMDiff (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ x) hap hbx
  have hfa : f (a p) = b x := by simp only [f, comp_apply, a.left_inv hap, x]
  have hg : AnalyticAt ℂ g (b x) := hAnti x
  have hga : g (b x) = starRingEnd ℂ (c y) := by
    simp only [g, comp_apply, b.left_inv hbx, y]
  have hH : AnalyticAt ℂ H (c y) := analyticAt_between_manifold_charts e.symm.contMDiff
    (chart_mem_atlas ℂ y) (show k ∈ range chart from mem_range_self _) hcy hk'
  have hH' : AnalyticAt ℂ ((starRingEnd ℂ) ∘ H ∘ (starRingEnd ℂ)) (g (b x)) := by
    rw [hga]
    exact analyticAt_conj_comp_conj hH
  have hgf : AnalyticAt ℂ (g ∘ f) (a p) := (hfa.symm ▸ hg).comp hf
  have hH'' : AnalyticAt ℂ ((starRingEnd ℂ) ∘ H ∘ (starRingEnd ℂ)) ((g ∘ f) (a p)) := by
    rwa [comp_apply, hfa]
  apply contMDiffAt_of_analyticAt_chart (f := F) hFc.continuousAt
  change AnalyticAt ℂ (k ∘ F ∘ a.symm) (a p)
  apply (hH''.comp hgf).congr
  have hCa : Tendsto (e ∘ a.symm) (𝓝 (a p)) (𝓝 x) :=
    e.contMDiff.continuous.continuousAt.tendsto.comp (a.tendsto_symm hap)
  have hCb : Tendsto (R ∘ e ∘ a.symm) (𝓝 (a p)) (𝓝 y) := hR.continuousAt.tendsto.comp hCa
  filter_upwards [hCa.eventually (b.open_source.mem_nhds hbx),
    hCb.eventually (c.open_source.mem_nhds hcy)] with z hz hz'
  change e (a.symm z) ∈ b.source at hz
  change R (e (a.symm z)) ∈ c.source at hz'
  have hStar (q : OnePoint ℂ) :
      k (σ q) = starRingEnd ℂ (k q) := SphereCoordinates.chart_conj _ q
  simp only [H, g, f, F, comp_apply, b.left_inv hz, starRingEnd_self_apply, c.left_inv hz', hStar]

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial

private theorem isCircle_of_real_quadratic_on_curve {γ : ℝ → ℂ}
    (hγ : IsAnalyticJordanCurve γ) {A B C D : ℝ} (hA : A ≠ 0)
    (h : ∀ t, A * Complex.normSq (γ t) + B * (γ t).re + C * (γ t).im = D) :
    IsCircle (range γ) := by
  let c : ℂ := ⟨-B / (2 * A), -C / (2 * A)⟩
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (hγ.1 t (mem_univ t)).continuousAt
  have hnorm (t : ℝ) : ‖γ t - c‖ = ‖γ 0 - c‖ := by
    have he : A * ‖γ t - c‖ ^ 2 = A * ‖γ 0 - c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      have hquad (z : ℂ) : A * Complex.normSq (z - c) =
          A * Complex.normSq z + B * z.re + C * z.im + A * Complex.normSq c := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, c]
        field_simp [hA]
        ring
      rw [hquad, hquad, h, h]
    have hn := mul_left_cancel₀ hA he
    nlinarith [norm_nonneg (γ t - c), norm_nonneg (γ 0 - c)]
  have hr : 0 < ‖γ 0 - c‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero := hnorm (1 / 2)
    rw [hz, norm_zero, norm_eq_zero] at hzero
    have hsame := (sub_eq_zero.mp hz).trans (sub_eq_zero.mp hzero).symm
    have he := hγ.2.2.1 (show 0 ∈ Ico (0 : ℝ) 1 by norm_num)
      (show 1 / 2 ∈ Ico (0 : ℝ) 1 by norm_num) hsame
    norm_num at he
  refine ⟨c, ‖γ 0 - c‖, hr, ?_⟩
  have hTranslated := range_eq_norm_level_of_periodic (g := fun t ↦ γ t - c)
    (hc.sub continuous_const) (fun t ↦ congrArg (· - c) (hγ.2.1 t))
    (fun s hs t ht he ↦ hγ.2.2.1 hs ht (sub_left_inj.mp he)) hr hnorm
  ext z
  have he : z - c ∈ range (fun t ↦ γ t - c) ↔ z ∈ range γ := by
    simp only [mem_range, sub_left_inj]
  rw [← he, hTranslated]
  rfl

/-- A degree-one spherical rational map agreeing with conjugation along an
analytic Jordan curve forces the curve to be a Euclidean circle. -/
theorem isCircle_of_linear_schwarz_function {γ : ℝ → ℂ} (hγ : IsAnalyticJordanCurve γ)
    {P Q : ℂ[X]} (hd : max P.natDegree Q.natDegree ≤ 1)
    (hfix : ∀ t, evalRat P Q (OnePoint.some (γ t)) = OnePoint.some (starRingEnd ℂ (γ t))) :
    IsCircle (range γ) := by
  rw [max_le_iff] at hd
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd.2
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd.1
  have he (t : ℝ) : (a * γ t + b) * starRingEnd ℂ (γ t) = c * γ t + d := by
    have hf := hfix t
    change (if (C a * X + C b).eval (γ t) = 0 then none else
      Option.some ((C c * X + C d).eval (γ t) / (C a * X + C b).eval (γ t))) =
        Option.some (starRingEnd ℂ (γ t)) at hf
    have hq : (C a * X + C b).eval (γ t) ≠ 0 := by
      intro hz
      have hnone : (none : Option ℂ) = Option.some (starRingEnd ℂ (γ t)) := by
        simpa only [if_pos hz] using hf
      cases hnone
    rw [if_neg hq] at hf
    have hf' := (div_eq_iff hq).mp (Option.some.inj hf)
    simpa only [eval_add, eval_mul, eval_C, eval_X, mul_comm (starRingEnd ℂ (γ t))] using hf'.symm
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b ≠ 0 := by
      rintro rfl
      have hf := hfix 0
      have hInf : evalRat (C c * X + C d) (C (0 : ℂ) * X + C 0) (OnePoint.some (γ 0)) =
          OnePoint.infty := by
        change (if (C (0 : ℂ) * X + C 0).eval (γ 0) = 0 then none else _) = (none : Option ℂ)
        simp
      rw [hInf] at hf
      exact OnePoint.infty_ne_coe _ hf
    have hconj (t : ℝ) : starRingEnd ℂ (γ t) = (c / b) * γ t + d / b := by
      have ht : b * starRingEnd ℂ (γ t) = c * γ t + d := by simpa using he t
      calc
        _ = (c * γ t + d) / b := (eq_div_iff hb).mpr (by simpa only [mul_comm b] using ht)
        _ = _ := by rw [add_div, mul_div_right_comm]
    have hc : c ≠ 0 := by
      rintro rfl
      have ht₀ := hconj 0
      have ht₁ := hconj (1 / 2)
      simp only [zero_div, zero_mul, zero_add] at ht₀ ht₁
      have hInjective : Injective (starRingEnd ℂ) :=
        Function.LeftInverse.injective starRingEnd_self_apply
      have ht := hInjective (ht₀.trans ht₁.symm)
      have hEq := hγ.2.2.1 (show 0 ∈ Ico (0 : ℝ) 1 by norm_num)
        (show 1 / 2 ∈ Ico (0 : ℝ) 1 by norm_num) ht
      norm_num at hEq
    exact not_fixed_affine_conjugate_curve (continuousOn_univ.mp hγ.1.continuousOn)
      hγ.2.1 hγ.2.2.1 (div_ne_zero hc hb) hconj
  have hre (t : ℝ) : a.re * Complex.normSq (γ t) + (b.re - c.re) * (γ t).re +
      (b.im + c.im) * (γ t).im = d.re := by
    have ht := congrArg Complex.re (he t)
    change ((a * γ t + b) * starRingEnd ℂ (γ t)).re = (c * γ t + d).re at ht
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im] at ht
    rw [Complex.normSq_apply]
    linear_combination ht
  have him (t : ℝ) : a.im * Complex.normSq (γ t) + (b.im - c.im) * (γ t).re +
      (-b.re - c.re) * (γ t).im = d.im := by
    have ht := congrArg Complex.im (he t)
    change ((a * γ t + b) * starRingEnd ℂ (γ t)).im = (c * γ t + d).im at ht
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im] at ht
    rw [Complex.normSq_apply]
    linear_combination ht
  by_cases ha₁ : a.re = 0
  · have ha₂ : a.im ≠ 0 := fun h ↦ ha (Complex.ext (by simpa using ha₁) (by simpa using h))
    exact isCircle_of_real_quadratic_on_curve hγ ha₂ him
  · exact isCircle_of_real_quadratic_on_curve hγ ha₁ hre

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Topology Polynomial
open scoped Manifold ContDiff IntermediateField

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem injective_evalRatFuncSphere_of_ratDegree_one {r : RatFunc ℂ}
    (hd : RatFunc.ratDegree r = 1) : Injective (evalRatFuncSphere r) := by
  have hr : RatFunc.ratDegree r ≠ 0 := by omega
  have hTop : ℂ⟮r⟯ = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp
    ((RatFunc.ratDegree_eq_finrank r).symm.trans hd)
  have hX : (RatFunc.X : RatFunc ℂ) ∈ ℂ⟮r⟯ := by rw [hTop]; exact IntermediateField.mem_top
  let e := RatFunc.algEquivOfTranscendental r
    (r.transcendental_of_ne_C (mt (RatFunc.ratDegree_eq_zero_iff r).mpr hr))
  let s := e.symm ⟨RatFunc.X, hX⟩
  have hs : RatFunc.ratComp s r = RatFunc.X := by
    rw [RatFunc.ratComp_eq_algEquivOfTranscendental s hr]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨RatFunc.X, hX⟩)
  have h := evalRatFuncSphere_ratComp s r hr
  rw [hs, evalRatFuncSphere_X] at h
  have hInv : LeftInverse (evalRatFuncSphere s) (evalRatFuncSphere r) := by
    intro x
    exact congrFun h.symm x
  exact hInv.injective

/-- In a spherical Schwarz graph model, a first projection of degree one
forces the original oval to be a Euclidean circle. -/
theorem isCircle_of_schwarzGraphProjection_degree_one
    {V : Set ℂ} {P Q P₁ Q₁ : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r)
    (hC₁ : IsCoprime P₁ Q₁) (hd₁ : max P₁.natDegree Q₁.natDegree = 1) :
    let := schwarzGraphChartedSpace hC hd hV hS
    ∀ (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (SchwarzGraphSurface V P Q S) ω),
      (fun z ↦ (schwarzGraphProjection V P Q S (e z)).1) = evalRat P₁ Q₁ →
      IsCircle (range γ) := by
  intro hChart e h₁
  let π := schwarzGraphProjection V P Q S
  let f : OnePoint ℂ → OnePoint ℂ := fun z ↦ (π (e z)).1
  let g : OnePoint ℂ → OnePoint ℂ := fun z ↦ (π (e z)).2
  have hf₁ : f = evalRat P₁ Q₁ := h₁
  let α := polynomialFraction P₁ Q₁
  have hpos : 0 < max P₁.natDegree Q₁.natDegree := by omega
  have hQ₁ := polynomialFraction_denom_ne_zero hC₁ hpos
  have hα : RatFunc.ratDegree α = 1 := (polynomialFraction_degree hC₁ hQ₁).trans hd₁
  have hi : Injective f := by
    change Injective (fun z ↦ (schwarzGraphProjection V P Q S (e z)).1)
    rw [h₁, evalRat_eq_evalRatFuncSphere hC₁ hpos hQ₁]
    exact injective_evalRatFuncSphere_of_ratDegree_one hα
  have ho : IsOpenMap f := hf₁.symm ▸ isOpenMap_evalRat hC₁ hpos
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
    (contMDiff_schwarzGraphProjection_first hC hd hV hS).comp e.contMDiff
  have hsurj : Surjective f := hf₁.symm ▸ surjective_evalRat hC₁ hpos
  let A := (Equiv.ofBijective f ⟨hi, hsurj⟩).toHomeomorphOfContinuousOpen hf.continuous ho
  have hAinv := exists_analytic_inverse_of_analytic_homeomorph_sphere A hf
  let R := schwarzGraphLiftReflection P Q r hr hr₂
  have hπ (x : SchwarzGraphSurface V P Q S) : (π (R x)).1 =
      OnePoint.map (starRingEnd ℂ) (π x).2 := rfl
  have hg : Injective g := by
    intro x y heq
    have hxy : f (e.symm (R (e x))) = f (e.symm (R (e y))) := by
      simpa only [f, e.apply_symm_apply, hπ] using congrArg (OnePoint.map (starRingEnd ℂ)) heq
    exact e.injective ((schwarzGraphLiftReflection_involutive r hr hr₂).injective
      (e.symm.injective (hi hxy)))
  let H := g ∘ A.symm
  have hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H :=
    ((contMDiff_schwarzGraphProjection_second hC hd hV hS).comp e.contMDiff).comp hAinv
  have hHi : Injective H := hg.comp A.symm.injective
  obtain ⟨U, W, hUW, hp, hRep⟩ := exists_polynomials_of_holomorphic_sphere hH
    ⟨OnePoint.infty, OnePoint.some 0, hHi.ne (OnePoint.infty_ne_coe 0)⟩
  let β := polynomialFraction U W
  have hW := polynomialFraction_denom_ne_zero hUW hp
  have hβ : RatFunc.ratDegree β = max U.natDegree W.natDegree := polynomialFraction_degree hUW hW
  have hRep' : H = evalRatFuncSphere β := hRep.trans (evalRat_eq_evalRatFuncSphere hUW hp hW)
  have hiβ : Injective (evalRatFuncSphere β) := hRep' ▸ hHi
  have hdeg := ratDegree_eq_one_of_injective_sphere β (by omega) hiβ
  refine isCircle_of_linear_schwarz_function hγ (P := U) (Q := W) (by omega) ?_
  intro t
  rw [← hRep]
  let x := schwarzGraphLiftCurve P Q S hTrace t
  let z := e.symm x
  have hfz : A z = OnePoint.some (γ t) := by
    change (π (e (e.symm x))).1 = _
    rw [e.apply_symm_apply]
    rfl
  rw [← hfz]
  change g (A.symm (A z)) = _
  rw [A.symm_apply_apply]
  change (π (e (e.symm x))).2 = _
  rw [e.apply_symm_apply]
  exact congrArg OnePoint.some (hEq _ (mem_range_self t))

end

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Topology Polynomial
open scoped Manifold ContDiff IntermediateField nonZeroDivisors

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- Spherical conjugation, including its fixed point at infinity. -/
abbrev sphereConj : OnePoint ℂ → OnePoint ℂ := OnePoint.map (starRingEnd ℂ)

private theorem sphereConj_involutive : Involutive sphereConj := by
  intro z
  cases z with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (starRingEnd_self_apply z)

private theorem linear_polynomials_coprime {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    IsCoprime (C a * X + C b) (C c * X + C d) := by
  let Δ := a * d - b * c
  have he : C (-c) * (C a * X + C b) + C a * (C c * X + C d) = C Δ := by
    simp only [Δ, map_neg, map_sub, map_mul]
    ring
  refine ⟨C Δ⁻¹ * C (-c), C Δ⁻¹ * C a, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, he, ← map_mul, inv_mul_cancel₀ h, map_one]

private theorem linear_polynomials_max_natDegree {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    max (C a * X + C b).natDegree (C c * X + C d).natDegree = 1 := by
  apply le_antisymm (max_le natDegree_linear_le natDegree_linear_le)
  by_cases hc : c = 0
  · have ha : a ≠ 0 := by rintro rfl; simp [hc] at h
    exact (natDegree_linear ha).symm.le.trans (le_max_left _ _)
  · exact (natDegree_linear hc).symm.le.trans (le_max_right _ _)

/-- The biholomorphic sphere map represented by an invertible linear fraction. -/
private def linearSphereEquiv {a b c d : ℂ} (h : a * d - b * c ≠ 0) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω := by
  let P := C a * X + C b
  let Q := C c * X + C d
  have hC : IsCoprime P Q := linear_polynomials_coprime h
  have hd : max P.natDegree Q.natDegree = 1 := linear_polynomials_max_natDegree h
  have hp : 0 < max P.natDegree Q.natDegree := hd.symm ▸ Nat.zero_lt_one
  have hQ := polynomialFraction_denom_ne_zero hC hp
  have hi : Injective (evalRat P Q) := by
    rw [evalRat_eq_evalRatFuncSphere hC hp hQ]
    exact injective_evalRatFuncSphere_of_ratDegree_one
      ((polynomialFraction_degree hC hQ).trans hd)
  have hc := SphereCoordinates.contMDiff_evalRat hC hp
  let e := (Equiv.ofBijective (evalRat P Q) ⟨hi, surjective_evalRat hC hp⟩)
    |>.toHomeomorphOfContinuousOpen hc.continuous (isOpenMap_evalRat hC hp)
  exact ⟨e.toEquiv, hc, exists_analytic_inverse_of_analytic_homeomorph_sphere e hc⟩

private theorem linearSphereEquiv_apply {a b c d : ℂ} (h : a * d - b * c ≠ 0)
    (z : OnePoint ℂ) :
    linearSphereEquiv h z = evalRat (C a * X + C b) (C c * X + C d) z := rfl

private theorem linearSphereEquiv_apply_coe {a b c d : ℂ} (h : a * d - b * c ≠ 0) (z : ℂ) :
    linearSphereEquiv h (OnePoint.some z) =
      if c * z + d = 0 then OnePoint.infty else OnePoint.some ((a * z + b) / (c * z + d)) := by
  rw [linearSphereEquiv_apply]
  change (if (C c * X + C d).eval z = 0 then OnePoint.infty else
    OnePoint.some ((C a * X + C b).eval z / (C c * X + C d).eval z)) = _
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C, eval_add, eval_mul, eval_C, eval_X, eval_C]

private theorem linearSphereEquiv_apply_infty {a b c d : ℂ} (h : a * d - b * c ≠ 0)
    (hc : c ≠ 0) :
    linearSphereEquiv h OnePoint.infty = OnePoint.some (a / c) := by
  rw [linearSphereEquiv_apply]
  change (if (C c * X + C d).natDegree < (C a * X + C b).natDegree then OnePoint.infty
    else if (C a * X + C b).natDegree = (C c * X + C d).natDegree then
      OnePoint.some ((C a * X + C b).leadingCoeff / (C c * X + C d).leadingCoeff)
    else OnePoint.some 0) = _
  rw [natDegree_linear hc, leadingCoeff_linear hc]
  by_cases ha : a = 0
  · simp [ha]
  · simp [natDegree_linear ha, leadingCoeff_linear ha]

/-- Three distinct finite points are the images of zero, one and infinity under
a biholomorphism of the sphere. -/
private theorem exists_sphereEquiv_zero_one_infty {x y z : ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      e (OnePoint.some 0) = OnePoint.some x ∧
      e (OnePoint.some 1) = OnePoint.some y ∧
      e OnePoint.infty = OnePoint.some z := by
  have ha : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hb : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hc : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have h : (z * (y - x)) * (z - y) - (x * (z - y)) * (y - x) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero hc ha) hb using 1
    ring
  refine ⟨linearSphereEquiv h, ?_, ?_, ?_⟩
  · rw [linearSphereEquiv_apply_coe]
    simp [hb]
  · rw [linearSphereEquiv_apply_coe]
    have he : y - x + (z - y) = z - x := by ring
    simp only [mul_one, he, if_neg hc]
    apply congrArg OnePoint.some
    apply (div_eq_iff hc).mpr
    ring
  · rw [linearSphereEquiv_apply_infty h ha]
    simp [ha]

/-- An injective holomorphic self-map of the sphere fixing zero, one and
infinity is the identity. -/
private theorem holomorphicSphere_eq_id_of_fixes_three {F : OnePoint ℂ → OnePoint ℂ}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hi : Injective F)
    (h₀ : F (OnePoint.some 0) = OnePoint.some 0)
    (h₁ : F (OnePoint.some 1) = OnePoint.some 1)
    (hInf : F OnePoint.infty = OnePoint.infty) : F = id := by
  obtain ⟨P, Q, hC, hp, hRep⟩ := exists_polynomials_of_holomorphic_sphere hF
    ⟨OnePoint.infty, OnePoint.some 0, hi.ne (OnePoint.infty_ne_coe 0)⟩
  have hQ := polynomialFraction_denom_ne_zero hC hp
  have hR := hRep.trans (evalRat_eq_evalRatFuncSphere hC hp hQ)
  have hdeg : RatFunc.ratDegree (polynomialFraction P Q) = max P.natDegree Q.natDegree :=
    polynomialFraction_degree hC hQ
  have hOne := ratDegree_eq_one_of_injective_sphere (polynomialFraction P Q)
    (by rw [hdeg]; omega) (hR ▸ hi)
  have hDegree : max P.natDegree Q.natDegree = 1 := hdeg.symm.trans hOne
  have hlt : Q.natDegree < P.natDegree := by
    rw [hRep] at hInf
    change (if Q.natDegree < P.natDegree then OnePoint.infty
      else if P.natDegree = Q.natDegree then OnePoint.some (P.leadingCoeff / Q.leadingCoeff)
      else OnePoint.some 0) = OnePoint.infty at hInf
    split_ifs at hInf with h
    · exact h
    · exact (OnePoint.coe_ne_infty _ hInf).elim
    · exact (OnePoint.coe_ne_infty _ hInf).elim
  have hQ₀ : Q.natDegree ≤ 0 := by omega
  have hP₁ : P.natDegree ≤ 1 := by omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hP₁
  rw [eq_C_of_natDegree_le_zero hQ₀] at hRep hQ
  generalize Q.coeff 0 = d at *
  have hd : d ≠ 0 := fun h ↦ hQ (by simp [h])
  have he (z : ℂ) : F (OnePoint.some z) = OnePoint.some ((a * z + b) / d) := by
    rw [hRep]
    change (if (C d).eval z = 0 then OnePoint.infty else
      OnePoint.some ((C a * X + C b).eval z / (C d).eval z)) = _
    simp [hd]
  have hb := OnePoint.coe_injective ((he 0).symm.trans h₀)
  have ha := OnePoint.coe_injective ((he 1).symm.trans h₁)
  have hb' : b = 0 := by simpa [hd] using hb
  have ha' : a = d := by
    have hh := (div_eq_iff hd).mp ha
    simpa [hb'] using hh
  funext z
  cases z with
  | infty => exact hInf
  | coe z => rw [he, hb', ha']; simp [hd]

/-- The fixed locus of conjugation is the real projective line. -/
def sphereRealLocus : Set (OnePoint ℂ) := {z | sphereConj z = z}

private theorem range_eq_sphereRealLocus_of_periodic {f : ℝ → OnePoint ℂ}
    (hf : Continuous f) (hp : Periodic f 1) (hi : InjOn f (Ico 0 1))
    (hfix : ∀ t, sphereConj (f t) = f t) : range f = sphereRealLocus := by
  refine subset_antisymm (range_subset_iff.mpr hfix) ?_
  intro z hz
  change sphereConj z = z at hz
  by_contra hmiss
  have hPole (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω)
      (he : e z = OnePoint.infty) (hc : Function.Commute sphereConj (e : OnePoint ℂ → OnePoint ℂ)) : False := by
    let g : ℝ → OnePoint ℂ := e ∘ f
    let k : ℝ → ℝ := Complex.re ∘ SphereCoordinates.affineChart ∘ g
    have hg (t : ℝ) : g t ≠ OnePoint.infty := by
      intro ht
      exact hmiss ⟨t, e.injective (ht.trans he.symm)⟩
    have hgc : Continuous g := e.contMDiff.continuous.comp hf
    have hkc : Continuous k := Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t ↦
      (SphereCoordinates.affineChart.continuousAt (by simpa using hg t)).comp hgc.continuousAt)
    have hkp : Periodic k 1 := fun t ↦ congrArg
      (Complex.re ∘ SphereCoordinates.affineChart ∘ e) (hp t)
    have hCoe (t : ℝ) :
        (OnePoint.some (SphereCoordinates.affineChart (g t)) : OnePoint ℂ) = g t :=
      SphereCoordinates.coe_affineChart_of_ne_infty (hg t)
    have hRe (t : ℝ) : (k t : ℂ) = SphereCoordinates.affineChart (g t) := by
      apply Complex.conj_eq_iff_re.mp
      apply OnePoint.coe_injective
      change sphereConj (OnePoint.some (SphereCoordinates.affineChart (g t))) = _
      exact (congrArg sphereConj (hCoe t)).trans
        (((hc (f t)).trans (congrArg e (hfix t))).trans (hCoe t).symm)
    apply not_injOn_Ico_of_periodic_real hkc hkp
    intro s hs t ht heq
    apply hi hs ht
    apply e.injective
    change g s = g t
    rw [← hCoe s, ← hCoe t, ← hRe s, ← hRe t, heq]
  cases z with
  | infty => exact hPole (Diffeomorph.refl 𝓘(ℂ) _ _) rfl (fun _ ↦ rfl)
  | coe a =>
    have ha : starRingEnd ℂ a = a := OnePoint.coe_injective hz
    have h : (0 : ℂ) * (-a) - 1 * 1 ≠ 0 := by norm_num
    refine hPole (linearSphereEquiv h) ?_ ?_
    · simp [linearSphereEquiv_apply_coe]
    · intro w
      simp only [linearSphereEquiv_apply]
      have hmap := evalRat_map_conj (C (0 : ℂ) * X + C 1) (C (1 : ℂ) * X + C (-a)) w
      simpa [ha] using hmap.symm

/-- A spherical Schwarz graph admits a complex coordinate in which its
reflection is conjugation and its lifted oval is the whole real circle. -/
theorem schwarzGraph_real_sphere_model
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r) :
    let := schwarzGraphChartedSpace hC hd hV hS
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (SchwarzGraphSurface V P Q S) ω) →
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (SchwarzGraphSurface V P Q S) ω,
      (∀ z, schwarzGraphLiftReflection P Q r hr hr₂ (e z) = e (sphereConj z)) ∧
      range (e.symm ∘ schwarzGraphLiftCurve P Q S hTrace) = sphereRealLocus := by
  intro hChart ⟨e₀⟩
  let : IsManifold 𝓘(ℂ) ω (SchwarzGraphSurface V P Q S) := schwarzGraphIsManifold hC hd hV hS
  let R := schwarzGraphLiftReflection P Q r hr hr₂
  let c := schwarzGraphLiftCurve P Q S hTrace
  let f := e₀.symm ∘ c
  have hfInj : InjOn f (Ico 0 1) := e₀.symm.injective.comp_injOn
    (schwarzGraphLiftCurve_injOn hγ.2.2.1 hTrace)
  have hMany : (f '' Ico (0 : ℝ) 1).Infinite :=
    (Set.Ico_infinite (zero_lt_one : (0 : ℝ) < 1)).image hfInj
  obtain ⟨x', hx', hx'Inf⟩ := (hMany.sdiff (Set.finite_singleton OnePoint.infty)).nonempty
  obtain ⟨y', hy', hy'Fin⟩ := ((hMany.sdiff
    ((Set.finite_singleton OnePoint.infty).insert x'))).nonempty
  obtain ⟨z', hz', hz'Fin⟩ := ((hMany.sdiff
    (((Set.finite_singleton OnePoint.infty).insert y').insert x'))).nonempty
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hx'Inf)
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show y' ≠ OnePoint.infty from by
    intro h
    exact hy'Fin (by simp [h]))
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show z' ≠ OnePoint.infty from by
    intro h
    exact hz'Fin (by simp [h]))
  have hxy : x ≠ y := fun h ↦ hy'Fin (by simp [h])
  have hxz : x ≠ z := fun h ↦ hz'Fin (by simp [h])
  have hyz : y ≠ z := fun h ↦ hz'Fin (by simp [h])
  obtain ⟨m, hm₀, hm₁, hmInf⟩ := exists_sphereEquiv_zero_one_infty hxy hxz hyz
  let e := m.trans e₀
  have hFix (w : OnePoint ℂ) (hw : m w ∈ f '' Ico (0 : ℝ) 1) : R (e w) = e w := by
    obtain ⟨t, _, ht⟩ := hw
    have he : e w = c t := by
      change e₀ (m w) = c t
      rw [← ht]
      exact e₀.apply_symm_apply _
    rw [he]
    exact schwarzGraphLiftReflection_fixes_trace r hr hr₂ hTrace hEq t
  let F := sphereConj ∘ e.symm ∘ R ∘ e
  have hHolo : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := contMDiff_conj_sphere_model
    (continuous_schwarzGraphLiftReflection r hr hr₂)
    (analyticAt_schwarzGraphLiftReflection r hr hr₂ hC hd hV hS) e
  have hInj : Injective F := sphereConj_involutive.injective.comp (e.symm.injective.comp
    ((schwarzGraphLiftReflection_involutive r hr hr₂).injective.comp e.injective))
  have hAt (w : OnePoint ℂ) (hw : m w ∈ f '' Ico (0 : ℝ) 1) :
      F w = sphereConj w := by
    change sphereConj (e.symm (R (e w))) = _
    rw [hFix w hw, e.symm_apply_apply]
  have hId : F = id := holomorphicSphere_eq_id_of_fixes_three hHolo hInj
    ((hAt _ (hm₀.symm ▸ hx')).trans (congrArg OnePoint.some (map_zero (starRingEnd ℂ))))
    ((hAt _ (hm₁.symm ▸ hy')).trans (congrArg OnePoint.some (map_one (starRingEnd ℂ))))
    (hAt _ (hmInf.symm ▸ hz'))
  have hR (w : OnePoint ℂ) : R (e w) = e (sphereConj w) := by
    have h := congrFun hId w
    change sphereConj (e.symm (R (e w))) = w at h
    apply e.symm.injective
    exact (sphereConj_involutive.injective (h.trans (sphereConj_involutive w).symm)).trans
      (e.symm_apply_apply _).symm
  refine ⟨e, hR, range_eq_sphereRealLocus_of_periodic
    (e.symm.contMDiff.continuous.comp (continuous_schwarzGraphLiftCurve
      (continuousOn_univ.mp hγ.1.continuousOn) hTrace))
    (schwarzGraphLiftCurve_periodic hγ.2.1 hTrace |>.comp e.symm)
    (e.symm.injective.comp_injOn (schwarzGraphLiftCurve_injOn hγ.2.2.1 hTrace)) ?_⟩
  intro t
  have h := hR (e.symm (c t))
  have hf : R (c t) = c t := schwarzGraphLiftReflection_fixes_trace r hr hr₂ hTrace hEq t
  rw [e.apply_symm_apply, hf] at h
  exact e.injective (h.symm.trans (e.apply_symm_apply (c t)).symm)

/-- Coefficient conjugation on the complex rational function field. -/
def ratFuncConj : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (starRingEnd ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (Function.LeftInverse.injective starRingEnd_self_apply)))

theorem ratFuncConj_polynomialFraction (P Q : ℂ[X]) :
    ratFuncConj (polynomialFraction P Q) =
      polynomialFraction (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) :=
  RatFunc.map_apply_div (Polynomial.mapRingHom (starRingEnd ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (Function.LeftInverse.injective starRingEnd_self_apply))) P Q

theorem evalRatFuncSphere_conj {f : RatFunc ℂ} (hf : RatFunc.ratDegree f ≠ 0)
    (z : OnePoint ℂ) :
    evalRatFuncSphere (ratFuncConj f) (sphereConj z) = sphereConj (evalRatFuncSphere f z) := by
  have h : polynomialFraction f.num f.denom = f := RatFunc.num_div_denom f
  have hf' : 0 < max f.num.natDegree f.denom.natDegree := Nat.pos_of_ne_zero hf
  have hd : 0 < max (f.num.map (starRingEnd ℂ)).natDegree (f.denom.map (starRingEnd ℂ)).natDegree := by
    simpa only [conj_natDegree] using hf'
  have hC := conj_isCoprime f.isCoprime_num_denom
  have hRep := evalRat_eq_evalRatFuncSphere hC hd (polynomialFraction_denom_ne_zero hC hd)
  calc
    evalRatFuncSphere (ratFuncConj f) (sphereConj z) =
        evalRat (f.num.map (starRingEnd ℂ)) (f.denom.map (starRingEnd ℂ)) (sphereConj z) := by
          rw [hRep, ← ratFuncConj_polynomialFraction, h]
    _ = sphereConj (evalRatFuncSphere f z) := evalRat_map_conj _ _ _

/-- Consequences of a spherical normalization in rational coordinates. The
advance is real and its restriction to the real projective line is bijective. -/
theorem schwarzGraph_real_rational_model
    {V : Set ℂ} {P Q : ℂ[X]} {S : ℂ → ℂ} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hNotCircle : ¬ IsCircle (range γ))
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (hV : IsOpen V) (hS : AnalyticOnNhd ℂ S V)
    (hTrace : range γ ⊆ V) (hEq : ∀ z ∈ range γ, S z = starRingEnd ℂ z)
    (r : V ≃ₜ V) (hr : ∀ z : V, (r z : ℂ) = starRingEnd ℂ (S z)) (hr₂ : Involutive r) :
    let := schwarzGraphChartedSpace hC (show 0 < _ by omega) hV hS
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (SchwarzGraphSurface V P Q S) ω) →
    ∃ (u g : RatFunc ℂ),
      2 ≤ RatFunc.ratDegree u ∧
      RatFunc.ratDegree g = max P.natDegree Q.natDegree ∧
      ratFuncConj g = g ∧
      BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus ∧
      BijOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ) ∧
      (∀ x ∈ sphereRealLocus, ∃ W ∈ 𝓝 x, InjOn (evalRatFuncSphere u) W) ∧
      Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRat P Q) ∧
      ℂ⟮u, ratFuncConj u⟯ = ⊤ := by
  intro hChart hSphere
  have hp : 0 < max P.natDegree Q.natDegree := by omega
  obtain ⟨e, hR, hLocus⟩ := schwarzGraph_real_sphere_model hC hp hγ hV hS hTrace hEq r hr hr₂ hSphere
  obtain ⟨P₁, Q₁, P₂, Q₂, P₃, Q₃, hC₁, hC₂, hC₃, hdeg₁, hdeg₂, hdeg₃, he₁, he₂, he₃⟩ :=
    schwarzGraph_rational_model hC hp hγ hF hV hS hTrace hEq e
  let u := polynomialFraction P₁ Q₁
  let v := polynomialFraction P₂ Q₂
  let g := polynomialFraction P₃ Q₃
  let R := schwarzGraphLiftReflection P Q r hr hr₂
  let T := schwarzGraphAdvance V P Q S
  let π := schwarzGraphProjection V P Q S
  let c := schwarzGraphLiftCurve P Q S hTrace
  have hden₁ := polynomialFraction_denom_ne_zero hC₁ hdeg₁
  have hden₂ := polynomialFraction_denom_ne_zero hC₂ hdeg₂
  have hden₃ := polynomialFraction_denom_ne_zero hC₃ hdeg₃
  have huDeg : RatFunc.ratDegree u = max P₁.natDegree Q₁.natDegree := polynomialFraction_degree hC₁ hden₁
  have hgDeg : RatFunc.ratDegree g = max P₃.natDegree Q₃.natDegree := polynomialFraction_degree hC₃ hden₃
  have hu : 2 ≤ RatFunc.ratDegree u := by
    by_contra! h
    have h' : max P₁.natDegree Q₁.natDegree = 1 := by omega
    exact hNotCircle (isCircle_of_schwarzGraphProjection_degree_one hC hp hγ hV hS
      hTrace hEq r hr hr₂ hC₁ h' e he₁)
  have huRep := evalRat_eq_evalRatFuncSphere hC₁ hdeg₁ hden₁
  have hvRep := evalRat_eq_evalRatFuncSphere hC₂ hdeg₂ hden₂
  have hgRep := evalRat_eq_evalRatFuncSphere hC₃ hdeg₃ hden₃
  have huAt (z : OnePoint ℂ) : evalRatFuncSphere u z = (π (e z)).1 := congrFun (he₁.trans huRep).symm z
  have hgAt (z : OnePoint ℂ) : evalRatFuncSphere g z = e.symm (T (e z)) := congrFun (he₃.trans hgRep).symm z
  have hgComm : Function.Commute sphereConj (evalRatFuncSphere g) := by
    intro z
    apply e.injective
    have h₁ := hR (evalRatFuncSphere g z)
    have h₂ := hR z
    change R (e (evalRatFuncSphere g z)) = e (sphereConj (evalRatFuncSphere g z)) at h₁
    change R (e z) = e (sphereConj z) at h₂
    change e (sphereConj (evalRatFuncSphere g z)) = e (evalRatFuncSphere g (sphereConj z))
    rw [← h₁, hgAt, e.apply_symm_apply, hgAt, e.apply_symm_apply, ← h₂]
    exact schwarzGraphLiftReflection_commute r hr hr₂ (e z)
  have hgReal : ratFuncConj g = g := by
    apply injective_evalRatFuncSphere
    funext z
    have h := evalRatFuncSphere_conj (f := g) (by omega) (sphereConj z)
    rw [sphereConj_involutive] at h
    exact h.trans ((hgComm (sphereConj z)).trans (congrArg _ (sphereConj_involutive z)))
  have hvConj : v = ratFuncConj u := by
    apply injective_evalRatFuncSphere
    funext z
    have h := evalRatFuncSphere_conj (f := u) (by omega) (sphereConj z)
    rw [sphereConj_involutive, huAt] at h
    rw [h, ← hR z, ← hvRep, ← he₂]
    change (π (e z)).2 = sphereConj (sphereConj (π (e z)).2)
    exact (sphereConj_involutive _).symm
  have hSemi : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRat P Q) := by
    intro z
    rw [huAt, hgAt, e.apply_symm_apply, huAt]
    exact schwarzGraphAdvance_semiconj_first (e z)
  have hgDeg' : RatFunc.ratDegree g = max P.natDegree Q.natDegree := by
    rw [hgDeg]
    apply evalRat_natDegree_eq_of_semiconj hC₃ hdeg₃ hC hp hC₁ hdeg₁
    rwa [huRep, hgRep]
  have heTrace : BijOn e sphereRealLocus (range c) := by
    rw [← hLocus]
    refine ⟨?_, e.injective.injOn, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, (e.apply_symm_apply (c t)).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨e.symm (c t), ⟨t, rfl⟩, e.apply_symm_apply _⟩
  have hInvTrace : BijOn e.symm (range c) sphereRealLocus := by
    rw [← hLocus, range_comp]
    exact e.symm.injective.injOn.bijOn_image
  have hgBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus :=
    EqOn.bijOn_iff (fun z _ ↦ (hgAt z).symm) |>.mp
      (hInvTrace.comp ((schwarzGraphAdvance_bijOn_liftedCurve
        hC hp hγ hF hV hS hTrace hEq).comp heTrace))
  have hπ : BijOn (fun x ↦ (π x).1) (range c) (OnePoint.some '' range γ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨γ t, mem_range_self t, rfl⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨w, rfl⟩ h
      exact congrArg (fun a : V ↦ ForwardImageGerm.stage _ 0 a)
        (Subtype.ext (OnePoint.coe_injective h))
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨c t, mem_range_self t, rfl⟩
  have huBij : BijOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ) :=
    EqOn.bijOn_iff (fun z _ ↦ (huAt z).symm) |>.mp (hπ.comp heTrace)
  have huLoc : ∀ z ∈ sphereRealLocus, ∃ W ∈ 𝓝 z, InjOn (evalRatFuncSphere u) W := by
    let I := ForwardImageGerm.stage (restrictStages V (schwarzGraphStage P Q S)) 0
    have hOpen : IsOpen (range I) :=
      ((schwarzGraph_analytic_stages hC hp hS).isOpenMap_stage hV (schwarzGraphStage P Q S) 0).isOpen_range
    intro z hz
    obtain ⟨t, ht⟩ := heTrace.mapsTo hz
    have hz' : z ∈ e ⁻¹' range I := ⟨⟨γ t, hTrace (mem_range_self t)⟩, ht⟩
    refine ⟨e ⁻¹' range I, (hOpen.preimage e.contMDiff.continuous).mem_nhds hz', ?_⟩
    rintro x ⟨a, ha⟩ y ⟨b, hb⟩ he
    rw [huAt, huAt, ← ha, ← hb] at he
    have hab : a = b := Subtype.ext (OnePoint.coe_injective he)
    exact e.injective (ha.symm.trans ((congrArg I hab).trans hb))
  refine ⟨u, g, hu, hgDeg', hgReal, hgBij, huBij, huLoc, hSemi, ?_⟩
  rw [← hvConj]
  exact adjoin_schwarzGraph_projections_eq_top hC hp hV hS e.toHomeomorph u v (by omega)
    (he₁.trans huRep) (he₂.trans hvRep)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial
open scoped Polynomial IntermediateField

/-- A reduced rational fraction with monic denominator is already normalized. -/
private theorem polynomialFraction_num_denom {P Q : ℂ[X]}
    (hC : IsCoprime P Q) (hQ : Q.Monic) :
    (polynomialFraction P Q).num = P ∧ (polynomialFraction P Q).denom = Q := by
  let f := polynomialFraction P Q
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x := f) hQ.ne_zero).mpr rfl
  have hqd : Q ∣ f.denom :=
    hC.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left Q f.num)
  have hdq : f.denom ∣ Q := RatFunc.denom_div_dvd P Q
  have hden : f.denom = Q := by
    have hdeg := natDegree_le_of_dvd hdq hQ.ne_zero
    obtain ⟨A, hA⟩ := hqd
    have hAne : A ≠ 0 := fun h ↦ f.denom_ne_zero (by simp [hA, h])
    rw [hA, natDegree_mul hQ.ne_zero hAne] at hdeg
    have hA₀ : A.natDegree = 0 := by omega
    have hl := (RatFunc.monic_denom f).leadingCoeff
    rw [hA, leadingCoeff_mul, hQ.leadingCoeff, one_mul] at hl
    have hc : A = 1 := by
      conv_lhs => rw [eq_C_of_natDegree_le_zero hA₀.le, ← hA₀, coeff_natDegree, hl, map_one]
    rw [hA, hc, mul_one]
  have hnum : f.num = P := by
    rw [hden] at he
    exact mul_right_cancel₀ hQ.ne_zero he
  exact ⟨hnum, hden⟩

/-- Fixed rational functions have fixed numerator and denominator in reduced
monic form. -/
theorem ratFuncConj_fixed_num_denom {g : RatFunc ℂ} (hg : ratFuncConj g = g) :
    g.num.map (starRingEnd ℂ) = g.num ∧ g.denom.map (starRingEnd ℂ) = g.denom := by
  let P := g.num.map (starRingEnd ℂ)
  let Q := g.denom.map (starRingEnd ℂ)
  have hRep : polynomialFraction P Q = g := (ratFuncConj_polynomialFraction g.num g.denom).symm.trans
    ((congrArg ratFuncConj (RatFunc.num_div_denom g)).trans hg)
  have h := polynomialFraction_num_denom (conj_isCoprime g.isCoprime_num_denom)
    ((RatFunc.monic_denom g).map (starRingEnd ℂ))
  change (polynomialFraction P Q).num = P ∧ (polynomialFraction P Q).denom = Q at h
  rw [hRep] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A regular real fiber induces conjugation with exactly one fixed root. -/
theorem exists_regular_real_fiber {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus) :
    ∃ y : ℝ, let p := g.num - C (y : ℂ) * g.denom
      p.natDegree = RatFunc.ratDegree g ∧ p.Separable ∧
      p.map (starRingEnd ℂ) = p ∧
      ∃! z : ℂ, p.IsRoot z ∧ starRingEnd ℂ z = z := by
  let F := evalRatFuncSphere g
  let j (y : ℝ) : OnePoint ℂ := OnePoint.some (y : ℂ)
  obtain ⟨y, hDeg, hSep, hInf⟩ := exists_regular_affine_fiber hg Complex.ofReal_injective
  let p := sphereFiberPolynomial g (j y)
  have hRoot (z : ℂ) : p.IsRoot z ↔ F (OnePoint.some z) = j y :=
    isRoot_sphereFiberPolynomial_iff g z _
  have hyReal : j y ∈ sphereRealLocus := congrArg OnePoint.some (Complex.conj_ofReal y)
  obtain ⟨x, hx, he⟩ := hBij.surjOn hyReal
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hInf (h ▸ he))
  refine ⟨y, hDeg, hSep, ?_, z, ⟨(hRoot z).mpr he, OnePoint.coe_injective hx⟩, ?_⟩
  · have h := ratFuncConj_fixed_num_denom hReal
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Complex.conj_ofReal, h.1, h.2]
  · rintro w ⟨hw, hRealw⟩
    exact OnePoint.coe_injective (hBij.injOn (congrArg OnePoint.some hRealw) hx ((hRoot w).mp hw |>.trans he.symm))


end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial
open scoped IntermediateField

/-- Under uniformization, a putative witness yields a real rational
semiconjugacy with an injective oval and conjugate projections generating
the full rational function field. -/
theorem exists_real_rational_semiconj_of_julia (hUnif : ComplexCurveUniformization)
    {P Q : ℂ[X]} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hNotCircle : ¬ IsCircle (range γ))
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (t : ℝ) (hJulia : InJuliaSet (evalRat P Q) (OnePoint.some (γ t))) :
    ∃ (u g : RatFunc ℂ),
      2 ≤ RatFunc.ratDegree u ∧
      RatFunc.ratDegree g = max P.natDegree Q.natDegree ∧
      ratFuncConj g = g ∧
      BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus ∧
      BijOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ) ∧
      (∀ x ∈ sphereRealLocus, ∃ W ∈ 𝓝 x, InjOn (evalRatFuncSphere u) W) ∧
      Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRat P Q) ∧
      ℂ⟮u, ratFuncConj u⟯ = ⊤ := by
  obtain ⟨V, S, r, hV, hConn, hTrace, hS, hEq, hr, hr₂⟩ := exists_schwarzReflection_neighborhood hγ
  exact schwarzGraph_real_rational_model hC hd hγ hNotCircle hF hV hS hTrace hEq r hr hr₂
    (schwarzGraph_sphere_model_of_julia hUnif hC hd hγ hF hV hConn hS hTrace hEq r hr hr₂ t hJulia)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set

/-- Müller's finite-group criterion for an involution with one fixed point. -/
def MullerFixedPointCriterion : Prop :=
  ∀ {G Ω : Type} [Group G] [Finite G] [Finite Ω] [MulAction G Ω]
    [FaithfulSMul G Ω] [MulAction.IsPretransitive G Ω]
    (α : MulAut G) (s : Ω ≃ Ω) (ω : Ω),
    Involutive α → Involutive s →
    (∀ (a : G) (x : Ω), s (a • x) = α a • s x) →
    s ω = ω → (∀ x, s x = x → x = ω) →
    ∀ M : Subgroup G, MulAction.stabilizer G ω ≤ M → ∀ a ∈ M, α a ∈ M

private theorem monodromy_natural {E X D Y : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace D] [TopologicalSpace Y] {p : E → X} {r : D → Y}
    (hp : IsCoveringMap p) (hr : IsCoveringMap r) {f : E → D} {g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (h : r ∘ f = g ∘ p)
    {x : X} {y : Y} (hxy : g x = y) (γ : FundamentalGroup X x) (e : p ⁻¹' {x}) :
    let F : p ⁻¹' {x} → r ⁻¹' {y} := fun a ↦
      ⟨f a.val, (congrFun h a.val).trans ((congrArg g a.property).trans hxy)⟩
    hr.monodromy (FundamentalGroup.mapOfEq ⟨g,hg⟩ hxy γ) (F e) = F (hp.monodromy γ e) := by
  dsimp only
  apply hr.monodromy_eq_of_map_eq ((hp.liftPathQuotient γ e).map ⟨f,hf⟩)
  rw [← Path.Homotopic.Quotient.map_comp]
  have hc : (⟨r,hr.continuous⟩ : C(D,Y)).comp ⟨f,hf⟩ =
      (⟨g,hg⟩ : C(X,Y)).comp ⟨p,hp.continuous⟩ := ContinuousMap.ext (congrFun h)
  apply eq_of_heq
  have he : HEq
      ((hp.liftPathQuotient γ e).map ((⟨r,hr.continuous⟩ : C(D,Y)).comp ⟨f,hf⟩))
      ((hp.liftPathQuotient γ e).map ((⟨g,hg⟩ : C(X,Y)).comp ⟨p,hp.continuous⟩)) := by rw [hc]
  refine he.trans ?_
  rw [Path.Homotopic.Quotient.map_comp, hp.map_liftPathQuotient,
    FundamentalGroup.mapOfEq_apply]
  have ha : p e.val = x := e.property
  have hb : p (hp.monodromy γ e).val = x := (hp.monodromy γ e).property
  have hMap := Path.Homotopic.Quotient.map_cast γ.toPath (hx := ha) (hy := hb)
    (f := ⟨g,hg⟩)
  exact (heq_of_eq hMap).trans ((Path.Homotopic.Quotient.cast_heq _ _).trans
    ((Path.Homotopic.Quotient.cast_heq _ _).trans
      (Path.Homotopic.Quotient.cast_heq _ _)).symm)

/-- A factor of a finite covering respects the involution on the block containing
the unique fixed sheet of a compatible involution. -/
theorem factor_preserved_by_real_monodromy (hMuller : MullerFixedPointCriterion)
    {E D X : Type} [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X]
    [PathConnectedSpace E] {p : E → X} {r : D → X} {q : E → D}
    (hp : IsCoveringMap p) (hr : IsCoveringMap r) (hq : Continuous q) (hComp : r ∘ q = p)
    {sE : E → E} {sX : X → X} (hcE : Continuous sE) (hcX : Continuous sX)
    (hsE : Involutive sE) (hComm : p ∘ sE = sX ∘ p)
    {x : X} (hx : sX x = x) [Finite (p ⁻¹' {x})]
    (o : p ⁻¹' {x}) (ho : sE o.val = o.val)
    (hUnique : ∀ i : p ⁻¹' {x}, sE i.val = i.val → i = o)
    {i : p ⁻¹' {x}} (hi : q i.val = q o.val) : q (sE i.val) = q o.val := by
  let J := p ⁻¹' {x}
  let m := hp.monodromyPerm x
  let G := m.range
  let s₀ (e : J) : J :=
    ⟨sE e.val, (congrFun hComm e.val).trans ((congrArg sX e.property).trans hx)⟩
  have hs₀ : Involutive s₀ := fun a ↦ Subtype.ext (hsE a.val)
  let s : Equiv.Perm J := ⟨s₀,s₀,hs₀,hs₀⟩
  let Q (e : J) : r ⁻¹' {x} := ⟨q e.val, (congrFun hComp e.val).trans e.property⟩
  have hConj (γ : FundamentalGroup X x) (e : J) :
      m (FundamentalGroup.mapOfEq ⟨sX,hcX⟩ hx γ) (s e) = s (m γ e) :=
    monodromy_natural hp hp hcE hcX hComm hx γ e
  have hQ (γ : FundamentalGroup X x) (e : J) : hr.monodromy γ (Q e) = Q (m γ e) := by
    have hId : r ∘ q = id ∘ p := hComp
    have he : FundamentalGroup.mapOfEq ⟨id,continuous_id⟩ (x := x) rfl γ = γ := by
      rw [FundamentalGroup.mapOfEq_apply]
      change (γ.toPath.map (ContinuousMap.id X)).cast rfl rfl = γ.toPath
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      obtain ⟨P⟩ := γ.toPath
      congr 1
    have hn := monodromy_natural hp hr hq continuous_id hId (x := x) rfl γ e
    change hr.monodromy (FundamentalGroup.mapOfEq ⟨id,continuous_id⟩ (x := x) rfl γ)
      (Q e) = Q (m γ e) at hn
    exact (congrArg (fun l : FundamentalGroup X x ↦ hr.monodromy l (Q e)) he.symm).trans hn
  let : MulAction.IsPretransitive G J := ⟨fun a b ↦ by
    let Γ : Path.Homotopic.Quotient a.val b.val := .mk (PathConnectedSpace.somePath _ _)
    let γ : FundamentalGroup X x := (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm
    refine ⟨⟨m γ, ⟨γ,rfl⟩⟩, ?_⟩
    change hp.monodromy γ a = b
    apply hp.monodromy_eq_of_map_eq Γ
    exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).trans
      (Path.Homotopic.Quotient.cast_heq _ _)).symm⟩
  let : FaithfulSMul G J := ⟨fun h ↦ Subtype.ext (Equiv.ext h)⟩
  have hs₂ : s * s = 1 := Equiv.ext hs₀
  have hsInv : s⁻¹ = s := by
    rw [← mul_left_inj s, inv_mul_cancel, hs₂]
  have hG (a : G) : MulAut.conj s a.val ∈ G := by
    obtain ⟨γ,hγ⟩ := a.property
    refine ⟨FundamentalGroup.mapOfEq ⟨sX,hcX⟩ hx γ, Equiv.ext fun e ↦ ?_⟩
    rw [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsInv, ← hγ,
      ← hConj, show s (s e) = e from hs₀ e]
  let invol (a : G) : G := ⟨MulAut.conj s a.val, hG a⟩
  have hInvol : Involutive invol := by
    intro a
    apply Subtype.ext
    change MulAut.conj s (MulAut.conj s a.val) = a.val
    rw [← MulAut.mul_apply, ← map_mul, hs₂, map_one, MulAut.one_apply]
  let α : MulAut G :=
    ⟨⟨invol,invol,hInvol,hInvol⟩,fun a b ↦ Subtype.ext ((MulAut.conj s).map_mul a.val b.val)⟩
  have hCompat (a : G) (j : J) : s (a • j) = α a • s j := by
    change s (a.val j) = (MulAut.conj s a.val) (s j)
    rw [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsInv,
      show s (s j) = j from hs₀ j]
  have hBlock (a : G) {j k : J} (he : Q j = Q k) : Q (a • j) = Q (a • k) := by
    obtain ⟨γ,hγ⟩ := a.property
    change Q (a.val j) = Q (a.val k)
    rw [← hγ, ← hQ, ← hQ, he]
  let M : Subgroup G :=
    { carrier := {a | Q (a • o) = Q o}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ (hBlock a hb).trans ha
      inv_mem' := fun {a} ha ↦ by
        change Q (a⁻¹ • o) = Q o
        simpa only [inv_smul_smul] using (hBlock a⁻¹ ha).symm }
  have hM : MulAction.stabilizer G o ≤ M :=
    fun a ha ↦ congrArg Q (MulAction.mem_stabilizer_iff.mp ha)
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq G o i
  have haM : a ∈ M := by
    change Q (a • o) = Q o
    rw [ha]
    exact Subtype.ext hi
  have hα : α a ∈ M := hMuller α s o hInvol hs₀ hCompat (Subtype.ext ho)
    (fun j hj ↦ hUnique j (congrArg Subtype.val hj)) M hM a haM
  have he : s i = α a • o := (congrArg s ha).symm.trans
    ((hCompat a o).trans (congrArg (α a • ·) (Subtype.ext ho)))
  exact congrArg Subtype.val ((congrArg Q he).trans hα)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped Pointwise

universe u

/-- An involution of an odd finite set has a fixed point. -/
private theorem exists_fixed_of_involutive_odd_natCard
    {Ω : Type*} [Finite Ω] (s : Ω → Ω) (hs : Involutive s)
    (hOdd : Odd (Nat.card Ω)) : ∃ x, s x = x := by
  classical
  let := Fintype.ofFinite Ω
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Function.End Ω := s
  have hPow : S ^ 2 ^ 1 = 1 := funext hs
  have h := Equiv.Perm.card_fixedPoints_modEq (n := 1) hPow
  by_contra! hNone
  let : IsEmpty S.fixedPoints := ⟨fun x ↦ hNone x x.property⟩
  rw [Fintype.card_of_isEmpty (α := S.fixedPoints)] at h
  rw [Nat.card_eq_fintype_card, Nat.odd_iff] at hOdd
  change Nat.ModEq 2 (Fintype.card Ω) 1 at hOdd
  exact (by decide : ¬ (0 ≡ 1 [MOD 2])) (h.symm.trans hOdd)

/-- Subgroup invariance can be expressed elementwise for an involution. -/
private theorem subgroup_map_eq_of_mapsTo_involutive
    {G : Type*} [Group G] (α : MulAut G) (hα : Involutive α)
    (H : Subgroup G) (hH : ∀ a ∈ H, α a ∈ H) :
    H.map α.toMonoidHom = H := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hH b hb
  · intro ha
    exact ⟨α a, hH a ha, hα a⟩

/-- Restrict an involutory automorphism to an invariant subgroup. -/
private def subgroupInvolutiveMulAut {G : Type*} [Group G] (α : MulAut G) (hα : Involutive α)
    (W : Subgroup G) (hW : ∀ a ∈ W, α a ∈ W) : MulAut W :=
  { toFun := fun x ↦ ⟨α x.val, hW x.val x.property⟩
    invFun := fun x ↦ ⟨α x.val, hW x.val x.property⟩
    left_inv := fun x ↦ Subtype.ext (hα x.val)
    right_inv := fun x ↦ Subtype.ext (hα x.val)
    map_mul' := fun a b ↦ Subtype.ext (map_mul α a.val b.val) }

/-- Odd-order elements have the square root used in Müller's argument. -/
private theorem exists_pow_square_eq_of_odd_orderOf {G : Type*} [Group G]
    (d : G) (hOdd : Odd (orderOf d)) : ∃ n : ℕ, (d ^ n) ^ 2 = d := by
  obtain ⟨k, hk⟩ := hOdd
  refine ⟨k + 1, ?_⟩
  have hn : (k + 1) * 2 = orderOf d + 1 := by omega
  rw [← pow_mul, hn, pow_succ, pow_orderOf_eq_one, one_mul]

-- Source: https://arxiv.org/abs/1502.07336 (Müller, Lemma 3.5)
/-- If the ambient group has odd order, every subgroup containing all
elements fixed by an involutory automorphism is invariant. -/
theorem mapsTo_subgroup_of_odd_group_of_fixed_mem {G : Type*} [Group G]
    (α : MulAut G) (hα : Involutive α) (hOdd : Odd (Nat.card G))
    (M : Subgroup G) (hFix : ∀ a, α a = a → a ∈ M) :
    ∀ a ∈ M, α a ∈ M := by
  intro a ha
  let d := a * (α a)⁻¹
  have hd : α d = d⁻¹ := by
    dsimp only [d]
    rw [map_mul, map_inv, hα, mul_inv_rev, inv_inv]
  obtain ⟨n, hn⟩ := exists_pow_square_eq_of_odd_orderOf d (hOdd.of_dvd_nat (orderOf_dvd_natCard d))
  let b := d ^ n
  have hb : b * b = d := (pow_two b).symm.trans hn
  have hαb : α b = b⁻¹ := by
    dsimp only [b]
    rw [map_pow, hd, inv_pow]
  let c := b * α a
  have hc : α c = c := by
    change α (b * α a) = b * α a
    rw [map_mul, hαb, hα]
    calc
      b⁻¹ * a = b⁻¹ * (d * α a) := by simp [d, mul_assoc]
      _ = b * α a := by rw [← hb]; group
  have he : a = c * (α a)⁻¹ * c := by
    dsimp only [c]
    calc
      a = d * α a := by simp [d, mul_assoc]
      _ = (b * α a) * (α a)⁻¹ * (b * α a) := by rw [← hb]; group
  have hαe := congrArg α he
  rw [map_mul, map_mul, map_inv, hc, hα] at hαe
  exact hαe ▸ M.mul_mem (M.mul_mem (hFix c hc) (M.inv_mem ha)) (hFix c hc)

/-- The cosets of an invariant subgroup above the unique fixed coset still
have exactly one fixed coset. This is the quotient step in Müller's proof. -/
theorem unique_fixed_coset_of_le
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H W : Subgroup G) (hHW : H ≤ W) (hOdd : Odd H.index)
    (hH : ∀ a ∈ H, α a ∈ H) (hW : ∀ a ∈ W, α a ∈ W)
    (hFix : ∀ a, a⁻¹ * α a ∈ H → a ∈ H) :
    ∀ a, a⁻¹ * α a ∈ W → a ∈ W := by
  intro a ha
  let d : W := ⟨a⁻¹ * α a, ha⟩
  let H' := H.subgroupOf W
  let β := subgroupInvolutiveMulAut α hα W hW
  have hβ : Involutive β := fun x ↦ Subtype.ext (hα x.val)
  have hd : d * β d = 1 := by
    apply Subtype.ext
    change (a⁻¹ * α a) * α (a⁻¹ * α a) = 1
    rw [map_mul, map_inv, hα]
    group
  let f : W ⧸ H' → W ⧸ H' := Quotient.map (fun x ↦ d * β x) (by
    intro x y h
    apply QuotientGroup.leftRel_apply.mpr
    have h' := QuotientGroup.leftRel_apply.mp h
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul]
    exact hH _ h')
  have hf : Involutive f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      change (↑(d * β (d * β x)) : W ⧸ H') = x
      rw [map_mul, hβ, ← mul_assoc, hd, one_mul]
  have hCard : Odd (Nat.card (W ⧸ H')) :=
    hOdd.of_dvd_nat (Subgroup.relIndex_dvd_index_of_le hHW)
  obtain ⟨x, hx⟩ := exists_fixed_of_involutive_odd_natCard f hf hCard
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  change (↑(d * β x) : W ⧸ H') = x at hx
  have hx' := QuotientGroup.eq.mp hx.symm
  change (x : G)⁻¹ * ((a⁻¹ * α a) * α x) ∈ H at hx'
  have hax : (a * (x : G))⁻¹ * α (a * (x : G)) ∈ H := by
    rw [mul_inv_rev, map_mul]
    simpa only [mul_assoc] using hx'
  have hz : a * (x : G) ∈ W := hHW (hFix _ hax)
  simpa using W.mul_mem hz (W.inv_mem x.property)

private theorem exists_invariant_sylow_two
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 2)]
    (α : MulAut G) (hα : Involutive α) :
    ∃ P : Sylow 2 G, ∀ x ∈ P, α x ∈ P := by
  let f : Sylow 2 G → Sylow 2 G := fun P ↦ α • P
  have he : α * α = 1 := by
    ext x
    exact hα x
  have hf : Involutive f := by
    intro P
    change α • (α • P) = P
    rw [← mul_smul, he, one_smul]
  have hOdd : Odd (Nat.card (Sylow 2 G)) := by
    apply Nat.not_even_iff_odd.mp
    simpa only [even_iff_two_dvd] using (not_dvd_card_sylow 2 G)
  obtain ⟨P, hP⟩ := exists_fixed_of_involutive_odd_natCard f hf hOdd
  refine ⟨P, fun x hx ↦ ?_⟩
  have hm := Subgroup.smul_mem_pointwise_smul x α (P : Subgroup G) hx
  change α x ∈ (α • P : Sylow 2 G) at hm
  exact hP ▸ hm

-- Source: https://arxiv.org/abs/1502.07336 (Müller, Lemma 3.6)
/-- If a proper inclusion in a minimal counterexample has no involution
outside the stabilizer, the Sylow argument gives a nontrivial invariant
normal subgroup inside the stabilizer. -/
private theorem exists_normal_subgroup_of_no_involution_outside
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H M : Subgroup G) (hHM : H < M) (hEven : 2 ∣ Nat.card G) (hOdd : Odd H.index)
    (hH : ∀ a ∈ H, α a ∈ H)
    (hGen : ∀ B : Subgroup G, B ≤ M → B ⊔ B.map α.toMonoidHom ≠ ⊤ → B ≤ H)
    (hInv : ∀ a ∈ M, a ^ 2 = 1 → a ∈ H) :
    ∃ Q : Subgroup G, Q.Normal ∧ Q ≠ ⊥ ∧ Q ≤ H ∧ ∀ a ∈ Q, α a ∈ Q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β := subgroupInvolutiveMulAut α hα H hH
  have hβ : Involutive β := fun x ↦ Subtype.ext (hα x.val)
  obtain ⟨P, hP⟩ := exists_invariant_sylow_two β hβ
  let S := (P : Subgroup H).map H.subtype
  let T : Set G := {x | x ∈ S ∧ x ^ 2 = 1}
  let Q := Subgroup.closure T
  have hSH : S ≤ H := Subgroup.map_subtype_le _
  have hQS : Q ≤ S := (Subgroup.closure_le S).mpr fun _ hx ↦ hx.1
  have hQH : Q ≤ H := hQS.trans hSH
  have hPS : IsPGroup 2 S := P.isPGroup'.map H.subtype
  have hαT : ∀ x ∈ T, α x ∈ T := by
    rintro x ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨⟨β y, hP y hy, rfl⟩, ?_⟩
    rw [← map_pow, hx, map_one]
  have hαQ : ∀ x ∈ Q, α x ∈ Q := by
    intro x hx
    have hle : Q ≤ Q.comap α.toMonoidHom :=
      (Subgroup.closure_le (Q.comap α.toMonoidHom)).mpr fun z hz ↦ Subgroup.subset_closure (hαT z hz)
    exact hle hx
  have hHN : 2 ∣ Nat.card H := by
    have h := H.index_mul_card
    rw [← h] at hEven
    exact (Nat.prime_two.dvd_mul.mp hEven).resolve_left (by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hOdd)
  have hPQ : 2 ∣ Nat.card P := P.dvd_card_of_dvd_card hHN
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 hPQ
  have hzpow : z ^ 2 = 1 := by
    have he := pow_orderOf_eq_one z
    rwa [hz] at he
  let zG : G := z.val.val
  have hzT : zG ∈ T := by
    refine ⟨⟨z.val, z.property, rfl⟩, ?_⟩
    exact congrArg (fun x : P ↦ x.val.val) hzpow
  have hzQ : Q ≠ ⊥ := by
    intro h
    have hz' : zG = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.subset_closure hzT)
    have hz1 : z = 1 := Subtype.ext (Subtype.ext hz')
    rw [hz1, orderOf_one] at hz
    omega
  let N := Subgroup.normalizer T
  have hConj (m : G) (hm : m ∈ M) : ∃ v : H, (v : G) * m ∈ N := by
    let c : MulAut G := MulAut.conj m
    let B := Q.map c.toMonoidHom
    have hBH : B ≤ H := by
      change (Subgroup.closure T).map c.toMonoidHom ≤ H
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      have hca : c a = m * a * m⁻¹ := rfl
      apply hInv
      · change c a ∈ M
        rw [hca]
        exact M.mul_mem (M.mul_mem hm (hHM.le (hSH ha.1))) (M.inv_mem hm)
      · change (c a) ^ 2 = 1
        rw [← map_pow, ha.2, map_one]
    have hPB : IsPGroup 2 (B.subgroupOf H) := ((hPS.to_le hQS).map c.toMonoidHom).comap_subtype
    obtain ⟨P', hP'⟩ := hPB.exists_le_sylow
    obtain ⟨v, hv⟩ := MulAction.exists_smul_eq H P' P
    refine ⟨v, Subgroup.mem_normalizer_fintype ?_⟩
    intro a ha
    have hA : c a ∈ B := ⟨a, Subgroup.subset_closure ha, rfl⟩
    let a' : H := ⟨c a, hBH hA⟩
    have ha' : a' ∈ (P' : Subgroup H) := hP' hA
    have h := Subgroup.smul_mem_pointwise_smul a' (MulAut.conj v : MulAut H)
      (P' : Subgroup H) ha'
    rw [← Sylow.coe_subgroup_smul, hv] at h
    have hEq : (((MulAut.conj v) a' : H) : G) = ((v : G) * m) * a * ((v : G) * m)⁻¹ := by
      change (v : G) * (m * a * m⁻¹) * (v : G)⁻¹ = _
      group
    refine ⟨⟨(MulAut.conj v) a', h, hEq⟩, ?_⟩
    change ((MulAut.conj ((v : G) * m)) a) ^ 2 = 1
    rw [← map_pow, ha.2, map_one]
  let D := M ⊓ N
  have hD : ¬ D ≤ H := by
    intro h
    apply hHM.not_ge
    intro m hm
    obtain ⟨v, hv⟩ := hConj m hm
    have hvm : (v : G) * m ∈ D := ⟨M.mul_mem (hHM.le v.property) hm, hv⟩
    simpa using H.mul_mem (H.inv_mem v.property) (h hvm)
  have hαN : ∀ a ∈ N, α a ∈ N := by
    intro a ha
    apply Subgroup.mem_normalizer_fintype
    intro b hb
    have hb' := (Subgroup.mem_set_normalizer_iff.mp ha (α b)).mp (hαT b hb)
    have h := hαT _ hb'
    rw [map_mul, map_mul, map_inv, hα] at h
    exact h
  have hGen' : D ⊔ D.map α.toMonoidHom = ⊤ := by
    by_contra h
    exact hD (hGen D inf_le_left h)
  have hN : N = ⊤ := top_le_iff.mp (hGen' ▸ sup_le inf_le_right (by
    rintro x ⟨a, ha, rfl⟩
    exact hαN a ha.2))
  have hNormal : Q.Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_le_iff.mp (hN ▸ Subgroup.normalizer_le_normalizer_closure T))
  exact ⟨Q, hNormal, hzQ, hQH, hαQ⟩

/-- Two involutions exchanged by the automorphism give a cyclic subgroup
on which the involution acts by inversion. -/
private theorem mapsTo_subgroup_of_two_involutions
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H M : Subgroup G) (hHM : H ≤ M) (hOdd : Odd H.index)
    (hH : ∀ a ∈ H, α a ∈ H) {a : G} (ha : a ^ 2 = 1)
    (hGen : Subgroup.zpowers a ⊔ (Subgroup.zpowers a).map α.toMonoidHom = ⊤) :
    ∀ x ∈ M, α x ∈ M := by
  let b := α a
  have hb : b ^ 2 = 1 := by
    rw [← map_pow, ha, map_one]
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hb)
  let c := a * b
  let C := Subgroup.zpowers c
  let A := Subgroup.zpowers a
  have hαc : α c = c⁻¹ := by
    dsimp only [c]
    rw [map_mul, show α b = a from hα a, mul_inv_rev, ha', hb']
  have hconj : MulAut.conj a c = c⁻¹ := by
    change a * (a * b) * a⁻¹ = (a * b)⁻¹
    calc
      a * (a * b) * a⁻¹ = (a * a) * (b * a⁻¹) := by group
      _ = (a * b)⁻¹ := by rw [← pow_two, ha, one_mul, mul_inv_rev, hb']
  have hAn : A ≤ Subgroup.normalizer (C : Set G) := by
    apply Subgroup.zpowers_le.mpr
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [show C = Subgroup.zpowers c from rfl, MonoidHom.map_zpowers]
    change Subgroup.zpowers ((MulAut.conj a) c) = Subgroup.zpowers c
    rw [hconj, Subgroup.zpowers_inv]
  have hCA : C ⊔ A = ⊤ := by
    apply top_le_iff.mp
    rw [← hGen, MonoidHom.map_zpowers]
    refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
    have h1 : a ∈ C ⊔ A := (le_sup_right : A ≤ C ⊔ A) (Subgroup.mem_zpowers a)
    have h2 : c ∈ C ⊔ A := (le_sup_left : C ≤ C ⊔ A) (Subgroup.mem_zpowers c)
    simpa [c] using (C ⊔ A).mul_mem ((C ⊔ A).inv_mem h1) h2
  have hNormal : C.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    exact top_le_iff.mp (hCA ▸ sup_le Subgroup.le_normalizer hAn)
  let : C.Normal := hNormal
  have hIndex : C.index ∣ 2 := by
    calc
      C.index = C.relIndex (C ⊔ A) := by rw [hCA, Subgroup.relIndex_top_right]
      _ = C.relIndex A := Subgroup.relIndex_sup_left A C
      _ ∣ Nat.card A := (C.subgroupOf A).index_dvd_card
      _ ∣ 2 := by
        change Nat.card (Subgroup.zpowers a) ∣ 2
        rw [Nat.card_zpowers]
        exact orderOf_dvd_of_pow_eq_one ha
  have hCH : C ⊔ H = ⊤ := by
    apply Subgroup.index_eq_one.mp
    have hD : (C ⊔ H).index ∣ 2 := (Subgroup.index_dvd_of_le le_sup_left).trans hIndex
    have hD' : Odd (C ⊔ H).index := hOdd.of_dvd_nat (Subgroup.index_dvd_of_le le_sup_right)
    rcases (Nat.dvd_prime Nat.prime_two).mp hD with h | h
    · exact h
    · rw [h, Nat.odd_iff] at hD'
      exact (by decide : ¬ (2 % 2 = 1)) hD' |>.elim
  have hInversion (x : G) (hx : x ∈ C) : α x = x⁻¹ := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [map_zpow, hαc, inv_zpow]
  intro x hx
  have hmem : x ∈ (C : Set G) * (H : Set G) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left C H Subgroup.le_normalizer_of_normal, hCH]
    exact Subgroup.mem_top x
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hmem
  have hyM : y ∈ M := by
    simpa using M.mul_mem hx (M.inv_mem (hHM hz))
  rw [map_mul, hInversion y hy]
  exact M.mul_mem (M.inv_mem hyM) (hHM (hH z hz))

private theorem odd_index_of_unique_fixed_coset
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H : Subgroup G) (hH : ∀ x ∈ H, α x ∈ H)
    (hFix : ∀ x, x⁻¹ * α x ∈ H → x ∈ H) : Odd H.index := by
  classical
  let Ω := G ⧸ H
  let := Fintype.ofFinite Ω
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s : Function.End Ω := Quotient.map α (by
    intro x y h
    apply QuotientGroup.leftRel_apply.mpr
    rw [← map_inv, ← map_mul]
    exact hH _ (QuotientGroup.leftRel_apply.mp h))
  have hs (x : G) : s (QuotientGroup.mk x) = QuotientGroup.mk (α x) := rfl
  have hInv : Involutive s := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hs, hs, hα]
  let o : s.fixedPoints := ⟨QuotientGroup.mk (1 : G), by
    change s (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G)
    rw [hs, map_one]⟩
  let : Unique s.fixedPoints := ⟨⟨o⟩, fun x ↦ Subtype.ext (by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.val
    have h : QuotientGroup.mk (α a) = (QuotientGroup.mk a : Ω) := by
      rw [← hs, ha]
      exact x.property
    have hmem := hFix a (QuotientGroup.eq.mp h.symm)
    rw [← ha]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hmem))⟩
  have hMod := Equiv.Perm.card_fixedPoints_modEq (n := 1) (show s ^ 2 ^ 1 = 1 from funext hInv)
  have hOne : Fintype.card s.fixedPoints = 1 := Fintype.card_unique
  rw [hOne] at hMod
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.odd_iff]
  exact hMod

/-- The finite-group criterion phrased using cosets of the distinguished
point stabilizer. -/
private def MullerCosetCriterionFor (G : Type*) [Group G] : Prop :=
  ∀ (α : MulAut G), Involutive α → ∀ H : Subgroup G, Odd H.index →
    (∀ a ∈ H, α a ∈ H) → (∀ a, a⁻¹ * α a ∈ H → a ∈ H) →
    ∀ M : Subgroup G, H ≤ M → ∀ a ∈ M, α a ∈ M

private theorem natCard_lt_of_subgroup_ne_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H ≠ ⊤) : Nat.card H < Nat.card G := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective (↑) Subtype.coe_injective
  intro h
  apply hH
  exact top_le_iff.mp fun a _ ↦ by
    obtain ⟨x, rfl⟩ := h a
    exact x.property

private theorem muller_of_quotient
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H M N : Subgroup G) [N.Normal]
    (hN : N ≤ H) (hαN : ∀ a ∈ N, α a ∈ N)
    (hOdd : Odd H.index) (hH : ∀ a ∈ H, α a ∈ H)
    (hFix : ∀ a, a⁻¹ * α a ∈ H → a ∈ H) (hHM : H ≤ M)
    (hq : MullerCosetCriterionFor (G ⧸ N)) :
    ∀ a ∈ M, α a ∈ M := by
  let j := QuotientGroup.mk' N
  let β := QuotientGroup.congr N N α (subgroup_map_eq_of_mapsTo_involutive α hα N hαN)
  have hβ (x : G) : β (j x) = j (α x) := QuotientGroup.congr_mk' N N α _ x
  have hji : Surjective j := QuotientGroup.mk_surjective
  have hInv : Involutive β := by
    intro x
    obtain ⟨a, rfl⟩ := hji x
    rw [hβ, hβ, hα]
  have hPre (D : Subgroup G) (hD : N ≤ D) : (D.map j).comap j = D := by
    rw [Subgroup.comap_map_eq, show j.ker = N from QuotientGroup.ker_mk' N, sup_of_le_left hD]
  have hOdd' : Odd (H.map j).index := by
    rw [← Subgroup.index_comap_of_surjective (H.map j) hji, hPre H hN]
    exact hOdd
  have hH' : ∀ a ∈ H.map j, β a ∈ H.map j := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hβ]
    exact ⟨α a, hH a ha, rfl⟩
  have hFix' : ∀ a, a⁻¹ * β a ∈ H.map j → a ∈ H.map j := by
    intro x hx
    obtain ⟨a, rfl⟩ := hji x
    rw [hβ, ← map_inv, ← map_mul] at hx
    have he : a⁻¹ * α a ∈ (H.map j).comap j := hx
    rw [hPre H hN] at he
    exact ⟨a, hFix a he, rfl⟩
  intro a ha
  have h := hq β hInv (H.map j) hOdd' hH' hFix' (M.map j) (Subgroup.map_mono hHM)
    (j a) ⟨a, ha, rfl⟩
  rw [hβ] at h
  have h' : α a ∈ (M.map j).comap j := h
  rwa [hPre M (hN.trans hHM)] at h'

-- Source: https://arxiv.org/abs/1502.07336 (Müller, Proposition 1.6)
/-- The fixed-coset formulation permits induction on the group order and
the stabilizer index. -/
private theorem muller_coset_induction_step
    {G : Type u} [Group G] [Finite G] (α : MulAut G) (hα : Involutive α)
    (H : Subgroup G) (hOdd : Odd H.index) (hH : ∀ a ∈ H, α a ∈ H)
    (hFix : ∀ a, a⁻¹ * α a ∈ H → a ∈ H)
    (hGroup : ∀ {K : Type u} [Group K] [Finite K], Nat.card K < Nat.card G →
      MullerCosetCriterionFor K)
    (hIndex : ∀ W : Subgroup G, W.index < H.index → Odd W.index →
      (∀ a ∈ W, α a ∈ W) → (∀ a, a⁻¹ * α a ∈ W → a ∈ W) →
      ∀ M : Subgroup G, W ≤ M → ∀ a ∈ M, α a ∈ M)
    (M : Subgroup G) (hHM : H ≤ M) : ∀ a ∈ M, α a ∈ M := by
  classical
  by_contra! hBad
  obtain ⟨a, ha, han⟩ := hBad
  have hProper : H < M := lt_of_le_of_ne hHM (by
    intro h
    apply han
    exact h ▸ hH a (h.symm ▸ ha))
  let M' := M.map α.toMonoidHom
  let W := M ⊓ M'
  have hHW : H ≤ W := by
    intro x hx
    exact ⟨hHM hx, ⟨α x, hHM (hH x hx), hα x⟩⟩
  have hW : ∀ x ∈ W, α x ∈ W := by
    rintro x ⟨hx, hw⟩
    obtain ⟨y, hy, he⟩ := hw
    change α y = x at he
    have hxy : α x = y := by rw [← he, hα]
    exact ⟨hxy.symm ▸ hy, ⟨x, hx, rfl⟩⟩
  have hWH : W = H := by
    by_contra hne
    have hlt : H < W := lt_of_le_of_ne hHW (Ne.symm hne)
    have hOddW := hOdd.of_dvd_nat (Subgroup.index_dvd_of_le hHW)
    have hFixW := unique_fixed_coset_of_le α hα H W hHW hOdd hH hW hFix
    exact han (hIndex W (Subgroup.index_strictAnti hlt) hOddW hW hFixW M inf_le_left a ha)
  have hGen (B : Subgroup G) (hBM : B ≤ M)
      (hLt : B ⊔ B.map α.toMonoidHom ≠ ⊤) : B ≤ H := by
    let L := B ⊔ B.map α.toMonoidHom
    have hL : ∀ x ∈ L, α x ∈ L := by
      have hα₂ : α.toMonoidHom.comp α.toMonoidHom = MonoidHom.id G := MonoidHom.ext hα
      have hm : L.map α.toMonoidHom = L := by
        dsimp only [L]
        rw [Subgroup.map_sup, Subgroup.map_map, hα₂, Subgroup.map_id, sup_comm]
      exact fun x hx ↦ hm ▸ ⟨x, hx, rfl⟩
    let β := subgroupInvolutiveMulAut α hα L hL
    have hβ : Involutive β := fun x ↦ Subtype.ext (hα x.val)
    let H' := H.subgroupOf L
    let M₁ := M.subgroupOf L
    have hFix' : ∀ x : L, x⁻¹ * β x ∈ H' → x ∈ H' :=
      fun x hx ↦ hFix x hx
    have hH' : ∀ x ∈ H', β x ∈ H' := fun x hx ↦ hH x hx
    have hOdd' : Odd H'.index := odd_index_of_unique_fixed_coset β hβ H' hH' hFix'
    have hHM' : H' ≤ M₁ := fun _ hx ↦ hHM hx
    have hM₁ := hGroup (natCard_lt_of_subgroup_ne_top hLt) β hβ H' hOdd' hH' hFix' M₁ hHM'
    intro x hx
    let xL : L := ⟨x, (le_sup_left : B ≤ L) hx⟩
    have hxM : xL ∈ M₁ := hBM hx
    have hαxM : α x ∈ M := hM₁ xL hxM
    rw [← hWH]
    exact ⟨hBM hx, ⟨α x, hαxM, hα x⟩⟩
  have hEven : 2 ∣ Nat.card G := by
    by_contra hn
    have ho : Odd (Nat.card G) := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    exact han (mapsTo_subgroup_of_odd_group_of_fixed_mem α hα ho M (fun x hx ↦
      hHM (hFix x (by rw [hx, inv_mul_cancel]; exact H.one_mem))) a ha)
  by_cases hInv : ∃ x ∈ M, x ∉ H ∧ x ^ 2 = 1
  · obtain ⟨x, hx, hxH, hx2⟩ := hInv
    have hTop : Subgroup.zpowers x ⊔ (Subgroup.zpowers x).map α.toMonoidHom = ⊤ := by
      by_contra h
      exact hxH (hGen _ (Subgroup.zpowers_le.mpr hx) h (Subgroup.mem_zpowers x))
    exact han (mapsTo_subgroup_of_two_involutions α hα H M hHM hOdd hH hx2 hTop a ha)
  · have hInv' : ∀ x ∈ M, x ^ 2 = 1 → x ∈ H :=
      fun x hx he ↦ not_not.mp fun hn ↦ hInv ⟨x, hx, hn, he⟩
    obtain ⟨N, hNorm, hN, hNH, hαN⟩ :=
      exists_normal_subgroup_of_no_involution_outside α hα H M hProper hEven hOdd hH hGen hInv'
    let : N.Normal := hNorm
    have hLt : Nat.card (G ⧸ N) < Nat.card G := by
      rw [← Subgroup.index_eq_card]
      have hc : 1 < Nat.card N := by
        apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        refine ⟨Nat.card_pos.ne', ?_⟩
        intro he
        have hSub := (Nat.card_eq_one_iff_unique.mp he).1
        apply hN
        exact (Subgroup.eq_bot_iff_forall N).mpr fun x hx ↦
          congrArg Subtype.val (hSub.elim (⟨x, hx⟩ : N) 1)
      have hp : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
      have hm := N.index_mul_card
      exact hm ▸ lt_mul_of_one_lt_right hp hc
    exact han (muller_of_quotient α hα H M N hNH hαN hOdd hH hFix hHM (hGroup hLt) a ha)

private theorem muller_coset_criterion {G : Type u} [Group G] [Finite G] :
    MullerCosetCriterionFor G := by
  let P (n : ℕ) := ∀ (K : Type u) [Group K] [Finite K], Nat.card K = n → MullerCosetCriterionFor K
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ _ hn α hα
      let Q (m : ℕ) := ∀ H : Subgroup K, H.index = m → Odd H.index →
        (∀ a ∈ H, α a ∈ H) → (∀ a, a⁻¹ * α a ∈ H → a ∈ H) →
        ∀ M : Subgroup K, H ≤ M → ∀ a ∈ M, α a ∈ M
      have hQ (m : ℕ) : Q m := by
        induction m using Nat.strong_induction_on with
        | h m ih' =>
          intro H hm hOdd hH hFix
          refine muller_coset_induction_step α hα H hOdd hH hFix ?_ ?_
          · intro L _ _ h
            exact ih _ (h.trans_eq hn) L rfl
          · intro W h
            exact ih' _ (h.trans_eq hm) W rfl
      intro H
      exact hQ H.index H rfl
  exact hP (Nat.card G) G rfl

-- Source: https://arxiv.org/abs/1502.07336 (Müller, Proposition 1.6)
/-- A compatible involution fixing one point of a finite transitive
permutation action preserves all subgroups above that point's stabilizer. -/
theorem muller_fixedPointCriterion : MullerFixedPointCriterion := by
  intro G Ω _ _ _ _ _ _ α s ω hα _ hCompat hω hUnique
  let H := MulAction.stabilizer G ω
  have hH : ∀ a ∈ H, α a ∈ H := by
    intro a ha
    change a • ω = ω at ha
    change α a • ω = ω
    simpa only [ha, hω] using (hCompat a ω).symm
  have hFix : ∀ a, a⁻¹ * α a ∈ H → a ∈ H := by
    intro a ha
    change (a⁻¹ * α a) • ω = ω at ha
    have he : α a • ω = a • ω := by
      have h := congrArg (a • ·) ha
      simpa only [smul_smul, mul_inv_cancel_left] using h
    change a • ω = ω
    exact hUnique _ (by rw [hCompat, hω, he])
  exact muller_coset_criterion α hα H (odd_index_of_unique_fixed_coset α hα H hH hFix) hH hFix

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set Polynomial
open scoped Polynomial BigOperators

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/Polynomial/Derivative.lean#L362
private theorem coeff_mul_derivative_top (P Q : ℂ[X]) :
    (P * Q.derivative).coeff (P.natDegree + Q.natDegree - 1) =
      P.leadingCoeff * Q.leadingCoeff * Q.natDegree := by
  rcases hQ : Q.natDegree with _ | n
  · simp [derivative_of_natDegree_zero hQ]
  · rw [Nat.add_succ_sub_one, coeff_mul_add_eq_of_natDegree_le le_rfl
      ((natDegree_derivative_le Q).trans_eq (by omega)), coeff_derivative, leadingCoeff,
      leadingCoeff, hQ, Nat.cast_add_one, mul_assoc]

private theorem natDegree_mul_derivative_le (P Q : ℂ[X]) :
    (P * Q.derivative).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
  by_cases h : Q.natDegree = 0
  · simp [derivative_of_natDegree_zero h]
  · have hp := natDegree_mul_le (p := P) (q := Q.derivative)
    have hq := natDegree_derivative_le Q
    omega

private theorem natDegree_wronskian_of_ne {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hd : P.natDegree ≠ Q.natDegree) :
    (P.derivative * Q - P * Q.derivative).natDegree = P.natDegree + Q.natDegree - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have h₁ := natDegree_mul_derivative_le Q P
    have h₂ := natDegree_mul_derivative_le P Q
    rw [mul_comm Q, add_comm Q.natDegree] at h₁
    exact (natDegree_sub_le _ _).trans (max_le h₁ h₂)
  · rw [coeff_sub, coeff_mul_derivative_top, mul_comm P.derivative, add_comm P.natDegree,
      coeff_mul_derivative_top]
    have he : Q.leadingCoeff * P.leadingCoeff * (P.natDegree : ℂ) -
        P.leadingCoeff * Q.leadingCoeff * (Q.natDegree : ℂ) =
        ((P.natDegree : ℂ) - Q.natDegree) * P.leadingCoeff * Q.leadingCoeff := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hd))
      (leadingCoeff_ne_zero.mpr hP)) (leadingCoeff_ne_zero.mpr hQ)

private theorem sphereWronskian_natDegree {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) :
    (sphereWronskian g).natDegree = RatFunc.ratDegree g +
      (sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty)).natDegree - 1 := by
  let P := g.num
  let Q := g.denom
  let d := max P.natDegree Q.natDegree
  let S := sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty)
  have hP : P ≠ 0 := sphereRatFunc_num_ne_zero hg
  have hQ : Q ≠ 0 := g.denom_ne_zero
  change (P.derivative * Q - P * Q.derivative).natDegree = d + S.natDegree - 1
  by_cases hlt : Q.natDegree < P.natDegree
  · have hS : S = Q := by
      have he : evalRatFuncSphere g OnePoint.infty = OnePoint.infty := if_pos hlt
      simp [S, he, sphereFiberPolynomial, Q]
    rw [natDegree_wronskian_of_ne hP hQ hlt.ne.symm, hS, show d = P.natDegree from max_eq_left hlt.le]
  · by_cases hEq : P.natDegree = Q.natDegree
    · let y := P.leadingCoeff / Q.leadingCoeff
      have hS : S = P - C y * Q := by
        have he : evalRatFuncSphere g OnePoint.infty = OnePoint.some y := by
          change (if Q.natDegree < P.natDegree then OnePoint.infty else
            if P.natDegree = Q.natDegree then OnePoint.some (P.leadingCoeff / Q.leadingCoeff)
            else OnePoint.some 0) = _
          rw [if_neg hlt, if_pos hEq]
        rw [show S = sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty) from rfl, he]
        rfl
      have hne : S ≠ 0 := sphereFiberPolynomial_ne_zero hg _
      have hDrop : S.natDegree < d :=
        (sphereFiberPolynomial_natDegree_lt_iff hg _).mpr rfl
      have hd : d = Q.natDegree := max_eq_right ((not_lt.mp hlt))
      have hNe : S.natDegree ≠ Q.natDegree := (hd ▸ hDrop).ne
      have hW := natDegree_wronskian_of_ne hne hQ hNe
      rw [hS, wronskian_sub_constant_multiple] at hW
      rw [hW, hd, add_comm Q.natDegree, ← hS]
    · have hS : S = P := by
        have he : evalRatFuncSphere g OnePoint.infty = OnePoint.some 0 := by
          change (if Q.natDegree < P.natDegree then OnePoint.infty else
            if P.natDegree = Q.natDegree then OnePoint.some (P.leadingCoeff / Q.leadingCoeff)
            else OnePoint.some 0) = _
          rw [if_neg hlt, if_neg hEq]
        simp [S, he, sphereFiberPolynomial, P]
      rw [natDegree_wronskian_of_ne hP hQ hEq, hS, show d = Q.natDegree from max_eq_right (not_lt.mp hlt),
        add_comm]

private theorem finsum_onePoint_eq_natDegree_add {p : ℂ[X]} {f : OnePoint ℂ → ℕ}
    (hf : ∀ x : ℂ, f (OnePoint.some x) = p.rootMultiplicity x) :
    ∑ᶠ z, f z = p.natDegree + f OnePoint.infty := by
  classical
  let e : ℂ ↪ OnePoint ℂ := ⟨OnePoint.some, OnePoint.coe_injective⟩
  let s := p.roots.toFinset.map e
  have hS : OnePoint.infty ∉ s := by
    simp [s, e, OnePoint.coe_ne_infty]
  have hSupport : Function.support f ⊆ (↑(insert OnePoint.infty s) : Set (OnePoint ℂ)) := by
    intro z hz
    cases z with
    | infty => simp
    | coe x =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_map.mpr
      refine ⟨x, Multiset.mem_toFinset.mpr ?_, rfl⟩
      rw [← Multiset.count_pos, count_roots, ← hf]
      exact Nat.pos_of_ne_zero hz
  rw [finsum_eq_sum_of_support_subset f hSupport, Finset.sum_insert hS, add_comm]
  congr 1
  rw [show s = p.roots.toFinset.map e from rfl, Finset.sum_map]
  simp_rw [show ∀ x, f (e x) = p.rootMultiplicity x from hf, ← count_roots]
  rw [Multiset.toFinset_sum_count_eq, (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- The multiplicities in every spherical fiber sum to the rational degree. -/
theorem finsum_sphereLocalDegree_fiber {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (y : OnePoint ℂ) :
    (∑ᶠ z : OnePoint ℂ, (evalRatFuncSphere g ⁻¹' {y}).indicator (sphereLocalDegree g) z) =
      RatFunc.ratDegree g := by
  let p := sphereFiberPolynomial g y
  let f := (evalRatFuncSphere g ⁻¹' {y}).indicator (sphereLocalDegree g)
  have hOn (z : OnePoint ℂ) (h : evalRatFuncSphere g z = y) : f z = sphereLocalDegree g z :=
    Set.indicator_of_mem (show z ∈ evalRatFuncSphere g ⁻¹' {y} from h) _
  have hOff (z : OnePoint ℂ) (h : evalRatFuncSphere g z ≠ y) : f z = 0 :=
    Set.indicator_of_notMem (show z ∉ evalRatFuncSphere g ⁻¹' {y} from h) _
  have hFin (x : ℂ) : f (OnePoint.some x) = p.rootMultiplicity x := by
    by_cases h : evalRatFuncSphere g (OnePoint.some x) = y
    · rw [hOn _ h]
      change (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some x))).rootMultiplicity x = _
      rw [h]
    · rw [hOff _ h]
      exact (rootMultiplicity_eq_zero (fun hx ↦ h ((isRoot_sphereFiberPolynomial_iff g x y).mp hx))).symm
  change (∑ᶠ z, f z) = RatFunc.ratDegree g
  rw [finsum_onePoint_eq_natDegree_add hFin]
  have hLe := sphereFiberPolynomial_natDegree_le g y
  by_cases h : evalRatFuncSphere g OnePoint.infty = y
  · rw [hOn _ h]
    change p.natDegree + (RatFunc.ratDegree g -
      (sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty)).natDegree) = RatFunc.ratDegree g
    rw [h]
    exact Nat.add_sub_of_le hLe
  · have hn := mt (sphereFiberPolynomial_natDegree_lt_iff hg y).mp h
    rw [hOff _ h, add_zero]
    exact le_antisymm hLe (not_lt.mp hn)

/-- Riemann–Hurwitz for a nonconstant rational self-map of the sphere. -/
theorem finsum_sphereLocalDegree_sub_one {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) :
    (∑ᶠ z : OnePoint ℂ, (sphereLocalDegree g z - 1)) = 2 * RatFunc.ratDegree g - 2 := by
  rw [finsum_onePoint_eq_natDegree_add (sphereLocalDegree_some_sub_one hg), sphereWronskian_natDegree hg]
  let d := RatFunc.ratDegree g
  let n := (sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty)).natDegree
  have hn : n < d := (sphereFiberPolynomial_natDegree_lt_iff hg _).mpr rfl
  change d + n - 1 + (d - n - 1) = 2 * d - 2
  omega

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Filter Set Polynomial
open scoped Topology Polynomial BigOperators IntermediateField

theorem finite_sphereLocalDegree_ne_one {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) :
    {z | sphereLocalDegree g z ≠ 1}.Finite := by
  let W := sphereWronskian g
  refine ((W.finite_setOfPred_isRoot (sphereWronskian_ne_zero hg)).image
    OnePoint.some).insert OnePoint.infty |>.subset ?_
  intro z hz
  cases z with
  | infty => exact mem_insert _ _
  | coe x =>
    apply mem_insert_of_mem
    refine ⟨x, ?_, rfl⟩
    apply (rootMultiplicity_pos (sphereWronskian_ne_zero hg)).mp
    rw [← sphereLocalDegree_some_sub_one hg]
    exact Nat.sub_pos_of_lt (lt_of_le_of_ne (sphereLocalDegree_pos hg _) (Ne.symm hz))

/-- A fiber has at most the rational degree many points, and attains that
bound whenever all its local degrees are one. -/
theorem ncard_sphere_fiber_le {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g) (y : OnePoint ℂ) :
    ((evalRatFuncSphere g) ⁻¹' {y}).ncard ≤ RatFunc.ratDegree g := by
  classical
  let s := evalRatFuncSphere g ⁻¹' {y}
  have hs : s.Finite := evalRat_finite_fiber g.isCoprime_num_denom hg y
  have hd := finsum_sphereLocalDegree_fiber hg y
  rw [← finsum_mem_def] at hd
  change (∑ᶠ z ∈ s, sphereLocalDegree g z) = RatFunc.ratDegree g at hd
  rw [finsum_mem_eq_finite_toFinset_sum _ hs] at hd
  rw [ncard_eq_toFinset_card _ hs, ← hd, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun z _ ↦ sphereLocalDegree_pos hg z

theorem ncard_sphere_fiber_eq_of_regular {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (y : OnePoint ℂ) (hReg : ∀ z, evalRatFuncSphere g z = y → sphereLocalDegree g z = 1) :
    ((evalRatFuncSphere g) ⁻¹' {y}).ncard = RatFunc.ratDegree g := by
  classical
  let s := evalRatFuncSphere g ⁻¹' {y}
  have hs : s.Finite := evalRat_finite_fiber g.isCoprime_num_denom hg y
  have hd := finsum_sphereLocalDegree_fiber hg y
  rw [← finsum_mem_def] at hd
  change (∑ᶠ z ∈ s, sphereLocalDegree g z) = RatFunc.ratDegree g at hd
  rw [finsum_mem_eq_finite_toFinset_sum _ hs] at hd
  rw [ncard_eq_toFinset_card _ hs, ← hd, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  exact (hReg z (hs.mem_toFinset.mp hz)).symm

private theorem eventually_ratFunc_denom_eval₂_ne_zero (r : RatFunc ℂ) :
    ∀ᶠ z : ℂ in cofinite, r.denom.eval₂ (RingHom.id ℂ) z ≠ 0 :=
  (r.denom.finite_setOfPred_isRoot r.denom_ne_zero).compl_mem_cofinite

private theorem eventually_ratFunc_eval_inv (r : RatFunc ℂ) :
    ∀ᶠ z : ℂ in cofinite, RatFunc.eval (RingHom.id ℂ) z r⁻¹ =
      (RatFunc.eval (RingHom.id ℂ) z r)⁻¹ := by
  by_cases hr : r = 0
  · simp [hr]
  filter_upwards [eventually_ratFunc_denom_eval₂_ne_zero r,
    eventually_ratFunc_denom_eval₂_ne_zero r⁻¹] with z hz hz'
  have h : RatFunc.eval (RingHom.id ℂ) z r⁻¹ * RatFunc.eval (RingHom.id ℂ) z r = 1 := by
    rw [← RatFunc.eval_mul (RingHom.id ℂ) z hz' hz, inv_mul_cancel₀ hr, RatFunc.eval_one]
  have hn : RatFunc.eval (RingHom.id ℂ) z r ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact zero_ne_one h
  simpa only [one_div] using (eq_div_iff hn).mpr h

/-- A rational function in two generators is determined by their affine
evaluations outside a finite set. -/
private theorem exists_eventually_eval_of_mem_ratFunc_adjoin_pair {u g r : RatFunc ℂ}
    (hr : r ∈ ℂ⟮u, g⟯) :
    ∃ H : ℂ × ℂ → ℂ, ∀ᶠ z : ℂ in cofinite, RatFunc.eval (RingHom.id ℂ) z r =
      H (RatFunc.eval (RingHom.id ℂ) z u, RatFunc.eval (RingHom.id ℂ) z g) := by
  refine IntermediateField.adjoin_induction (F := ℂ)
    (p := fun a _ ↦ ∃ H : ℂ × ℂ → ℂ, ∀ᶠ z : ℂ in cofinite,
      RatFunc.eval (RingHom.id ℂ) z a =
        H (RatFunc.eval (RingHom.id ℂ) z u, RatFunc.eval (RingHom.id ℂ) z g))
    ?_ ?_ ?_ ?_ ?_ hr
  · intro a ha
    rcases mem_insert_iff.mp ha with he | he
    · subst a
      exact ⟨Prod.fst, Eventually.of_forall fun _ ↦ rfl⟩
    · rw [mem_singleton_iff] at he
      subst a
      exact ⟨Prod.snd, Eventually.of_forall fun _ ↦ rfl⟩
  · intro a
    refine ⟨fun _ ↦ a, Eventually.of_forall fun z ↦ ?_⟩
    rw [RatFunc.algebraMap_eq_C, RatFunc.eval_C, RingHom.id_apply]
  · rintro a b _ _ ⟨A, ha⟩ ⟨B, hb⟩
    refine ⟨fun v ↦ A v + B v, ?_⟩
    filter_upwards [ha, hb, eventually_ratFunc_denom_eval₂_ne_zero a,
      eventually_ratFunc_denom_eval₂_ne_zero b] with z hza hzb hda hdb
    rw [RatFunc.eval_add (RingHom.id ℂ) z hda hdb, hza, hzb]
  · rintro a _ ⟨A, ha⟩
    refine ⟨fun v ↦ (A v)⁻¹, ?_⟩
    filter_upwards [ha, eventually_ratFunc_eval_inv a] with z hza h
    rw [h, hza]
  · rintro a b _ _ ⟨A, ha⟩ ⟨B, hb⟩
    refine ⟨fun v ↦ A v * B v, ?_⟩
    filter_upwards [ha, hb, eventually_ratFunc_denom_eval₂_ne_zero a,
      eventually_ratFunc_denom_eval₂_ne_zero b] with z hza hzb hda hdb
    rw [RatFunc.eval_mul (RingHom.id ℂ) z hda hdb, hza, hzb]

/-- Primitivity implies that the pair of rational maps is injective outside
a finite subset of the sphere. -/
theorem exists_finite_injOn_evalRatFuncSphere_pair {u g : RatFunc ℂ}
    (hGen : ℂ⟮u, g⟯ = ⊤) :
    ∃ B : Set (OnePoint ℂ), B.Finite ∧
      InjOn (fun z ↦ (evalRatFuncSphere u z, evalRatFuncSphere g z)) Bᶜ := by
  have hX : RatFunc.X ∈ ℂ⟮u, g⟯ := hGen.symm ▸ IntermediateField.mem_top
  obtain ⟨H, hH⟩ := exists_eventually_eval_of_mem_ratFunc_adjoin_pair hX
  let Good := {z : ℂ | z = H (RatFunc.eval (RingHom.id ℂ) z u, RatFunc.eval (RingHom.id ℂ) z g) ∧
    u.denom.eval z ≠ 0 ∧ g.denom.eval z ≠ 0}
  have hGood : Good ∈ (cofinite : Filter ℂ) := by
    filter_upwards [hH, eventually_ratFunc_denom_eval₂_ne_zero u,
      eventually_ratFunc_denom_eval₂_ne_zero g] with z hz hu hg
    exact ⟨by simpa only [RatFunc.eval_X] using hz, hu, hg⟩
  let B := insert OnePoint.infty (OnePoint.some '' Goodᶜ)
  have hB : B.Finite := ((mem_cofinite.mp hGood).image OnePoint.some).insert _
  refine ⟨B, hB, ?_⟩
  intro x hx y hy hxy
  have hFin (v : OnePoint ℂ) (hv : v ∈ Bᶜ) : ∃ a : ℂ, v = OnePoint.some a ∧ a ∈ Good := by
    have hv' : v ≠ OnePoint.infty := fun h ↦ hv (h ▸ mem_insert _ _)
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hv'
    refine ⟨a, rfl, ?_⟩
    by_contra h
    exact hv (mem_insert_of_mem _ ⟨a, h, rfl⟩)
  obtain ⟨a, rfl, ha, hau, hag⟩ := hFin x hx
  obtain ⟨b, rfl, hb, hbu, hbg⟩ := hFin y hy
  have hEval (r : RatFunc ℂ) (z : ℂ) (hz : r.denom.eval z ≠ 0) :
      evalRatFuncSphere r (OnePoint.some z) = OnePoint.some (RatFunc.eval (RingHom.id ℂ) z r) := by
    change (if r.denom.eval z = 0 then OnePoint.infty else
      OnePoint.some (r.num.eval z / r.denom.eval z)) = _
    rw [if_neg hz]
    rfl
  apply congrArg OnePoint.some
  rw [ha, hb]
  congr 1
  exact Prod.ext
    (OnePoint.coe_injective (by
      simpa only [hEval u a hau, hEval u b hbu] using congrArg Prod.fst hxy))
    (OnePoint.coe_injective (by
      simpa only [hEval g a hag, hEval g b hbg] using congrArg Prod.snd hxy))

/-- Equal-degree primitive semiconjugacies cover the entire spherical fiber
product. Generic surjectivity follows by counting, and compactness fills
in the exceptional fibers. -/
theorem exists_preimage_pair_of_primitive_semiconj {u g f : RatFunc ℂ}
    (hg : 0 < RatFunc.ratDegree g) (hd : RatFunc.ratDegree f = RatFunc.ratDegree g)
    (hGen : ℂ⟮u, g⟯ = ⊤)
    (hSemi : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (a b : OnePoint ℂ) (hEq : evalRatFuncSphere f a = evalRatFuncSphere u b) :
    ∃ z, evalRatFuncSphere u z = a ∧ evalRatFuncSphere g z = b := by
  let U := evalRatFuncSphere u
  let G := evalRatFuncSphere g
  let F := evalRatFuncSphere f
  let pair := fun z ↦ (U z, G z)
  have hf : 0 < RatFunc.ratDegree f := hd.symm ▸ hg
  obtain ⟨B, hB, hi⟩ := exists_finite_injOn_evalRatFuncSphere_pair hGen
  let Bad := G '' (B ∪ {z | sphereLocalDegree g z ≠ 1})
  have hBad : Bad.Finite := (hB.union (finite_sphereLocalDegree_ne_one hg)).image G
  have hGeneric (v : OnePoint ℂ) (hv : v ∉ Bad) :
      ∀ w, F w = U v → (w, v) ∈ range pair := by
    let s := G ⁻¹' {v}
    let t := F ⁻¹' {U v}
    let e : s → t := fun z ↦ ⟨U z.val, ((hSemi z.val).symm.trans (congrArg U z.property))⟩
    have hs : s.Finite := evalRat_finite_fiber g.isCoprime_num_denom hg v
    have ht : t.Finite := evalRat_finite_fiber f.isCoprime_num_denom hf (U v)
    let := hs.to_subtype
    let := ht.to_subtype
    have hInj : Injective e := by
      intro z z' he
      have hA (x : s) : x.val ∈ Bᶜ := fun hx ↦
        hv ⟨x.val, Or.inl hx, x.property⟩
      exact Subtype.ext (hi (hA z) (hA z')
        (Prod.ext (congrArg Subtype.val he) (z.property.trans z'.property.symm)))
    have hLe : Nat.card t ≤ Nat.card s := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_sphere_fiber_eq_of_regular hg v (fun z hz ↦
        not_not.mp fun h ↦ hv ⟨z, Or.inr h, hz⟩), ← hd]
      exact ncard_sphere_fiber_le hf (U v)
    have hCard : Nat.card s = Nat.card t := le_antisymm (Nat.card_le_card_of_injective e hInj) hLe
    have hSurj := ((Nat.bijective_iff_injective_and_card e).mpr ⟨hInj, hCard⟩).2
    intro w hw
    obtain ⟨z, hz⟩ := hSurj ⟨w, hw⟩
    exact ⟨z.val, Prod.ext (congrArg Subtype.val hz) z.property⟩
  have hp : Continuous pair :=
    (continuous_evalRatFuncSphere u).prodMk
      (continuous_evalRatFuncSphere g)
  have hClosed : IsClosed (range pair) := (isCompact_range hp).isClosed
  have hmem : (a, b) ∈ range pair := by
    rw [← hClosed.closure_eq, mem_closure_iff]
    intro N hN hab
    obtain ⟨L, R, hL, hR, ha, hb, hSub⟩ := isOpen_prod_iff.mp hN a b hab
    let V := R ∩ U ⁻¹' (F '' L)
    have hV : IsOpen V := hR.inter
      ((isOpenMap_evalRat f.isCoprime_num_denom hf L hL).preimage (continuous_evalRatFuncSphere u))
    have hbV : b ∈ V := ⟨hb, ⟨a, ha, hEq⟩⟩
    obtain ⟨c, hc⟩ := OnePoint.denseRange_coe.exists_mem_open hV ⟨b, hbV⟩
    have hi' : (OnePoint.some ⁻¹' V : Set ℂ).Infinite :=
      infinite_of_mem_nhds c ((hV.preimage OnePoint.continuous_coe).mem_nhds hc)
    obtain ⟨x, hx, hxBad⟩ := hi'.exists_notMem_finite (hBad.preimage OnePoint.coe_injective.injOn)
    obtain ⟨w, hw, he⟩ := hx.2
    exact ⟨(w, OnePoint.some x), hSub ⟨hw, hx.1⟩, hGeneric _ hxBad w he⟩
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped BigOperators

/-- Euler characteristic of a sphere with finitely many orbifold weights. -/
def sphereOrbifoldEulerCharacteristic (ν : OnePoint ℂ → ℕ) : ℚ :=
  2 - ∑ᶠ z, (1 - (ν z : ℚ)⁻¹)

-- Source: https://arxiv.org/abs/1108.1900 (Pakovich, Proposition 3.2)
/-- The weighted Euler characteristic inequality, with equality exactly
when every point satisfies the covering identity. -/
theorem sphereOrbifoldEulerCharacteristic_le {g : RatFunc ℂ}
    (hg : 0 < RatFunc.ratDegree g) {ν μ : OnePoint ℂ → ℕ}
    (hν : ∀ z, 0 < ν z) (hμ : ∀ z, 0 < μ z)
    (hνFin : {z | ν z ≠ 1}.Finite) (hμFin : {z | μ z ≠ 1}.Finite)
    (hDiv : ∀ z, μ (evalRatFuncSphere g z) ∣ ν z * sphereLocalDegree g z) :
    sphereOrbifoldEulerCharacteristic ν ≤ RatFunc.ratDegree g * sphereOrbifoldEulerCharacteristic μ ∧
    (sphereOrbifoldEulerCharacteristic ν = RatFunc.ratDegree g * sphereOrbifoldEulerCharacteristic μ ↔
      ∀ z, μ (evalRatFuncSphere g z) = ν z * sphereLocalDegree g z) := by
  classical
  let G := evalRatFuncSphere g
  let e := sphereLocalDegree g
  let d := RatFunc.ratDegree g
  let A (z : OnePoint ℂ) : ℚ := 1 - (ν z : ℚ)⁻¹
  let B (w : OnePoint ℂ) : ℚ := 1 - (μ w : ℚ)⁻¹
  let E (z : OnePoint ℂ) : ℚ := e z - (1 : ℚ)
  let T (z : OnePoint ℂ) : ℚ := (e z : ℚ) * B (G z)
  have hEPos : ∀ z, 0 < e z := sphereLocalDegree_pos hg
  have hEF := finite_sphereLocalDegree_ne_one hg
  have hTF := hμFin.preimage' (fun w _ ↦ evalRat_finite_fiber g.isCoprime_num_denom hg w)
  have hAs : HasFiniteSupport A := hνFin.subset fun z hz ↦ by
    intro he
    exact hz (by simp [A, he])
  have hBs : HasFiniteSupport B := hμFin.subset fun z hz ↦ by
    intro he
    exact hz (by simp [B, he])
  have hEs : HasFiniteSupport E := hEF.subset fun z hz ↦ by
    intro he
    exact hz (by simp [E, e, he])
  have hTs : HasFiniteSupport T := hTF.subset fun z hz ↦ by
    intro he
    have he' : μ (G z) = 1 := he
    exact hz (by simp [T, B, he'])
  have hEr : (∑ᶠ z, E z) = 2 * (d : ℚ) - 2 := by
    let n (z : OnePoint ℂ) := e z - 1
    have hn : support n ⊆ (↑hEF.toFinset : Set (OnePoint ℂ)) := by
      intro z hz
      exact hEF.mem_toFinset.mpr (fun he ↦ hz (by simp [n, e, he]))
    have he : support E ⊆ (↑hEF.toFinset : Set (OnePoint ℂ)) := by
      intro z hz
      exact hEF.mem_toFinset.mpr (fun he ↦ hz (by simp [E, e, he]))
    have hD := finsum_sphereLocalDegree_sub_one hg
    change (∑ᶠ z, n z) = 2 * d - 2 at hD
    rw [finsum_eq_sum_of_support_subset n hn] at hD
    have hd : 2 ≤ 2 * d := by dsimp only [d]; omega
    rw [finsum_eq_sum_of_support_subset E he]
    calc
      (∑ z ∈ hEF.toFinset, E z) = ((∑ z ∈ hEF.toFinset, n z : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun z _ ↦
          (Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (hEPos z).ne')).symm
      _ = _ := by rw [hD, Nat.cast_sub hd]; push_cast; rfl
  have hTr : (∑ᶠ z, T z) = (d : ℚ) * ∑ᶠ w, B w := by
    have hTFin : support T ⊆ (↑hTF.toFinset : Set (OnePoint ℂ)) :=
      fun z hz ↦ hTF.mem_toFinset.mpr (fun h ↦ hz (by
        have he : μ (G z) = 1 := h
        simp [T, B, he]))
    have hBFin : support B ⊆ (↑hμFin.toFinset : Set (OnePoint ℂ)) :=
      fun z hz ↦ hμFin.mem_toFinset.mpr (fun he ↦ hz (by simp [B, he]))
    rw [finsum_eq_sum_of_support_subset T hTFin, finsum_eq_sum_of_support_subset B hBFin]
    rw [← Finset.sum_fiberwise_of_maps_to (g := G)
      (fun z hz ↦ hμFin.mem_toFinset.mpr (hTF.mem_toFinset.mp hz)) T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hFiber := evalRat_finite_fiber g.isCoprime_num_denom hg w
    have hEq : hTF.toFinset.filter (fun z ↦ G z = w) = hFiber.toFinset := by
      ext z
      rw [Finset.mem_filter, hTF.mem_toFinset, hFiber.mem_toFinset]
      change (μ (G z) ≠ 1 ∧ G z = w) ↔ G z = w
      exact ⟨And.right, fun he ↦ ⟨he.symm ▸ hμFin.mem_toFinset.mp hw, he⟩⟩
    rw [hEq]
    have hm := finsum_sphereLocalDegree_fiber hg w
    rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hFiber] at hm
    calc
      (∑ z ∈ hFiber.toFinset, T z) = ∑ z ∈ hFiber.toFinset, (e z : ℚ) * B w :=
        Finset.sum_congr rfl fun z hz ↦ by
          have he : G z = w := hFiber.mem_toFinset.mp hz
          simp only [T, he]
      _ = (d : ℚ) * B w := by rw [← Finset.sum_mul, ← Nat.cast_sum, hm]
  let D := fun z ↦ T z - E z
  have hDs : HasFiniteSupport D := hTs.sub hEs
  have hPoint (z : OnePoint ℂ) : D z ≤ A z ∧ (D z = A z ↔ μ (G z) = ν z * e z) := by
    have h1 : (0 : ℚ) < μ (G z) := by exact_mod_cast hμ (G z)
    have h2 : (0 : ℚ) < ν z := by exact_mod_cast hν z
    have he : D z = 1 - (e z : ℚ) / (μ (G z) : ℚ) := by
      dsimp only [D, E, T, B]
      rw [div_eq_mul_inv]
      ring
    have hle : μ (G z) ≤ ν z * e z := Nat.le_of_dvd (Nat.mul_pos (hν z) (hEPos z)) (hDiv z)
    constructor
    · rw [he]
      apply sub_le_sub_left
      rw [le_div_iff₀ h1, inv_mul_eq_div, div_le_iff₀ h2]
      exact_mod_cast (hle.trans_eq (mul_comm (ν z) (e z)))
    · rw [he]
      unfold A
      rw [sub_right_inj, div_eq_iff h1.ne', inv_mul_eq_div, eq_div_iff h2.ne']
      norm_cast
      rw [mul_comm]
      exact eq_comm
  let S := (support A) ∪ support D
  have hS : S.Finite := hAs.union hDs
  have hDA : (∑ᶠ z, D z) ≤ ∑ᶠ z, A z :=
    finsum_le_finsum' hDs hAs fun z ↦ (hPoint z).1
  have hEqIff : (∑ᶠ z, D z) = (∑ᶠ z, A z) ↔ ∀ z, D z = A z := by
    refine ⟨fun h z ↦ ?_, finsum_congr⟩
    by_cases hz : z ∈ S
    · have hSupA : support A ⊆ (↑hS.toFinset : Set (OnePoint ℂ)) :=
        fun a ha ↦ hS.mem_toFinset.mpr (Or.inl ha)
      have hSupD : support D ⊆ (↑hS.toFinset : Set (OnePoint ℂ)) :=
        fun a ha ↦ hS.mem_toFinset.mpr (Or.inr ha)
      rw [finsum_eq_sum_of_support_subset D hSupD, finsum_eq_sum_of_support_subset A hSupA] at h
      have h0 : ∑ a ∈ hS.toFinset, (A a - D a) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ ↦ sub_nonneg.mpr (hPoint a).1)).mp h0 z (hS.mem_toFinset.mpr hz))).symm
    · have hAn : A z = 0 := not_not.mp (fun h ↦ hz (Or.inl h))
      have hDn : D z = 0 := not_not.mp (fun h ↦ hz (Or.inr h))
      rw [hAn, hDn]
  have hDsum : (∑ᶠ z, D z) = (d : ℚ) * (∑ᶠ w, B w) - (2 * (d : ℚ) - 2) := by
    rw [show (∑ᶠ z, D z) = (∑ᶠ z, T z) - (∑ᶠ z, E z) from finsum_sub_distrib hTs hEs, hTr, hEr]
  unfold sphereOrbifoldEulerCharacteristic
  change 2 - (∑ᶠ z, A z) ≤ (d : ℚ) * (2 - ∑ᶠ w, B w) ∧
    (2 - (∑ᶠ z, A z) = (d : ℚ) * (2 - ∑ᶠ w, B w) ↔ ∀ z, μ (G z) = ν z * e z)
  refine ⟨by rw [hDsum] at hDA; linarith, ?_⟩
  refine ⟨fun h z ↦ (hPoint z).2.mp (hEqIff.mp ?_ z), fun h ↦ ?_⟩
  · rw [hDsum]
    linarith
  · have he := hEqIff.mpr fun z ↦ (hPoint z).2.mpr (h z)
    rw [hDsum] at he
    linarith

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Filter Set Polynomial SphereCoordinates
open scoped Topology Polynomial ENNReal

def sphereChartIndex : OnePoint ℂ → Bool
  | OnePoint.infty => true
  | OnePoint.some _ => false

theorem mem_sphereChartIndex_source (x : OnePoint ℂ) :
    x ∈ (chart (sphereChartIndex x)).source := by
  cases x with
  | infty => exact OnePoint.infty_ne_coe 0
  | coe x => exact OnePoint.coe_ne_infty x

private theorem rootMultiplicity_reflect_zero {P : ℂ[X]} {d : ℕ}
    (hP : P ≠ 0) (hd : P.natDegree ≤ d) :
    (P.reflect d).rootMultiplicity 0 = d - P.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_) (le_natTrailingDegree
    (reflect_eq_zero_iff.not.mpr hP) ?_)
  · rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  · intro i hi
    rw [coeff_reflect, revAt_le (hi.le.trans (Nat.sub_le _ _))]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Polynomial/Order.lean#L66
private theorem analyticOrderAt_eval_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (x : ℂ) :
    analyticOrderAt P.eval x = P.rootMultiplicity x := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP x
  refine (P.differentiable.analyticAt x).analyticOrderAt_eq_natCast.mpr
    ⟨Q.eval, Q.differentiable.analyticAt x, fun h ↦ hQ (dvd_iff_isRoot.mpr h), .of_forall fun z ↦ ?_⟩
  conv_lhs => rw [hPQ]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]

private theorem analyticOrderAt_eval_div_of_ne_zero {P Q : ℂ[X]} (hP : P ≠ 0)
    {z : ℂ} (hQ : Q.eval z ≠ 0) :
    analyticOrderAt (fun w ↦ P.eval w / Q.eval w) z = P.rootMultiplicity z := by
  have hInv : AnalyticAt ℂ (fun w ↦ (Q.eval w)⁻¹) z :=
    (Q.differentiable.analyticAt z).inv hQ
  simp only [div_eq_mul_inv]
  change analyticOrderAt (P.eval * fun w ↦ (Q.eval w)⁻¹) z = _
  rw [analyticOrderAt_mul (P.differentiable.analyticAt z) hInv,
    hInv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hQ), add_zero, analyticOrderAt_eval_of_ne_zero hP]

private theorem chartPolynomial_sub_C_mul (b : Bool) (d : ℕ) (P Q : ℂ[X]) (a : ℂ) :
    _root_.OMA.S_mo_116040.SphereCoordinates.chartPolynomial b d (P - C a * Q) =
      _root_.OMA.S_mo_116040.SphereCoordinates.chartPolynomial b d P - C a * _root_.OMA.S_mo_116040.SphereCoordinates.chartPolynomial b d Q := by
  cases b with
  | false => rfl
  | true =>
    change (P - C a * Q).reflect d = P.reflect d - C a * Q.reflect d
    ext n
    simp

theorem sphereLocalDegree_eq_analyticOrder {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (x : OnePoint ℂ) :
    let b := sphereChartIndex x
    let c := sphereChartIndex (evalRatFuncSphere g x)
    let z := (chart b) x
    let G := (chart c) ∘ evalRatFuncSphere g ∘ (chart b).symm
    analyticOrderAt (fun w ↦ G w - G z) z = sphereLocalDegree g x := by
  let P := g.num
  let Q := g.denom
  let d := RatFunc.ratDegree g
  let y := evalRatFuncSphere g x
  let b := sphereChartIndex x
  let c := sphereChartIndex y
  let z := (chart b) x
  let G := (chart c) ∘ evalRatFuncSphere g ∘ (chart b).symm
  let CP := _root_.OMA.S_mo_116040.SphereCoordinates.chartPolynomial b d
  let A := CP P
  let B := CP Q
  let S := sphereFiberPolynomial g y
  have hgS : S ≠ 0 := sphereFiberPolynomial_ne_zero hg y
  have hS : CP S ≠ 0 := by
    dsimp only [CP]
    cases b with
    | false => exact hgS
    | true => exact reflect_eq_zero_iff.not.mpr hgS
  have hMult : (CP S).rootMultiplicity z = sphereLocalDegree g x := by
    cases x with
    | coe x => rfl
    | infty =>
      change (S.reflect d).rootMultiplicity 0 = d - S.natDegree
      exact rootMultiplicity_reflect_zero hgS (sphereFiberPolynomial_natDegree_le g y)
  have hSrc : (chart b).symm z = x := (chart b).left_inv (mem_sphereChartIndex_source x)
  have hEval (w : ℂ) : evalRatFuncSphere g ((chart b).symm w) =
      _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue (A.eval w) (B.eval w) :=
    _root_.OMA.S_mo_116040.SphereCoordinates.evalRat_in_chart hg b w
  have hy : y = _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue (A.eval z) (B.eval z) := by
    change evalRatFuncSphere g x = _
    rw [← hSrc]
    exact hEval z
  have hyChart : y ∈ (chart c).source := mem_sphereChartIndex_source y
  have hAt : G z = (chart c) y := congrArg (chart c) (congrArg (evalRatFuncSphere g) hSrc)
  change analyticOrderAt (fun w ↦ G w - G z) z = (sphereLocalDegree g x : ℕ∞)
  cases hyVal : y with
  | infty =>
    have hc : c = true := by simp [c, hyVal, sphereChartIndex]
    have hTarget : _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue (A.eval z) (B.eval z) ∈ (chart true).source := by
      rwa [← hy, ← hc]
    have hDen : A.eval z ≠ 0 := (_root_.OMA.S_mo_116040.SphereCoordinates.sphereValue_mem_chart_true
      (_root_.OMA.S_mo_116040.SphereCoordinates.chartPolynomial_no_common_zero g.isCoprime_num_denom hg b z)).mp hTarget
    have hZ : G z = 0 := by rw [hAt, hc, hyVal]; exact invChart_infty
    have hEv : (fun w ↦ G w - G z) =ᶠ[𝓝 z] (fun w ↦ (CP S).eval w / A.eval w) := by
      filter_upwards [A.continuous.continuousAt.eventually_ne hDen] with w hw
      have hS' : CP S = B := by rw [show S = sphereFiberPolynomial g y from rfl, hyVal]; rfl
      rw [hZ, sub_zero, hS']
      change (chart c) (evalRatFuncSphere g ((chart b).symm w)) = _
      rw [hEval, hc, _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue_eq_chart_true_symm hw,
        (chart true).right_inv (by simp)]
    exact (analyticOrderAt_congr hEv).trans
      ((analyticOrderAt_eval_div_of_ne_zero hS hDen).trans (congrArg Nat.cast hMult))
  | coe a =>
    have hc : c = false := by simp [c, hyVal, sphereChartIndex]
    have hTarget : _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue (A.eval z) (B.eval z) ∈ (chart false).source := by
      rwa [← hy, ← hc]
    have hDen : B.eval z ≠ 0 := (_root_.OMA.S_mo_116040.SphereCoordinates.sphereValue_mem_chart_false _ _).mp hTarget
    have hZ : G z = a := by rw [hAt, hc, hyVal]; exact affineChart_coe a
    have hEv : (fun w ↦ G w - G z) =ᶠ[𝓝 z] (fun w ↦ (CP S).eval w / B.eval w) := by
      filter_upwards [B.continuous.continuousAt.eventually_ne hDen] with w hw
      have hS' : CP S = A - C a * B := by
        rw [show S = sphereFiberPolynomial g y from rfl, hyVal]
        exact chartPolynomial_sub_C_mul b d P Q a
      rw [hZ, hS', eval_sub, eval_mul, eval_C]
      change (chart c) (evalRatFuncSphere g ((chart b).symm w)) - a = _
      rw [hEval, hc, _root_.OMA.S_mo_116040.SphereCoordinates.sphereValue_eq_chart_false_symm hw,
        (chart false).right_inv (by simp)]
      field_simp
    exact (analyticOrderAt_congr hEv).trans
      ((analyticOrderAt_eval_div_of_ne_zero hS hDen).trans (congrArg Nat.cast hMult))

open Function Filter Set SphereCoordinates
open scoped Topology ENNReal

def sphereDegreeChart (x : OnePoint ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chart (sphereChartIndex x)

def sphereDegreeGerm (F : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) : ℂ → ℂ :=
  sphereDegreeChart (F x) ∘ F ∘ (sphereDegreeChart x).symm

theorem mem_sphereDegreeChart (x : OnePoint ℂ) : x ∈ (sphereDegreeChart x).source :=
  mem_sphereChartIndex_source x

theorem sphereDegreeGerm_center (F : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) :
    sphereDegreeGerm F x (sphereDegreeChart x x) = sphereDegreeChart (F x) (F x) := by
  change sphereDegreeChart (F x) (F ((sphereDegreeChart x).symm (sphereDegreeChart x x))) = _
  rw [(sphereDegreeChart x).left_inv (mem_sphereDegreeChart x)]

theorem analyticAt_sphereDegreeGerm {r : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r)
    (x : OnePoint ℂ) :
    AnalyticAt ℂ (sphereDegreeGerm (evalRatFuncSphere r) x) (sphereDegreeChart x x) := by
  apply analyticAt_evalRat_between_charts r.isCoprime_num_denom hr
  change evalRatFuncSphere r ((sphereDegreeChart x).symm (sphereDegreeChart x x)) ∈
    (sphereDegreeChart (evalRatFuncSphere r x)).source
  rw [(sphereDegreeChart x).left_inv (mem_sphereDegreeChart x)]
  exact mem_sphereDegreeChart _

theorem sphereDegreeGerm_comp (F G : OnePoint ℂ → OnePoint ℂ) (hG : Continuous G)
    (x : OnePoint ℂ) : sphereDegreeGerm (F ∘ G) x =ᶠ[𝓝 (sphereDegreeChart x x)]
      sphereDegreeGerm F (G x) ∘ sphereDegreeGerm G x := by
  let a := sphereDegreeChart x
  let b := sphereDegreeChart (G x)
  have hT : Tendsto (G ∘ a.symm) (𝓝 (a x)) (𝓝 (G x)) := by
    exact (hG.continuousAt (x := x)).tendsto.comp (a.tendsto_symm (mem_sphereDegreeChart x))
  filter_upwards [hT.eventually (b.open_source.mem_nhds (mem_sphereDegreeChart (G x)))] with w hw
  change sphereDegreeChart (F (G x)) (F (G (a.symm w))) =
    sphereDegreeChart (F (G x)) (F (b.symm (b (G (a.symm w)))))
  exact (congrArg (fun y ↦ sphereDegreeChart (F (G x)) (F y)) (b.left_inv hw)).symm

theorem sphereLocalDegree_of_chart_comp {r q : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hq : 0 < RatFunc.ratDegree q) (x : OnePoint ℂ) :
    analyticOrderAt
      (fun w ↦ sphereDegreeGerm (evalRatFuncSphere r ∘ evalRatFuncSphere q) x w -
        sphereDegreeGerm (evalRatFuncSphere r ∘ evalRatFuncSphere q) x (sphereDegreeChart x x))
      (sphereDegreeChart x x) =
    (sphereLocalDegree r (evalRatFuncSphere q x) * sphereLocalDegree q x : ℕ) := by
  let F := evalRatFuncSphere r
  let G := evalRatFuncSphere q
  let a := sphereDegreeChart x x
  let B := sphereDegreeGerm F (G x)
  let A := sphereDegreeGerm G x
  have hA := analyticAt_sphereDegreeGerm hq x
  have hB : AnalyticAt ℂ (B · - B (A a)) (A a) := by
    have h := analyticAt_sphereDegreeGerm hr (G x)
    change AnalyticAt ℂ B (sphereDegreeChart (G x) (G x)) at h
    rw [show A a = sphereDegreeChart (G x) (G x) from sphereDegreeGerm_center G x]
    exact h.sub analyticAt_const
  have hG : Continuous G := continuous_evalRat q.isCoprime_num_denom hq
  have hEq := sphereDegreeGerm_comp F G hG x
  have hCenter := hEq.eq_of_nhds
  calc
    _ = analyticOrderAt ((B · - B (A a)) ∘ A) a := by
      apply analyticOrderAt_congr
      filter_upwards [hEq] with w hw
      exact congrArg₂ Sub.sub hw hCenter
    _ = _ := by
      have hAOrder : analyticOrderAt (A · - A a) a = sphereLocalDegree q x :=
        sphereLocalDegree_eq_analyticOrder hq x
      have hBOrder : analyticOrderAt (B · - B (A a)) (A a) = sphereLocalDegree r (G x) := by
        rw [show A a = sphereDegreeChart (G x) (G x) from sphereDegreeGerm_center G x]
        exact sphereLocalDegree_eq_analyticOrder hr (G x)
      rw [hB.analyticOrderAt_comp hA, hAOrder, hBOrder, ENat.natCast_mul]

open Function Filter Set
open scoped Topology ENNReal

theorem exists_local_power_coordinate_of_order {f : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f a) (ho : analyticOrderAt (f · - f a) a = (n : ℕ∞)) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e a ∧ e a = 0 ∧ deriv e a ≠ 0 ∧
      ∀ᶠ w in 𝓝 a, f w = f a + (e w) ^ n := by
  have hnc : ¬ ∀ᶠ w in 𝓝 a, f w = f a := by
    intro h
    have ht : analyticOrderAt (f · - f a) a = ⊤ :=
      analyticOrderAt_eq_top.mpr (h.mono fun w hw ↦ sub_eq_zero.mpr hw)
    exact ENat.natCast_ne_top n (ho.symm.trans ht)
  obtain ⟨k, e, _, he, he0, he', hform⟩ := OMA.S_mo_116040.exists_local_power_coordinate hf hnc
  have heo : analyticOrderAt e a = 1 := by
    simpa [he0] using he.analyticOrderAt_sub_eq_one_of_deriv_ne_zero he'
  have hPow : analyticOrderAt (e ^ k) a = (k : ℕ∞) := by
    rw [analyticOrderAt_pow he, heo, nsmul_one]
  have hEq : (f · - f a) =ᶠ[𝓝 a] e ^ k := hform.mono fun w hw ↦ by simp [hw]
  have hkn : k = n := by exact_mod_cast hPow.symm.trans ((analyticOrderAt_congr hEq).symm.trans ho)
  exact ⟨e, he, he0, he', hkn ▸ hform⟩

private theorem exists_eventuallyEq_root_mul_of_pow {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hn : 0 < n) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ w in 𝓝 a, f w ^ n = g w ^ n) :
    ∃ ξ : ℂ, ξ ^ n = 1 ∧ (fun w ↦ f w) =ᶠ[𝓝 a] (fun w ↦ ξ * g w) := by
  let R := {ξ : ℂ // ξ ∈ Polynomial.nthRootsFinset n (1 : ℂ)}
  by_contra! hBad
  have hNe (ξ : R) : ∀ᶠ w in 𝓝[≠] a, f w ≠ (ξ : ℂ) * g w :=
    (hf.eventually_eq_or_eventually_ne (analyticAt_const.mul hg)).resolve_left
      (hBad ξ ((Polynomial.mem_nthRootsFinset hn 1).mp ξ.property))
  have hFalse : ∀ᶠ _w in 𝓝[≠] a, False := by
    filter_upwards [nhdsWithin_le_nhds h, eventually_all.mpr hNe] with w hw hwNe
    obtain ⟨ξ, hξ, he⟩ := OMA.S_mo_116040.exists_root_of_unity_mul hn hw
    exact hwNe ⟨ξ, (Polynomial.mem_nthRootsFinset hn 1).mpr hξ⟩ he
  exact hFalse.exists.choose_spec

/-- Two analytic coordinates of an injective germ satisfying a power equation
have coprime vanishing orders. -/
theorem coprime_analyticOrders_of_pow_eq {s t : ℂ → ℂ} {a : ℂ} {p q m n : ℕ}
    (hs : AnalyticAt ℂ s a) (ht : AnalyticAt ℂ t a) (hs0 : s a = 0) (ht0 : t a = 0)
    (hp : analyticOrderAt s a = (p : ℕ∞)) (hq : analyticOrderAt t a = (q : ℕ∞))
    (hp' : 0 < p) (hq' : 0 < q) (hn : 0 < n)
    (hEq : ∀ᶠ w in 𝓝 a, s w ^ m = t w ^ n)
    (hInj : ∃ V ∈ 𝓝 a, InjOn (fun w ↦ (s w, t w)) (V \ {a})) : Nat.Coprime p q := by
  obtain ⟨V, hV, hI⟩ := hInj
  obtain ⟨e, he, he0, he', hS⟩ := exists_local_power_coordinate_of_order hs (by simpa [hs0] using hp)
  let L := he.hasStrictDerivAt.localInverse _ _ _ he'
  have hLeft : ∀ᶠ w in 𝓝 a, L (e w) = w := he.hasStrictDerivAt.eventually_left_inverse he'
  have hRight : ∀ᶠ w in 𝓝 (0 : ℂ), e (L w) = w := by
    simpa only [he0] using he.hasStrictDerivAt.eventually_right_inverse he'
  have hL0 : L 0 = a := by simpa only [he0] using hLeft.self_of_nhds
  have hL : AnalyticAt ℂ L 0 := by simpa only [he0] using he.analyticAt_localInverse he'
  have hLT : Tendsto L (𝓝 0) (𝓝 a) := hL0 ▸ hL.continuousAt
  let T := t ∘ L
  have hT : AnalyticAt ℂ T 0 := (hL0.symm ▸ ht).comp hL
  have hT0 : T 0 = 0 := by simp [T, hL0, ht0]
  have hTord : analyticOrderAt T 0 = (q : ℕ∞) := by
    have hcomp : T ∘ e =ᶠ[𝓝 a] t := hLeft.mono fun w hw ↦ congrArg t hw
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := T) he he'
    rw [analyticOrderAt_congr hcomp, he0, hq] at h
    exact h.symm
  obtain ⟨r, hr, _, _, hR⟩ :=
    exists_local_power_coordinate_of_order hT (by simpa [hT0] using hTord)
  have hM : p * m = q * n := by
    have h := analyticOrderAt_congr (show s ^ m =ᶠ[𝓝 a] t ^ n from hEq)
    rw [analyticOrderAt_pow hs, analyticOrderAt_pow ht, hp, hq] at h
    have h' : ((m * p : ℕ) : ℕ∞) = ((n * q : ℕ) : ℕ∞) := by
      simpa only [nsmul_eq_mul, ENat.natCast_mul] using h
    exact_mod_cast (show ((p * m : ℕ) : ℕ∞) = ((q * n : ℕ) : ℕ∞) by
      simpa only [mul_comm] using h')
  have hS' : ∀ᶠ w in 𝓝 (0 : ℂ), s (L w) = w ^ p := by
    filter_upwards [hLT.eventually hS, hRight] with w hw hwe
    simpa only [hs0, zero_add, hwe] using hw
  have hPow : ∀ᶠ w in 𝓝 (0 : ℂ), r w ^ (q * n) = w ^ (q * n) := by
    filter_upwards [hLT.eventually hEq, hS', hR] with w hw hws hwr
    rw [hT0, zero_add] at hwr
    change t (L w) = r w ^ q at hwr
    rw [hws, hwr, ← pow_mul, ← pow_mul, hM] at hw
    exact hw.symm
  obtain ⟨ξ, _, hξ⟩ := exists_eventuallyEq_root_mul_of_pow (Nat.mul_pos hq' hn) hr analyticAt_id hPow
  by_contra hc
  let d := p.gcd q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp'
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ d
  have hζp := (hζ.pow_eq_one_iff_dvd p).mpr (Nat.gcd_dvd_left p q)
  have hζq := (hζ.pow_eq_one_iff_dvd q).mpr (Nat.gcd_dvd_right p q)
  have hζ0 : ζ ≠ 0 := fun h ↦ (zero_ne_one : (0 : ℂ) ≠ 1)
    (by simpa [h, zero_pow hd.ne'] using hζ.pow_eq_one)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (lt_of_le_of_ne hd fun h ↦ hc h.symm)
  have hZ : Tendsto (fun w : ℂ ↦ ζ * w) (𝓝 0) (𝓝 0) := by
    have hC : Continuous (fun w : ℂ ↦ ζ * w) := continuous_const.mul continuous_id
    simpa using hC.continuousAt (x := (0 : ℂ)) |>.tendsto
  have hT' : ∀ᶠ w in 𝓝 (0 : ℂ), t (L w) = (ξ * w) ^ q := by
    filter_upwards [hR, hξ] with w hwr hwξ
    rw [hT0, zero_add] at hwr
    simpa only [T, comp_apply, id_eq, hwξ] using hwr
  have hNear : ∀ᶠ w in 𝓝 (0 : ℂ), L w ∈ V ∧ e (L w) = w ∧
      s (L w) = w ^ p ∧ t (L w) = (ξ * w) ^ q :=
    (hLT.eventually hV).and (hRight.and (hS'.and hT'))
  have hFalse : ∀ᶠ _w in 𝓝[≠] (0 : ℂ), False := by
    filter_upwards [nhdsWithin_le_nhds hNear, nhdsWithin_le_nhds (hZ.eventually hNear),
      self_mem_nhdsWithin] with w hw hz hw0
    have ha (v : ℂ) (hv : v ≠ 0) (hv' : e (L v) = v) : L v ≠ a :=
      fun h ↦ hv (hv'.symm.trans (h ▸ he0))
    have hSame := hI (show L w ∈ V \ {a} from ⟨hw.1, ha w hw0 hw.2.1⟩)
      (show L (ζ * w) ∈ V \ {a} from ⟨hz.1, ha _ (mul_ne_zero hζ0 hw0) hz.2.1⟩) (by
        apply Prod.ext
        · change s (L w) = s (L (ζ * w))
          rw [hw.2.2.1, hz.2.2.1, mul_pow, hζp, one_mul]
        · change t (L w) = t (L (ζ * w))
          rw [hw.2.2.2, hz.2.2.2, mul_left_comm ξ ζ w, mul_pow ζ, hζq, one_mul])
    exact hζ1 (mul_right_cancel₀ hw0
      (hz.2.1.symm.trans ((congrArg e hSame).symm.trans (hw.2.1.trans (one_mul w).symm))))
  exact hFalse.exists.choose_spec

open Function Filter Set SphereCoordinates
open scoped Topology ENNReal IntermediateField

theorem sphereLocalDegree_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hf : 0 < RatFunc.ratDegree f)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (x : OnePoint ℂ) :
    sphereLocalDegree f (evalRatFuncSphere u x) * sphereLocalDegree u x =
      sphereLocalDegree u (evalRatFuncSphere g x) * sphereLocalDegree g x := by
  have he : evalRatFuncSphere u ∘ evalRatFuncSphere g =
      evalRatFuncSphere f ∘ evalRatFuncSphere u := funext h
  have he' := sphereLocalDegree_of_chart_comp hu hg x
  rw [he, sphereLocalDegree_of_chart_comp hf hu x] at he'
  exact_mod_cast he'

/-- In a primitive semiconjugacy the two local projection degrees are coprime. -/
theorem coprime_sphereLocalDegree_of_primitive_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hf : 0 < RatFunc.ratDegree f) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (x : OnePoint ℂ) : Nat.Coprime (sphereLocalDegree u x) (sphereLocalDegree g x) := by
  let U := evalRatFuncSphere u
  let G := evalRatFuncSphere g
  let F := evalRatFuncSphere f
  let E := sphereDegreeChart x
  let a := E x
  let S := sphereDegreeGerm U x
  let T := sphereDegreeGerm G x
  let A := sphereDegreeGerm F (U x)
  let B := sphereDegreeGerm U (G x)
  have hS : AnalyticAt ℂ S a := analyticAt_sphereDegreeGerm hu x
  have hT : AnalyticAt ℂ T a := analyticAt_sphereDegreeGerm hg x
  have hSA : S a = sphereDegreeChart (U x) (U x) := sphereDegreeGerm_center U x
  have hTA : T a = sphereDegreeChart (G x) (G x) := sphereDegreeGerm_center G x
  have hA : AnalyticAt ℂ A (S a) := hSA.symm ▸ analyticAt_sphereDegreeGerm hf (U x)
  have hB : AnalyticAt ℂ B (T a) := hTA.symm ▸ analyticAt_sphereDegreeGerm hu (G x)
  have hAO : analyticOrderAt (A · - A (S a)) (S a) = sphereLocalDegree f (U x) := by
    rw [hSA]
    exact sphereLocalDegree_eq_analyticOrder hf (U x)
  have hBO : analyticOrderAt (B · - B (T a)) (T a) = sphereLocalDegree u (G x) := by
    rw [hTA]
    exact sphereLocalDegree_eq_analyticOrder hu (G x)
  obtain ⟨e, he, he0, he', hE⟩ := exists_local_power_coordinate_of_order hA hAO
  obtain ⟨k, hk, hk0, hk', hK⟩ := exists_local_power_coordinate_of_order hB hBO
  have hcomp : A ∘ S =ᶠ[𝓝 a] B ∘ T := by
    have h1 := sphereDegreeGerm_comp F U (continuous_evalRat u.isCoprime_num_denom hu) x
    have h2 := sphereDegreeGerm_comp U G (continuous_evalRat g.isCoprime_num_denom hg) x
    rw [show U ∘ G = F ∘ U from funext h] at h2
    exact h1.symm.trans h2
  have hPower : ∀ᶠ w in 𝓝 a, e (S w) ^ sphereLocalDegree f (U x) =
      k (T w) ^ sphereLocalDegree u (G x) := by
    have hc : A (S a) = B (T a) := hcomp.eq_of_nhds
    filter_upwards [hcomp, hS.continuousAt.tendsto.eventually hE,
      hT.continuousAt.tendsto.eventually hK] with w hw hwe hwk
    change A (S w) = B (T w) at hw
    rw [hwe, hwk, hc] at hw
    exact add_left_cancel hw
  have hSO : analyticOrderAt (e ∘ S) a = sphereLocalDegree u x := by
    rw [he.analyticOrderAt_comp hS,
      show analyticOrderAt e (S a) = 1 by
        simpa [he0] using he.analyticOrderAt_sub_eq_one_of_deriv_ne_zero he', one_mul]
    exact sphereLocalDegree_eq_analyticOrder hu x
  have hTO : analyticOrderAt (k ∘ T) a = sphereLocalDegree g x := by
    rw [hk.analyticOrderAt_comp hT,
      show analyticOrderAt k (T a) = 1 by
        simpa [hk0] using hk.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hk', one_mul]
    exact sphereLocalDegree_eq_analyticOrder hg x
  apply coprime_analyticOrders_of_pow_eq (he.comp hS) (hk.comp hT) he0 hk0 hSO hTO
    (sphereLocalDegree_pos hu x) (sphereLocalDegree_pos hg x)
    (sphereLocalDegree_pos hu (G x)) hPower
  obtain ⟨Bad, hBad, hInj⟩ := exists_finite_injOn_evalRatFuncSphere_pair hGen
  let eInv := he.hasStrictDerivAt.localInverse _ _ _ he'
  let kInv := hk.hasStrictDerivAt.localInverse _ _ _ hk'
  have hEl : ∀ᶠ w in 𝓝 (S a), eInv (e w) = w := he.hasStrictDerivAt.eventually_left_inverse he'
  have hKl : ∀ᶠ w in 𝓝 (T a), kInv (k w) = w := hk.hasStrictDerivAt.eventually_left_inverse hk'
  have hEt : Tendsto E.symm (𝓝 a) (𝓝 x) := E.tendsto_symm (mem_sphereDegreeChart x)
  have hTarget (w : ℂ) : w ∈ E.target := by simp [E, sphereDegreeChart]
  have hUc : Continuous U := continuous_evalRat u.isCoprime_num_denom hu
  have hGc : Continuous G := continuous_evalRat g.isCoprime_num_denom hg
  let V := {w : ℂ | E.symm w ∈ (Bad \ {x})ᶜ ∧
    U (E.symm w) ∈ (sphereDegreeChart (U x)).source ∧
    G (E.symm w) ∈ (sphereDegreeChart (G x)).source ∧
    eInv (e (S w)) = S w ∧ kInv (k (T w)) = T w}
  refine ⟨V, ?_, ?_⟩
  · have hBadN : (Bad \ {x})ᶜ ∈ 𝓝 x :=
      ((hBad.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
    have hUN := ((hUc.continuousAt (x := x)).tendsto.comp hEt).eventually
      ((sphereDegreeChart (U x)).open_source.mem_nhds (mem_sphereDegreeChart (U x)))
    have hGN := ((hGc.continuousAt (x := x)).tendsto.comp hEt).eventually
      ((sphereDegreeChart (G x)).open_source.mem_nhds (mem_sphereDegreeChart (G x)))
    exact (hEt.eventually hBadN).and (hUN.and (hGN.and
      ((hS.continuousAt.tendsto.eventually hEl).and (hT.continuousAt.tendsto.eventually hKl))))
  · intro v hv w hw hEq
    have hOut (y : ℂ) (hy : y ∈ V \ {a}) : E.symm y ∈ Badᶜ := by
      intro hmem
      exact hy.1.1 ⟨hmem, fun heq ↦ hy.2
        ((E.right_inv (hTarget y)).symm.trans (congrArg E heq))⟩
    have hSv : S v = S w := hv.1.2.2.2.1.symm.trans
      ((congrArg eInv (congrArg Prod.fst hEq)).trans hw.1.2.2.2.1)
    have hTv : T v = T w := hv.1.2.2.2.2.symm.trans
      ((congrArg kInv (congrArg Prod.snd hEq)).trans hw.1.2.2.2.2)
    have hPair := hInj (hOut v hv) (hOut w hw) (Prod.ext
      ((sphereDegreeChart (U x)).injOn hv.1.2.1 hw.1.2.1 hSv)
      ((sphereDegreeChart (G x)).injOn hv.1.2.2.1 hw.1.2.2.1 hTv))
    exact E.symm.injOn (hTarget v) (hTarget w) hPair

open Function Set
open scoped IntermediateField

/-- The least common multiple of local degrees over each target point. -/
def sphereTargetWeight (u : RatFunc ℂ) (hu : 0 < RatFunc.ratDegree u) (y : OnePoint ℂ) : ℕ :=
  (evalRat_finite_fiber u.isCoprime_num_denom hu y).toFinset.lcm (sphereLocalDegree u)

theorem sphereTargetWeight_dvd_iff {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (y : OnePoint ℂ) (k : ℕ) :
    sphereTargetWeight u hu y ∣ k ↔ ∀ z, evalRatFuncSphere u z = y → sphereLocalDegree u z ∣ k := by
  rw [sphereTargetWeight, Finset.lcm_dvd_iff]
  exact forall_congr' fun z ↦
    imp_congr ((evalRat_finite_fiber u.isCoprime_num_denom hu y).mem_toFinset) Iff.rfl

theorem sphereLocalDegree_dvd_targetWeight {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (x : OnePoint ℂ) : sphereLocalDegree u x ∣ sphereTargetWeight u hu (evalRatFuncSphere u x) :=
  (sphereTargetWeight_dvd_iff hu _ _).mp dvd_rfl x rfl

theorem sphereTargetWeight_pos {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) (y : OnePoint ℂ) :
    0 < sphereTargetWeight u hu y := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun z _ ↦ (sphereLocalDegree_pos hu z).ne'

theorem finite_sphereTargetWeight_ne_one {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) :
    {y | sphereTargetWeight u hu y ≠ 1}.Finite := by
  refine ((finite_sphereLocalDegree_ne_one hu).image (evalRatFuncSphere u)).subset ?_
  intro y hy
  by_contra h
  apply hy
  exact Nat.dvd_one.mp ((sphereTargetWeight_dvd_iff hu y 1).mpr fun z hz ↦
    by simp [show sphereLocalDegree u z = 1 from not_not.mp fun he ↦ h ⟨z, he, hz⟩])

/-- The weights on the source that make the rational map an orbifold covering. -/
def sphereSourceWeight (u : RatFunc ℂ) (hu : 0 < RatFunc.ratDegree u) (x : OnePoint ℂ) : ℕ :=
  sphereTargetWeight u hu (evalRatFuncSphere u x) / sphereLocalDegree u x

theorem sphereSourceWeight_mul_degree {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (x : OnePoint ℂ) :
    sphereSourceWeight u hu x * sphereLocalDegree u x =
      sphereTargetWeight u hu (evalRatFuncSphere u x) :=
  Nat.div_mul_cancel (sphereLocalDegree_dvd_targetWeight hu x)

theorem sphereSourceWeight_pos {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) (x : OnePoint ℂ) :
    0 < sphereSourceWeight u hu x := by
  apply Nat.pos_of_ne_zero
  intro h
  have hEq := sphereSourceWeight_mul_degree hu x
  rw [h, zero_mul] at hEq
  exact (sphereTargetWeight_pos hu _).ne' hEq.symm

theorem finite_sphereSourceWeight_ne_one {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) :
    {x | sphereSourceWeight u hu x ≠ 1}.Finite := by
  refine ((finite_sphereTargetWeight_ne_one hu).preimage'
    (fun y _ ↦ evalRat_finite_fiber u.isCoprime_num_denom hu y)).subset ?_
  intro x hx h
  have hEq : sphereTargetWeight u hu (evalRatFuncSphere u x) = 1 := h
  exact hx (Nat.dvd_one.mp (by rw [← hEq, ← sphereSourceWeight_mul_degree hu x]; exact dvd_mul_right _ _))

/-- Minimal pullback of weights through a rational map. -/
def sphereWeightPullback (g : RatFunc ℂ) (ν : OnePoint ℂ → ℕ) (z : OnePoint ℂ) : ℕ :=
  let n := ν (evalRatFuncSphere g z)
  n / n.gcd (sphereLocalDegree g z)

private theorem div_gcd_dvd_iff_dvd_mul_right {n m k : ℕ} (hm : 0 < m) :
    n / n.gcd m ∣ k ↔ n ∣ m * k := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n m) (Nat.gcd_pos_of_pos_right n hm)]
  refine ⟨fun h ↦ h.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right n m) k), fun h ↦ ?_⟩
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right n k) h

theorem sphereWeightPullback_dvd_iff {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) (k : ℕ) :
    sphereWeightPullback g ν x ∣ k ↔ ν (evalRatFuncSphere g x) ∣ sphereLocalDegree g x * k :=
  div_gcd_dvd_iff_dvd_mul_right (sphereLocalDegree_pos hg x)

private theorem div_gcd_eq_of_coprime_mul {p q m n : ℕ} (hm : 0 < m)
    (h : p * m = q * n) (hc : p.Coprime q) : n / n.gcd m = p := by
  have he : p * n.gcd m = n := by
    rw [← Nat.gcd_mul_left, h, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  exact Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_right _ hm) he.symm

-- Source: https://arxiv.org/abs/1108.1900 (Pakovich, Theorems 4.2 and 6.1)
/-- In a primitive rational semiconjugacy the canonical weights of the
projection are fixed by minimal pullback under the two dynamical maps. -/
theorem sphereWeightPullback_eq_of_primitive_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f)) :
    sphereWeightPullback f (sphereTargetWeight u hu) = sphereTargetWeight u hu ∧
      sphereWeightPullback g (sphereSourceWeight u hu) = sphereSourceWeight u hu := by
  let U := evalRatFuncSphere u
  let G := evalRatFuncSphere g
  let F := evalRatFuncSphere f
  let ν := sphereTargetWeight u hu
  let μ := sphereSourceWeight u hu
  have hf : 0 < RatFunc.ratDegree f := hd.symm ▸ hg
  have hPoint (x : OnePoint ℂ) :
      sphereLocalDegree u (G x) / (sphereLocalDegree u (G x)).gcd (sphereLocalDegree f (U x)) =
        sphereLocalDegree u x :=
    div_gcd_eq_of_coprime_mul (sphereLocalDegree_pos hf _)
      (by simpa only [mul_comm] using sphereLocalDegree_semiconj hu hg hf h x)
      (coprime_sphereLocalDegree_of_primitive_semiconj hu hg hf hGen h x)
  have ht : sphereWeightPullback f ν = ν := by
    funext y
    have hTest k : ν y ∣ k ↔ sphereWeightPullback f ν y ∣ k := by
      rw [sphereWeightPullback_dvd_iff hf]
      change sphereTargetWeight u hu y ∣ k ↔
        sphereTargetWeight u hu (F y) ∣ sphereLocalDegree f y * k
      rw [sphereTargetWeight_dvd_iff, sphereTargetWeight_dvd_iff]
      constructor
      · intro hAll z hz
        obtain ⟨x, hx, hx'⟩ := exists_preimage_pair_of_primitive_semiconj hg hd hGen h y z hz.symm
        change U x = y at hx
        change G x = z at hx'
        have hp := (div_gcd_dvd_iff_dvd_mul_right (k := k) (sphereLocalDegree_pos hf (U x))).mp
          (by rw [hPoint x]; exact hAll x hx)
        rwa [hx, hx'] at hp
      · intro hAll x hx
        have hGx : U (G x) = F y := (h x).trans (congrArg F hx)
        have hp := hAll (G x) hGx
        rw [← hx] at hp
        have hD := (div_gcd_dvd_iff_dvd_mul_right (sphereLocalDegree_pos hf (U x))).mpr hp
        rwa [hPoint x] at hD
    exact Nat.dvd_antisymm ((hTest _).mp dvd_rfl) ((hTest _).mpr dvd_rfl)
  refine ⟨ht, ?_⟩
  funext x
  have hSource (z : OnePoint ℂ) (k : ℕ) : μ z ∣ k ↔ ν (U z) ∣ sphereLocalDegree u z * k :=
    Nat.div_dvd_iff_dvd_mul (sphereLocalDegree_dvd_targetWeight hu z) (sphereLocalDegree_pos hu z)
  have hTest k : sphereWeightPullback g μ x ∣ k ↔ μ x ∣ k := by
    rw [sphereWeightPullback_dvd_iff hg, hSource, hSource, ← mul_assoc,
      ← sphereLocalDegree_semiconj hu hg hf h, mul_assoc, show U (G x) = F (U x) from h x]
    exact (sphereWeightPullback_dvd_iff hf ν (U x) _).symm.trans
      (by rw [ht])
  exact Nat.dvd_antisymm ((hTest _).mpr dvd_rfl) ((hTest _).mp dvd_rfl)

theorem sphereOrbifoldEulerCharacteristic_nonneg_of_fixed_pullback {g : RatFunc ℂ}
    (hg : 2 ≤ RatFunc.ratDegree g) {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite)
    (hFixed : sphereWeightPullback g ν = ν) :
    0 ≤ sphereOrbifoldEulerCharacteristic ν ∧
      (sphereOrbifoldEulerCharacteristic ν = 0 →
        ∀ x, ν (evalRatFuncSphere g x) = ν x * sphereLocalDegree g x) := by
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hDiv (x : OnePoint ℂ) : ν (evalRatFuncSphere g x) ∣ ν x * sphereLocalDegree g x := by
    rw [mul_comm]
    apply (sphereWeightPullback_dvd_iff hg' ν x (ν x)).mp
    rw [hFixed]
  obtain ⟨hLe, hIff⟩ := sphereOrbifoldEulerCharacteristic_le hg' hPos hPos hFin hFin hDiv
  refine ⟨?_, fun h ↦ hIff.mp (by simp [h])⟩
  by_contra! h
  have hDeg : (1 : ℚ) < RatFunc.ratDegree g := by
    exact_mod_cast (show 1 < RatFunc.ratDegree g by omega)
  have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hDeg) h
  nlinarith only [hLe, hn]

theorem sphereOrbifoldEulerCharacteristic_of_primitive_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 2 ≤ RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f)) :
    0 ≤ sphereOrbifoldEulerCharacteristic (sphereTargetWeight u hu) ∧
      sphereOrbifoldEulerCharacteristic (sphereSourceWeight u hu) =
        RatFunc.ratDegree u * sphereOrbifoldEulerCharacteristic (sphereTargetWeight u hu) := by
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hf : 2 ≤ RatFunc.ratDegree f := hd.symm ▸ hg
  obtain ⟨hF, _⟩ := sphereWeightPullback_eq_of_primitive_semiconj hu hg' hd hGen h
  have hCover x := (sphereSourceWeight_mul_degree hu x).symm
  exact ⟨(sphereOrbifoldEulerCharacteristic_nonneg_of_fixed_pullback hf
    (sphereTargetWeight_pos hu) (finite_sphereTargetWeight_ne_one hu) hF).1,
    (sphereOrbifoldEulerCharacteristic_le hu (sphereSourceWeight_pos hu)
      (sphereTargetWeight_pos hu) (finite_sphereSourceWeight_ne_one hu)
      (finite_sphereTargetWeight_ne_one hu) (fun x ↦ (hCover x).dvd)).2.mpr hCover⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040
noncomputable section

open Function Set Polynomial
open scoped Polynomial BigOperators

theorem sphereLocalDegree_sphereConj_of_real {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g) (z : OnePoint ℂ) :
    sphereLocalDegree g (sphereConj z) = sphereLocalDegree g z := by
  have he := evalRatFuncSphere_conj hg.ne' z
  rw [hReal] at he
  obtain ⟨hP, hQ⟩ := ratFuncConj_fixed_num_denom hReal
  have hFiber (y : OnePoint ℂ) : sphereFiberPolynomial g (sphereConj y) =
      (sphereFiberPolynomial g y).map (starRingEnd ℂ) := by
    cases y with
    | infty => exact hQ.symm
    | coe a =>
      change g.num - C ((starRingEnd ℂ) a) * g.denom =
        (g.num - C a * g.denom).map (starRingEnd ℂ)
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hP, hQ]
  cases z with
  | infty => rfl
  | coe a =>
    change (sphereFiberPolynomial g (evalRatFuncSphere g (sphereConj (OnePoint.some a)))).rootMultiplicity
        ((starRingEnd ℂ) a) = (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some a))).rootMultiplicity a
    rw [he, hFiber]
    exact (eq_rootMultiplicity_map (LeftInverse.injective starRingEnd_self_apply) a).symm

theorem sphereWeightPullback_lcm {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (ν μ : OnePoint ℂ → ℕ) (z : OnePoint ℂ) :
    sphereWeightPullback g (fun w ↦ (ν w).lcm (μ w)) z =
      (sphereWeightPullback g ν z).lcm (sphereWeightPullback g μ z) := by
  have hDvd k : sphereWeightPullback g (fun w ↦ (ν w).lcm (μ w)) z ∣ k ↔
      (sphereWeightPullback g ν z).lcm (sphereWeightPullback g μ z) ∣ k := by
    simp only [sphereWeightPullback_dvd_iff hg, Nat.lcm_dvd_iff]
  exact Nat.dvd_antisymm ((hDvd _).mpr dvd_rfl) ((hDvd _).mp dvd_rfl)

theorem sphereWeightPullback_sphereConj_of_real {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g) (ν : OnePoint ℂ → ℕ) (z : OnePoint ℂ) :
    sphereWeightPullback g (ν ∘ sphereConj) z = sphereWeightPullback g ν (sphereConj z) := by
  have he := evalRatFuncSphere_conj hg.ne' z
  rw [hReal] at he
  simp only [sphereWeightPullback, comp_apply, he, sphereLocalDegree_sphereConj_of_real hg hReal]

theorem reflected_lcm_fixed_pullback {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g) {ν : OnePoint ℂ → ℕ}
    (hFixed : sphereWeightPullback g ν = ν) :
    sphereWeightPullback g (fun z ↦ (ν z).lcm (ν (sphereConj z))) =
      fun z ↦ (ν z).lcm (ν (sphereConj z)) := by
  funext z
  change sphereWeightPullback g (fun w ↦ (ν w).lcm ((ν ∘ sphereConj) w)) z = _
  rw [sphereWeightPullback_lcm hg, sphereWeightPullback_sphereConj_of_real hg hReal, hFixed]

theorem ncard_sphereOrbifold_support_le_of_nonneg {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite) :
    (0 ≤ sphereOrbifoldEulerCharacteristic ν → {z | ν z ≠ 1}.ncard ≤ 4) ∧
    (0 < sphereOrbifoldEulerCharacteristic ν → {z | ν z ≠ 1}.ncard ≤ 3) := by
  classical
  let A (z : OnePoint ℂ) : ℚ := 1 - (ν z : ℚ)⁻¹
  have hSupp : support A ⊆ (↑hFin.toFinset : Set (OnePoint ℂ)) :=
    fun z hz ↦ hFin.mem_toFinset.mpr (fun h ↦ hz (by simp [A, h]))
  have hPoint (z : OnePoint ℂ) (hz : z ∈ hFin.toFinset) : (1 / 2 : ℚ) ≤ A z := by
    have hz' : ν z ≠ 1 := hFin.mem_toFinset.mp hz
    have hν2 : (2 : ℚ) ≤ (ν z : ℚ) := by exact_mod_cast (show 2 ≤ ν z from by have := hPos z; omega)
    have hInv : (ν z : ℚ)⁻¹ ≤ (1 / 2 : ℚ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      simpa using hν2
    dsimp only [A]
    linarith
  have hS : ({z | ν z ≠ 1}.ncard : ℚ) * (1 / 2) ≤ ∑ᶠ z, A z := by
    rw [finsum_eq_sum_of_support_subset A hSupp, ncard_eq_toFinset_card _ hFin]
    simpa using Finset.sum_le_sum hPoint
  have h1 : (0 : ℚ) ≤ sphereOrbifoldEulerCharacteristic ν →
      ({z | ν z ≠ 1}.ncard : ℚ) ≤ 4 := by
    change 0 ≤ 2 - (∑ᶠ z, A z) → _
    intro h
    linarith only [hS, h]
  have h2 : (0 : ℚ) < sphereOrbifoldEulerCharacteristic ν →
      ({z | ν z ≠ 1}.ncard : ℚ) < 4 := by
    change 0 < 2 - (∑ᶠ z, A z) → _
    intro h
    linarith only [hS, h]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast h1 h
  · have hlt : {z | ν z ≠ 1}.ncard < 4 := by exact_mod_cast h2 h
    omega

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040
noncomputable section

open Function Set Polynomial
open scoped BigOperators Polynomial

/-- Exponents of the poles of a flat differential of order `k`. -/
def sphereWeightExponent (k : ℕ) (ν : OnePoint ℂ → ℕ) (z : OnePoint ℂ) : ℕ :=
  k - k / ν z

private theorem cast_sphereWeightExponent {k : ℕ} {ν : OnePoint ℂ → ℕ} (z : OnePoint ℂ)
    (hν : 0 < ν z) (hdvd : ν z ∣ k) :
    (sphereWeightExponent k ν z : ℚ) = (k : ℚ) * (1 - (ν z : ℚ)⁻¹) := by
  rw [sphereWeightExponent, Nat.cast_sub (Nat.div_le_self _ _), Nat.cast_div hdvd (by exact_mod_cast hν.ne'),
    mul_sub, mul_one, div_eq_mul_inv]

private theorem sphereWeightExponent_cover {k x y e : ℕ}
    (hx : 0 < x) (he : 0 < e) (hy : y = x * e) (hd : y ∣ k) :
    k * (e - 1) + (k - k / x) = e * (k - k / y) := by
  have hky : (k / y) * e = k / x := by
    have hxe : x ∣ y := hy.symm ▸ dvd_mul_right x e
    have hye : y / x = e := by rw [hy, Nat.mul_div_cancel_left _ hx]
    simpa only [hye] using Nat.div_mul_div hd hxe
  have hcast (n : ℕ) : ((k - k / n : ℕ) : ℤ) = (k : ℤ) - (k / n : ℕ) :=
    Nat.cast_sub (Nat.div_le_self _ _)
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add, Nat.cast_mul, hcast, Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_one]
  have hky' : (k / y : ℕ) * (e : ℤ) = (k / x : ℕ) := by exact_mod_cast hky
  linear_combination hky'

private def sphereLinearFactor : OnePoint ℂ → ℂ[X]
  | OnePoint.infty => 1
  | OnePoint.some a => X - C a

private theorem sphereLinearFactor_ne_zero (z : OnePoint ℂ) : sphereLinearFactor z ≠ 0 := by
  cases z with
  | infty => exact one_ne_zero
  | coe a => exact X_sub_C_ne_zero a

open Classical in
private theorem rootMultiplicity_sphereLinearFactor (x : ℂ) (y : OnePoint ℂ) :
    (sphereLinearFactor y).rootMultiplicity x = if y = OnePoint.some x then 1 else 0 := by
  cases y with
  | infty => simp [sphereLinearFactor]
  | coe a => simp [sphereLinearFactor, rootMultiplicity_X_sub_C, eq_comm]

private theorem rootMultiplicity_pow {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) (n : ℕ) :
    (p ^ n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

private theorem rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (p : ι → ℂ[X])
    (h : ∀ i ∈ s, p i ≠ 0) (x : ℂ) :
    (∏ i ∈ s, p i).rootMultiplicity x = ∑ i ∈ s, (p i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs j (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (h i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hs)),
      ih hs]

private theorem polynomial_eq_C_mul_of_forall_rootMultiplicity {A B : ℂ[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (h : ∀ x, A.rootMultiplicity x = B.rootMultiplicity x) :
    ∃ c : ℂ, c ≠ 0 ∧ A = C c * B := by
  classical
  have hRoots : A.roots = B.roots := Multiset.ext.mpr fun x ↦ by simpa only [count_roots] using h x
  refine ⟨A.leadingCoeff / B.leadingCoeff,
    div_ne_zero (leadingCoeff_ne_zero.mpr hA) (leadingCoeff_ne_zero.mpr hB), ?_⟩
  let r := (B.roots.map fun x ↦ X - C x).prod
  have hB' : B = C B.leadingCoeff * r := (IsAlgClosed.splits B).eq_prod_roots
  calc
    A = C A.leadingCoeff * r := by
      conv_lhs => rw [(IsAlgClosed.splits A).eq_prod_roots, hRoots]
    _ = C (A.leadingCoeff / B.leadingCoeff) * (C B.leadingCoeff * r) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hB)]
    _ = C (A.leadingCoeff / B.leadingCoeff) * B := congrArg (_ * ·) hB'.symm

/-- The affine denominator of the power of the conformal density. -/
def sphereOrbifoldPolynomial (k : ℕ) (ν : OnePoint ℂ → ℕ)
    (hFin : {z | ν z ≠ 1}.Finite) : ℂ[X] :=
  ∏ z ∈ hFin.toFinset, sphereLinearFactor z ^ sphereWeightExponent k ν z

theorem sphereOrbifoldPolynomial_ne_zero (k : ℕ) (ν : OnePoint ℂ → ℕ)
    (hFin : {z | ν z ≠ 1}.Finite) : sphereOrbifoldPolynomial k ν hFin ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun z _ ↦ pow_ne_zero _ (sphereLinearFactor_ne_zero z)

private theorem rootMultiplicity_sphereOrbifoldPolynomial (k : ℕ) (ν : OnePoint ℂ → ℕ)
    (hFin : {z | ν z ≠ 1}.Finite) (x : ℂ) :
    (sphereOrbifoldPolynomial k ν hFin).rootMultiplicity x = sphereWeightExponent k ν (OnePoint.some x) := by
  classical
  rw [sphereOrbifoldPolynomial, rootMultiplicity_finset_prod _ _ (fun z _ ↦
    pow_ne_zero _ (sphereLinearFactor_ne_zero z))]
  simp only [rootMultiplicity_pow (sphereLinearFactor_ne_zero _), rootMultiplicity_sphereLinearFactor]
  rw [Finset.sum_eq_single (OnePoint.some x)]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h
    have hv : ν (OnePoint.some x) = 1 := not_not.mp fun he ↦ h (hFin.mem_toFinset.mpr he)
    simp [sphereWeightExponent, hv]

private theorem rootMultiplicity_sphereFiberProduct {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (k : ℕ) (ν : OnePoint ℂ → ℕ) (hFin : {z | ν z ≠ 1}.Finite) (x : ℂ) :
    (∏ z ∈ hFin.toFinset, sphereFiberPolynomial g z ^ sphereWeightExponent k ν z).rootMultiplicity x =
      sphereLocalDegree g (OnePoint.some x) * sphereWeightExponent k ν (evalRatFuncSphere g (OnePoint.some x)) := by
  classical
  let y := evalRatFuncSphere g (OnePoint.some x)
  rw [rootMultiplicity_finset_prod _ _ (fun z _ ↦ pow_ne_zero _ (sphereFiberPolynomial_ne_zero hg z)),
    Finset.sum_eq_single y]
  · rw [rootMultiplicity_pow (sphereFiberPolynomial_ne_zero hg y), mul_comm]
    rfl
  · intro z _ hz
    have hr : ¬ (sphereFiberPolynomial g z).IsRoot x :=
      fun h ↦ hz ((isRoot_sphereFiberPolynomial_iff g x z).mp h).symm
    simp [rootMultiplicity_pow (sphereFiberPolynomial_ne_zero hg z), rootMultiplicity_eq_zero hr]
  · intro h
    have hv : ν y = 1 := not_not.mp fun he ↦ h (hFin.mem_toFinset.mpr he)
    simp [sphereWeightExponent, hv]

/-- The weighted covering identity determines the polynomial pullback up to a nonzero scalar. -/
theorem sphereOrbifoldPolynomial_pullback {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {k : ℕ} {ν : OnePoint ℂ → ℕ} (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k)
    (hFin : {z | ν z ≠ 1}.Finite)
    (hCover : ∀ z, ν (evalRatFuncSphere g z) = ν z * sphereLocalDegree g z) :
    ∃ c : ℂ, c ≠ 0 ∧ (sphereWronskian g) ^ k * sphereOrbifoldPolynomial k ν hFin =
      C c * ∏ z ∈ hFin.toFinset, sphereFiberPolynomial g z ^ sphereWeightExponent k ν z := by
  refine polynomial_eq_C_mul_of_forall_rootMultiplicity
    (mul_ne_zero (pow_ne_zero _ (sphereWronskian_ne_zero hg)) (sphereOrbifoldPolynomial_ne_zero k ν hFin))
    (Finset.prod_ne_zero_iff.mpr fun z _ ↦ pow_ne_zero _ (sphereFiberPolynomial_ne_zero hg z)) ?_
  intro x
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (sphereWronskian_ne_zero hg))
    (sphereOrbifoldPolynomial_ne_zero k ν hFin)), rootMultiplicity_pow (sphereWronskian_ne_zero hg),
    rootMultiplicity_sphereOrbifoldPolynomial, rootMultiplicity_sphereFiberProduct hg,
    ← sphereLocalDegree_some_sub_one hg]
  exact sphereWeightExponent_cover (hPos _) (sphereLocalDegree_pos hg _) (hCover _) (hDvd _)

theorem exists_pos_common_multiple_sphereWeights {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite) :
    ∃ k > 0, ∀ z, ν z ∣ k := by
  classical
  refine ⟨hFin.toFinset.lcm ν, Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    fun z _ ↦ (hPos z).ne'), fun z ↦ ?_⟩
  by_cases hz : ν z = 1
  · rw [hz]; exact one_dvd _
  · exact Finset.dvd_lcm (hFin.mem_toFinset.mpr hz)

private theorem sum_sphereWeightExponent_of_euler_zero {k : ℕ} {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k) (hFin : {z | ν z ≠ 1}.Finite)
    (hEuler : sphereOrbifoldEulerCharacteristic ν = 0) :
    (∑ z ∈ hFin.toFinset, sphereWeightExponent k ν z) = 2 * k := by
  have hs : (∑ᶠ z, (1 - (ν z : ℚ)⁻¹)) = 2 := sub_eq_zero.mp hEuler |>.symm
  have hSupp : support (fun z ↦ 1 - (ν z : ℚ)⁻¹) ⊆ (↑hFin.toFinset : Set (OnePoint ℂ)) :=
    fun z hz ↦ hFin.mem_toFinset.mpr fun h ↦ hz (by simp [h])
  rw [finsum_eq_sum_of_support_subset _ hSupp] at hs
  apply Nat.cast_injective (R := ℚ)
  push_cast
  simp only [cast_sphereWeightExponent _ (hPos _) (hDvd _)]
  rw [← Finset.mul_sum, hs, mul_comm]

private theorem eval_sphereFiberPolynomial {g : RatFunc ℂ} {x : ℂ} (hQ : g.denom.eval x ≠ 0)
    (z : OnePoint ℂ) :
    (sphereFiberPolynomial g z).eval x =
      g.denom.eval x * (sphereLinearFactor z).eval (g.num.eval x / g.denom.eval x) := by
  cases z with
  | infty => simp [sphereFiberPolynomial, sphereLinearFactor]
  | coe a => simp [sphereFiberPolynomial, sphereLinearFactor]; field_simp

def ratFuncAffineValue (g : RatFunc ℂ) (x : ℂ) : ℂ := g.num.eval x / g.denom.eval x

theorem hasDerivAt_ratFuncAffineValue {g : RatFunc ℂ} {x : ℂ} (hQ : g.denom.eval x ≠ 0) :
    HasDerivAt (ratFuncAffineValue g) ((sphereWronskian g).eval x / (g.denom.eval x)^2) x := by
  have h := (g.num.hasDerivAt x).div (g.denom.hasDerivAt x) hQ
  change HasDerivAt (g.num.eval / g.denom.eval) _ x
  simpa only [sphereWronskian, eval_sub, eval_mul, mul_comm] using h

/-- A parabolic orbifold self-cover preserves its meromorphic `k`-differential
up to a nonzero scalar. The equation is written with its affine poles cleared. -/
theorem sphereOrbifoldPolynomial_deriv_pullback {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {k : ℕ} {ν : OnePoint ℂ → ℕ} (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k)
    (hFin : {z | ν z ≠ 1}.Finite) (hEuler : sphereOrbifoldEulerCharacteristic ν = 0)
    (hCover : ∀ z, ν (evalRatFuncSphere g z) = ν z * sphereLocalDegree g z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, g.denom.eval x ≠ 0 →
      (deriv (ratFuncAffineValue g) x) ^ k * (sphereOrbifoldPolynomial k ν hFin).eval x =
        c * (sphereOrbifoldPolynomial k ν hFin).eval (ratFuncAffineValue g x) := by
  obtain ⟨c, hc, hEq⟩ := sphereOrbifoldPolynomial_pullback hg hPos hDvd hFin hCover
  refine ⟨c, hc, fun x hQ ↦ ?_⟩
  have hProd : (∏ z ∈ hFin.toFinset, sphereFiberPolynomial g z ^ sphereWeightExponent k ν z).eval x =
      g.denom.eval x ^ (2 * k) * (sphereOrbifoldPolynomial k ν hFin).eval (ratFuncAffineValue g x) := by
    rw [eval_prod]
    simp_rw [eval_pow, eval_sphereFiberPolynomial hQ, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_sphereWeightExponent_of_euler_zero hPos hDvd hFin hEuler]
    simp only [sphereOrbifoldPolynomial, ratFuncAffineValue, eval_prod, eval_pow]
  have hEval := congrArg (Polynomial.eval x) hEq
  rw [eval_mul, eval_pow, eval_mul, eval_C, hProd] at hEval
  rw [(hasDerivAt_ratFuncAffineValue hQ).deriv, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hQ)),
    ← pow_mul]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hEval

private theorem sphereWeightExponent_lt {k : ℕ} {ν : OnePoint ℂ → ℕ} (hk : 0 < k)
    (z : OnePoint ℂ) (hPos : 0 < ν z) (hDvd : ν z ∣ k) : sphereWeightExponent k ν z < k :=
  Nat.sub_lt hk (Nat.div_pos (Nat.le_of_dvd hk hDvd) hPos)

theorem rootMultiplicity_sphereOrbifoldPolynomial_lt {k : ℕ} {ν : OnePoint ℂ → ℕ} (hk : 0 < k)
    (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k) (hFin : {z | ν z ≠ 1}.Finite) (x : ℂ) :
    (sphereOrbifoldPolynomial k ν hFin).rootMultiplicity x < k := by
  rw [rootMultiplicity_sphereOrbifoldPolynomial]
  exact sphereWeightExponent_lt hk _ (hPos _) (hDvd _)

theorem natDegree_sphereOrbifoldPolynomial_of_euler_zero {k : ℕ} {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k) (hFin : {z | ν z ≠ 1}.Finite)
    (hEuler : sphereOrbifoldEulerCharacteristic ν = 0) :
    (sphereOrbifoldPolynomial k ν hFin).natDegree + sphereWeightExponent k ν OnePoint.infty = 2 * k := by
  classical
  have hDeg (z : OnePoint ℂ) : (sphereLinearFactor z).natDegree = if z = OnePoint.infty then 0 else 1 := by
    cases z <;> simp [sphereLinearFactor]
  rw [sphereOrbifoldPolynomial, natDegree_prod _ _
    (fun z _ ↦ pow_ne_zero _ (sphereLinearFactor_ne_zero z))]
  simp only [natDegree_pow, hDeg, mul_ite, mul_zero, mul_one]
  rw [← sum_sphereWeightExponent_of_euler_zero hPos hDvd hFin hEuler]
  by_cases hInf : OnePoint.infty ∈ hFin.toFinset
  · have hErased : (∑ z ∈ hFin.toFinset, if z = OnePoint.infty then 0 else sphereWeightExponent k ν z) =
        ∑ z ∈ hFin.toFinset.erase OnePoint.infty, sphereWeightExponent k ν z := by
      rw [← Finset.sum_erase_add _ _ hInf, if_pos rfl, add_zero]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [if_neg (Finset.mem_erase.mp hz).1]
    rw [hErased, Finset.sum_erase_add _ _ hInf]
  · have hνInf : ν OnePoint.infty = 1 := not_not.mp fun h ↦ hInf (hFin.mem_toFinset.mpr h)
    rw [show sphereWeightExponent k ν OnePoint.infty = 0 by simp [sphereWeightExponent, hνInf], add_zero]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hn : z ≠ OnePoint.infty := fun he ↦ hInf (he ▸ hz)
    simp [hn]

/-- Affine density of the flat orbifold metric. Values at the finitely many
poles can be dropped from length and area integrals. -/
def sphereOrbifoldDensity (k : ℕ) (ν : OnePoint ℂ → ℕ)
    (hFin : {z | ν z ≠ 1}.Finite) (x : ℂ) : ℝ :=
  (‖(sphereOrbifoldPolynomial k ν hFin).eval x‖ ^ (1 / (k : ℝ)))⁻¹

theorem sphereOrbifoldDensity_deriv_pullback {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {k : ℕ} {ν : OnePoint ℂ → ℕ} (hk : 0 < k) (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k)
    (hFin : {z | ν z ≠ 1}.Finite) (hEuler : sphereOrbifoldEulerCharacteristic ν = 0)
    (hCover : ∀ z, ν (evalRatFuncSphere g z) = ν z * sphereLocalDegree g z) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, g.denom.eval x ≠ 0 → (sphereOrbifoldPolynomial k ν hFin).eval x ≠ 0 →
      (sphereOrbifoldPolynomial k ν hFin).eval (ratFuncAffineValue g x) ≠ 0 →
      ‖deriv (ratFuncAffineValue g) x‖ * sphereOrbifoldDensity k ν hFin (ratFuncAffineValue g x) =
        a * sphereOrbifoldDensity k ν hFin x := by
  obtain ⟨c, hc, hEq⟩ := sphereOrbifoldPolynomial_deriv_pullback hg hPos hDvd hFin hEuler hCover
  refine ⟨‖c‖ ^ (1 / (k : ℝ)), Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _, fun x hx hSrc hDst ↦ ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hNorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ (1 / (k : ℝ))) (hEq x hx)
  simp only [norm_mul, norm_pow, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)] at hNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hk', Real.rpow_one] at hNorm
  simpa only [sphereOrbifoldDensity, ← div_eq_mul_inv, div_eq_div_iff
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hDst) _).ne'
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hSrc) _).ne'] using hNorm

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Metric Polynomial Set MeasureTheory
open scoped Topology Polynomial BigOperators

private theorem integrableOn_norm_rpow_sub_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : -(Module.finrank ℝ E : ℝ) < p) (x : E) (r : ℝ) :
    IntegrableOn (fun y ↦ ‖y - x‖ ^ p) (ball x r) μ := by
  have hdim : 1 ≤ Module.finrank ℝ E := (Module.finrank_pos (R := ℝ) (M := E))
  have hOrigin : IntegrableOn (fun y : E ↦ ‖y‖ ^ p) (ball (0 : E) r) μ := by
    apply integrableOn_ball_of_norm_le_rpow hdim (C := 1) (α := -p) (by linarith)
    · exact .of_forall fun y ↦ by simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) p)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  let e : E ≃ₜ E := Homeomorph.addRight (-x)
  have he : MeasurePreserving e μ μ := measurePreserving_add_right μ (-x)
  have hSet : e ⁻¹' ball 0 r = ball x r := by ext y; simp [e, mem_ball, dist_eq_norm, sub_eq_add_neg]
  simp only [sub_eq_add_neg]
  change IntegrableOn ((fun y : E ↦ ‖y‖ ^ p) ∘ e) _ μ
  rw [← hSet]
  exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hOrigin

private theorem integrableOn_norm_rpow_compl_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p R : ℝ} (hp : p < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ p) (closedBall 0 R)ᶜ μ := by
  let f := (Ioi R).indicator (fun y : ℝ ↦ y ^ p)
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
  have he : (closedBall (0 : E) R)ᶜ.indicator (fun y : E ↦ ‖y‖ ^ p) = f ∘ norm := by
    funext y
    simp [f, indicator, mem_closedBall, dist_zero_right]
  rw [he]
  change Integrable (fun x : E ↦ f ‖x‖) μ
  rw [integrable_fun_norm_addHaar μ]
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos (R := ℝ) (M := E)
  have hInt : Integrable ((Ioi R).indicator (fun t : ℝ ↦ t ^ ((d : ℝ) - 1 + p))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) hR)
  refine hInt.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  by_cases hRt : R < t
  · simp only [f, indicator_of_mem (show t ∈ Ioi R from hRt), smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add (mem_Ioi.mp ht)]
    congr 1
    norm_cast
  · simp [f, indicator_of_notMem (show t ∉ Ioi R from hRt)]

private theorem eventually_le_norm_polynomial_eval {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ C > 0, ∃ R > 0, ∀ z : ℂ, R < ‖z‖ → C * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  classical
  have hFin : {z : ℂ | z ∈ P.roots}.Finite := P.roots.toFinset.finite_toSet
    |>.subset fun z hz ↦ Multiset.mem_toFinset.mpr hz
  obtain ⟨R, hR, hRoots⟩ := hFin.isBounded.exists_pos_norm_lt
  have hLC : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  refine ⟨‖P.leadingCoeff‖ / 2 ^ P.natDegree, by positivity, 2 * R, by positivity, fun z hz ↦ ?_⟩
  have hFactor (a : ℂ) (ha : a ∈ P.roots) : ‖z‖ / 2 ≤ ‖z - a‖ := by
    linarith [hRoots a ha, norm_le_norm_add_norm_sub a z, norm_sub_rev a z]
  have hProd (s : Multiset ℂ) (hs : ∀ a ∈ s, a ∈ P.roots) :
      (‖z‖ / 2) ^ s.card ≤ ‖(s.map (z - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hFactor a (hs _ (Multiset.mem_cons_self _ _)))
        (ih fun b hb ↦ hs _ (Multiset.mem_cons_of_mem hb)) (by positivity) (norm_nonneg _)
  rw [show ‖P.leadingCoeff‖ / 2 ^ P.natDegree * ‖z‖ ^ P.natDegree =
    ‖P.leadingCoeff‖ * (‖z‖ / 2) ^ P.natDegree by rw [div_pow]; ring]
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul,
    (IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact mul_le_mul_of_nonneg_left (hProd P.roots fun _ h ↦ h) (norm_nonneg _)

/-- Local multiplicities and degree at infinity control the integrability of
negative powers of an affine polynomial on the plane and on its real line. -/
theorem integrable_norm_polynomial_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (i : E →ₗᵢ[ℝ] ℂ) {P : ℂ[X]} (hP : P ≠ 0) {p : ℝ} (hp : p < 0)
    (hLoc : ∀ x : E, -(Module.finrank ℝ E : ℝ) < (P.rootMultiplicity (i x) : ℝ) * p)
    (hInf : (P.natDegree : ℝ) * p < -(Module.finrank ℝ E : ℝ)) :
    Integrable (fun x ↦ ‖P.eval (i x)‖ ^ p) μ := by
  let ρ (x : E) := ‖P.eval (i x)‖ ^ p
  have hρ : Measurable ρ := ((P.continuous.comp i.continuous).norm.measurable.pow_const _)
  have hLocInt : LocallyIntegrable ρ μ := by
    intro x
    let m := P.rootMultiplicity (i x)
    obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP (i x)
    have hQx : Q.eval (i x) ≠ 0 := fun h ↦ hQ (dvd_iff_isRoot.mpr h)
    let C := ‖Q.eval (i x)‖ / 2
    have hC : 0 < C := by positivity
    have hQNear : {y | C < ‖Q.eval (i y)‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (Q.continuous.comp i.continuous).norm).mem_nhds
        (half_lt_self (norm_pos_iff.mpr hQx))
    obtain ⟨R, hR, hBound⟩ := Metric.mem_nhds_iff.mp hQNear
    refine ⟨ball x R, ball_mem_nhds _ hR, ?_⟩
    have hDom := (integrableOn_norm_rpow_sub_ball (μ := μ) (hLoc x) x R).const_mul (C ^ p)
    refine hDom.mono' hρ.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hEval : ‖P.eval (i y)‖ = ‖y - x‖ ^ m * ‖Q.eval (i y)‖ := by
      rw [hPQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow, ← map_sub, i.norm_map]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hEval,
      Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hC (hBound hy).le hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨C, hC, R, hR, hBound⟩ := eventually_le_norm_polynomial_eval hP
  have hTail : IntegrableOn ρ (closedBall 0 R)ᶜ μ := by
    have hDom := (integrableOn_norm_rpow_compl_closedBall (μ := μ) hInf hR).const_mul (C ^ p)
    refine hDom.mono' hρ.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hRx : R < ‖x‖ := by simpa [mem_closedBall] using hx
    have hAt := hBound (i x) (by simpa using hRx)
    rw [i.norm_map] at hAt
    have hNorm : 0 < ‖x‖ := hR.trans hRx
    have hB : 0 < C * ‖x‖ ^ P.natDegree := by positivity
    calc
      ‖ρ x‖ = ‖P.eval (i x)‖ ^ p := Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ (C * ‖x‖ ^ P.natDegree) ^ p := Real.rpow_le_rpow_of_nonpos hB hAt hp.le
      _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
  have hBoth := (hLocInt.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).union hTail
  rwa [union_compl_self, integrableOn_univ] at hBoth

theorem integrable_sphereOrbifoldDensity_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (i : E →ₗᵢ[ℝ] ℂ) {k : ℕ} {ν : OnePoint ℂ → ℕ}
    (hk : 0 < k) (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k) (hFin : {z | ν z ≠ 1}.Finite)
    (hEuler : sphereOrbifoldEulerCharacteristic ν = 0) :
    Integrable (fun x ↦ (sphereOrbifoldDensity k ν hFin (i x)) ^ Module.finrank ℝ E) μ := by
  let d := Module.finrank ℝ E
  let A := sphereOrbifoldPolynomial k ν hFin
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < d := Module.finrank_pos (R := ℝ) (M := E)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hDeg : k < A.natDegree := by
    have hEq := natDegree_sphereOrbifoldPolynomial_of_euler_zero hPos hDvd hFin hEuler (k := k)
    have hDiv := Nat.div_pos (Nat.le_of_dvd hk (hDvd OnePoint.infty)) (hPos OnePoint.infty)
    dsimp only [sphereWeightExponent] at hEq
    change A.natDegree + (k - k / ν OnePoint.infty) = 2 * k at hEq
    omega
  have hNear (x : E) : -(d : ℝ) < (A.rootMultiplicity (i x) : ℝ) * (-(d : ℝ) / k) := by
    have hlt : (A.rootMultiplicity (i x) : ℝ) < k := by
      exact_mod_cast rootMultiplicity_sphereOrbifoldPolynomial_lt hk hPos hDvd hFin (i x)
    rw [← mul_div_assoc, lt_div_iff₀ hkR, mul_comm (-(d : ℝ))]
    exact mul_lt_mul_of_neg_right hlt (neg_lt_zero.mpr hdR)
  have hAtInf : (A.natDegree : ℝ) * (-(d : ℝ) / k) < -(d : ℝ) := by
    have hlt : (k : ℝ) < A.natDegree := by exact_mod_cast hDeg
    rw [← mul_div_assoc, div_lt_iff₀ hkR]
    exact (mul_lt_mul_of_neg_right hlt (neg_lt_zero.mpr hdR)) |>.trans_eq (mul_comm _ _)
  have hInt := integrable_norm_polynomial_rpow i (sphereOrbifoldPolynomial_ne_zero k ν hFin)
    (μ := μ) (p := -(d : ℝ) / k) (div_neg_of_neg_of_pos (neg_lt_zero.mpr hdR) hkR) hNear hAtInf
  convert hInt using 1
  funext x
  change ((‖A.eval (i x)‖ ^ (1 / (k : ℝ)))⁻¹) ^ d = ‖A.eval (i x)‖ ^ (-(d : ℝ) / k)
  rw [← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Filter Function Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal BigOperators

/-- Changing variables on a countable partition into sets of injectivity counts
each point of the target once for every point of its fiber. -/
theorem lintegral_jacobian_of_finite_fibers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} {X Y : Set E} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hMap : MapsTo f X Y) {n : ℕ}
    (hCard : ∀ y ∈ Y, (X ∩ f ⁻¹' {y}).ncard = n)
    (hFin : ∀ y ∈ Y, (X ∩ f ⁻¹' {y}).Finite)
    (hLocal : ∀ x ∈ X, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    {L : E → E →L[ℝ] E} (hL : ∀ x ∈ X, HasFDerivAt f (L x) x)
    (w : E → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ x in X, ENNReal.ofReal |(L x).det| * w (f x) ∂μ =
      (n : ℝ≥0∞) * ∫⁻ y in Y, w y ∂μ := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · by_cases h : Y = ∅
    · simp [h]
    · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h
      have hn := hCard y hy
      simp_all
  let := hne.to_subtype
  choose U ho hm hi using fun x : X ↦ hLocal x x.2
  obtain ⟨u, hu⟩ := eq_open_union_nat U ho
  have hCover : X ⊆ ⋃ k, U (u k) := by
    rw [hu]
    exact fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩
  let A (k : ℕ) := X ∩ U (u k)
  let D := disjointed A
  have hUnion : ⋃ k, D k = X := by
    rw [iUnion_disjointed]
    simpa [A, inter_iUnion] using inter_eq_left.mpr hCover
  have hSub (k : ℕ) : D k ⊆ X := (disjointed_le _ _).trans inter_subset_left
  have hD : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed (fun k ↦ hX.inter (ho (u k)).measurableSet)
  have hI (k : ℕ) : InjOn f (D k) := (hi (u k)).mono ((disjointed_le _ _).trans inter_subset_right)
  have hDeriv (k : ℕ) (x : E) (hx : x ∈ D k) : HasFDerivWithinAt f (L x) (D k) x :=
    (hL x (hSub k hx)).hasFDerivWithinAt
  have hImage (k : ℕ) : MeasurableSet (f '' D k) :=
    measurable_image_of_fderivWithin (hD k) (hDeriv k) (hI k)
  have hCount (y : E) (hy : y ∈ Y) :
      (∑' k, (f '' D k).indicator w y) = (n : ℝ≥0∞) * w y := by
    let B := {k | y ∈ f '' D k}
    let fiber := X ∩ f ⁻¹' {y}
    have hex (k : B) : ∃ x, x ∈ D k ∧ f x = y := k.2
    choose v hv he using hex
    let g (k : B) : fiber := ⟨v k, hSub k (hv k), he k⟩
    have hg : Bijective g := by
      constructor
      · intro i j hij
        by_contra hne
        have hvEq : v i = v j := congrArg Subtype.val hij
        exact (Set.disjoint_left.mp (disjoint_disjointed A (fun h ↦ hne (Subtype.ext h))))
          (hv i) (hvEq ▸ hv j)
      · intro x
        obtain ⟨k, hk⟩ := mem_iUnion.mp (show (x : E) ∈ ⋃ k, D k from hUnion.symm ▸ x.2.1)
        let i : B := ⟨k, ⟨x, hk, x.2.2⟩⟩
        exact ⟨i, Subtype.ext (hI k (hv i) hk ((he i).trans (show f x = y from x.2.2).symm))⟩
    let := (hFin y hy).to_subtype
    let : Finite B := Finite.of_injective g hg.1
    have hB : B.Finite := Set.toFinite _
    have hBn : B.ncard = n := (Nat.card_congr (Equiv.ofBijective g hg)).trans (hCard y hy)
    have hZero (k : ℕ) (hk : k ∉ hB.toFinset) : (f '' D k).indicator w y = 0 :=
      indicator_of_notMem (show y ∉ f '' D k from fun h ↦ hk (hB.mem_toFinset.mpr h)) _
    have hTerm (k : ℕ) (hk : k ∈ hB.toFinset) : (f '' D k).indicator w y = w y :=
      indicator_of_mem (show y ∈ f '' D k from hB.mem_toFinset.mp hk) _
    rw [tsum_eq_sum (s := hB.toFinset) hZero]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul,
      ← ncard_eq_toFinset_card _ hB, hBn]
  calc
    _ = ∑' k, ∫⁻ x in D k, ENNReal.ofReal |(L x).det| * w (f x) ∂μ := by
      rw [← hUnion, lintegral_iUnion hD (disjoint_disjointed A)]
    _ = ∑' k, ∫⁻ y in f '' D k, w y ∂μ := tsum_congr fun k ↦
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hD k) (hDeriv k) (hI k) w).symm
    _ = ∫⁻ y in Y, ∑' k, (f '' D k).indicator w y ∂μ := by
      rw [lintegral_tsum]
      · apply tsum_congr
        intro k
        rw [lintegral_indicator (hImage k), Measure.restrict_restrict (hImage k),
          inter_eq_left.mpr (image_subset_iff.mpr fun x hx ↦ hMap (hSub k hx))]
      · exact fun k ↦ (hw.indicator (hImage k)).aemeasurable
    _ = _ := by
      rw [setLIntegral_congr_fun hY hCount, lintegral_const_mul _ hw]

end OMA.S_mo_116040


namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Polynomial MeasureTheory
open scoped Topology Polynomial BigOperators

def sphereAffineRoots (A : ℂ[X]) : Set (OnePoint ℂ) :=
  OnePoint.some '' {z | A.IsRoot z}

theorem finite_sphereAffineRoots {A : ℂ[X]} (hA : A ≠ 0) : (sphereAffineRoots A).Finite := by
  classical
  apply Finite.image _
  exact A.roots.toFinset.finite_toSet.subset fun z hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hA).mpr hz)

def sphereOrbifoldExceptionalTargets (g : RatFunc ℂ) (A : ℂ[X]) : Set (OnePoint ℂ) :=
  {OnePoint.infty, evalRatFuncSphere g OnePoint.infty, OnePoint.some 0} ∪ sphereAffineRoots A ∪
    evalRatFuncSphere g '' sphereAffineRoots A ∪ evalRatFuncSphere g '' {z | sphereLocalDegree g z ≠ 1}

theorem finite_sphereOrbifoldExceptionalTargets {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {A : ℂ[X]} (hA : A ≠ 0) : (sphereOrbifoldExceptionalTargets g A).Finite :=
  ((((finite_singleton _).insert _).insert _).union (finite_sphereAffineRoots hA) |>.union
    ((finite_sphereAffineRoots hA).image _)).union ((finite_sphereLocalDegree_ne_one hg).image _)

theorem sphereOrbifoldExceptionalTargets_avoid {g : RatFunc ℂ} {A : ℂ[X]} {x : ℂ}
    (hx : evalRatFuncSphere g (OnePoint.some x) ∉ sphereOrbifoldExceptionalTargets g A) :
    g.denom.eval x ≠ 0 ∧ A.eval x ≠ 0 ∧ A.eval (ratFuncAffineValue g x) ≠ 0 ∧
      sphereLocalDegree g (OnePoint.some x) = 1 := by
  have hDen : g.denom.eval x ≠ 0 := by
    intro h
    apply hx
    rw [(isRoot_sphereFiberPolynomial_iff g x OnePoint.infty).mp h]
    exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  have hVal : evalRatFuncSphere g (OnePoint.some x) = OnePoint.some (ratFuncAffineValue g x) := if_neg hDen
  refine ⟨hDen, fun he ↦ hx (Or.inl (Or.inr ⟨_, ⟨x, he, rfl⟩, rfl⟩)), ?_, ?_⟩
  · intro he
    exact hx (Or.inl (Or.inl (Or.inr ⟨_, he, hVal.symm⟩)))
  · by_contra h
    exact hx (Or.inr ⟨_, h, rfl⟩)

private theorem star_eval_of_map_eq_self {P : ℂ[X]} (hP : P.map (starRingEnd ℂ) = P) (x : ℝ) :
    starRingEnd ℂ (P.eval (x : ℂ)) = P.eval (x : ℂ) := by
  rw [← Polynomial.eval_map_apply, hP, Complex.conj_ofReal]

private theorem ofReal_re_ratFuncAffineValue_of_real {g : RatFunc ℂ} (hReal : ratFuncConj g = g) (x : ℝ) :
    ((ratFuncAffineValue g x).re : ℂ) = ratFuncAffineValue g x := by
  obtain ⟨hP, hQ⟩ := ratFuncConj_fixed_num_denom hReal
  apply Complex.conj_eq_iff_re.mp
  change starRingEnd ℂ (g.num.eval (x : ℂ) / g.denom.eval (x : ℂ)) = g.num.eval _ / g.denom.eval _
  rw [map_div₀, star_eval_of_map_eq_self hP, star_eval_of_map_eq_self hQ]

private theorem norm_deriv_eq_abs_re {g : RatFunc ℂ} (hReal : ratFuncConj g = g)
    {x : ℝ} (hQx : g.denom.eval (x : ℂ) ≠ 0) :
    ‖deriv (ratFuncAffineValue g) (x : ℂ)‖ = |(deriv (ratFuncAffineValue g) (x : ℂ)).re| := by
  obtain ⟨hP, hQ⟩ := ratFuncConj_fixed_num_denom hReal
  have hW : (sphereWronskian g).map (starRingEnd ℂ) = sphereWronskian g := by
    simp only [sphereWronskian, Polynomial.map_sub, Polynomial.map_mul, ← Polynomial.derivative_map, hP, hQ]
  rw [(hasDerivAt_ratFuncAffineValue hQx).deriv]
  have hFixed : starRingEnd ℂ ((sphereWronskian g).eval (x : ℂ) / (g.denom.eval (x : ℂ)) ^ 2) =
      (sphereWronskian g).eval (x : ℂ) / (g.denom.eval (x : ℂ)) ^ 2 := by
    rw [map_div₀, map_pow, star_eval_of_map_eq_self hW, star_eval_of_map_eq_self hQ]
  exact (congrArg norm (Complex.conj_eq_iff_re.mp hFixed).symm).trans (by rw [Complex.norm_real, Real.norm_eq_abs])

private theorem realPoint_mem_sphereRealLocus (x : ℝ) : OnePoint.some (x : ℂ) ∈ sphereRealLocus := by
  change OnePoint.some (starRingEnd ℂ (x : ℂ)) = _
  rw [Complex.conj_ofReal]

theorem sphereOrbifoldDensity_nonneg (k : ℕ) (ν : OnePoint ℂ → ℕ)
    (hFin : {z | ν z ≠ 1}.Finite) (x : ℂ) : 0 ≤ sphereOrbifoldDensity k ν hFin x := by
  exact inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)

theorem sphereOrbifoldDensity_pos {k : ℕ} {ν : OnePoint ℂ → ℕ}
    {hFin : {z | ν z ≠ 1}.Finite} {x : ℂ} (h : (sphereOrbifoldPolynomial k ν hFin).eval x ≠ 0) :
    0 < sphereOrbifoldDensity k ν hFin x :=
  inv_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _)

/-- Real length determines the dilation of the parabolic orbifold density. -/
theorem sphereOrbifoldDensity_dilation_eq_one_on_real {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g) (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    {k : ℕ} {ν : OnePoint ℂ → ℕ} (hk : 0 < k) (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k)
    (hFin : {z | ν z ≠ 1}.Finite) (hEuler : sphereOrbifoldEulerCharacteristic ν = 0)
    {a : ℝ} (hScale : ∀ x, g.denom.eval x ≠ 0 → (sphereOrbifoldPolynomial k ν hFin).eval x ≠ 0 →
      (sphereOrbifoldPolynomial k ν hFin).eval (ratFuncAffineValue g x) ≠ 0 →
      ‖deriv (ratFuncAffineValue g) x‖ * sphereOrbifoldDensity k ν hFin (ratFuncAffineValue g x) =
        a * sphereOrbifoldDensity k ν hFin x) : a = 1 := by
  let A := sphereOrbifoldPolynomial k ν hFin
  let F := evalRatFuncSphere g
  let j (x : ℝ) := OnePoint.some (x : ℂ)
  let B := sphereOrbifoldExceptionalTargets g A
  let X := (F ∘ j ⁻¹' B)ᶜ
  let Y := (j ⁻¹' B)ᶜ
  let f (x : ℝ) := (ratFuncAffineValue g x).re
  let ρ (x : ℝ) := sphereOrbifoldDensity k ν hFin (x : ℂ)
  have hj : Injective j := OnePoint.coe_injective.comp Complex.ofReal_injective
  have hB := finite_sphereOrbifoldExceptionalTargets hg (sphereOrbifoldPolynomial_ne_zero k ν hFin)
  have hBX : ((F ∘ j) ⁻¹' B).Finite := by
    rw [preimage_comp]
    exact (hB.preimage' (fun y _ ↦ evalRat_finite_fiber g.isCoprime_num_denom hg y)).preimage hj.injOn
  have hBY : (j ⁻¹' B).Finite := hB.preimage hj.injOn
  have hXm : MeasurableSet X := hBX.measurableSet.compl
  have hX (x : ℝ) (hx : x ∈ X) := sphereOrbifoldExceptionalTargets_avoid (A := A) (x := (x : ℂ)) hx
  have hF (x : ℝ) (hx : x ∈ X) : F (j x) = j (f x) :=
    (if_neg (hX x hx).1 : F (j x) = OnePoint.some (ratFuncAffineValue g x)).trans
      (congrArg OnePoint.some (ofReal_re_ratFuncAffineValue_of_real hReal x).symm)
  have hf : BijOn f X Y := by
    refine ⟨fun x hx ↦ ?_, fun x hx z hz he ↦ ?_, fun y hy ↦ ?_⟩
    · change j (f x) ∉ B
      rw [← hF x hx]
      exact hx
    · exact hj (hBij.injOn (realPoint_mem_sphereRealLocus x) (realPoint_mem_sphereRealLocus z)
        ((hF x hx).trans ((congrArg j he).trans (hF z hz).symm)))
    · obtain ⟨z, hz, hzEq⟩ := hBij.surjOn (realPoint_mem_sphereRealLocus y)
      cases z with
      | infty =>
        have hb : j y ∈ B := by
          change OnePoint.some (y : ℂ) ∈ B
          rw [← hzEq]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        exact (hy hb).elim
      | coe z =>
        have hzReal : starRingEnd ℂ z = z := OnePoint.coe_injective hz
        obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp hzReal
        have hx : x ∈ X := by
          intro hb
          apply hy
          change OnePoint.some (y : ℂ) ∈ B
          rw [← hzEq]
          exact hb
        exact ⟨x, hx, hj ((hF x hx).symm.trans hzEq)⟩
  have hDeriv (x : ℝ) (hx : x ∈ X) :
      HasDerivAt f (deriv (ratFuncAffineValue g) (x : ℂ)).re x :=
    ((hasDerivAt_ratFuncAffineValue (hX x hx).1).differentiableAt.hasDerivAt).real_of_complex
  have hEq (x : ℝ) (hx : x ∈ X) : |(deriv (ratFuncAffineValue g) (x : ℂ)).re| * ρ (f x) = a * ρ x := by
    have H := hX x hx
    rw [← norm_deriv_eq_abs_re hReal H.1]
    change ‖deriv (ratFuncAffineValue g) (x : ℂ)‖ * sphereOrbifoldDensity k ν hFin ((f x : ℝ) : ℂ) = _
    rw [show ((f x : ℝ) : ℂ) = ratFuncAffineValue g x from ofReal_re_ratFuncAffineValue_of_real hReal x]
    exact hScale _ H.1 H.2.1 H.2.2.1
  have hFull : ∫ x, ρ x = a * ∫ x, ρ x := by
    calc
      ∫ x, ρ x = ∫ x in f '' X, ρ x := by
        rw [hf.image_eq, hBY.countable.measure_restrict_compl volume]
      _ = ∫ x in X, |(deriv (ratFuncAffineValue g) (x : ℂ)).re| * ρ (f x) := by
        exact integral_image_eq_integral_abs_deriv_smul hXm (fun x hx ↦ (hDeriv x hx).hasDerivWithinAt)
          hf.injOn ρ
      _ = ∫ x in X, a * ρ x := setIntegral_congr_fun hXm hEq
      _ = a * ∫ x, ρ x := by
        rw [hBX.countable.measure_restrict_compl volume, integral_const_mul]
  have hInt : Integrable ρ := by
    simpa [ρ, Module.finrank_self] using integrable_sphereOrbifoldDensity_pow
      (μ := (volume : Measure ℝ)) Complex.ofRealLI hk hPos hDvd hFin hEuler
  have hρ : 0 < ∫ x, ρ x := by
    apply (integral_pos_iff_support_of_nonneg (fun x ↦ sphereOrbifoldDensity_nonneg _ _ _ _) hInt).mpr
    have hRoots : {x : ℝ | A.eval (x : ℂ) = 0}.Finite :=
      ((finite_sphereAffineRoots (sphereOrbifoldPolynomial_ne_zero k ν hFin)).preimage hj.injOn).subset
        fun x hx ↦ ⟨(x : ℂ), hx, rfl⟩
    have hSub : ({x : ℝ | A.eval (x : ℂ) = 0}ᶜ : Set ℝ) ⊆ support ρ := fun _ hx ↦
      (sphereOrbifoldDensity_pos hx).ne'
    have hFull : (volume : Measure ℝ) {x : ℝ | A.eval (x : ℂ) = 0}ᶜ = (volume : Measure ℝ) univ := by
      rw [← Measure.restrict_apply_univ, hRoots.countable.measure_restrict_compl volume]
    have hVol : 0 < (volume : Measure ℝ) univ := by simp
    exact hVol.trans_le (hFull ▸ measure_mono hSub)
  nlinarith

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Filter Function Polynomial Topology MeasureTheory SphereCoordinates
open scoped Topology Polynomial BigOperators ENNReal

private theorem infty_mem_exceptional (g : RatFunc ℂ) (A : ℂ[X]) :
    OnePoint.infty ∈ sphereOrbifoldExceptionalTargets g A := Or.inl (Or.inl (Or.inl (Or.inl rfl)))

private theorem image_infty_mem_exceptional (g : RatFunc ℂ) (A : ℂ[X]) :
    evalRatFuncSphere g OnePoint.infty ∈ sphereOrbifoldExceptionalTargets g A :=
  Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))

private theorem zero_mem_exceptional (g : RatFunc ℂ) (A : ℂ[X]) :
    OnePoint.some 0 ∈ sphereOrbifoldExceptionalTargets g A :=
  Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))

private theorem deriv_ratFuncAffineValue_ne_zero {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {z : ℂ} (hQ : g.denom.eval z ≠ 0) (hz : sphereLocalDegree g (OnePoint.some z) = 1) :
    deriv (ratFuncAffineValue g) z ≠ 0 := by
  have hM := sphereLocalDegree_some_sub_one hg z
  rw [hz, Nat.sub_self] at hM
  have hW : (sphereWronskian g).eval z ≠ 0 := by
    intro h
    have hn := (rootMultiplicity_pos (sphereWronskian_ne_zero hg)).mpr h
    omega
  rw [(hasDerivAt_ratFuncAffineValue hQ).deriv]
  exact div_ne_zero hW (pow_ne_zero _ hQ)

private def complexDerivativeAsReal (d : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ

private theorem det_complexDerivativeAsReal (d : ℂ) : (complexDerivativeAsReal d).det = ‖d‖ ^ 2 := by
  have h : (complexDerivativeAsReal d : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    ext z
    change z * d = d * z
    exact mul_comm _ _
  change LinearMap.det (complexDerivativeAsReal d : ℂ →ₗ[ℝ] ℂ) = _
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- Squared dilation agrees with the degree by the planar area formula. -/
theorem sphereOrbifoldDensity_dilation_sq_eq_degree {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {k : ℕ} {ν : OnePoint ℂ → ℕ} (hk : 0 < k) (hPos : ∀ z, 0 < ν z) (hDvd : ∀ z, ν z ∣ k)
    (hFin : {z | ν z ≠ 1}.Finite) (hEuler : sphereOrbifoldEulerCharacteristic ν = 0)
    {a : ℝ} (hScale : ∀ x, g.denom.eval x ≠ 0 → (sphereOrbifoldPolynomial k ν hFin).eval x ≠ 0 →
      (sphereOrbifoldPolynomial k ν hFin).eval (ratFuncAffineValue g x) ≠ 0 →
      ‖deriv (ratFuncAffineValue g) x‖ * sphereOrbifoldDensity k ν hFin (ratFuncAffineValue g x) =
        a * sphereOrbifoldDensity k ν hFin x) : a ^ 2 = RatFunc.ratDegree g := by
  let A := sphereOrbifoldPolynomial k ν hFin
  let F := evalRatFuncSphere g
  let B := sphereOrbifoldExceptionalTargets g A
  let f := ratFuncAffineValue g
  let ρ := sphereOrbifoldDensity k ν hFin
  let Y := (OnePoint.some ⁻¹' B)ᶜ
  let X := f ⁻¹' Y
  let L (x : ℂ) := complexDerivativeAsReal (deriv f x)
  let w (x : ℂ) := ENNReal.ofReal (ρ x ^ 2)
  have hA : A ≠ 0 := sphereOrbifoldPolynomial_ne_zero k ν hFin
  have hB := finite_sphereOrbifoldExceptionalTargets hg hA
  have hYf : (OnePoint.some ⁻¹' B).Finite := hB.preimage OnePoint.coe_injective.injOn
  have hY : IsOpen Y := hYf.isClosed.isOpen_compl
  have hf : Measurable f := g.num.continuous.measurable.div g.denom.continuous.measurable
  have hPre (x : ℂ) : x ∈ X ↔ F (OnePoint.some x) ∉ B := by
    change OnePoint.some (ratFuncAffineValue g x) ∉ B ↔ evalRatFuncSphere g (OnePoint.some x) ∉ B
    by_cases hQ : g.denom.eval x = 0
    · rw [show ratFuncAffineValue g x = 0 by simp [ratFuncAffineValue, hQ],
        (isRoot_sphereFiberPolynomial_iff g x OnePoint.infty).mp hQ]
      simp only [not_iff_not]; exact iff_of_true (zero_mem_exceptional g A) (infty_mem_exceptional g A)
    · rw [show evalRatFuncSphere g (OnePoint.some x) = OnePoint.some (ratFuncAffineValue g x) from if_neg hQ]
  have hXf : Xᶜ.Finite := by
    have hXF : Xᶜ = OnePoint.some ⁻¹' (F ⁻¹' B) := by ext x; simp [hPre x]
    rw [hXF]
    exact (hB.preimage' (fun y _ ↦ evalRat_finite_fiber g.isCoprime_num_denom hg y)).preimage
      OnePoint.coe_injective.injOn
  have hD (x : ℂ) (hx : x ∈ X) := sphereOrbifoldExceptionalTargets_avoid (A := A) (hPre x |>.mp hx)
  have hL (x : ℂ) (hx : x ∈ X) : HasFDerivAt f (L x) x :=
    ((hasDerivAt_ratFuncAffineValue (hD x hx).1).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hXm : MeasurableSet X := hf hY.measurableSet
  have hMeas : Measurable w := by
    unfold w ρ sphereOrbifoldDensity
    fun_prop
  have hRegular (y : ℂ) (hy : y ∈ Y) :
      ∀ z, z ∈ F ⁻¹' {OnePoint.some y} → sphereLocalDegree g z = 1 := by
    intro z hz
    by_contra h
    exact hy (Or.inr ⟨z, h, hz⟩)
  have hFiber (y : ℂ) (hy : y ∈ Y) :
      X ∩ f ⁻¹' {y} = OnePoint.some ⁻¹' (F ⁻¹' {OnePoint.some y}) := by
    ext x
    change (f x ∈ Y ∧ f x = y) ↔ F (OnePoint.some x) = OnePoint.some y
    constructor
    · rintro ⟨hx, rfl⟩
      exact if_neg (hD x hx).1
    · intro hx
      have hxX : x ∈ X := (hPre x).mpr (hx.symm ▸ hy)
      exact ⟨hxX, OnePoint.coe_injective ((if_neg (hD x hxX).1).symm.trans hx)⟩
  have hFiberImage (y : ℂ) (hy : y ∈ Y) :
      OnePoint.some '' (X ∩ f ⁻¹' {y}) = F ⁻¹' {OnePoint.some y} := by
    rw [hFiber y hy]
    refine image_preimage_eq_of_subset fun z hz ↦ ?_
    cases z with
    | infty =>
      exact (hy (show OnePoint.some y ∈ B from hz ▸ image_infty_mem_exceptional g A)).elim
    | coe a => exact ⟨a, rfl⟩
  have hCount (y : ℂ) (hy : y ∈ Y) :
      (X ∩ f ⁻¹' {y}).ncard = RatFunc.ratDegree g := by
    rw [← ncard_image_of_injective _ OnePoint.coe_injective, hFiberImage y hy]
    exact ncard_sphere_fiber_eq_of_regular hg _ (hRegular y hy)
  have hFinite (y : ℂ) (hy : y ∈ Y) : (X ∩ f ⁻¹' {y}).Finite := by
    rw [hFiber y hy]
    exact (evalRat_finite_fiber g.isCoprime_num_denom hg _).preimage OnePoint.coe_injective.injOn
  have hLocal (x : ℂ) (hx : x ∈ X) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
    have hGood := hD x hx
    have hA : AnalyticAt ℂ f x :=
      (g.num.differentiable.analyticAt x).div (g.denom.differentiable.analyticAt x) hGood.1
    have hDeriv := hA.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (deriv_ratFuncAffineValue_ne_zero hg hGood.1 hGood.2.2.2)
    let e := hDeriv.toOpenPartialHomeomorph f
    exact ⟨e.source, e.open_source, hDeriv.mem_toOpenPartialHomeomorph_source, e.injOn⟩
  have hJac := lintegral_jacobian_of_finite_fibers (μ := (volume : Measure ℂ)) hXm hY.measurableSet
    (show MapsTo f X Y from fun _ h ↦ h) hCount hFinite hLocal hL w hMeas
  have hEq (x : ℂ) (hx : x ∈ X) : ENNReal.ofReal |(L x).det| * w (f x) = ENNReal.ofReal (a ^ 2) * w x := by
    have h := hD x hx
    rw [show (L x).det = ‖deriv f x‖ ^ 2 from det_complexDerivativeAsReal _, abs_of_nonneg (sq_nonneg _)]
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, hScale x h.1 h.2.1 h.2.2.1, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hMeasureX : (volume : Measure ℂ).restrict X = volume := by
    simpa using hXf.countable.measure_restrict_compl volume
  have hInt : Integrable (fun x ↦ ρ x ^ 2) := by
    simpa [ρ, Complex.finrank_real_complex] using integrable_sphereOrbifoldDensity_pow
      (μ := (volume : Measure ℂ)) (LinearIsometry.id : ℂ →ₗᵢ[ℝ] ℂ) hk hPos hDvd hFin hEuler
  have hIlt : (∫⁻ x, w x) < ⊤ := hInt.lintegral_lt_top
  have hIpos : 0 < ∫⁻ x, w x := by
    apply (lintegral_pos_iff_support hMeas).mpr
    have hSupp : Y ⊆ support w := by
      intro x hx hz
      have hEval : A.eval x ≠ 0 := fun h ↦ hx (Or.inl (Or.inl (Or.inr ⟨x, h, rfl⟩)))
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sphereOrbifoldDensity_pos hEval))).ne' hz
    have hMeasureY : (volume : Measure ℂ) Y = (volume : Measure ℂ) univ := by
      rw [← Measure.restrict_apply_univ, hYf.countable.measure_restrict_compl volume]
    have hVol : 0 < (volume : Measure ℂ) univ := by simp
    exact hVol.trans_le (hMeasureY ▸ measure_mono hSupp)
  have hVal : ENNReal.ofReal (a ^ 2) * (∫⁻ x, w x) = (RatFunc.ratDegree g : ℝ≥0∞) * (∫⁻ x, w x) := by
    calc
      _ = ∫⁻ x in X, ENNReal.ofReal (a ^ 2) * w x := by rw [hMeasureX, lintegral_const_mul _ hMeas]
      _ = ∫⁻ x in X, ENNReal.ofReal |(L x).det| * w (f x) :=
        lintegral_congr_ae ((ae_restrict_mem hXm).mono fun x hx ↦ (hEq x hx).symm)
      _ = _ := by rwa [hYf.countable.measure_restrict_compl volume] at hJac
  have hCancel := ENNReal.mul_left_inj hIpos.ne' hIlt.ne |>.mp hVal
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal hCancel

theorem sphereOrbifoldEulerCharacteristic_pos_of_real_fixed_pullback {g : RatFunc ℂ}
    (hg : 2 ≤ RatFunc.ratDegree g) (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    {ν : OnePoint ℂ → ℕ} (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite)
    (hFixed : sphereWeightPullback g ν = ν) : 0 < sphereOrbifoldEulerCharacteristic ν := by
  have hg' : 0 < RatFunc.ratDegree g := by omega
  obtain ⟨hNonneg, hCover⟩ := sphereOrbifoldEulerCharacteristic_nonneg_of_fixed_pullback hg hPos hFin hFixed
  refine lt_of_le_of_ne hNonneg fun hZero ↦ ?_
  obtain ⟨k, hk, hDvd⟩ := exists_pos_common_multiple_sphereWeights hPos hFin
  obtain ⟨a, _, hScale⟩ := sphereOrbifoldDensity_deriv_pullback hg' hk hPos hDvd hFin hZero.symm
    (hCover hZero.symm)
  have hRealEq := sphereOrbifoldDensity_dilation_eq_one_on_real hg' hReal hBij hk hPos hDvd hFin hZero.symm hScale
  have hAreaEq := sphereOrbifoldDensity_dilation_sq_eq_degree hg' hk hPos hDvd hFin hZero.symm hScale
  have hDeg : (2 : ℝ) ≤ RatFunc.ratDegree g := by exact_mod_cast hg
  rw [hRealEq] at hAreaEq
  norm_num at hAreaEq
  linarith

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped IntermediateField

theorem sphereOrbifoldEulerCharacteristic_pos_of_primitive_real_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 2 ≤ RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (hReal : ratFuncConj g = g) (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus) :
    let ν := sphereTargetWeight u hu
    let μ := sphereSourceWeight u hu
    0 < sphereOrbifoldEulerCharacteristic ν ∧ 0 < sphereOrbifoldEulerCharacteristic μ ∧
      0 < sphereOrbifoldEulerCharacteristic (fun z ↦ (μ z).lcm (μ (sphereConj z))) := by
  let ν := sphereTargetWeight u hu
  let μ := sphereSourceWeight u hu
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hFixed := (sphereWeightPullback_eq_of_primitive_semiconj hu hg' hd hGen h).2
  have hPos := sphereSourceWeight_pos hu
  have hFin := finite_sphereSourceWeight_ne_one hu
  have hSource := sphereOrbifoldEulerCharacteristic_pos_of_real_fixed_pullback hg hReal hBij hPos hFin hFixed
  have hEq := (sphereOrbifoldEulerCharacteristic_of_primitive_semiconj hu hg hd hGen h).2
  have hTarget : 0 < sphereOrbifoldEulerCharacteristic ν := by
    by_contra! hNonpos
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (RatFunc.ratDegree u : ℚ) by positivity) hNonpos
    exact hSource.not_ge (hEq.trans_le hn)
  refine ⟨hTarget, hSource, ?_⟩
  apply sphereOrbifoldEulerCharacteristic_pos_of_real_fixed_pullback hg hReal hBij
    (fun z ↦ Nat.lcm_pos (hPos z) (hPos (sphereConj z))) _ (reflected_lcm_fixed_pullback hg' hReal hFixed)
  refine (hFin.union (hFin.preimage OMA.S_mo_116040.sphereConj_involutive.injective.injOn)).subset ?_
  intro z hz
  by_contra he
  have hLeft : μ z = 1 := not_not.mp fun ha ↦ he (Or.inl ha)
  have hRight : μ (sphereConj z) = 1 := not_not.mp fun ha ↦ he (Or.inr ha)
  change (μ z).lcm (μ (sphereConj z)) ≠ 1 at hz
  exact hz (by rw [hLeft, hRight, Nat.lcm_self])

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function
open scoped BigOperators

theorem sphereTargetWeight_eq_one_iff {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) (y : OnePoint ℂ) :
    sphereTargetWeight u hu y = 1 ↔ ∀ x, evalRatFuncSphere u x = y → sphereLocalDegree u x = 1 := by
  rw [← Nat.dvd_one, sphereTargetWeight_dvd_iff]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ Nat.dvd_one

private theorem ncard_sphere_fiber_pos {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) (y : OnePoint ℂ) :
    0 < (evalRatFuncSphere u ⁻¹' {y}).ncard := by
  obtain ⟨x, hx⟩ := surjective_evalRat u.isCoprime_num_denom hu y
  exact (ncard_pos (evalRat_finite_fiber u.isCoprime_num_denom hu y)).mpr ⟨x, hx⟩

theorem sum_sphereLocalDegree_sub_one_fiber {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (y : OnePoint ℂ) :
    (∑ x ∈ (evalRat_finite_fiber u.isCoprime_num_denom hu y).toFinset, (sphereLocalDegree u x - 1)) =
      RatFunc.ratDegree u - (evalRatFuncSphere u ⁻¹' {y}).ncard := by
  let s := evalRat_finite_fiber u.isCoprime_num_denom hu y
  have hTotal := finsum_sphereLocalDegree_fiber hu y
  rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ s] at hTotal
  have hLe (x : OnePoint ℂ) (_ : x ∈ s.toFinset) : 1 ≤ sphereLocalDegree u x := sphereLocalDegree_pos hu x
  rw [Finset.sum_tsub_distrib _ hLe, hTotal, ncard_eq_toFinset_card _ s]
  simp

/-- Riemann–Hurwitz grouped by a finite set containing all the branch values. -/
theorem sum_sphereFiberDeficit_of_covers_ramification {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (B : Finset (OnePoint ℂ)) (hB : ∀ x, sphereLocalDegree u x ≠ 1 → evalRatFuncSphere u x ∈ B) :
    (∑ y ∈ B, (RatFunc.ratDegree u - (evalRatFuncSphere u ⁻¹' {y}).ncard)) = 2 * RatFunc.ratDegree u - 2 := by
  classical
  let F := evalRatFuncSphere u
  let S := F ⁻¹' (↑B : Set (OnePoint ℂ))
  let D (x : OnePoint ℂ) := sphereLocalDegree u x - 1
  have hS : S.Finite := B.finite_toSet.preimage' (fun y _ ↦ evalRat_finite_fiber u.isCoprime_num_denom hu y)
  have hSub : support D ⊆ (↑hS.toFinset : Set (OnePoint ℂ)) :=
    fun x hx ↦ hS.mem_toFinset.mpr (hB x (fun he ↦ hx (by simp [D, he])))
  have hTotal := finsum_sphereLocalDegree_sub_one hu
  change (∑ᶠ x, D x) = _ at hTotal
  rw [finsum_eq_sum_of_support_subset _ hSub, ← Finset.sum_fiberwise_of_maps_to (g := F)
    (fun x hx ↦ hS.mem_toFinset.mp hx) D] at hTotal
  rw [← hTotal]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hs := evalRat_finite_fiber u.isCoprime_num_denom hu y
  have hEq : hS.toFinset.filter (fun x ↦ F x = y) = hs.toFinset := by
    ext x
    rw [Finset.mem_filter, hS.mem_toFinset, hs.mem_toFinset]
    change (F x ∈ B ∧ F x = y) ↔ F x = y
    exact ⟨And.right, fun he ↦ ⟨he.symm ▸ hy, he⟩⟩
  rw [hEq]
  exact (sum_sphereLocalDegree_sub_one_fiber hu y).symm

theorem ncard_sphereTargetWeight_ne_one_ge_two {u : RatFunc ℂ} (hu : 2 ≤ RatFunc.ratDegree u) :
    2 ≤ {y | sphereTargetWeight u (by omega) y ≠ 1}.ncard := by
  let d := RatFunc.ratDegree u
  have hu' : 0 < d := by omega
  let W := {y | sphereTargetWeight u hu' y ≠ 1}
  have hW : W.Finite := finite_sphereTargetWeight_ne_one hu'
  have hB (x : OnePoint ℂ) (hx : sphereLocalDegree u x ≠ 1) : evalRatFuncSphere u x ∈ hW.toFinset :=
    hW.mem_toFinset.mpr (fun h ↦ hx ((sphereTargetWeight_eq_one_iff hu' _).mp h x rfl))
  have hSum := sum_sphereFiberDeficit_of_covers_ramification hu' hW.toFinset hB
  have hLe : (∑ y ∈ hW.toFinset, (d - (evalRatFuncSphere u ⁻¹' {y}).ncard)) ≤ hW.toFinset.card * (d - 1) := by
    simpa using (Finset.sum_le_sum (s := hW.toFinset) fun y _ ↦
      Nat.sub_le_sub_left (ncard_sphere_fiber_pos hu' y) d)
  by_contra! hh
  change W.ncard < 2 at hh
  rw [ncard_eq_toFinset_card _ hW] at hh
  have hc : hW.toFinset.card ≤ 1 := by omega
  have hm := Nat.mul_le_mul_right (d - 1) hc
  change _ = 2 * d - 2 at hSum
  rw [hSum] at hLe
  omega

private theorem sphereTargetWeight_eq_degree_of_singleton_fiber {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    {y x : OnePoint ℂ} (h : evalRatFuncSphere u ⁻¹' {y} = {x}) :
    sphereTargetWeight u hu y = RatFunc.ratDegree u := by
  classical
  have he := finsum_sphereLocalDegree_fiber hu y
  rw [h, finsum_eq_single _ x (fun z hz ↦ by simp [hz]), indicator_of_mem (mem_singleton x)] at he
  apply Nat.dvd_antisymm
  · apply (sphereTargetWeight_dvd_iff hu y _).mpr
    intro z hz
    have hz' : z ∈ ({x} : Set (OnePoint ℂ)) := h ▸ (show z ∈ evalRatFuncSphere u ⁻¹' {y} from hz)
    rw [mem_singleton_iff.mp hz', he]
  · have hx : x ∈ evalRatFuncSphere u ⁻¹' {y} := h.symm ▸ mem_singleton x
    rw [← he, ← show evalRatFuncSphere u x = y from hx]
    exact sphereLocalDegree_dvd_targetWeight hu x

/-- A rational sphere map branched at just two values is totally ramified over both. -/
theorem sphereFiber_singletons_of_two_targetWeights {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    {a b : OnePoint ℂ} (hab : a ≠ b) (h : {y | sphereTargetWeight u hu y ≠ 1} = {a, b}) :
    (∃ x, evalRatFuncSphere u ⁻¹' {a} = {x}) ∧ (∃ x, evalRatFuncSphere u ⁻¹' {b} = {x}) ∧
      sphereTargetWeight u hu a = RatFunc.ratDegree u ∧ sphereTargetWeight u hu b = RatFunc.ratDegree u := by
  classical
  let B : Finset (OnePoint ℂ) := {a, b}
  have hB (x : OnePoint ℂ) (hx : sphereLocalDegree u x ≠ 1) : evalRatFuncSphere u x ∈ B := by
    have hw : evalRatFuncSphere u x ∈ {y | sphereTargetWeight u hu y ≠ 1} :=
      fun he ↦ hx ((sphereTargetWeight_eq_one_iff hu _).mp he x rfl)
    rw [h] at hw
    simpa [B] using hw
  have hSum := sum_sphereFiberDeficit_of_covers_ramification hu B hB
  have hCountA := ncard_sphere_fiber_pos hu a
  have hCountB := ncard_sphere_fiber_pos hu b
  have hLeA := ncard_sphere_fiber_le hu a
  have hLeB := ncard_sphere_fiber_le hu b
  simp [B, hab] at hSum
  obtain ⟨x, hx⟩ := ncard_eq_one.mp (show (evalRatFuncSphere u ⁻¹' {a}).ncard = 1 by omega)
  obtain ⟨z, hz⟩ := ncard_eq_one.mp (show (evalRatFuncSphere u ⁻¹' {b}).ncard = 1 by omega)
  exact ⟨⟨x, hx⟩, ⟨z, hz⟩, sphereTargetWeight_eq_degree_of_singleton_fiber hu hx,
    sphereTargetWeight_eq_degree_of_singleton_fiber hu hz⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Filter Function Set
open scoped Topology ENNReal

theorem sphereLocalDegree_eq_one_of_locally_injective {u : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (x : OnePoint ℂ)
    (hInj : ∃ W ∈ 𝓝 x, InjOn (evalRatFuncSphere u) W) :
    sphereLocalDegree u x = 1 := by
  let U := evalRatFuncSphere u
  let e := sphereDegreeChart x
  let k := sphereDegreeChart (U x)
  let a := e x
  let F := sphereDegreeGerm U x
  let n := sphereLocalDegree u x
  have hn : 0 < n := sphereLocalDegree_pos hu x
  by_contra hne
  have hgt : 1 < n := by change n ≠ 1 at hne; omega
  obtain ⟨c, hc, hc0, hc', hPower⟩ := exists_local_power_coordinate_of_order
    (analyticAt_sphereDegreeGerm hu x) (sphereLocalDegree_eq_analyticOrder hu x)
  obtain ⟨W, hW, hWI⟩ := hInj
  have hT : Tendsto e.symm (𝓝 a) (𝓝 x) := e.tendsto_symm (mem_sphereDegreeChart x)
  have hU := (SphereCoordinates.continuous_evalRat u.isCoprime_num_denom hu).continuousAt.tendsto.comp hT
  let V := {w | w ∈ e.target ∧ e.symm w ∈ W ∧ U (e.symm w) ∈ k.source ∧
    F w = F a + c w ^ n}
  have hV : V ∈ 𝓝 a := by
    have hTarget : ∀ᶠ w in 𝓝 a, w ∈ e.target :=
      e.open_target.mem_nhds (e.map_source (mem_sphereDegreeChart x))
    filter_upwards [hTarget, hT.eventually hW,
      hU.eventually (k.open_source.mem_nhds (mem_sphereDegreeChart (U x))), hPower]
      with w hw hwW hwK hwP
    exact ⟨hw, hwW, hwK, hwP⟩
  have hMap : map c (𝓝 a) = 𝓝 0 := hc0 ▸ map_nhds_nonzero_deriv hc hc'
  have hImg : c '' V ∈ 𝓝 (0 : ℂ) := hMap ▸ image_mem_map hV
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζne : ζ ≠ 1 := by simpa using hζ.pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero hgt
  have hMul : Tendsto (fun w : ℂ ↦ ζ * w) (𝓝 0) (𝓝 0) := by
    have hm : Continuous (fun w : ℂ ↦ ζ * w) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hm.continuousAt (x := 0)).tendsto
  have hNear : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ c '' V ∧ ζ * w ∈ c '' V ∧ w ≠ 0 := by
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ c '' V := nhdsWithin_le_nhds hImg
    have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ζ * w ∈ c '' V :=
      nhdsWithin_le_nhds (hMul.eventually hImg)
    exact h1.and (h2.and self_mem_nhdsWithin)
  obtain ⟨w, ⟨b, hb, hbw⟩, ⟨d, hd, hdw⟩, hw⟩ := hNear.exists
  have hF : F b = F d := by
    rw [hb.2.2.2, hd.2.2.2, hbw, hdw, mul_pow, hζ.pow_eq_one, one_mul]
  have heq := hWI hb.2.1 hd.2.1 (k.injOn hb.2.2.1 hd.2.2.1 hF)
  have hbd := e.symm.injOn hb.1 hd.1 heq
  apply hζne
  apply mul_right_cancel₀ hw
  rw [one_mul, ← hdw, ← hbd, hbw]

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set Polynomial
open scoped IntermediateField BigOperators Polynomial

/-- The least target weights making every weighted local degree divide the weight
at its image. -/
def sphereWeightPushforward (u : RatFunc ℂ) (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (y : OnePoint ℂ) : ℕ :=
  (evalRat_finite_fiber u.isCoprime_num_denom hu y).toFinset.lcm
    (fun x ↦ sphereLocalDegree u x * ν x)

theorem sphereWeightPushforward_dvd_iff {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (y : OnePoint ℂ) (k : ℕ) :
    sphereWeightPushforward u hu ν y ∣ k ↔
      ∀ x, evalRatFuncSphere u x = y → sphereLocalDegree u x * ν x ∣ k := by
  rw [sphereWeightPushforward, Finset.lcm_dvd_iff]
  exact forall_congr' fun x ↦
    imp_congr ((evalRat_finite_fiber u.isCoprime_num_denom hu y).mem_toFinset) Iff.rfl

theorem sphereWeightPushforward_pos {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    {ν : OnePoint ℂ → ℕ} (hPos : ∀ x, 0 < ν x) (y : OnePoint ℂ) :
    0 < sphereWeightPushforward u hu ν y :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x _ ↦
    (Nat.mul_pos (sphereLocalDegree_pos hu x) (hPos x)).ne')

theorem finite_sphereWeightPushforward_ne_one {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    {ν : OnePoint ℂ → ℕ} (hFin : {x | ν x ≠ 1}.Finite) :
    {y | sphereWeightPushforward u hu ν y ≠ 1}.Finite := by
  refine (((finite_sphereLocalDegree_ne_one hu).union hFin).image
    (evalRatFuncSphere u)).subset ?_
  intro y hy
  by_contra h
  apply hy
  refine Nat.dvd_one.mp ((sphereWeightPushforward_dvd_iff hu ν y 1).mpr fun x hx ↦ ?_)
  have hDeg : sphereLocalDegree u x = 1 := by
    by_contra he
    exact h ⟨x, Or.inl he, hx⟩
  have hWeight : ν x = 1 := by
    by_contra he
    exact h ⟨x, Or.inr he, hx⟩
  simp [hDeg, hWeight]

theorem sphereWeightPullback_pushforward_degree {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) :
    sphereWeightPushforward u hu ν (evalRatFuncSphere u x) =
      sphereLocalDegree u x * sphereWeightPullback u (sphereWeightPushforward u hu ν) x := by
  set μ := sphereWeightPushforward u hu ν
  have hd : sphereLocalDegree u x ∣ μ (evalRatFuncSphere u x) :=
    (dvd_mul_right (sphereLocalDegree u x) (ν x)).trans
      ((sphereWeightPushforward_dvd_iff hu ν _ _).mp dvd_rfl x rfl)
  simp only [sphereWeightPullback, Nat.gcd_eq_right hd]
  exact (Nat.mul_div_cancel' hd).symm

theorem sphereWeightPullback_pushforward_dvd {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) :
    ν x ∣ sphereWeightPullback u (sphereWeightPushforward u hu ν) x := by
  have h := (sphereWeightPushforward_dvd_iff hu ν _ _).mp dvd_rfl x rfl
  rwa [sphereWeightPullback_pushforward_degree hu ν x,
    Nat.mul_dvd_mul_iff_left (sphereLocalDegree_pos hu x)] at h

theorem sphereWeightPullback_pos {g : RatFunc ℂ}
    {ν : OnePoint ℂ → ℕ} (hPos : ∀ x, 0 < ν x) (x : OnePoint ℂ) :
    0 < sphereWeightPullback g ν x := by
  exact Nat.div_pos (Nat.gcd_le_left _ (hPos _)) (Nat.gcd_pos_of_pos_left _ (hPos _))

theorem finite_sphereWeightPullback_ne_one {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    {ν : OnePoint ℂ → ℕ} (hFin : {x | ν x ≠ 1}.Finite) :
    {x | sphereWeightPullback g ν x ≠ 1}.Finite := by
  refine (hFin.preimage' (fun y _ ↦ evalRat_finite_fiber g.isCoprime_num_denom hg y)).subset ?_
  intro x hx h
  exact hx (by simp [sphereWeightPullback, show ν (evalRatFuncSphere g x) = 1 from h])

theorem sphereWeightPullback_commute_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hf : 0 < RatFunc.ratDegree f)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (ν : OnePoint ℂ → ℕ) :
    sphereWeightPullback g (sphereWeightPullback u ν) =
      sphereWeightPullback u (sphereWeightPullback f ν) := by
  funext x
  have hDvd k : sphereWeightPullback g (sphereWeightPullback u ν) x ∣ k ↔
      sphereWeightPullback u (sphereWeightPullback f ν) x ∣ k := by
    simp only [sphereWeightPullback_dvd_iff hu, sphereWeightPullback_dvd_iff hg,
      sphereWeightPullback_dvd_iff hf, h x, ← mul_assoc, sphereLocalDegree_semiconj hu hg hf h x]
  exact Nat.dvd_antisymm ((hDvd _).mpr dvd_rfl) ((hDvd _).mp dvd_rfl)

/-- Weighted pushforward preserves minimality in a primitive semiconjugacy. -/
theorem sphereWeightPushforward_fixed_of_primitive_semiconj {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    {ν : OnePoint ℂ → ℕ} (hFixed : sphereWeightPullback g ν = ν) :
    sphereWeightPullback f (sphereWeightPushforward u hu ν) = sphereWeightPushforward u hu ν := by
  let U := evalRatFuncSphere u
  let G := evalRatFuncSphere g
  let F := evalRatFuncSphere f
  have hf : 0 < RatFunc.ratDegree f := hd.symm ▸ hg
  have hPoint (x : OnePoint ℂ) (k : ℕ) :
      sphereLocalDegree u (G x) * ν (G x) ∣ sphereLocalDegree f (U x) * k ↔
        sphereLocalDegree u x * ν x ∣ k := by
    have hν (l : ℕ) : ν (G x) ∣ sphereLocalDegree g x * l ↔ ν x ∣ l := by
      rw [← sphereWeightPullback_dvd_iff hg, hFixed]
    constructor
    · intro hk
      have hDeg := (dvd_mul_right (sphereLocalDegree u (G x)) (ν (G x))).trans hk
      have hMul := Nat.mul_dvd_mul_left (sphereLocalDegree u x) hDeg
      rw [mul_comm (sphereLocalDegree u x) (sphereLocalDegree u (G x)), mul_left_comm,
        ← mul_assoc, sphereLocalDegree_semiconj hu hg hf h x,
        mul_assoc, Nat.mul_dvd_mul_iff_left (sphereLocalDegree_pos hu (G x))] at hMul
      have hCoprime := coprime_sphereLocalDegree_of_primitive_semiconj hu hg hf hGen h x
      obtain ⟨l, hl⟩ := hCoprime.dvd_of_dvd_mul_left hMul
      rw [hl, ← mul_assoc, sphereLocalDegree_semiconj hu hg hf h x, mul_assoc,
        Nat.mul_dvd_mul_iff_left (sphereLocalDegree_pos hu (G x))] at hk
      exact hl ▸ Nat.mul_dvd_mul_left _ ((hν l).mp hk)
    · intro hk
      obtain ⟨l, hl⟩ := hk
      rw [hl, mul_assoc (sphereLocalDegree u x), ← mul_assoc (sphereLocalDegree f (U x)),
        sphereLocalDegree_semiconj hu hg hf h x, mul_assoc,
        Nat.mul_dvd_mul_iff_left (sphereLocalDegree_pos hu (G x))]
      exact (hν _).mpr (dvd_mul_right _ _)
  funext y
  have hDvd k : sphereWeightPullback f (sphereWeightPushforward u hu ν) y ∣ k ↔
      sphereWeightPushforward u hu ν y ∣ k := by
    rw [sphereWeightPullback_dvd_iff hf, sphereWeightPushforward_dvd_iff,
      sphereWeightPushforward_dvd_iff]
    constructor
    · intro hAll x hx
      apply (hPoint x k).mp
      change U x = y at hx
      rw [hx]
      exact hAll (G x) ((h x).trans (congrArg F hx))
    · intro hAll z hz
      obtain ⟨x, hx, hx'⟩ := exists_preimage_pair_of_primitive_semiconj hg hd hGen h y z hz.symm
      change U x = y at hx
      change G x = z at hx'
      simpa only [hx, hx'] using (hPoint x k).mpr (hAll x hx)
  exact Nat.dvd_antisymm ((hDvd _).mpr dvd_rfl) ((hDvd _).mp dvd_rfl)

private def refineSphereWeights {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) : ℕ :=
  let ρ := sphereWeightPullback u (sphereWeightPushforward u hu ν)
  (ρ x).lcm (ρ (sphereConj x))

private theorem refineSphereWeights_symm {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) :
    refineSphereWeights hu ν (sphereConj x) = refineSphereWeights hu ν x := by
  rw [refineSphereWeights, refineSphereWeights, sphereConj_involutive x, Nat.lcm_comm]

private theorem dvd_refineSphereWeights {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    (ν : OnePoint ℂ → ℕ) (x : OnePoint ℂ) :
    ν x ∣ refineSphereWeights hu ν x :=
  (sphereWeightPullback_pushforward_dvd hu ν x).trans (Nat.dvd_lcm_left _ _)

private theorem finite_refineSphereWeights_ne_one {u : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u)
    {ν : OnePoint ℂ → ℕ} (hFin : {x | ν x ≠ 1}.Finite) :
    {x | refineSphereWeights hu ν x ≠ 1}.Finite := by
  let ρ := sphereWeightPullback u (sphereWeightPushforward u hu ν)
  have hρ := finite_sphereWeightPullback_ne_one hu (finite_sphereWeightPushforward_ne_one hu hFin)
  refine (hρ.union (hρ.preimage sphereConj_involutive.injective.injOn)).subset ?_
  intro x hx
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  have ha' : ρ x = 1 := not_not.mp ha
  have hb' : ρ (sphereConj x) = 1 := not_not.mp hb
  exact hx (by change (ρ x).lcm (ρ (sphereConj x)) = 1; simp [ha', hb'])

private theorem exists_support_stage_of_uniform_ncard {X : Type*} {S : ℕ → Set X}
    (hMono : Monotone S) (hFin : ∀ n, (S n).Finite) {k : ℕ} (hCard : ∀ n, (S n).ncard ≤ k) :
    ∃ N, (⋃ n, S n) = S N := by
  obtain ⟨_, ⟨N, rfl⟩, hMax⟩ := BddAbove.exists_isGreatest_of_nonempty
    (S := range fun n ↦ (S n).ncard) ⟨k, by rintro _ ⟨n, rfl⟩; exact hCard n⟩
    (range_nonempty _)
  refine ⟨N, subset_antisymm (iUnion_subset fun n ↦ ?_) (subset_iUnion S N)⟩
  have he : S N = S (max n N) :=
    eq_of_subset_of_ncard_le (hMono (le_max_right _ _)) (hMax ⟨_, rfl⟩) (hFin _)
  exact (hMono (le_max_left n N)).trans he.symm.subset

private theorem exists_weight_stage_eq_succ {X : Type*} {w : ℕ → X → ℕ}
    (hMono : Monotone w) (hFin : (⋃ n, {x | w n x ≠ 1}).Finite)
    (hBound : ∀ x, ∃ k, ∀ n, w n x ≤ k) : ∃ N, w (N + 1) = w N := by
  let S := ⋃ n, {x | w n x ≠ 1}
  choose B hB using hBound
  let mass (n : ℕ) := ∑ x ∈ hFin.toFinset, w n x
  have hMass : BddAbove (range mass) := by
    refine ⟨∑ x ∈ hFin.toFinset, B x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Finset.sum_le_sum (fun x _ ↦ hB x n)
  obtain ⟨_, ⟨N, rfl⟩, hMax⟩ := hMass.exists_isGreatest_of_nonempty (range_nonempty _)
  refine ⟨N, funext fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · have hle (y : X) : w N y ≤ w (N + 1) y := hMono (Nat.le_succ N) y
    refine (not_lt.mp fun hlt ↦ ?_).antisymm (hle x)
    exact (Finset.sum_lt_sum (fun y _ ↦ hle y) ⟨x, hFin.mem_toFinset.mpr hx, hlt⟩).not_ge
      (hMax (show mass (N + 1) ∈ range mass from mem_range_self _))
  · have hOne (n : ℕ) : w n x = 1 := by
      by_contra h
      exact hx (mem_iUnion.mpr ⟨n, h⟩)
    rw [hOne, hOne]

private def unboundedSphereWeights (w : ℕ → OnePoint ℂ → ℕ) : Set (OnePoint ℂ) :=
  {x | ¬ ∃ k, ∀ n, w n x ≤ k}

private theorem preimage_unboundedSphereWeights_subset {g : RatFunc ℂ}
    (hg : 0 < RatFunc.ratDegree g) {w : ℕ → OnePoint ℂ → ℕ}
    (hPos : ∀ n x, 0 < w n x) (hFixed : ∀ n, sphereWeightPullback g (w n) = w n) :
    evalRatFuncSphere g ⁻¹' unboundedSphereWeights w ⊆ unboundedSphereWeights w := by
  intro x hx
  change ¬ ∃ k, ∀ n, w n (evalRatFuncSphere g x) ≤ k at hx
  rintro ⟨k, hk⟩
  refine hx ⟨sphereLocalDegree g x * k, fun n ↦ ?_⟩
  have hd : w n (evalRatFuncSphere g x) ∣ sphereLocalDegree g x * w n x :=
    (sphereWeightPullback_dvd_iff hg (w n) x (w n x)).mp (by rw [hFixed n])
  exact (Nat.le_of_dvd (Nat.mul_pos (sphereLocalDegree_pos hg x) (hPos n x)) hd).trans
    (Nat.mul_le_mul_left _ (hk n))

/-- Repeatedly enforcing reflection invariance and equality of covering weights
either stabilizes or produces finite backward invariant sets. -/
theorem exists_symmetric_orbifold_weights_or_backwardInvariant {u g f : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 2 ≤ RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    (hSurj : Surjective (evalRatFuncSphere u)) :
    (∃ ν μ : OnePoint ℂ → ℕ, (∀ x, 0 < ν x) ∧ (∀ y, 0 < μ y) ∧
      {x | ν x ≠ 1}.Finite ∧ {y | μ y ≠ 1}.Finite ∧
      0 < sphereOrbifoldEulerCharacteristic ν ∧
      sphereWeightPullback g ν = ν ∧ sphereWeightPullback f μ = μ ∧
      (∀ x, ν (sphereConj x) = ν x) ∧
      ∀ x, μ (evalRatFuncSphere u x) = ν x * sphereLocalDegree u x) ∨
    ∃ A B : Set (OnePoint ℂ), A.Nonempty ∧ A.Finite ∧ B.Finite ∧
      evalRatFuncSphere u ⁻¹' A = B ∧ evalRatFuncSphere f ⁻¹' A ⊆ A ∧
      evalRatFuncSphere g ⁻¹' B ⊆ B ∧ MapsTo sphereConj B B := by
  let U := evalRatFuncSphere u
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hf : 0 < RatFunc.ratDegree f := hd.symm ▸ hg'
  let w (n : ℕ) := (refineSphereWeights hu)^[n] (sphereSourceWeight u hu)
  let v (n : ℕ) := sphereWeightPushforward u hu (w n)
  have hStep (n : ℕ) : w (n + 1) = refineSphereWeights hu (w n) :=
    iterate_succ_apply' _ _ _
  have hDvd (n : ℕ) (x : OnePoint ℂ) : w n x ∣ w (n + 1) x := by
    rw [hStep]
    exact dvd_refineSphereWeights hu (w n) x
  have hPos (n : ℕ) : ∀ x, 0 < w n x := by
    induction n with
    | zero => exact sphereSourceWeight_pos hu
    | succ n ih =>
      intro x
      rw [hStep, refineSphereWeights]
      exact Nat.lcm_pos (sphereWeightPullback_pos (sphereWeightPushforward_pos hu ih) x)
        (sphereWeightPullback_pos (sphereWeightPushforward_pos hu ih) (sphereConj x))
  have hFin (n : ℕ) : {x | w n x ≠ 1}.Finite := by
    induction n with
    | zero => exact finite_sphereSourceWeight_ne_one hu
    | succ n ih => rw [hStep]; exact finite_refineSphereWeights_ne_one hu ih
  have hFixed (n : ℕ) : sphereWeightPullback g (w n) = w n := by
    induction n with
    | zero => exact (sphereWeightPullback_eq_of_primitive_semiconj hu hg' hd hGen h).2
    | succ n ih =>
      rw [hStep]
      apply reflected_lcm_fixed_pullback hg' hReal
      rw [sphereWeightPullback_commute_semiconj hu hg' hf h,
        sphereWeightPushforward_fixed_of_primitive_semiconj hu hg' hd hGen h ih]
  have hVPos (n : ℕ) : ∀ x, 0 < v n x := sphereWeightPushforward_pos hu (hPos n)
  have hVFixed (n : ℕ) : sphereWeightPullback f (v n) = v n :=
    sphereWeightPushforward_fixed_of_primitive_semiconj hu hg' hd hGen h (hFixed n)
  have hEuler (n : ℕ) : 0 < sphereOrbifoldEulerCharacteristic (w n) :=
    sphereOrbifoldEulerCharacteristic_pos_of_real_fixed_pullback hg hReal hBij
      (hPos n) (hFin n) (hFixed n)
  have hMono : Monotone w :=
    monotone_nat_of_le_succ fun n x ↦ Nat.le_of_dvd (hPos (n + 1) x) (hDvd n x)
  have hSupportMono : Monotone (fun n ↦ {x | w n x ≠ 1}) := by
    intro n m hnm x hx hOne
    exact hx (le_antisymm ((hMono hnm x).trans_eq hOne) (hPos n x))
  obtain ⟨K, hSupport⟩ := exists_support_stage_of_uniform_ncard hSupportMono hFin
    (fun n ↦ (ncard_sphereOrbifold_support_le_of_nonneg (hPos n) (hFin n)).2 (hEuler n))
  have hSupportFin : (⋃ n, {x | w n x ≠ 1}).Finite := by rw [hSupport]; exact hFin K
  by_cases hBound : ∀ x, ∃ k, ∀ n, w n x ≤ k
  · obtain ⟨N, hN⟩ := exists_weight_stage_eq_succ hMono hSupportFin hBound
    have hEq := (hStep N).symm.trans hN
    refine Or.inl ⟨w N, v N, hPos N, hVPos N, hFin N,
      finite_sphereWeightPushforward_ne_one hu (hFin N), hEuler N, hFixed N, hVFixed N,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · exact (congrFun hEq (sphereConj x)).symm.trans
        ((refineSphereWeights_symm hu (w N) x).trans (congrFun hEq x))
    · have hdvd := sphereWeightPullback_pushforward_dvd hu (w N) x
      have hBack : sphereWeightPullback u (v N) x ∣ w N x := by
        rw [← hEq]
        exact Nat.dvd_lcm_left _ _
      change sphereWeightPushforward u hu (w N) (U x) = _
      rw [sphereWeightPullback_pushforward_degree hu (w N) x]
      exact (mul_comm _ _).trans (congrArg (· * sphereLocalDegree u x) (Nat.dvd_antisymm hBack hdvd))
  · let A := unboundedSphereWeights v
    let B := unboundedSphereWeights w
    have hCover : U ⁻¹' A = B := by
      ext x
      change (¬ ∃ k, ∀ n, v n (U x) ≤ k) ↔ (¬ ∃ k, ∀ n, w n x ≤ k)
      apply not_congr
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, fun n ↦ ?_⟩
        have hdvd := (sphereWeightPushforward_dvd_iff hu (w n) _ _).mp dvd_rfl x rfl
        exact (Nat.le_of_dvd (hVPos n (U x)) ((dvd_mul_left _ _).trans hdvd)).trans (hk n)
      · rintro ⟨k, hk⟩
        refine ⟨sphereLocalDegree u x * k, fun n ↦ ?_⟩
        change sphereWeightPushforward u hu (w n) (U x) ≤ _
        rw [sphereWeightPullback_pushforward_degree hu (w n) x]
        apply Nat.mul_le_mul_left
        have hdvd : sphereWeightPullback u (v n) x ∣ w (n + 1) x := by
          rw [hStep]
          exact Nat.dvd_lcm_left _ _
        exact (Nat.le_of_dvd (hPos (n + 1) x) hdvd).trans (hk (n + 1))
    have hBFin : B.Finite := hSupportFin.subset fun x hx ↦ by
      by_contra hOut
      refine hx ⟨1, fun n ↦ ?_⟩
      exact le_of_eq (not_not.mp fun hn ↦ hOut (mem_iUnion.mpr ⟨n, hn⟩))
    have hA : U '' B = A := by rw [← hCover, hSurj.image_preimage]
    obtain ⟨x, hx⟩ : B.Nonempty := not_forall.mp hBound
    have hxA : x ∈ U ⁻¹' A := hCover.symm ▸ hx
    refine Or.inr ⟨A, B, ⟨U x, hxA⟩, hA ▸ hBFin.image U, hBFin,
      hCover, preimage_unboundedSphereWeights_subset hf hVPos hVFixed,
      preimage_unboundedSphereWeights_subset hg' hPos hFixed, ?_⟩
    intro y hy
    rintro ⟨k, hk⟩
    refine hy ⟨k, fun n ↦ ?_⟩
    have hSym := refineSphereWeights_symm hu (w n) y
    rw [← hStep] at hSym
    exact (hMono (Nat.le_succ n) y).trans (hSym ▸ hk (n + 1))

theorem evalRatFuncSphere_surjective_of_degree_pos {u : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) : Surjective (evalRatFuncSphere u) :=
  surjective_evalRat u.isCoprime_num_denom hu

theorem sphereLocalDegree_eq_of_singleton_fiber {u : RatFunc ℂ}
    (hu : 0 < RatFunc.ratDegree u) {x y : OnePoint ℂ}
    (h : evalRatFuncSphere u ⁻¹' {y} = {x}) : sphereLocalDegree u x = RatFunc.ratDegree u := by
  classical
  have he := finsum_sphereLocalDegree_fiber hu y
  rw [h, finsum_eq_single _ x (fun z hz ↦ by simp [hz]), indicator_of_mem (mem_singleton x)] at he
  exact he

/-- A finite backward invariant set is totally invariant. Each of its points
accounts for a full fiber, so Riemann–Hurwitz bounds the set by two points. -/
theorem sphere_finite_backwardInvariant {g : RatFunc ℂ} (hg : 2 ≤ RatFunc.ratDegree g)
    {B : Set (OnePoint ℂ)} (hFin : B.Finite) (hBack : evalRatFuncSphere g ⁻¹' B ⊆ B) :
    BijOn (evalRatFuncSphere g) B B ∧
      (∀ x ∈ B, sphereLocalDegree g x = RatFunc.ratDegree g) ∧ B.ncard ≤ 2 := by
  classical
  let G := evalRatFuncSphere g
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hImage : G '' (G ⁻¹' B) = B := (evalRatFuncSphere_surjective_of_degree_pos hg').image_preimage B
  have hCard : B.ncard ≤ (G ⁻¹' B).ncard :=
    (congrArg ncard hImage.symm).le.trans (ncard_image_le (hFin.subset hBack))
  have hPre : G ⁻¹' B = B := eq_of_subset_of_ncard_le hBack hCard hFin
  rw [hPre] at hImage
  have hInj : InjOn G B := injOn_of_ncard_image_eq (congrArg ncard hImage) hFin
  have hTot (x : OnePoint ℂ) (hx : x ∈ B) : sphereLocalDegree g x = RatFunc.ratDegree g := by
    apply sphereLocalDegree_eq_of_singleton_fiber hg'
    ext z
    change (G z = G x) ↔ z = x
    refine ⟨fun he ↦ hInj (hBack (show G z ∈ B from ?_)) hx he, congrArg G⟩
    rw [he]
    exact hImage ▸ mem_image_of_mem G hx
  refine ⟨⟨fun x hx ↦ hImage ▸ mem_image_of_mem G hx, hInj, fun y hy ↦ ?_⟩, hTot, ?_⟩
  · exact hImage.symm ▸ hy
  · let D := RatFunc.ratDegree g
    let e (x : OnePoint ℂ) := sphereLocalDegree g x - 1
    let E := {x | sphereLocalDegree g x ≠ 1}
    have hE : E.Finite := finite_sphereLocalDegree_ne_one hg'
    have hSub : hFin.toFinset ⊆ hE.toFinset := fun x hx ↦
      hE.mem_toFinset.mpr (by change sphereLocalDegree g x ≠ 1; rw [hTot x (hFin.mem_toFinset.mp hx)]; omega)
    have hSum := finsum_sphereLocalDegree_sub_one hg'
    rw [finsum_eq_sum_of_support_subset e (s := hE.toFinset) (by
      intro x hx
      apply hE.mem_toFinset.mpr
      intro he
      exact hx (by simp [e, he]))] at hSum
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg (f := e) hSub (fun _ _ _ ↦ Nat.zero_le _)
    have hSumB : (∑ x ∈ hFin.toFinset, e x) = B.ncard * (D - 1) := by
      calc
        _ = ∑ _x ∈ hFin.toFinset, (D - 1) := Finset.sum_congr rfl fun x hx ↦ by
          simp only [e, hTot x (hFin.mem_toFinset.mp hx), D]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
          ncard_eq_toFinset_card B hFin]
    rw [hSumB, hSum, show 2 * D - 2 = 2 * (D - 1) by dsimp only [D]; omega] at hLe
    exact (Nat.mul_le_mul_right_iff (by dsimp only [D]; omega : 0 < D - 1)).mp hLe

private theorem sphereFiberPolynomial_eq_power_of_totalDegree {g : RatFunc ℂ}
    (hg : 0 < RatFunc.ratDegree g) {a b : ℂ}
    (hImage : evalRatFuncSphere g (OnePoint.some a) = OnePoint.some b)
    (hDegree : sphereLocalDegree g (OnePoint.some a) = RatFunc.ratDegree g) :
    ∃ c : ℂ, c ≠ 0 ∧ sphereFiberPolynomial g (OnePoint.some b) = C c * (X - C a) ^ RatFunc.ratDegree g := by
  let p := sphereFiberPolynomial g (OnePoint.some b)
  let d := RatFunc.ratDegree g
  have hp : p ≠ 0 := sphereFiberPolynomial_ne_zero hg _
  change (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some a))).rootMultiplicity a = d at hDegree
  rw [hImage] at hDegree
  obtain ⟨q, hpq, _⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  change p.rootMultiplicity a = d at hDegree
  rw [hDegree] at hpq
  have hq : q ≠ 0 := by rintro rfl; simp at hpq; exact hp hpq
  have hLe := sphereFiberPolynomial_natDegree_le g (OnePoint.some b)
  change p.natDegree ≤ d at hLe
  rw [hpq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq,
    (monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one] at hLe
  have he := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  refine ⟨q.coeff 0, fun hz ↦ hq (by rw [he, hz, map_zero]), ?_⟩
  exact hpq.trans ((mul_comm _ _).trans (congrArg (· * (X - C a) ^ d) he))

private theorem conj_eq_of_eq_norm_sub {z a : ℂ} (ha : a.im ≠ 0)
    (h : ‖z - a‖ = ‖z - starRingEnd ℂ a‖) : starRingEnd ℂ z = z := by
  have hSq := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im] at hSq
  have hMul : z.im * a.im = 0 := by nlinarith only [hSq]
  have hz : z.im = 0 := (mul_eq_zero.mp hMul).resolve_right ha
  exact Complex.ext (by simp) (by simp [hz])

/-- A totally invariant nonreal conjugate pair is incompatible with a
real rational map of degree at least two acting bijectively on the real line. -/
theorem false_of_nonreal_totallyRamified_pair {g : RatFunc ℂ} (hg : 2 ≤ RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    {a b : ℂ} (ha : a.im ≠ 0)
    (hImageA : evalRatFuncSphere g (OnePoint.some a) = OnePoint.some b)
    (hImageB : evalRatFuncSphere g (OnePoint.some (starRingEnd ℂ a)) =
      OnePoint.some (starRingEnd ℂ b))
    (hDegA : sphereLocalDegree g (OnePoint.some a) = RatFunc.ratDegree g)
    (hDegB : sphereLocalDegree g (OnePoint.some (starRingEnd ℂ a)) = RatFunc.ratDegree g) : False := by
  classical
  have hg' : 0 < RatFunc.ratDegree g := by omega
  let d := RatFunc.ratDegree g
  let A := starRingEnd ℂ a
  let B := starRingEnd ℂ b
  obtain ⟨c, hc, hPolyA⟩ := sphereFiberPolynomial_eq_power_of_totalDegree hg' hImageA hDegA
  obtain ⟨e, _, hPolyB⟩ := sphereFiberPolynomial_eq_power_of_totalDegree hg' hImageB hDegB
  obtain ⟨y, hDegree, hSep, _, x, ⟨hx, hxReal⟩, hxUnique⟩ := exists_regular_real_fiber hg' hReal hBij
  let p := g.num - C (y : ℂ) * g.denom
  change p.natDegree = d at hDegree
  change p.Separable at hSep
  change p.IsRoot x at hx
  have hNormY : ‖(y : ℂ) - b‖ = ‖(y : ℂ) - B‖ := by
    rw [← Complex.norm_conj ((y : ℂ) - b), map_sub, Complex.conj_ofReal]
  have hNorm (z : ℂ) (hz : p.IsRoot z) : ‖c‖ * ‖z-a‖^d = ‖e‖ * ‖z-A‖^d := by
    have hValue : g.num.eval z = (y : ℂ) * g.denom.eval z := by
      simpa [p, IsRoot, sub_eq_zero] using hz
    have hEval (t k q : ℂ)
        (hP : sphereFiberPolynomial g (OnePoint.some q) = C k * (X - C t) ^ d) :
        ‖k‖ * ‖z - t‖ ^ d = ‖(y : ℂ) - q‖ * ‖g.denom.eval z‖ := by
      have he := congrArg (fun P : ℂ[X] ↦ P.eval z) hP
      simp only [sphereFiberPolynomial, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        hValue, ← sub_mul] at he
      simpa only [norm_mul, norm_pow] using (congrArg norm he).symm
    rw [hEval a c b hPolyA, hEval A e B hPolyB, hNormY]
  have hNormX : ‖x - a‖ = ‖x - A‖ := by
    rw [← Complex.norm_conj (x - a), map_sub, hxReal]
  have hXA : x ≠ a := fun h ↦ ha (by
    have he := congrArg Complex.im (show starRingEnd ℂ a = a from h ▸ hxReal)
    simp only [Complex.conj_im] at he
    linarith)
  have hCoeff : ‖c‖ = ‖e‖ := by
    have h := hNorm x hx
    rw [← hNormX] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXA))) h
  have hAll (z : ℂ) (hz : p.IsRoot z) : starRingEnd ℂ z = z := by
    have h := hNorm z hz
    rw [← hCoeff] at h
    apply conj_eq_of_eq_norm_sub ha
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hg'.ne').mp
      (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) h)
  have hp : p ≠ 0 := fun h ↦ by simpa [h] using hDegree.trans_ne hg'.ne'
  have hSub : p.roots.toFinset ⊆ {x} := by
    intro z hz
    rw [Finset.mem_singleton]
    have hpz := (mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
    exact hxUnique z ⟨hpz, hAll z hpz⟩
  have hCard : p.roots.toFinset.card ≤ 1 := by simpa using Finset.card_le_card hSub
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hDegree] at hCard
  omega

theorem sphere_finite_backwardInvariant_subset_real {g : RatFunc ℂ}
    (hg : 2 ≤ RatFunc.ratDegree g) (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    {B : Set (OnePoint ℂ)} (hFin : B.Finite)
    (hBack : evalRatFuncSphere g ⁻¹' B ⊆ B) (hConj : MapsTo sphereConj B B) :
    B ⊆ sphereRealLocus := by
  intro z hz
  by_contra hNonreal
  obtain ⟨hPerm, hDegree, hCard⟩ := sphere_finite_backwardInvariant hg hFin hBack
  have hNe : z ≠ sphereConj z := fun he ↦ hNonreal he.symm
  have hB : {z, sphereConj z} = B :=
    eq_of_subset_of_ncard_le (insert_subset hz (singleton_subset_iff.mpr (hConj hz)))
      (by simpa [ncard_pair hNe] using hCard) hFin
  cases z with
  | infty => exact hNonreal rfl
  | coe a =>
    have ha : a.im ≠ 0 := fun him ↦ hNonreal (by
      change OnePoint.some (starRingEnd ℂ a) = OnePoint.some a
      congr 1
      exact Complex.ext (by simp) (by simp [him]))
    have hG := hPerm.mapsTo hz
    rw [← hB] at hG
    have hGFin : evalRatFuncSphere g (OnePoint.some a) ≠ OnePoint.infty := by
      intro he
      rw [he] at hG
      simp [sphereConj, OnePoint.infty_ne_coe] at hG
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp hGFin
    have hg' : 0 < RatFunc.ratDegree g := by omega
    have hc := evalRatFuncSphere_conj hg'.ne' (OnePoint.some a) (f := g)
    rw [hReal, ← hb] at hc
    exact false_of_nonreal_totallyRamified_pair hg hReal hBij ha hb.symm hc
      (hDegree _ hz) (hDegree _ (hConj hz))

/-- For an unramified real oval the refinement yields a reflection-invariant
source and a positive-characteristic target on which the projection is a covering. -/
theorem exists_symmetric_orbifold_weights_of_primitive_real_semiconj {u g f : RatFunc ℂ}
    (hu : 2 ≤ RatFunc.ratDegree u) (hg : 2 ≤ RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    (hUInj : InjOn (evalRatFuncSphere u) sphereRealLocus)
    (hUnramified : ∀ x ∈ sphereRealLocus, sphereLocalDegree u x = 1) :
    ∃ ν μ : OnePoint ℂ → ℕ, (∀ x, 0 < ν x) ∧ (∀ y, 0 < μ y) ∧
      {x | ν x ≠ 1}.Finite ∧ {y | μ y ≠ 1}.Finite ∧
      0 < sphereOrbifoldEulerCharacteristic ν ∧ 0 < sphereOrbifoldEulerCharacteristic μ ∧
      sphereWeightPullback g ν = ν ∧ sphereWeightPullback f μ = μ ∧
      (∀ x, ν (sphereConj x) = ν x) ∧
      ∀ x, μ (evalRatFuncSphere u x) = ν x * sphereLocalDegree u x := by
  have hu' : 0 < RatFunc.ratDegree u := by omega
  have hSurj := evalRatFuncSphere_surjective_of_degree_pos hu'
  rcases exists_symmetric_orbifold_weights_or_backwardInvariant hu' hg hd hGen h hReal hBij hSurj with
    ⟨ν, μ, hν, hμ, hνFin, hμFin, hνEuler, hνFixed, hμFixed, hSym, hCover⟩ |
    ⟨A, B, ⟨y, hy⟩, _, hBFin, hPre, _, hBack, hConj⟩
  · have hEuler := (sphereOrbifoldEulerCharacteristic_le hu' hν hμ hνFin hμFin
      (fun x ↦ (hCover x).dvd)).2.mpr hCover
    have hPos : 0 < sphereOrbifoldEulerCharacteristic μ := by
      by_contra! hNonpos
      rw [hEuler] at hνEuler
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℚ) ≤ RatFunc.ratDegree u)
        hNonpos).not_gt hνEuler
    exact ⟨ν, μ, hν, hμ, hνFin, hμFin, hνEuler, hPos, hνFixed, hμFixed, hSym, hCover⟩
  · exfalso
    have hBReal := sphere_finite_backwardInvariant_subset_real hg hReal hBij hBFin hBack hConj
    obtain ⟨x, hx⟩ := hSurj y
    have hRealOfFiber (z : OnePoint ℂ) (hz : evalRatFuncSphere u z = y) : z ∈ sphereRealLocus := by
      apply hBReal
      rw [← hPre]
      change evalRatFuncSphere u z ∈ A
      rwa [hz]
    have hSingleton : evalRatFuncSphere u ⁻¹' {y} = {x} := by
      ext z
      change (evalRatFuncSphere u z = y) ↔ z = x
      exact ⟨fun hz ↦ hUInj (hRealOfFiber z hz) (hRealOfFiber x hx) (hz.trans hx.symm),
        fun hz ↦ hz.symm ▸ hx⟩
    have he := sphereLocalDegree_eq_of_singleton_fiber hu' hSingleton
    rw [hUnramified x (hRealOfFiber x hx)] at he
    omega

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Function Set
open scoped IntermediateField

/-- The positive target weights can be chosen with three marked points
or with two marked points of equal weight. -/
theorem exists_symmetric_orbifold_weights_with_spherical_support {u g f : RatFunc ℂ}
    (hu : 2 ≤ RatFunc.ratDegree u) (hg : 2 ≤ RatFunc.ratDegree g)
    (hd : RatFunc.ratDegree f = RatFunc.ratDegree g) (hGen : ℂ⟮u, g⟯ = ⊤)
    (h : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    (hUInj : InjOn (evalRatFuncSphere u) sphereRealLocus)
    (hUnramified : ∀ x ∈ sphereRealLocus, sphereLocalDegree u x = 1) :
    ∃ ν μ : OnePoint ℂ → ℕ, (∀ x, 0 < ν x) ∧ (∀ y, 0 < μ y) ∧
      {x | ν x ≠ 1}.Finite ∧ {y | μ y ≠ 1}.Finite ∧
      0 < sphereOrbifoldEulerCharacteristic ν ∧ 0 < sphereOrbifoldEulerCharacteristic μ ∧
      sphereWeightPullback g ν = ν ∧ sphereWeightPullback f μ = μ ∧
      (∀ x, ν (sphereConj x) = ν x) ∧
      (∀ x, μ (evalRatFuncSphere u x) = ν x * sphereLocalDegree u x) ∧
      ({y | μ y ≠ 1}.ncard = 3 ∨ ∃ a b, a ≠ b ∧ {y | μ y ≠ 1} = {a,b} ∧ μ a = μ b) := by
  have hu' : 0 < RatFunc.ratDegree u := by omega
  have hg' : 0 < RatFunc.ratDegree g := by omega
  let ν₀ := sphereSourceWeight u hu'
  let μ₀ := sphereTargetWeight u hu'
  let U := evalRatFuncSphere u
  let S := {y | μ₀ y ≠ 1}
  have hCard : 2 ≤ S.ncard := ncard_sphereTargetWeight_ne_one_ge_two hu
  by_cases hTwo : S.ncard ≤ 2
  · obtain ⟨a, b, hab, hS⟩ := ncard_eq_two.mp (hCard.antisymm' hTwo)
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ha, hb⟩ := sphereFiber_singletons_of_two_targetWeights hu' hab hS
    have hTriv (z : OnePoint ℂ) : ν₀ z = 1 := by
      have hCover := sphereSourceWeight_mul_degree hu' z
      change ν₀ z * sphereLocalDegree u z = μ₀ (U z) at hCover
      have he : μ₀ (U z) = sphereLocalDegree u z := by
        change sphereTargetWeight u hu' (U z) = sphereLocalDegree u z
        by_cases hM : U z ∈ S
        · rw [hS] at hM
          rcases (mem_insert_iff.mp hM) with haz | hbz
          · have hxz : z ∈ U ⁻¹' {a} := haz
            have hz : z = x := mem_singleton_iff.mp (hx ▸ hxz)
            rw [haz, ha, hz, sphereLocalDegree_eq_of_singleton_fiber hu' hx]
          · have hby : U z = b := hbz
            have hyz : z ∈ U ⁻¹' {b} := hby
            have hz : z = y := mem_singleton_iff.mp (hy ▸ hyz)
            rw [hby, hb, hz, sphereLocalDegree_eq_of_singleton_fiber hu' hy]
        · have hOne : sphereTargetWeight u hu' (U z) = 1 := not_not.mp hM
          rw [hOne]
          exact (Nat.dvd_one.mp (hOne ▸ sphereLocalDegree_dvd_targetWeight hu' z)).symm
      exact Nat.eq_of_mul_eq_mul_right (sphereLocalDegree_pos hu' z)
        (hCover.trans (he.trans (one_mul _).symm))
    have hFixed := sphereWeightPullback_eq_of_primitive_semiconj hu' hg' hd hGen h
    have hEuler := sphereOrbifoldEulerCharacteristic_pos_of_primitive_real_semiconj hu' hg hd hGen h hReal hBij
    exact ⟨ν₀, μ₀, sphereSourceWeight_pos hu', sphereTargetWeight_pos hu',
      finite_sphereSourceWeight_ne_one hu', finite_sphereTargetWeight_ne_one hu',
      hEuler.2.1, hEuler.1, hFixed.2, hFixed.1, fun z ↦ (hTriv _).trans (hTriv z).symm,
      fun z ↦ (sphereSourceWeight_mul_degree hu' z).symm,
      Or.inr ⟨a, b, hab, hS, ha.trans hb.symm⟩⟩
  · obtain ⟨ν, μ, hν, hμ, hνFin, hμFin, hνEuler, hμEuler, hνFixed, hμFixed, hSym, hCover⟩ :=
      exists_symmetric_orbifold_weights_of_primitive_real_semiconj hu hg hd hGen h hReal hBij hUInj hUnramified
    have hSub : S ⊆ {y | μ y ≠ 1} := by
      intro y hy he
      apply hy
      apply Nat.dvd_one.mp
      rw [← he]
      apply (sphereTargetWeight_dvd_iff hu' y _).mpr
      intro z hz
      change U z = y at hz
      rw [← hz, hCover]
      exact dvd_mul_left _ _
    have hUpper := (ncard_sphereOrbifold_support_le_of_nonneg hμ hμFin).2 hμEuler
    have hLower := ncard_le_ncard hSub hμFin
    exact ⟨ν, μ, hν, hμ, hνFin, hμFin, hνEuler, hμEuler, hνFixed, hμFixed, hSym, hCover,
      Or.inl (by omega)⟩

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set Polynomial
open scoped BigOperators Classical Polynomial

def sphereTripleWeights (i j k : ℕ) (y : OnePoint ℂ) : ℕ :=
  if y = OnePoint.some 0 then i else
    if y = OnePoint.some 1 then j else if y = OnePoint.infty then k else 1

private theorem sphereTripleWeights_pos {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (y : OnePoint ℂ) : 0 < sphereTripleWeights i j k y := by
  unfold sphereTripleWeights
  split_ifs <;> omega

private theorem finite_sphereTripleWeights_ne_one (i j k : ℕ) :
    {z | sphereTripleWeights i j k z ≠ 1}.Finite := by
  refine (((finite_singleton (OnePoint.infty : OnePoint ℂ)).insert
    (OnePoint.some 1)).insert (OnePoint.some 0)).subset ?_
  intro y hy
  by_contra h
  have hn : y ≠ OnePoint.some 0 ∧ y ≠ OnePoint.some 1 ∧ y ≠ OnePoint.infty := by
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using h
  exact hy (by simp [sphereTripleWeights, hn.1, hn.2.1, hn.2.2])

private theorem sphereOrbifoldEulerCharacteristic_triple (i j k : ℕ) :
    sphereOrbifoldEulerCharacteristic (sphereTripleWeights i j k) =
      (i : ℚ)⁻¹ + (j : ℚ)⁻¹ + (k : ℚ)⁻¹ - 1 := by
  classical
  let s : Finset (OnePoint ℂ) := {OnePoint.some 0, OnePoint.some 1, OnePoint.infty}
  let b (y : OnePoint ℂ) := 1 - (sphereTripleWeights i j k y : ℚ)⁻¹
  have h0 : (OnePoint.some (0 : ℂ)) ≠ OnePoint.some 1 := fun he ↦
    zero_ne_one (OnePoint.coe_injective he)
  have h1 := OnePoint.coe_ne_infty (1 : ℂ)
  have h2 := OnePoint.coe_ne_infty (0 : ℂ)
  have hSupp : support b ⊆ (↑s : Set (OnePoint ℂ)) := by
    intro y hy
    by_contra h
    have hn : y ≠ OnePoint.some 0 ∧ y ≠ OnePoint.some 1 ∧ y ≠ OnePoint.infty := by
      simpa [s] using h
    exact hy (by simp [b, sphereTripleWeights, hn.1, hn.2.1, hn.2.2])
  change 2 - (∑ᶠ y, b y) = _
  rw [finsum_eq_sum_of_support_subset b hSupp]
  simp [s, b, sphereTripleWeights, h0, h0.symm, h1, h2, h1.symm, h2.symm]
  ring

private theorem dvd_degrees_of_polynomial_power {p q : ℂ[X]} {c : ℂ} {n : ℕ} (hp : p ≠ 0)
    (hn : 0 < n) (he : p = C c * q ^ n) :
    (n ∣ p.natDegree) ∧ ∀ x, n ∣ p.rootMultiplicity x := by
  have hc : c ≠ 0 := by rintro rfl; simp at he; exact hp he
  have hq : q ≠ 0 := by rintro rfl; simp [hn.ne'] at he; exact hp he
  constructor
  · rw [he, natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc), natDegree_pow]
    exact dvd_mul_right _ _
  · intro x
    have hne : C c * q ^ n ≠ 0 := he ▸ hp
    rw [he, rootMultiplicity_mul hne, rootMultiplicity_C, zero_add,
      rootMultiplicity_pow hq]
    exact dvd_mul_right _ _

private theorem isCoprime_of_no_common_complex_root {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hRoot : ∀ z, P.eval z = 0 → Q.eval z ≠ 0) : IsCoprime P Q := by
  classical
  let g := EuclideanDomain.gcd P Q
  have hgdP : g ∣ P := EuclideanDomain.gcd_dvd_left _ _
  have hgdQ : g ∣ Q := EuclideanDomain.gcd_dvd_right _ _
  have hg : g ≠ 0 := fun he ↦ hQ (zero_dvd_iff.mp (he ▸ hgdQ))
  apply EuclideanDomain.gcd_isUnit_iff.mp
  by_contra hUnit
  have hdeg : g.degree ≠ 0 := fun he ↦ hUnit (isUnit_iff_degree_eq_zero.mpr he)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g hdeg
  exact hRoot x (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hgdP))
    (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hgdQ))

/-- Projective fiber powers certify a spherical orbifold cover. The Euler
characteristic equality rules out any additional ramification. -/
theorem exists_sphereOrbifold_cover_of_power_polynomials
    {P Q A B C₀ : ℂ[X]} {i j k D : ℕ} {a b c : ℂ}
    (hCoprime : IsCoprime P Q) (hQ : Q ≠ 0)
    (hDegree : max P.natDegree Q.natDegree = D) (hD : 0 < D)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hiD : i ∣ D) (hjD : j ∣ D) (hkD : k ∣ D)
    (hχ : (D : ℚ) * ((i : ℚ)⁻¹ + (j : ℚ)⁻¹ + (k : ℚ)⁻¹ - 1) = 2)
    (hZero : P = C a * A ^ i) (hOne : P - Q = C b * B ^ j)
    (hInf : Q = C c * C₀ ^ k) :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = D ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights i j k (evalRatFuncSphere g z) := by
  classical
  let g : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  let s := Q.leadingCoeff⁻¹
  have hs : IsUnit s := isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hQ))
  have hGcd : gcd P Q = 1 := by
    rw [← normalize_gcd, normalize_eq_one]
    exact gcd_isUnit_iff_isRelPrime.mpr hCoprime.isRelPrime
  have hn : g.num = C s * P := by simp [g, s, RatFunc.num_div, hGcd]
  have hd : g.denom = C s * Q := by simp [g, s, RatFunc.denom_div _ hQ, hGcd]
  have hDeg : RatFunc.ratDegree g = D := by
    rw [RatFunc.ratDegree_def, hn, hd, natDegree_C_mul_of_isUnit hs,
      natDegree_C_mul_of_isUnit hs, hDegree]
  have hg : 0 < RatFunc.ratDegree g := hDeg.symm ▸ hD
  let ν := sphereTripleWeights i j k
  have hPower (y : OnePoint ℂ) (hy : y ∈ ({OnePoint.some 0, OnePoint.some 1, OnePoint.infty} :
      Set (OnePoint ℂ))) :
      ∃ a' p, sphereFiberPolynomial g y = C a' * p ^ ν y := by
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | he | he
    · refine ⟨s * a, A, ?_⟩
      have hν : ν (OnePoint.some 0) = i := by simp [ν, sphereTripleWeights]
      rw [hν]
      simp only [sphereFiberPolynomial, map_zero, zero_mul, sub_zero, hn]
      rw [hZero, ← mul_assoc, ← map_mul]
    · subst y
      refine ⟨s * b, B, ?_⟩
      have hν : ν (OnePoint.some 1) = j := by norm_num [ν, sphereTripleWeights]
      rw [hν]
      simp only [sphereFiberPolynomial, map_one, one_mul, hn, hd]
      rw [← mul_sub, hOne, ← mul_assoc, ← map_mul]
    · subst y
      refine ⟨s * c, C₀, ?_⟩
      have hν : ν OnePoint.infty = k := by
        simp [ν, sphereTripleWeights, OnePoint.infty_ne_coe]
      rw [hν]
      change g.denom = _
      rw [hd, hInf, ← mul_assoc, ← map_mul]
  have hDiv (z : OnePoint ℂ) : ν (evalRatFuncSphere g z) ∣ sphereLocalDegree g z := by
    let y := evalRatFuncSphere g z
    by_cases hy : y ∈ ({OnePoint.some 0, OnePoint.some 1, OnePoint.infty} : Set (OnePoint ℂ))
    · obtain ⟨b', p, he⟩ := hPower y hy
      have hp := dvd_degrees_of_polynomial_power (sphereFiberPolynomial_ne_zero hg y)
        (sphereTripleWeights_pos hi hj hk y) he
      have hν : ν y ∣ D := by
        unfold ν sphereTripleWeights
        split_ifs <;> first | assumption | exact one_dvd _
      cases z with
      | infty =>
        change ν y ∣ RatFunc.ratDegree g - (sphereFiberPolynomial g y).natDegree
        rw [hDeg]
        exact Nat.dvd_sub hν hp.1
      | coe x => exact hp.2 x
    · have hn : y ≠ OnePoint.some 0 ∧ y ≠ OnePoint.some 1 ∧ y ≠ OnePoint.infty := by
        simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hy
      change ν y ∣ _
      simp [ν, sphereTripleWeights, hn.1, hn.2.1, hn.2.2]
  refine ⟨g, hDeg, fun z ↦ ?_⟩
  have he := (sphereOrbifoldEulerCharacteristic_le hg (ν := fun _ ↦ 1) (μ := ν)
    (fun _ ↦ Nat.one_pos) (sphereTripleWeights_pos hi hj hk) (by simp)
    (finite_sphereTripleWeights_ne_one i j k) (by simpa using hDiv)).2
  have hEuler : sphereOrbifoldEulerCharacteristic (fun _ ↦ 1) =
      RatFunc.ratDegree g * sphereOrbifoldEulerCharacteristic ν := by
    rw [hDeg, sphereOrbifoldEulerCharacteristic_triple, hχ]
    simp [sphereOrbifoldEulerCharacteristic]
  simpa using (he.mp hEuler z).symm

theorem exists_cyclic_sphereOrbifold_cover {n : ℕ} (hn : 0 < n) :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = n ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights n 1 n (evalRatFuncSphere g z) := by
  refine exists_sphereOrbifold_cover_of_power_polynomials
    (P := X ^ n) (Q := 1) (A := X) (B := X ^ n - 1) (C₀ := 1)
    (a := 1) (b := 1) (c := 1) (D := n)
    isCoprime_one_right one_ne_zero (by simp) hn hn Nat.one_pos hn
    dvd_rfl (one_dvd _) dvd_rfl ?_ (by simp) (by simp) (by simp)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem exists_dihedral_sphereOrbifold_cover {n : ℕ} (hn : 0 < n) :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = 2 * n ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights 2 2 n (evalRatFuncSphere g z) := by
  let Z : ℂ[X] := X ^ n
  let P := (Z + 1) ^ 2
  let Q := C (4 : ℂ) * Z
  have hZ : Z.natDegree = n := by simp [Z]
  have hQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ X_ne_zero)
  have hCoprime : IsCoprime P Q := by
    apply isCoprime_of_no_common_complex_root hQ
    intro z hP hQz
    have hz : z ^ n = 0 := by simpa [Q, Z] using hQz
    simp [P, Z, hz] at hP
  have hDegree : max P.natDegree Q.natDegree = 2 * n := by
    have hP : P.natDegree = 2 * n := by
      rw [show P = (Z + C 1) ^ 2 by simp [P], natDegree_pow, natDegree_add_C, hZ]
    have hQ' : Q.natDegree = n := by
      rw [show Q = C (4 : ℂ) * Z from rfl,
        natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num)), hZ]
    rw [hP, hQ', max_eq_left (by omega)]
  have hOne : P - Q = C 1 * (Z - 1) ^ 2 := by
    simp only [P, Q, map_ofNat, map_one, one_mul]
    ring
  refine exists_sphereOrbifold_cover_of_power_polynomials
    (A := Z + 1) (B := Z - 1) (C₀ := X) (a := 1) (b := 1) (c := 4)
    hCoprime hQ hDegree (by omega) (by decide) (by decide) hn
    (dvd_mul_right 2 n) (dvd_mul_right 2 n) (dvd_mul_left n 2) ?_ (by simp [P]) hOne rfl
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  norm_num
  field_simp

theorem exists_tetrahedral_sphereOrbifold_cover :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = 12 ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights 3 2 3 (evalRatFuncSphere g z) := by
  let a : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  have haSq : a ^ 2 = -3 := by
    dsimp only [a]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha : a ≠ 0 := fun h ↦ by norm_num [h] at haSq
  let A : ℂ[X] := X ^ 4 + C (2 * a) * X ^ 2 + 1
  let B : ℂ[X] := X ^ 4 - C (2 * a) * X ^ 2 + 1
  let P := A ^ 3
  let Q := B ^ 3
  have hAD : A.natDegree = 4 := by dsimp [A]; compute_degree!
  have hBD : B.natDegree = 4 := by dsimp [B]; compute_degree!
  have hQ : Q ≠ 0 := pow_ne_zero _ (by intro h; simp [h] at hBD)
  have hCoprime : IsCoprime P Q := by
    apply isCoprime_of_no_common_complex_root hQ
    intro z hp hq
    have heA : z ^ 4 + (2 * a) * z ^ 2 + 1 = 0 := by simpa [P, A] using hp
    have heB : z ^ 4 - (2 * a) * z ^ 2 + 1 = 0 := by simpa [Q, B] using hq
    have hAz : 4 * a * z ^ 2 = 0 := by linear_combination heA - heB
    have hz : z = 0 := by
      have h4 : (4 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha
      simpa using (mul_eq_zero.mp hAz).resolve_left h4
    simp [hz] at heA
  have hOne : P - Q = C (12 * a) * (X * (X ^ 4 - 1)) ^ 2 := by
    have hSq : (C a : ℂ[X]) ^ 2 = -3 := by
      rw [← map_pow, haSq, map_neg, map_ofNat]
    simp only [P, Q, A, B, map_mul, map_ofNat]
    linear_combination 16 * C a * X ^ 6 * hSq
  exact exists_sphereOrbifold_cover_of_power_polynomials
    (A := A) (B := X * (X ^ 4 - 1)) (C₀ := B)
    (a := 1) (b := 12 * a) (c := 1) hCoprime hQ
    (by simp [P, Q, natDegree_pow, hAD, hBD]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by simp [P]) hOne (by simp [Q])

theorem exists_octahedral_sphereOrbifold_cover :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = 24 ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights 3 2 4 (evalRatFuncSphere g z) := by
  let A : ℂ[X] := X^8 + 14 * X^4 + 1
  let B : ℂ[X] := X^12 - 33 * X^8 - 33 * X^4 + 1
  let H : ℂ[X] := X * (X^4 - 1)
  let P := A^3
  let Q := C (108 : ℂ) * H^4
  have hAD : A.natDegree = 8 := by dsimp [A]; compute_degree!
  have hHD : H.natDegree = 5 := by dsimp [H]; compute_degree!
  have hQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num))
    (pow_ne_zero _ (by intro he; simp [he] at hHD))
  have hCoprime : IsCoprime P Q := by
    apply isCoprime_of_no_common_complex_root hQ
    intro z hp hq
    have ha : z^8 + 14 * z^4 + 1 = 0 := by simpa [P, A] using hp
    have he : z = 0 ∨ z^4 = 1 := by
      simpa [Q, H, mul_eq_zero, sub_eq_zero] using hq
    rcases he with rfl | he
    · norm_num at ha
    · rw [show z ^ 8 = (z ^ 4) ^ 2 by rw [← pow_mul], he] at ha
      norm_num at ha
  have hOne : P - Q = C 1 * B^2 := by
    simp only [P, Q, A, H, B, map_one, map_ofNat, one_mul]
    ring
  have hDegree : max P.natDegree Q.natDegree = 24 := by
    simp [P, Q, natDegree_pow, hAD, hHD,
      natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (108 : ℂ) ≠ 0))]
  exact exists_sphereOrbifold_cover_of_power_polynomials
    (A := A) (B := B) (C₀ := H) (a := 1) (b := 1) (c := 108) hCoprime hQ hDegree
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by simp [P]) hOne rfl

-- Source: https://arxiv.org/abs/2102.01019 (Klein's icosahedral polynomial identity)
theorem exists_icosahedral_sphereOrbifold_cover :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = 60 ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights 3 2 5 (evalRatFuncSphere g z) := by
  let Y : ℂ[X] := X^5
  let R := Y^2 + 11 * Y - 1
  let F := X * R
  let H := Y^4 - 228 * Y^3 + 494 * Y^2 + 228 * Y + 1
  let T := Y^6 + 522 * Y^5 - 10005 * Y^4 - 10005 * Y^2 - 522 * Y + 1
  let P := H^3
  let Q := C (-1728 : ℂ) * F^5
  have hHD : H.natDegree = 20 := by dsimp [H, Y]; compute_degree!
  have hFD : F.natDegree = 11 := by dsimp [F, R, Y]; compute_degree!
  have hQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num))
    (pow_ne_zero _ (by intro he; simp [he] at hFD))
  have hCoprime : IsCoprime P Q := by
    apply isCoprime_of_no_common_complex_root hQ
    intro z hp hq
    let y := z^5
    have hh : y^4 - 228*y^3 + 494*y^2 + 228*y + 1 = 0 := by simpa [P, H, Y, y] using hp
    have hF : z = 0 ∨ y^2 + 11*y - 1 = 0 := by
      simpa [Q, F, R, Y, y, mul_eq_zero, sub_eq_zero] using hq
    rcases hF with rfl | hr
    · norm_num [y] at hh
    · have he : (3125 : ℂ) - 34375 * y = 0 := by
        linear_combination hh - (y^2 - 239*y + 3124) * hr
      have hY : y = 1 / 11 := by linear_combination -he / 34375
      norm_num [hY] at hr
  have hOne : P - Q = C 1 * T^2 := by
    simp only [P, Q, H, F, R, T, Y, map_neg, map_ofNat, map_one, one_mul]
    ring
  have hDegree : max P.natDegree Q.natDegree = 60 := by
    change max (H^3).natDegree (C (-1728 : ℂ) * F^5).natDegree = 60
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by norm_num : (-1728 : ℂ) ≠ 0)),
      natDegree_pow, natDegree_pow, hHD, hFD]
    norm_num
  exact exists_sphereOrbifold_cover_of_power_polynomials
    (A := H) (B := T) (C₀ := F) (a := 1) (b := 1) (c := -1728) hCoprime hQ hDegree
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by simp [P]) hOne rfl

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial Filter
open scoped BigOperators Manifold ContDiff Topology ENNReal Polynomial

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

private theorem sphereOrbifoldEulerCharacteristic_nonpos_of_three {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite)
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (ha : i ≤ ν a) (hb : j ≤ ν b) (hc : k ≤ ν c)
    (hL : (i : ℚ)⁻¹ + (j : ℚ)⁻¹ + (k : ℚ)⁻¹ ≤ 1) :
    sphereOrbifoldEulerCharacteristic ν ≤ 0 := by
  classical
  let A (z : OnePoint ℂ) : ℚ := 1 - (ν z : ℚ)⁻¹
  have hInv (n : ℕ) (hn : 0 < n) (z : OnePoint ℂ) (hz : n ≤ ν z) : (ν z : ℚ)⁻¹ ≤ (n : ℚ)⁻¹ := by
    have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
    have hz' : (n : ℚ) ≤ ν z := by exact_mod_cast hz
    simpa only [one_div] using one_div_le_one_div_of_le hn' hz'
  have hA (z : OnePoint ℂ) : 0 ≤ A z := by
    have hh := hInv 1 one_pos z (hPos z)
    simpa [A, sub_nonneg] using hh
  have hSupport : support A ⊆ (↑hFin.toFinset : Set (OnePoint ℂ)) :=
    fun z hz ↦ hFin.mem_toFinset.mpr (fun h ↦ hz (by simp [A, h]))
  let s : Finset (OnePoint ℂ) := {a, b, c}
  have hSub : s ⊆ hFin.toFinset := by
    intro z hz
    have hZ : z = a ∨ z = b ∨ z = c := by simpa [s] using hz
    rcases hZ with rfl | rfl | rfl <;> apply hFin.mem_toFinset.mpr <;> change ν _ ≠ 1 <;> omega
  have hSum : A a + A b + A c ≤ ∑ᶠ z, A z := by
    rw [finsum_eq_sum_of_support_subset A hSupport]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := A) hSub (fun z _ _ ↦ hA z)
    simpa [s, hab, hac, hbc, add_assoc] using h
  have h₁ := hInv i (by omega) a ha
  have h₂ := hInv j (by omega) b hb
  have h₃ := hInv k (by omega) c hc
  change 2 - (∑ᶠ z, A z) ≤ 0
  dsimp only [A] at hSum
  linarith only [hL, h₁, h₂, h₃, hSum]

theorem sphereOrbifold_sorted_triple_of_euler_pos {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ z, 0 < ν z) (hFin : {z | ν z ≠ 1}.Finite)
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 2 ≤ ν a) (hb : ν a ≤ ν b) (hc : ν b ≤ ν c)
    (hEuler : 0 < sphereOrbifoldEulerCharacteristic ν) :
    ν a = 2 ∧ (ν b = 2 ∨ (ν b = 3 ∧ ν c ≤ 5)) := by
  have hA : ν a = 2 := by
    by_contra h
    have hn : 3 ≤ ν a := by omega
    exact hEuler.not_ge (sphereOrbifoldEulerCharacteristic_nonpos_of_three hPos hFin hab hac hbc
      (by decide) (by decide) (by decide) hn (hn.trans hb) (hn.trans (hb.trans hc)) (by norm_num))
  refine ⟨hA, ?_⟩
  by_cases hB : ν b = 2
  · exact Or.inl hB
  have hB3 : ν b = 3 := by
    by_contra h
    have hn : 4 ≤ ν b := by omega
    exact hEuler.not_ge (sphereOrbifoldEulerCharacteristic_nonpos_of_three hPos hFin hab hac hbc
      (by decide) (by decide) (by decide) ha hn (hn.trans hc) (by norm_num))
  refine Or.inr ⟨hB3, ?_⟩
  by_contra! h
  exact hEuler.not_ge (sphereOrbifoldEulerCharacteristic_nonpos_of_three hPos hFin hab hac hbc
    (by decide) (by decide) (by decide) ha hB3.ge (by omega : 6 ≤ ν c) (by norm_num))

private theorem exists_sphereEquiv_to_three {a b c : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      e (OnePoint.some 0) = a ∧ e (OnePoint.some 1) = b ∧ e OnePoint.infty = c := by
  let s : Set (OnePoint ℂ) := {a,b,c}
  have hFin : s.Finite := ((finite_singleton c).insert b).insert a
  obtain ⟨p, hp⟩ := (hFin.preimage OnePoint.coe_injective.injOn).exists_notMem
  have hDet : (0 : ℂ) * (-p) - 1 * 1 ≠ 0 := by norm_num
  let m := OMA.S_mo_116040.linearSphereEquiv hDet
  have hPole : m (OnePoint.some p) = OnePoint.infty := by
    change OMA.S_mo_116040.linearSphereEquiv hDet (OnePoint.some p) = _
    rw [OMA.S_mo_116040.linearSphereEquiv_apply_coe]
    simp
  have hVal (z : OnePoint ℂ) (hz : z ∈ s) : m z ≠ OnePoint.infty := by
    intro he
    apply hp
    change OnePoint.some p ∈ s
    exact m.injective (he.trans hPole.symm) ▸ hz
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp (hVal a (by simp [s]))
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp (hVal b (by simp [s]))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hVal c (by simp [s]))
  have hNe {v w : OnePoint ℂ} {v' w' : ℂ} (hv : OnePoint.some v' = m v)
      (hw : OnePoint.some w' = m w) (h : v ≠ w) : v' ≠ w' := fun he ↦
    h (m.injective (hv.symm.trans ((congrArg OnePoint.some he).trans hw)))
  obtain ⟨e, h0, h1, h2⟩ := OMA.S_mo_116040.exists_sphereEquiv_zero_one_infty
    (hNe hx hy hab) (hNe hx hz hac) (hNe hy hz hbc)
  refine ⟨e.trans m.symm, ?_, ?_, ?_⟩
  · change m.symm (e (OnePoint.some 0)) = a
    rw [h0, hx, m.symm_apply_apply]
  · change m.symm (e (OnePoint.some 1)) = b
    rw [h1, hy, m.symm_apply_apply]
  · change m.symm (e OnePoint.infty) = c
    rw [h2, hz, m.symm_apply_apply]

private theorem exists_rational_model_sphere_diffeomorph
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω) :
    ∃ r : RatFunc ℂ, 0 < RatFunc.ratDegree r ∧ evalRatFuncSphere r = e ∧
      ∀ z, sphereLocalDegree r z = 1 := by
  have hNonconstant : ∃ x y, e x ≠ e y :=
    ⟨OnePoint.some 0, OnePoint.infty, fun he ↦ OnePoint.coe_ne_infty 0 (e.injective he)⟩
  obtain ⟨P,Q,hC,hd,hE⟩ := exists_polynomials_of_holomorphic_sphere e.contMDiff hNonconstant
  have hQ := OMA.S_mo_116040.polynomialFraction_denom_ne_zero hC hd
  let r := OMA.S_mo_116040.polynomialFraction P Q
  have hr : 0 < RatFunc.ratDegree r := by
    rw [RatFunc.ratDegree_def, OMA.S_mo_116040.polynomialFraction_degree hC hQ]
    exact hd
  have he : evalRatFuncSphere r = e :=
    (hE.trans (OMA.S_mo_116040.evalRat_eq_evalRatFuncSphere hC hd hQ)).symm
  exact ⟨r, hr, he, fun z ↦ sphereLocalDegree_eq_one_of_locally_injective hr z
    ⟨univ, univ_mem, he.symm ▸ e.injective.injOn⟩⟩

private theorem exists_sphereOrbifold_cover_of_normalized_weights {ν : OnePoint ℂ → ℕ}
    {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hSupport : {z | ν z ≠ 1} ⊆ {a,b,c}) {i j k : ℕ}
    (ha : ν a = i) (hb : ν b = j) (hc : ν c = k)
    (hMap : ∃ g : RatFunc ℂ, 0 < RatFunc.ratDegree g ∧
      ∀ z, sphereLocalDegree g z = sphereTripleWeights i j k (evalRatFuncSphere g z)) :
    ∃ g : RatFunc ℂ, 0 < RatFunc.ratDegree g ∧
      ∀ z, sphereLocalDegree g z = ν (evalRatFuncSphere g z) := by
  obtain ⟨e, h0, h1, h2⟩ := exists_sphereEquiv_to_three hab hac hbc
  obtain ⟨r, hR, hEq, hUnramified⟩ := exists_rational_model_sphere_diffeomorph e
  obtain ⟨g, hg, hCov⟩ := hMap
  have hν (z : OnePoint ℂ) : ν (e z) = sphereTripleWeights i j k z := by
    by_cases hZ : z = OnePoint.some 0
    · subst z
      simp [h0, ha, sphereTripleWeights]
    by_cases hO : z = OnePoint.some 1
    · subst z
      simp [h1, hb, hZ, sphereTripleWeights]
    by_cases hI : z = OnePoint.infty
    · subst z
      simp [h2, hc, hZ, hO, sphereTripleWeights]
    have hn : ν (e z) = 1 := by
      by_contra h
      have hm := hSupport h
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with hx | hx | hx
      · exact hZ (e.injective (hx.trans h0.symm))
      · exact hO (e.injective (hx.trans h1.symm))
      · exact hI (e.injective (hx.trans h2.symm))
    simp [sphereTripleWeights, hZ, hO, hI, hn]
  let G := RatFunc.ratComp r g
  have hG : 0 < RatFunc.ratDegree G := by
    change 0 < RatFunc.ratDegree (RatFunc.ratComp r g)
    rw [RatFunc.ratDegree_ratComp_eq_mul _ hg.ne']
    exact Nat.mul_pos hR hg
  have hComp : evalRatFuncSphere G = evalRatFuncSphere r ∘ evalRatFuncSphere g :=
    OMA.S_mo_116040.evalRatFuncSphere_ratComp r g hg.ne'
  refine ⟨G, hG, fun z ↦ ?_⟩
  have he := sphereLocalDegree_of_chart_comp hR hg z
  rw [← hComp, hUnramified, one_mul] at he
  have hDeg : sphereLocalDegree G z = sphereLocalDegree g z := by
    exact_mod_cast (sphereLocalDegree_eq_analyticOrder hG z).symm.trans he
  rw [hDeg, hCov, hComp, hEq, comp_apply, hν]

private theorem exists_sorted_spherical_support {ν : OnePoint ℂ → ℕ}
    (hFin : {z | ν z ≠ 1}.Finite) (hCard : {z | ν z ≠ 1}.ncard = 3) :
    ∃ a b c : OnePoint ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {z | ν z ≠ 1} = {a,b,c} ∧
      ν a ≤ ν b ∧ ν b ≤ ν c := by
  let S := {z | ν z ≠ 1}
  obtain ⟨a, ha, hMin⟩ := exists_min_image S ν hFin ((ncard_pos hFin).mp (by simp [hCard]))
  have hCard' : (S \ {a}).ncard = 2 := by rw [ncard_sdiff_singleton_of_mem ha]; exact congrArg (· - 1) hCard
  obtain ⟨b, c, hbc, hEq⟩ := ncard_eq_two.mp hCard'
  have hb : b ∈ S \ {a} := hEq.symm ▸ mem_insert b _
  have hc : c ∈ S \ {a} := hEq.symm ▸ mem_insert_of_mem _ (mem_singleton c)
  have hS : S = {a,b,c} := by rw [← hEq, insert_sdiff_singleton, insert_eq_of_mem ha]
  have hab : a ≠ b := fun he ↦ hb.2 (he ▸ mem_singleton a)
  have hac : a ≠ c := fun he ↦ hc.2 (he ▸ mem_singleton a)
  by_cases hle : ν b ≤ ν c
  · exact ⟨a,b,c,hab,hac,hbc,hS,hMin b hb.1,hle⟩
  · exact ⟨a,c,b,hac,hab,hbc.symm,hS.trans (by ext z; simp [or_comm]),hMin c hc.1,le_of_not_ge hle⟩

/-- Every positive finite weight function with three marked points, or with
two equally weighted marks, admits a rational spherical cover. -/
theorem exists_sphereOrbifold_cover_of_two_equal_or_three {ν : OnePoint ℂ → ℕ}
    (hPos : ∀ y, 0 < ν y) (hFin : {y | ν y ≠ 1}.Finite)
    (hEuler : 0 < sphereOrbifoldEulerCharacteristic ν)
    (hSupport : {y | ν y ≠ 1}.ncard = 3 ∨
      ∃ a b, a ≠ b ∧ {y | ν y ≠ 1} = {a,b} ∧ ν a = ν b) :
    ∃ g : RatFunc ℂ, 0 < RatFunc.ratDegree g ∧
      ∀ z, sphereLocalDegree g z = ν (evalRatFuncSphere g z) := by
  rcases hSupport with hThree | ⟨a,b,hab,hPair,he⟩
  · obtain ⟨a,b,c,hab,hac,hbc,hS,hAB,hBC⟩ := exists_sorted_spherical_support hFin hThree
    have ha : 2 ≤ ν a := by
      have he : a ∈ {z | ν z ≠ 1} := hS.symm ▸ mem_insert a _
      have hp := hPos a
      change ν a ≠ 1 at he
      omega
    obtain ⟨ha2, hb2 | ⟨hb3, hc5⟩⟩ :=
      sphereOrbifold_sorted_triple_of_euler_pos hPos hFin hab hac hbc ha hAB hBC hEuler
    · apply exists_sphereOrbifold_cover_of_normalized_weights hab hac hbc hS.subset ha2 hb2 (rfl : ν c = ν c)
      obtain ⟨g, hg, hCov⟩ := exists_dihedral_sphereOrbifold_cover (hPos c)
      exact ⟨g, hg.symm ▸ Nat.mul_pos (by decide) (hPos c), hCov⟩
    · have hSub : {z | ν z ≠ 1} ⊆ {b,a,c} := by
        rw [hS]
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at *
        tauto
      have hCases : ν c = 3 ∨ ν c = 4 ∨ ν c = 5 := by omega
      rcases hCases with h | h | h
      · apply exists_sphereOrbifold_cover_of_normalized_weights hab.symm hbc hac hSub hb3 ha2 h
        obtain ⟨g, hg, hCov⟩ := exists_tetrahedral_sphereOrbifold_cover
        exact ⟨g, by omega, hCov⟩
      · apply exists_sphereOrbifold_cover_of_normalized_weights hab.symm hbc hac hSub hb3 ha2 h
        obtain ⟨g, hg, hCov⟩ := exists_octahedral_sphereOrbifold_cover
        exact ⟨g, by omega, hCov⟩
      · apply exists_sphereOrbifold_cover_of_normalized_weights hab.symm hbc hac hSub hb3 ha2 h
        obtain ⟨g, hg, hCov⟩ := exists_icosahedral_sphereOrbifold_cover
        exact ⟨g, by omega, hCov⟩
  · obtain ⟨c, hc⟩ := hFin.exists_notMem
    have hPairC : c ∉ ({a,b} : Set (OnePoint ℂ)) := hPair ▸ hc
    have hca : a ≠ c := fun he ↦ hPairC (he ▸ mem_insert _ _)
    have hcb : c ≠ b := fun he ↦ hPairC (he.symm ▸ mem_insert_of_mem _ (mem_singleton b))
    have hSub : {z | ν z ≠ 1} ⊆ {a,c,b} := by
      rw [hPair]
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at *
      tauto
    apply exists_sphereOrbifold_cover_of_normalized_weights hca hab hcb hSub rfl (not_not.mp hc) he.symm
    obtain ⟨g, hg, hCov⟩ := exists_cyclic_sphereOrbifold_cover (hPos a)
    exact ⟨g, hg.symm ▸ hPos a, hCov⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set Topology
open scoped Topology IntermediateField

private theorem isCoveringMapOn_rational {r : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r)
    {U : Set (OnePoint ℂ)} (hReg : ∀ z, evalRatFuncSphere r z ∈ U → sphereLocalDegree r z = 1) :
    IsCoveringMapOn (evalRatFuncSphere r) U := by
  let F := evalRatFuncSphere r
  have hF := continuous_evalRatFuncSphere r
  refine hF.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun z _ ↦ evalRat_finite_fiber r.isCoprime_num_denom hr z) ?_
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  let e := sphereDegreeChart x
  let A := sphereDegreeGerm F x
  let a := e x
  obtain ⟨k, hk, _, hk', hPower⟩ := exists_local_power_coordinate_of_order
    (analyticAt_sphereDegreeGerm hr x) ((sphereLocalDegree_eq_analyticOrder hr x).trans (by rw [hReg x hx]))
  let L := hk.hasStrictDerivAt.localInverse _ _ _ hk'
  have hL : ∀ᶠ w in 𝓝 a, L (k w) = w := hk.hasStrictDerivAt.eventually_left_inverse hk'
  have hE : Tendsto e (𝓝 x) (𝓝 a) := e.continuousAt (mem_sphereDegreeChart x)
  let V := {z | z ∈ e.source ∧ A (e z) = A a + k (e z) ∧ L (k (e z)) = e z}
  have hV : V ∈ 𝓝 x := by
    filter_upwards [e.open_source.mem_nhds (mem_sphereDegreeChart x), hE.eventually hPower,
      hE.eventually hL] with z hz hp hleft
    exact ⟨hz, by simpa only [pow_one] using hp, hleft⟩
  obtain ⟨W,hWV,hW,hxW⟩ := mem_nhds_iff.mp hV
  refine ⟨W,hW.mem_nhds hxW, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hF.comp continuous_subtype_val, ?_, (isOpenMap_evalRatFuncSphere hr.ne').comp hW.isOpenMap_subtype_val⟩⟩
  intro z w he
  have hz := hWV z.property
  have hw := hWV w.property
  have hA : A (e z.val) = A (e w.val) := by
    change sphereDegreeChart (F x) (F (e.symm (e z.val))) =
      sphereDegreeChart (F x) (F (e.symm (e w.val)))
    rw [e.left_inv hz.1, e.left_inv hw.1]
    exact congrArg _ he
  rw [hz.2.1, hw.2.1] at hA
  have hEq := congrArg L (add_left_cancel hA)
  rw [hz.2.2, hw.2.2] at hEq
  exact Subtype.ext (e.injOn hz.1 hw.1 hEq)

private theorem isPathConnected_sphere_compl_of_finite {B : Set (OnePoint ℂ)}
    (hB : B.Finite) (hinf : OnePoint.infty ∈ B) : IsPathConnected Bᶜ := by
  have hf := hB.preimage OnePoint.coe_injective.injOn
  have hPath := hf.countable.isPathConnected_compl_of_one_lt_rank
    (E := ℂ) (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have hImage : OnePoint.some '' (OnePoint.some ⁻¹' B)ᶜ = Bᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hz
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun he : z = OnePoint.infty ↦ hz (he.symm ▸ hinf))
      exact ⟨w,hz,rfl⟩
  rw [← hImage]
  exact hPath.image' OnePoint.continuous_coe.continuousOn

/-- Müller's criterion applies to the monodromy of a real rational map.
Only the block containing its unique real preimage is needed. -/
theorem adjoin_eq_top_of_muller_monodromy (hMuller : MullerFixedPointCriterion)
    {u g : RatFunc ℂ} (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hReal : ratFuncConj g = g)
    (hBij : BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus)
    (hGen : ℂ⟮u, ratFuncConj u⟯ = ⊤) : ℂ⟮u, g⟯ = ⊤ := by
  let L := ℂ⟮u, g⟯
  let G := evalRatFuncSphere g
  have huL : u ∈ L := IntermediateField.mem_adjoin_pair_left ℂ u g
  have hgL : g ∈ L := IntermediateField.mem_adjoin_pair_right ℂ u g
  have hL : L ≠ ⊥ := by
    intro h
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (h ▸ hgL : g ∈ (⊥ : IntermediateField ℂ (RatFunc ℂ)))
    exact hg.ne' ((RatFunc.ratDegree_eq_zero_iff g).mpr ⟨a, by
      simpa only [RatFunc.algebraMap_eq_C] using ha.symm⟩)
  let w := RatFunc.Luroth.generator L
  let W := evalRatFuncSphere w
  have hW : L = ℂ⟮w⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hw : 0 < RatFunc.ratDegree w := Nat.pos_of_ne_zero fun h ↦
    RatFunc.Luroth.generator_ne_C hL ((RatFunc.ratDegree_eq_zero_iff w).mp h)
  let u₀ := (RatFunc.Luroth.algEquiv hL).symm ⟨u,huL⟩
  let g₀ := (RatFunc.Luroth.algEquiv hL).symm ⟨g,hgL⟩
  have hu₀ : RatFunc.ratComp u₀ w = u := by
    have he := congrArg Subtype.val ((RatFunc.Luroth.algEquiv hL).apply_symm_apply ⟨u,huL⟩)
    rw [RatFunc.Luroth.algEquiv_apply] at he
    exact he
  have hg₀ : RatFunc.ratComp g₀ w = g := by
    have he := congrArg Subtype.val ((RatFunc.Luroth.algEquiv hL).apply_symm_apply ⟨g,hgL⟩)
    rw [RatFunc.Luroth.algEquiv_apply] at he
    exact he
  have hg₀pos : 0 < RatFunc.ratDegree g₀ := by
    rw [← hg₀, RatFunc.ratDegree_ratComp_eq_mul _ hw.ne'] at hg
    exact Nat.pos_of_mul_pos_right hg
  have hUG : evalRatFuncSphere u = evalRatFuncSphere u₀ ∘ W :=
    hu₀ ▸ evalRatFuncSphere_ratComp u₀ w hw.ne'
  have hGG : G = evalRatFuncSphere g₀ ∘ W := by
    change evalRatFuncSphere g = _
    rw [← hg₀, evalRatFuncSphere_ratComp g₀ w hw.ne']
  have hComm (z : OnePoint ℂ) : G (sphereConj z) = sphereConj (G z) :=
    by simpa only [hReal] using evalRatFuncSphere_conj hg.ne' z (f := g)
  obtain ⟨D,hD,hPair⟩ := exists_finite_injOn_evalRatFuncSphere_pair hGen
  let B := insert (G OnePoint.infty) (G '' (D ∪ {z | sphereLocalDegree g z ≠ 1} ∪
    {z | sphereLocalDegree w z ≠ 1}) ∪ evalRatFuncSphere g₀ '' {z | sphereLocalDegree g₀ z ≠ 1})
  have hB : B.Finite := (((hD.union (finite_sphereLocalDegree_ne_one hg)).union
    (finite_sphereLocalDegree_ne_one hw)).image G |>.union
    ((finite_sphereLocalDegree_ne_one hg₀pos).image (evalRatFuncSphere g₀))).insert _
  let U := (B ∪ sphereConj '' B)ᶜ
  have hUF : Uᶜ.Finite := by rw [show Uᶜ = B ∪ sphereConj '' B by exact compl_compl _]; exact hB.union (hB.image sphereConj)
  have hU : IsOpen U := (hB.union (hB.image sphereConj)).isClosed.isOpen_compl
  have hUReal : MapsTo sphereConj U U := by
    intro z hz he
    rcases he with he | ⟨v,hv,he⟩
    · exact hz (Or.inr ⟨sphereConj z, he, sphereConj_involutive z⟩)
    · have he' := congrArg sphereConj he
      rw [sphereConj_involutive, sphereConj_involutive] at he'
      exact hz (Or.inl (he' ▸ hv))
  have hBnot (z : OnePoint ℂ) (hz : G z ∈ U) :
      z ∉ D ∧ sphereLocalDegree g z = 1 ∧ sphereLocalDegree w z = 1 := by
    have he : z ∉ D ∪ {z | sphereLocalDegree g z ≠ 1} ∪ {z | sphereLocalDegree w z ≠ 1} :=
      fun h ↦ hz (Or.inl (mem_insert_of_mem _ (Or.inl ⟨z,h,rfl⟩)))
    simpa only [mem_union, mem_ofPred_eq, not_or, not_not, and_assoc] using he
  have hp := isCoveringMapOn_rational hg (fun z hz ↦ (hBnot z hz).2.1)
  have hr := isCoveringMapOn_rational hg₀pos (U := U) fun z hz ↦ by
    by_contra h
    exact hz (Or.inl (mem_insert_of_mem _ (Or.inr ⟨z,h,rfl⟩)))
  have hFin : (G ⁻¹' Uᶜ).Finite :=
    hUF.preimage' (fun y _ ↦ evalRat_finite_fiber g.isCoprime_num_denom hg y)
  have hInf : OnePoint.infty ∈ G ⁻¹' Uᶜ := fun hi ↦ hi (Or.inl (mem_insert _ _))
  have hPath : IsPathConnected (G ⁻¹' U) := by
    simpa only [preimage_compl, compl_compl] using isPathConnected_sphere_compl_of_finite hFin hInf
  let j (x : ℝ) := OnePoint.some (x : ℂ)
  have hj : Injective j := OnePoint.coe_injective.comp Complex.ofReal_injective
  obtain ⟨b,hb⟩ := (hUF.preimage hj.injOn).exists_notMem
  let y := j b
  have hy : y ∈ U := not_not.mp hb
  have hyR : y ∈ sphereRealLocus := congrArg OnePoint.some (Complex.conj_ofReal b)
  obtain ⟨x,hxR,hx⟩ := hBij.surjOn hyR
  change G x = y at hx
  have hxU : G x ∈ U := by rwa [hx]
  let R := evalRatFuncSphere g₀
  let p := U.restrictPreimage G
  let r := U.restrictPreimage R
  let q : (G ⁻¹' U) → (R ⁻¹' U) := fun a ↦
    ⟨W a.val, by
      change R (W a.val) ∈ U
      rw [← show G a.val = R (W a.val) from congrFun hGG a.val]
      exact a.property⟩
  have hq : Continuous q := ((continuous_evalRatFuncSphere w).comp continuous_subtype_val).subtype_mk _
  have hComp : r ∘ q = p := funext fun a ↦ Subtype.ext (congrFun hGG a.val).symm
  let sX : U → U := fun a ↦ ⟨sphereConj a.val,hUReal a.property⟩
  let sE : (G ⁻¹' U) → (G ⁻¹' U) := fun a ↦
    ⟨sphereConj a.val, show G (sphereConj a.val) ∈ U by
      rw [hComm]
      exact hUReal a.property⟩
  have hConj : Continuous sphereConj := Complex.conjCLE.toHomeomorph.onePointCongr.continuous
  have hcX : Continuous sX := (hConj.comp continuous_subtype_val).subtype_mk _
  have hcE : Continuous sE := (hConj.comp continuous_subtype_val).subtype_mk _
  have hsE : Involutive sE := fun a ↦ Subtype.ext (sphereConj_involutive a.val)
  have hSq : p ∘ sE = sX ∘ p := funext fun a ↦ Subtype.ext (hComm a.val)
  let y₀ : U := ⟨y,hy⟩
  have hy₀ : sX y₀ = y₀ := Subtype.ext hyR
  let toFiber (a : OnePoint ℂ) (ha : G a = y) : p ⁻¹' {y₀} :=
    ⟨⟨a,show G a ∈ U by rwa [ha]⟩, Subtype.ext ha⟩
  let : Finite (G ⁻¹' {y} : Set (OnePoint ℂ)) :=
    (evalRat_finite_fiber g.isCoprime_num_denom hg y).to_subtype
  let : Finite (p ⁻¹' {y₀} : Set (G ⁻¹' U)) := Finite.of_injective
    (fun a ↦ (⟨a.val.val,congrArg Subtype.val a.property⟩ : G ⁻¹' {y})) (fun a b he ↦
      Subtype.ext (Subtype.ext (congrArg (fun v : G ⁻¹' {y} ↦ v.val) he)))
  let : PathConnectedSpace (G ⁻¹' U : Set (OnePoint ℂ)) :=
    isPathConnected_iff_pathConnectedSpace.mp hPath
  let o := toFiber x hx
  have ho : sE o.val = o.val := Subtype.ext hxR
  have hUnique (i : p ⁻¹' {y₀}) (hi : sE i.val = i.val) : i = o :=
    Subtype.ext (Subtype.ext (hBij.injOn (congrArg Subtype.val hi) hxR
      ((congrArg Subtype.val i.property).trans hx.symm)))
  have hfib (z : OnePoint ℂ) (hz : W z = W x) : z = x := by
    have hzG : G z = y := (congrFun hGG z).trans ((congrArg _ hz).trans ((congrFun hGG x).symm.trans hx))
    let i := toFiber z hzG
    have hcW : W (sphereConj z) = W x := congrArg Subtype.val
      (factor_preserved_by_real_monodromy hMuller hp.isCoveringMap_restrictPreimage
        hr.isCoveringMap_restrictPreimage hq hComp hcE hcX hsE hSq hy₀ o ho hUnique
        (i := i) (Subtype.ext hz))
    have huEq : evalRatFuncSphere u z = evalRatFuncSphere u x := by
      rw [hUG]
      exact congrArg (evalRatFuncSphere u₀) hz
    have huConj (v : OnePoint ℂ) : evalRatFuncSphere (ratFuncConj u) v =
        sphereConj (evalRatFuncSphere u (sphereConj v)) := by
      have he := evalRatFuncSphere_conj hu.ne' (sphereConj v) (f := u)
      rwa [sphereConj_involutive v] at he
    have huCEq : evalRatFuncSphere (ratFuncConj u) z = evalRatFuncSphere (ratFuncConj u) x := by
      rw [huConj, huConj, show sphereConj x = x from hxR, hUG]
      exact congrArg (sphereConj ∘ evalRatFuncSphere u₀) hcW
    exact hPair (hBnot z (show G z ∈ U by rwa [hzG])).1 (hBnot x hxU).1 (Prod.ext huEq huCEq)
  have hFiberEq : W ⁻¹' {W x} = {x} := by
    ext z
    exact ⟨hfib z, fun hz ↦ (mem_singleton_iff.mp hz).symm ▸ rfl⟩
  have hwDeg := sphereLocalDegree_eq_of_singleton_fiber hw hFiberEq
  rw [(hBnot x hxU).2.2] at hwDeg
  exact hW.trans (IntermediateField.finrank_eq_one_iff_eq_top.mp
    ((RatFunc.ratDegree_eq_finrank w).symm.trans hwDeg.symm))

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial
open scoped Polynomial IntermediateField

/-- Under uniformization, a noncircular invariant analytic oval through the
Julia set yields a primitive rational semiconjugacy with real advance. -/
theorem exists_primitive_real_rational_semiconj_of_julia (hUnif : ComplexCurveUniformization)
    {P Q : ℂ[X]} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hNotCircle : ¬ IsCircle (range γ))
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (t : ℝ) (hJulia : InJuliaSet (evalRat P Q) (OnePoint.some (γ t))) :
    ∃ (u g : RatFunc ℂ),
      2 ≤ RatFunc.ratDegree u ∧
      RatFunc.ratDegree g = max P.natDegree Q.natDegree ∧
      ratFuncConj g = g ∧
      BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus ∧
      BijOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ) ∧
      (∀ x ∈ sphereRealLocus, ∃ W ∈ 𝓝 x, InjOn (evalRatFuncSphere u) W) ∧
      RatFunc.ratComp u g = RatFunc.ratComp (polynomialFraction P Q) u ∧
      ℂ⟮u, g⟯ = ⊤ := by
  obtain ⟨u, g, hu, hg, hReal, hBij, hOval, hLoc, hSemiconj, hGen⟩ :=
    exists_real_rational_semiconj_of_julia hUnif hC hd hγ hNotCircle hF t hJulia
  have hd' : 0 < max P.natDegree Q.natDegree := by omega
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hEq : RatFunc.ratComp u g = RatFunc.ratComp (polynomialFraction P Q) u := by
    apply injective_evalRatFuncSphere
    rw [evalRatFuncSphere_ratComp u g hg'.ne',
      evalRatFuncSphere_ratComp _ u (by omega : RatFunc.ratDegree u ≠ 0),
      ← evalRat_eq_evalRatFuncSphere hC hd' (polynomialFraction_denom_ne_zero hC hd')]
    exact funext hSemiconj
  exact ⟨u, g, hu, hg, hReal, hBij, hOval, hLoc, hEq,
    adjoin_eq_top_of_muller_monodromy muller_fixedPointCriterion (by omega) hg' hReal hBij hGen⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set
open scoped Topology ENNReal

theorem sphereLocalDegree_ratComp_eq_mul {r s : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s) (x : OnePoint ℂ) :
    sphereLocalDegree (RatFunc.ratComp r s) x =
      sphereLocalDegree r (evalRatFuncSphere s x) * sphereLocalDegree s x := by
  have hPos : 0 < RatFunc.ratDegree (RatFunc.ratComp r s) := by
    rw [RatFunc.ratDegree_ratComp_eq_mul _ hs.ne']
    exact Nat.mul_pos hr hs
  have he := sphereLocalDegree_of_chart_comp hr hs x
  rw [← OMA.S_mo_116040.evalRatFuncSphere_ratComp _ _ hs.ne'] at he
  exact_mod_cast (sphereLocalDegree_eq_analyticOrder hPos x).symm.trans he

/-- A holomorphic lift germ through a rational map exists when the desired
local degree is divisible by that of the covering map. The roots of unity
parametrize all lift germs with the specified center. -/
theorem exists_sphereDegreeGerm_lifts_of_dvd {r s : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    {x y : OnePoint ℂ} (hImage : evalRatFuncSphere r y = evalRatFuncSphere s x)
    (hDvd : sphereLocalDegree r y ∣ sphereLocalDegree s x) :
    let a := sphereDegreeChart x x
    let b := sphereDegreeChart y y
    let T := sphereDegreeGerm (evalRatFuncSphere r) y
    let S := sphereDegreeGerm (evalRatFuncSphere s) x
    let n := sphereLocalDegree r y
    ∃ L : ℂ → ℂ → ℂ,
      (∀ ζ : ℂ, ζ ^ n = 1 → L ζ a = b ∧ AnalyticAt ℂ (L ζ) a ∧
        T ∘ L ζ =ᶠ[𝓝 a] S) ∧
      (∀ ζ ξ : ℂ, ζ ^ n = 1 → ξ ^ n = 1 → L ζ =ᶠ[𝓝 a] L ξ → ζ = ξ) ∧
      ∀ M : ℂ → ℂ, M a = b → AnalyticAt ℂ M a → T ∘ M =ᶠ[𝓝 a] S →
        ∃ ζ : ℂ, ζ ^ n = 1 ∧ M =ᶠ[𝓝 a] L ζ := by
  dsimp only
  let a := sphereDegreeChart x x
  let b := sphereDegreeChart y y
  let T := sphereDegreeGerm (evalRatFuncSphere r) y
  let S := sphereDegreeGerm (evalRatFuncSphere s) x
  let n := sphereLocalDegree r y
  have hn : 0 < n := sphereLocalDegree_pos hr y
  obtain ⟨m, hm⟩ := hDvd
  have hmPos : 0 < m := Nat.pos_of_ne_zero fun hZero ↦
    (sphereLocalDegree_pos hs x).ne' (by simp [hm, hZero])
  obtain ⟨u, hu, hu0, hu', hT⟩ := exists_local_power_coordinate_of_order
    (analyticAt_sphereDegreeGerm hr y) (sphereLocalDegree_eq_analyticOrder hr y)
  obtain ⟨v, hv, hv0, hv', hS⟩ := exists_local_power_coordinate_of_order
    (analyticAt_sphereDegreeGerm hs x) (sphereLocalDegree_eq_analyticOrder hs x)
  change AnalyticAt ℂ u b at hu
  change AnalyticAt ℂ v a at hv
  change u b = 0 at hu0
  change v a = 0 at hv0
  change ∀ᶠ w in 𝓝 b, T w = T b + u w ^ n at hT
  rw [hm] at hS
  change ∀ᶠ w in 𝓝 a, S w = S a + v w ^ (n * m) at hS
  have hBase : T b = S a := by
    change sphereDegreeGerm (evalRatFuncSphere r) y b = sphereDegreeGerm (evalRatFuncSphere s) x a
    rw [sphereDegreeGerm_center, sphereDegreeGerm_center, hImage]
  let K := hu.hasStrictDerivAt.localInverse _ _ _ hu'
  have hK : AnalyticAt ℂ K 0 := by simpa only [hu0] using hu.analyticAt_localInverse hu'
  have hLeft : ∀ᶠ w in 𝓝 b, K (u w) = w := hu.hasStrictDerivAt.eventually_left_inverse hu'
  have hRight : ∀ᶠ w in 𝓝 (0 : ℂ), u (K w) = w := by
    simpa only [hu0] using hu.hasStrictDerivAt.eventually_right_inverse hu'
  have hK0 : K 0 = b := by
    have he := (show (fun w ↦ K (u w)) =ᶠ[𝓝 b] id from hLeft).eq_of_nhds
    change K (u b) = b at he
    rwa [hu0] at he
  let A (ζ w : ℂ) := ζ * v w ^ m
  let L (ζ : ℂ) := K ∘ A ζ
  have hA0 (ζ : ℂ) : A ζ a = 0 := by simp [A, hv0, zero_pow hmPos.ne']
  have hA (ζ : ℂ) : AnalyticAt ℂ (A ζ) a := analyticAt_const.mul (hv.pow m)
  have hLT (ζ : ℂ) : Tendsto (A ζ) (𝓝 a) (𝓝 0) :=
    hA0 ζ ▸ (hA ζ).continuousAt
  have hL0 (ζ : ℂ) : L ζ a = b := by simp [L, hA0, hK0]
  have hU (ζ : ℂ) : u ∘ L ζ =ᶠ[𝓝 a] A ζ := (hLT ζ).eventually hRight
  refine ⟨L, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hLA : AnalyticAt ℂ (L ζ) a := (hA0 ζ ▸ hK).comp (hA ζ)
    refine ⟨hL0 ζ, hLA, ?_⟩
    have hLnear : Tendsto (L ζ) (𝓝 a) (𝓝 b) := hL0 ζ ▸ hLA.continuousAt
    filter_upwards [hLnear.eventually hT, hS, hU ζ] with w hw hs' hu'
    change T (L ζ w) = S w
    change u (L ζ w) = A ζ w at hu'
    rw [hw, hs', hBase, hu', show A ζ w = ζ * v w ^ m from rfl,
      mul_pow, hζ, one_mul, ← pow_mul, mul_comm m n]
  · intro ζ ξ _ _ he
    have hVne : ∀ᶠ w in 𝓝[≠] a, v w ≠ 0 :=
      hv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun ha ↦
        hv' ((hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq ha).deriv
    have hNear : ∀ᶠ w in 𝓝[≠] a, A ζ w = A ξ w ∧ v w ≠ 0 := by
      filter_upwards [hVne, nhdsWithin_le_nhds he, nhdsWithin_le_nhds (hU ζ),
        nhdsWithin_le_nhds (hU ξ)] with w hw hwEq hζ hξ
      exact ⟨hζ.symm.trans ((congrArg u hwEq).trans hξ), hw⟩
    obtain ⟨w, hw, hw'⟩ := hNear.exists
    exact mul_right_cancel₀ (pow_ne_zero _ hw') hw
  · intro M hM0 hM hEq
    change M a = b at hM0
    have hMT : Tendsto M (𝓝 a) (𝓝 b) := hM0 ▸ hM.continuousAt
    have hPow : ∀ᶠ w in 𝓝 a, (u (M w)) ^ n = (v w ^ m) ^ n := by
      filter_upwards [hMT.eventually hT, hS, hEq] with w hw hs' he
      change T (M w) = S w at he
      rw [hw, hs', hBase] at he
      rw [← pow_mul, mul_comm m n]
      exact add_left_cancel he
    obtain ⟨ζ, hζ, hζEq⟩ := OMA.S_mo_116040.exists_eventuallyEq_root_mul_of_pow hn
      ((hM0 ▸ hu).comp hM) (hv.pow m) hPow
    refine ⟨ζ, hζ, ?_⟩
    filter_upwards [hMT.eventually hLeft, hζEq] with w hw hw'
    exact hw.symm.trans (congrArg K hw')

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial
open scoped IntermediateField Polynomial

/-- Under uniformization, a noncircular invariant analytic oval meeting the
Julia set induces a spherical covering with reflection-invariant source weights. -/
theorem exists_spherical_orbifolds_of_julia (hUnif : ComplexCurveUniformization)
    {P Q : ℂ[X]} {γ : ℝ → ℂ}
    (hC : IsCoprime P Q) (hd : 2 ≤ max P.natDegree Q.natDegree)
    (hγ : IsAnalyticJordanCurve γ) (hNotCircle : ¬ IsCircle (range γ))
    (hF : BijOn (evalRat P Q) (OnePoint.some '' range γ) (OnePoint.some '' range γ))
    (t : ℝ) (hJulia : InJuliaSet (evalRat P Q) (OnePoint.some (γ t))) :
    ∃ (u g f θ : RatFunc ℂ) (ν μ : OnePoint ℂ → ℕ),
      2 ≤ RatFunc.ratDegree u ∧ 2 ≤ RatFunc.ratDegree g ∧
      RatFunc.ratDegree f = RatFunc.ratDegree g ∧ 0 < RatFunc.ratDegree θ ∧
      evalRatFuncSphere f = evalRat P Q ∧
      Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f) ∧
      ratFuncConj g = g ∧ ℂ⟮u, g⟯ = ⊤ ∧
      BijOn (evalRatFuncSphere g) sphereRealLocus sphereRealLocus ∧
      BijOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ) ∧
      (∀ x ∈ sphereRealLocus, sphereLocalDegree u x = 1) ∧
      sphereWeightPullback g ν = ν ∧ sphereWeightPullback f μ = μ ∧
      (∀ x, ν (sphereConj x) = ν x) ∧
      (∀ x, μ (evalRatFuncSphere u x) = ν x * sphereLocalDegree u x) ∧
      ∀ z, sphereLocalDegree θ z = μ (evalRatFuncSphere θ z) := by
  obtain ⟨u,g,hu,hg,hReal,hBij,hOval,hLoc,hComp,hGen⟩ :=
    exists_primitive_real_rational_semiconj_of_julia hUnif hC hd hγ hNotCircle hF t hJulia
  let f := OMA.S_mo_116040.polynomialFraction P Q
  have hd' : 0 < max P.natDegree Q.natDegree := by omega
  have hQ := OMA.S_mo_116040.polynomialFraction_denom_ne_zero hC hd'
  have hfDeg : RatFunc.ratDegree f = RatFunc.ratDegree g :=
    (OMA.S_mo_116040.polynomialFraction_degree hC hQ).trans hg.symm
  have hf : evalRatFuncSphere f = evalRat P Q :=
    (OMA.S_mo_116040.evalRat_eq_evalRatFuncSphere hC hd' hQ).symm
  have hSemi : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f) := by
    have he := congrArg evalRatFuncSphere hComp
    rw [OMA.S_mo_116040.evalRatFuncSphere_ratComp u g (by omega),
      OMA.S_mo_116040.evalRatFuncSphere_ratComp _ u (by omega)] at he
    exact congrFun he
  have hg' : 2 ≤ RatFunc.ratDegree g := hg.symm ▸ hd
  have hu' : 0 < RatFunc.ratDegree u := by omega
  have huUnramified : ∀ x ∈ sphereRealLocus, sphereLocalDegree u x = 1 :=
    fun x hx ↦ sphereLocalDegree_eq_one_of_locally_injective hu' x (hLoc x hx)
  obtain ⟨ν,μ,_,hμ,_,hμFin,_,hμEuler,hνFixed,hμFixed,hSym,hCover,hSupp⟩ :=
    exists_symmetric_orbifold_weights_with_spherical_support hu hg' hfDeg hGen hSemi
      hReal hBij hOval.injOn huUnramified
  obtain ⟨θ,hθ,hθCover⟩ := exists_sphereOrbifold_cover_of_two_equal_or_three hμ hμFin hμEuler hSupp
  exact ⟨u,g,f,θ,ν,μ,hu,hg',hfDeg,hθ,hf,hSemi,hReal,hGen,hBij,hOval,
    huUnramified,hνFixed,hμFixed,hSym,hCover,hθCover⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open CategoryTheory Filter Function Set TopCat TopologicalSpace
open scoped Topology

/-- A locally constant sheaf of admissible functions on a simply connected
space extends any chosen germ to a global admissible function. -/
theorem exists_global_localPredicate_of_stalk_bijective {X : TopCat}
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {T : X → Type} (P : TopCat.LocalPredicate T)
    (hBij : let F := (TopCat.subsheafToTypes P).presheaf
      ∀ x, ∃ U : Opens X, x ∈ U ∧ ∀ y (hy : y ∈ U), Bijective (F.germ U y hy))
    (x : X) (g : ((TopCat.subsheafToTypes P).presheaf.stalk x : Type)) :
    ∃ f : ∀ y : X, T y, P.pred (U := ⊤) (fun y ↦ f y) ∧
      f x = TopCat.stalkToFiber P x g := by
  let F := (TopCat.subsheafToTypes P).presheaf
  let p : F.EtaleSpace → X := TopCat.Presheaf.EtaleSpace.base
  have hp : IsCoveringMap p := TopCat.Presheaf.EtaleSpace.isCoveringMap_base hBij
  obtain ⟨s, ⟨hs, hComp⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x ⟨x, g⟩ rfl
  have hAt (y : X) : (s y).base = y := congrFun hComp y
  let f (y : X) : T y := hAt y ▸ TopCat.stalkToFiber P (s y).base (s y).germ
  have hBranch {U : Opens X} {z : F.EtaleSpace} (hz : z.base ∈ U)
      {w : X} (hw : z.base = w) (b : F.obj (Opposite.op U))
      (hb : z.germ = F.germ U z.base hz b) :
      (hw ▸ TopCat.stalkToFiber P z.base z.germ : T w) = b.1 ⟨w, hw ▸ hz⟩ := by
    subst w
    rw [hb]
    exact TopCat.stalkToFiber_germ P U z.base hz b
  refine ⟨f, P.locality _ (fun y ↦ ?_), ?_⟩
  · obtain ⟨U, _, b, hb⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
      (s.continuous.continuousAt (x := (y : X))).tendsto
    have hNear : ∀ᶠ z in 𝓝 (y : X), ∃ hz : z ∈ U, f z = b.1 ⟨z, hz⟩ :=
      hb.mono fun z ⟨hz, hgz⟩ ↦ ⟨hAt z ▸ hz, hBranch hz (hAt z) b hgz⟩
    obtain ⟨V, hsub, hopen, hy⟩ := mem_nhds_iff.mp hNear
    let V' : Opens X := ⟨V, hopen⟩
    have hVU : V' ≤ U := fun z hz ↦ (hsub hz).choose
    let ι : V' ⟶ (⊤ : Opens X) := homOfLE le_top
    refine ⟨V', hy, ι, ?_⟩
    have he : (fun z : V' ↦ f (ι z : (⊤ : Opens X))) =
        (fun z : V' ↦ b.1 ((homOfLE hVU) z : U)) := by
      funext z
      exact (hsub z.property).choose_spec
    rw [he]
    exact P.res (homOfLE hVU) b.1 b.2
  · have hEval (z : F.EtaleSpace) (he : z.base = x) (hz : z = ⟨x, g⟩) :
        (he ▸ TopCat.stalkToFiber P z.base z.germ : T x) = TopCat.stalkToFiber P x g := by
      subst z
      rfl
    exact hEval _ (hAt x) hs

end OMA.S_mo_116040

namespace OMA.S_mo_116040

open CategoryTheory Filter Function Opposite Set TopCat TopologicalSpace
open scoped Topology

/-- If sections are determined by one germ on connected opens, constant finite stalk
cardinality is sufficient for local triviality. -/
theorem germ_bijective_of_equiv_fin {X : TopCat} [LocallyConnectedSpace X]
    (F : X.Presheaf (Type)) (n : ℕ)
    (e : ∀ x : X, Fin n ≃ (F.stalk x : Type))
    (hInj : ∀ (U : Opens X), IsConnected (U : Set X) →
      ∀ x (hx : x ∈ U), Injective (F.germ U x hx)) :
    ∀ x, ∃ U : Opens X, x ∈ U ∧ ∀ y (hy : y ∈ U), Bijective (F.germ U y hy) := by
  classical
  intro x
  choose V hxV f hf using fun i : Fin n ↦ F.exists_germ_eq (e x i)
  have hN : (⋂ i, (V i : Set X)) ∈ 𝓝 x :=
    Filter.iInter_mem.mpr fun i ↦ (V i).isOpen.mem_nhds (hxV i)
  obtain ⟨W, hWV, hWopen, hxW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x _ hN
  let U : Opens X := ⟨W, hWopen⟩
  let j (i : Fin n) : U ⟶ V i := homOfLE fun w hw ↦ (mem_iInter.mp (hWV hw)) i
  let b (i : Fin n) := F.map (j i).op (f i)
  have hb (i : Fin n) : F.germ U x hxW (b i) = e x i :=
    (F.germ_res_apply (j i) x hxW (f i)).trans (hf i)
  refine ⟨U, hxW, fun y hy ↦ ⟨hInj U hWc y hy, ?_⟩⟩
  have hbInj : Injective b := fun i k h ↦ (e x).injective ((hb i).symm.trans
    ((congrArg (F.germ U x hxW) h).trans (hb k)))
  have h := (Finite.injective_iff_surjective (f := fun i ↦
    (e y).symm (F.germ U y hy (b i)))).mp
      ((e y).symm.injective.comp ((hInj U hWc y hy).comp hbInj))
  intro t
  obtain ⟨i, hi⟩ := h ((e y).symm t)
  exact ⟨b i, (e y).symm.injective hi⟩

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open CategoryTheory Filter Function Set TopCat TopologicalSpace
open scoped Topology Manifold ContDiff

local instance sphereLiftPresheafChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


/-- The sheaf of local holomorphic lifts of S through R, presented as
sections of the fibers indexed by the source point. -/
def sphereLiftLocalPredicate (R S : (OnePoint ℂ) → (OnePoint ℂ)) :
    TopCat.LocalPredicate (X := (TopCat.of (OnePoint ℂ))) (fun x ↦ {y : (OnePoint ℂ) // R y = S x}) :=
  TopCat.PrelocalPredicate.sheafify
    { pred := fun {U} f ↦ ∃ H : (OnePoint ℂ) → (OnePoint ℂ), ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω H (U : Set (OnePoint ℂ)) ∧
        ∀ x : U, H x = (f x).val
      res := by
        intro U V i f hf
        obtain ⟨H, hH, hEq⟩ := hf
        exact ⟨H, hH.mono i.le, fun x ↦ hEq ⟨x.val, i.le x.property⟩⟩ }

/-- A chosen value of an admissible lift germ extends to a global
holomorphic lift once the stalks trivialize on small disks. -/
theorem exists_global_sphereLift_of_stalk_bijective [SimplyConnectedSpace (OnePoint ℂ)]
    {R S : (OnePoint ℂ) → (OnePoint ℂ)} (x y : (OnePoint ℂ))
    (hStalk : let P := sphereLiftLocalPredicate R S
      ∃ a : (TopCat.subsheafToTypes P).presheaf.stalk x, (TopCat.stalkToFiber P x a).val = y)
    (hBij : let F := (TopCat.subsheafToTypes (sphereLiftLocalPredicate R S)).presheaf
      ∀ z, ∃ U : Opens (TopCat.of (OnePoint ℂ)), z ∈ U ∧ ∀ w (hw : w ∈ U), Bijective (F.germ U w hw)) :
    ∃ H : (OnePoint ℂ) → (OnePoint ℂ), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H ∧ H x = y ∧ R ∘ H = S := by
  let P := sphereLiftLocalPredicate R S
  let : LocallyPathConnectedSpace (OnePoint ℂ) := ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  obtain ⟨a, ha⟩ := hStalk
  obtain ⟨f, hf, hEval⟩ := exists_global_localPredicate_of_stalk_bijective P hBij x a
  let H (z : (OnePoint ℂ)) := (f z).val
  refine ⟨H, ?_, (congrArg Subtype.val hEval).trans ha, funext fun z ↦ (f z).property⟩
  intro z
  have hZ : z ∈ (⊤ : Opens (TopCat.of (OnePoint ℂ))) := trivial
  obtain ⟨U,hU,i,K,hK,hEq⟩ := hf ⟨z,hZ⟩
  have hNear : H =ᶠ[𝓝 z] K := by
    filter_upwards [U.isOpen.mem_nhds hU] with w hw
    exact (hEq ⟨w, hw⟩).symm
  exact ((hK z hU).contMDiffAt (U.isOpen.mem_nhds hU)).congr_of_eventuallyEq hNear

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open CategoryTheory Filter Function Opposite Set TopCat TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

local instance sphereLiftRepresentativeChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance sphereLiftRepresentativeManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold


abbrev sphereLiftPresheaf (R S : (OnePoint ℂ) → (OnePoint ℂ)) :=
  (TopCat.subsheafToTypes (sphereLiftLocalPredicate R S)).presheaf

def sphereLiftRepresentative {R S : (OnePoint ℂ) → (OnePoint ℂ)} (x : (OnePoint ℂ))
    (g : ((sphereLiftPresheaf R S).stalk x : Type)) (H : (OnePoint ℂ) → (OnePoint ℂ)) : Prop :=
  ∃ (U : Opens (TopCat.of (OnePoint ℂ))) (hx : x ∈ U) (f : ((sphereLiftPresheaf R S).obj (op U) : Type)),
    (sphereLiftPresheaf R S).germ U x hx f = g ∧ ∀ z : U, H z = (f.1 z).val

theorem sphereLift_section_extend {R S : (OnePoint ℂ) → (OnePoint ℂ)} {U : Opens (TopCat.of (OnePoint ℂ))}
    (f : ((sphereLiftPresheaf R S).obj (op U) : Type)) :
    ∃ H : (OnePoint ℂ) → (OnePoint ℂ), ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω H (U : Set (OnePoint ℂ)) ∧
      ∀ z : U, H z = (f.1 z).val := by
  classical
  let H (z : (OnePoint ℂ)) := if hz : z ∈ U then (f.1 ⟨z, hz⟩).val else z
  refine ⟨H, fun z hz ↦ ?_, fun z ↦ dif_pos z.property⟩
  obtain ⟨V,hVz,i,K,hK,hEq⟩ := f.2 ⟨z,hz⟩
  have hNear : H =ᶠ[𝓝 z] K := by
    filter_upwards [V.isOpen.mem_nhds hVz] with w hw
    exact (dif_pos (i.le hw)).trans (hEq ⟨w, hw⟩).symm
  exact (((hK z hVz).contMDiffAt (V.isOpen.mem_nhds hVz)).congr_of_eventuallyEq hNear).contMDiffWithinAt

theorem sphereLift_mkSection {R S : (OnePoint ℂ) → (OnePoint ℂ)} {U : Opens (TopCat.of (OnePoint ℂ))} {H : (OnePoint ℂ) → (OnePoint ℂ)}
    (hH : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω H (U : Set (OnePoint ℂ)))
    (hComp : EqOn (R ∘ H) S (U : Set (OnePoint ℂ))) :
    ∃ f : ((sphereLiftPresheaf R S).obj (op U) : Type), ∀ z : U, H z = (f.1 z).val := by
  let f (z : U) : {v : (OnePoint ℂ) // R v = S z} := ⟨H z, hComp z.property⟩
  let P := sphereLiftLocalPredicate R S
  have hf : P.pred f := fun z ↦ ⟨U, z.property, 𝟙 _, H, hH, fun _ ↦ rfl⟩
  exact ⟨⟨f, hf⟩, fun _ ↦ rfl⟩

theorem exists_sphereLiftRepresentative {R S : (OnePoint ℂ) → (OnePoint ℂ)} (x : (OnePoint ℂ))
    (g : ((sphereLiftPresheaf R S).stalk x : Type)) :
    ∃ H : (OnePoint ℂ) → (OnePoint ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x ∧
      R ∘ H =ᶠ[𝓝 x] S ∧ sphereLiftRepresentative x g H := by
  obtain ⟨U, hx, f, hf⟩ := (sphereLiftPresheaf R S).exists_germ_eq g
  obtain ⟨H, hH, hEq⟩ := sphereLift_section_extend f
  refine ⟨H, (hH x hx).contMDiffAt (U.isOpen.mem_nhds hx), ?_, U, hx, f, hf, hEq⟩
  filter_upwards [U.isOpen.mem_nhds hx] with z hz
  exact (congrArg R (hEq ⟨z, hz⟩)).trans (f.1 ⟨z, hz⟩).property

theorem exists_stalk_of_sphereLift {R S : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)} {H : (OnePoint ℂ) → (OnePoint ℂ)}
    (hH : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x) (hComp : R ∘ H =ᶠ[𝓝 x] S) :
    ∃ g : ((sphereLiftPresheaf R S).stalk x : Type), sphereLiftRepresentative x g H := by
  have hNear : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hH
  obtain ⟨W, hW, hOpen, hx⟩ := mem_nhds_iff.mp (hNear.and hComp)
  let U : Opens (TopCat.of (OnePoint ℂ)) := ⟨W, hOpen⟩
  obtain ⟨f, hf⟩ := sphereLift_mkSection (U := U) (R := R) (S := S)
    (fun z hz ↦ (hW hz).1.contMDiffWithinAt) (fun z hz ↦ (hW hz).2)
  exact ⟨(sphereLiftPresheaf R S).germ U x hx f, U, hx, f, rfl, hf⟩

theorem sphereLiftRepresentative.value {R S : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    {g : ((sphereLiftPresheaf R S).stalk x : Type)} {H : (OnePoint ℂ) → (OnePoint ℂ)}
    (h : sphereLiftRepresentative x g H) :
    H x = (TopCat.stalkToFiber (sphereLiftLocalPredicate R S) x g).val := by
  obtain ⟨U, hx, f, rfl, he⟩ := h
  rw [TopCat.stalkToFiber_germ]
  exact he ⟨x, hx⟩

theorem sphereLiftRepresentative.eq_iff {R S : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    {g k : ((sphereLiftPresheaf R S).stalk x : Type)} {H K : (OnePoint ℂ) → (OnePoint ℂ)}
    (hg : sphereLiftRepresentative x g H) (hk : sphereLiftRepresentative x k K) :
    g = k ↔ H =ᶠ[𝓝 x] K := by
  let F := sphereLiftPresheaf R S
  obtain ⟨U, hxU, f, rfl, hf⟩ := hg
  obtain ⟨V, hxV, b, rfl, hb⟩ := hk
  constructor
  · intro he
    obtain ⟨W, hxW, i, j, h⟩ := F.germ_eq x hxU hxV f b he
    filter_upwards [W.isOpen.mem_nhds hxW] with z hz
    have hVal := congrArg (fun s : (F.obj (op W) : Type) ↦ (s.1 ⟨z, hz⟩).val) h
    exact (hf ⟨z, i.le hz⟩).trans (hVal.trans (hb ⟨z, j.le hz⟩).symm)
  · intro h
    have hNear : ∀ᶠ z in 𝓝 x, z ∈ U ∧ z ∈ V ∧ H z = K z := by
      filter_upwards [U.isOpen.mem_nhds hxU, V.isOpen.mem_nhds hxV, h] with z hU hV he
      exact ⟨hU, hV, he⟩
    obtain ⟨W, hSub, hOpen, hxW⟩ := mem_nhds_iff.mp hNear
    let W' : Opens (TopCat.of (OnePoint ℂ)) := ⟨W, hOpen⟩
    let i : W' ⟶ U := homOfLE fun _ hz ↦ (hSub hz).1
    let j : W' ⟶ V := homOfLE fun _ hz ↦ (hSub hz).2.1
    have hEq : F.map i.op f = F.map j.op b := by
      apply Subtype.ext
      funext z
      apply Subtype.ext
      exact (hf ⟨z, i.le z.property⟩).symm.trans ((hSub z.property).2.2.trans (hb ⟨z, j.le z.property⟩))
    exact (F.germ_res_apply i x hxW f).symm.trans
      ((congrArg (fun s ↦ F.germ W' x hxW s) hEq).trans (F.germ_res_apply j x hxW b))

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

local instance sphereLiftChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance sphereLiftManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold


theorem sphereDegreeChart_target (x : (OnePoint ℂ)) : (sphereDegreeChart x).target = Set.univ :=
  SphereCoordinates.chart_target _

theorem sphereDegreeChart_mem_maximalAtlas (x : (OnePoint ℂ)) :
    sphereDegreeChart x ∈ maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  subset_maximalAtlas (mem_range_self (sphereChartIndex x))

theorem analyticAt_sphereDegreeGerm_of_contMDiffAt {H : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    (hH : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x) :
    AnalyticAt ℂ (sphereDegreeGerm H x) (sphereDegreeChart x x) := by
  let a := sphereDegreeChart x
  let b := sphereDegreeChart (H x)
  have ha := contMDiffAt_symm_of_mem_maximalAtlas (sphereDegreeChart_mem_maximalAtlas x)
    (a.map_source (mem_sphereDegreeChart x))
  have hb := contMDiffAt_of_mem_maximalAtlas (sphereDegreeChart_mem_maximalAtlas (H x))
    (mem_sphereDegreeChart (H x))
  have hax : a.symm (a x) = x := a.left_inv (mem_sphereDegreeChart x)
  have hb' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω b ((H ∘ a.symm) (a x)) := by
    rwa [comp_apply, hax]
  exact (contMDiffAt_iff_contDiffAt.mp
    (hb'.comp (a x) ((show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H (a.symm (a x)) by rwa [hax]).comp _ ha))).analyticAt

theorem sphereDegreeGerm_eventuallyEq_iff {H K : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    (hH : ContinuousAt H x) (hK : ContinuousAt K x) (h : H x = K x) :
    sphereDegreeGerm H x =ᶠ[𝓝 (sphereDegreeChart x x)] sphereDegreeGerm K x ↔ H =ᶠ[𝓝 x] K := by
  let a := sphereDegreeChart x
  let b := sphereDegreeChart (H x)
  have hx := mem_sphereDegreeChart x
  have hb := b.open_source.mem_nhds (mem_sphereDegreeChart (H x))
  constructor
  · intro he
    have h' := (a.continuousAt hx).tendsto.eventually he
    filter_upwards [h', a.open_source.mem_nhds hx, hH.tendsto.eventually hb,
      hK.tendsto.eventually (h ▸ hb)] with z hz ha hHz hKz
    change b (H (a.symm (a z))) = sphereDegreeChart (K x) (K (a.symm (a z))) at hz
    rw [a.left_inv ha, ← h] at hz
    exact b.injOn hHz hKz hz
  · intro he
    filter_upwards [(a.tendsto_symm hx).eventually he] with z hz
    change b (H (a.symm z)) = sphereDegreeChart (K x) (K (a.symm z))
    rw [← h, hz]

theorem sphereDegreeGerm_comp_of_continuousAt (F G : (OnePoint ℂ) → (OnePoint ℂ)) {x : (OnePoint ℂ)}
    (hG : ContinuousAt G x) :
    sphereDegreeGerm (F ∘ G) x =ᶠ[𝓝 (sphereDegreeChart x x)]
      sphereDegreeGerm F (G x) ∘ sphereDegreeGerm G x := by
  let a := sphereDegreeChart x
  let b := sphereDegreeChart (G x)
  have hT : Tendsto (G ∘ a.symm) (𝓝 (a x)) (𝓝 (G x)) :=
    hG.tendsto.comp (a.tendsto_symm (mem_sphereDegreeChart x))
  filter_upwards [hT.eventually (b.open_source.mem_nhds (mem_sphereDegreeChart (G x)))] with w hw
  change G (a.symm w) ∈ b.source at hw
  change sphereDegreeChart (F (G x)) (F (G (a.symm w))) =
    sphereDegreeChart (F (G x)) (F (b.symm (b (G (a.symm w)))))
  rw [b.left_inv hw]

theorem sphereDegreeGerm_lift_iff {R S H : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    (hH : ContinuousAt H x) (hR : ContinuousAt R (H x)) (hS : ContinuousAt S x)
    (he : R (H x) = S x) :
    sphereDegreeGerm R (H x) ∘ sphereDegreeGerm H x =ᶠ[𝓝 (sphereDegreeChart x x)]
        sphereDegreeGerm S x ↔ R ∘ H =ᶠ[𝓝 x] S := by
  have hc := sphereDegreeGerm_comp_of_continuousAt R H hH
  exact ⟨fun h ↦ (sphereDegreeGerm_eventuallyEq_iff (hR.comp hH) hS he).mp (hc.trans h),
    fun h ↦ hc.symm.trans ((sphereDegreeGerm_eventuallyEq_iff (hR.comp hH) hS he).mpr h)⟩

theorem sphereLift_of_coordinate {L : ℂ → ℂ} {x y : (OnePoint ℂ)}
    (hL : AnalyticAt ℂ L (sphereDegreeChart x x))
    (h0 : L (sphereDegreeChart x x) = sphereDegreeChart y y) :
    ∃ H : (OnePoint ℂ) → (OnePoint ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x ∧ H x = y ∧
      sphereDegreeGerm H x =ᶠ[𝓝 (sphereDegreeChart x x)] L := by
  let a := sphereDegreeChart x
  let b := sphereDegreeChart y
  let H := b.symm ∘ L ∘ a
  have hx := mem_sphereDegreeChart x
  have hy := mem_sphereDegreeChart y
  have ha := contMDiffAt_of_mem_maximalAtlas (sphereDegreeChart_mem_maximalAtlas x) hx
  have hb := contMDiffAt_symm_of_mem_maximalAtlas (sphereDegreeChart_mem_maximalAtlas y) (b.map_source hy)
  have hb' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω b.symm (L (a x)) := h0 ▸ hb
  have hc : H x = y := by change b.symm (L (a x)) = y; rw [h0, b.left_inv hy]
  refine ⟨H, hb'.comp x ((contMDiffAt_iff_contDiffAt.mpr hL.contDiffAt).comp x ha), hc, ?_⟩
  have ha' (z : ℂ) : z ∈ a.target := by rw [sphereDegreeChart_target]; trivial
  have hb'' (z : ℂ) : z ∈ b.target := by rw [sphereDegreeChart_target]; trivial
  exact Eventually.of_forall fun z ↦ by
    change sphereDegreeChart (H x) (b.symm (L (a (a.symm z)))) = L z
    rw [hc, a.right_inv (ha' z), b.right_inv (hb'' (L z))]

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open CategoryTheory Filter Function Opposite Set TopCat TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

local instance sphereLiftIdentityChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance sphereLiftIdentityManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold


theorem sphereLift_germ_injective {R S : (OnePoint ℂ) → (OnePoint ℂ)} (U : Opens (TopCat.of (OnePoint ℂ)))
    (hU : IsConnected (U : Set (OnePoint ℂ))) (x : (OnePoint ℂ)) (hx : x ∈ U) :
    Injective ((sphereLiftPresheaf R S).germ U x hx) := by
  intro f g hfg
  obtain ⟨H, hH, hf⟩ := sphereLift_section_extend f
  obtain ⟨K, hK, hg⟩ := sphereLift_section_extend g
  have ht := (sphereLiftRepresentative.eq_iff
    (show sphereLiftRepresentative x ((sphereLiftPresheaf R S).germ U x hx f) H from
      ⟨U, hx, f, rfl, hf⟩)
    (show sphereLiftRepresentative x ((sphereLiftPresheaf R S).germ U x hx g) K from
      ⟨U, hx, g, rfl, hg⟩)).mp hfg
  have hEq := contMDiffOn_sphere_eqOn_of_eventuallyEq U.isOpen hU.isPreconnected hH hK hx ht
  apply Subtype.ext
  funext z
  exact Subtype.ext ((hf z).symm.trans ((hEq z.property).trans (hg z)))

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open CategoryTheory Filter Function Opposite Set TopCat TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators

local instance sphereLiftStalkChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance sphereLiftStalkManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold


/-- The lift germs through a specified point of a fiber are indexed by local roots of unity. -/
theorem sphereLiftStalk_fiber_equiv {r s : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s) (x : (OnePoint ℂ))
    (y : {y : (OnePoint ℂ) // evalRatFuncSphere r y = evalRatFuncSphere s x})
    (hDiv : sphereLocalDegree r y ∣ sphereLocalDegree s x) :
    let P := sphereLiftLocalPredicate (evalRatFuncSphere r) (evalRatFuncSphere s)
    Nonempty ({ζ : ℂ // ζ ^ sphereLocalDegree r y = 1} ≃
      {g : ((TopCat.subsheafToTypes P).presheaf.stalk x : Type) //
        TopCat.stalkToFiber P x g = y}) := by
  dsimp only
  let R := evalRatFuncSphere r
  let S := evalRatFuncSphere s
  let P := sphereLiftLocalPredicate R S
  let F := sphereLiftPresheaf R S
  let Z := {ζ : ℂ // ζ ^ sphereLocalDegree r y = 1}
  have hR : Continuous R := SphereCoordinates.continuous_evalRat r.isCoprime_num_denom hr
  have hS : Continuous S := SphereCoordinates.continuous_evalRat s.isCoprime_num_denom hs
  obtain ⟨L, hL, hInj, hRep⟩ := exists_sphereDegreeGerm_lifts_of_dvd hr hs y.property hDiv
  have hLift (ζ : Z) : ∃ (H : (OnePoint ℂ) → (OnePoint ℂ)) (g : (F.stalk x : Type)),
      H x = y ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x ∧ sphereLiftRepresentative x g H ∧
      sphereDegreeGerm H x =ᶠ[𝓝 (sphereDegreeChart x x)] L ζ := by
    obtain ⟨h0, hAna, hComp⟩ := hL ζ ζ.property
    obtain ⟨H, hH, hc, hHe⟩ := sphereLift_of_coordinate hAna h0
    have hRy : R (H x) = S x := hc.symm ▸ y.property
    have hComp' : sphereDegreeGerm R (H x) ∘ sphereDegreeGerm H x =ᶠ[𝓝 (sphereDegreeChart x x)]
        sphereDegreeGerm S x := by
      rw [hc]
      exact (hHe.fun_comp (sphereDegreeGerm R y)).trans hComp
    have hEv := (sphereDegreeGerm_lift_iff hH.continuousAt hR.continuousAt hS.continuousAt hRy).mp hComp'
    obtain ⟨g, hg⟩ := exists_stalk_of_sphereLift hH hEv
    exact ⟨H, g, hc, hH, hg, hHe⟩
  choose H g hCenter hH hg hEq using hLift
  let q (ζ : Z) : {g : (F.stalk x : Type) // TopCat.stalkToFiber P x g = y} :=
    ⟨g ζ, Subtype.ext ((hg ζ).value.symm.trans (hCenter ζ))⟩
  refine ⟨Equiv.ofBijective q ⟨?_, ?_⟩⟩
  · intro ζ ξ he
    have he' : g ζ = g ξ := congrArg Subtype.val he
    have hHH := ((hg ζ).eq_iff (hg ξ)).mp he'
    have hL' := (sphereDegreeGerm_eventuallyEq_iff (hH ζ).continuousAt (hH ξ).continuousAt
      ((hCenter ζ).trans (hCenter ξ).symm)).mpr hHH
    exact Subtype.ext (hInj ζ ξ ζ.property ξ.property ((hEq ζ).symm.trans (hL'.trans (hEq ξ))))
  · intro a
    obtain ⟨K, hK, hRK, hKrep⟩ := exists_sphereLiftRepresentative x a.val
    have hc : K x = y := hKrep.value.trans (congrArg Subtype.val a.property)
    have he : R (K x) = S x := hRK.eq_of_nhds
    have hKS := (sphereDegreeGerm_lift_iff hK.continuousAt hR.continuousAt hS.continuousAt he).mpr hRK
    rw [hc] at hKS
    have h0 : sphereDegreeGerm K x (sphereDegreeChart x x) = sphereDegreeChart y y := by
      rw [sphereDegreeGerm_center, hc]
    obtain ⟨ζ, hζ, hKL⟩ := hRep _ h0 (analyticAt_sphereDegreeGerm_of_contMDiffAt hK) hKS
    let z : Z := ⟨ζ, hζ⟩
    refine ⟨z, Subtype.ext (((hg z).eq_iff hKrep).mpr ?_)⟩
    exact (sphereDegreeGerm_eventuallyEq_iff (hH z).continuousAt hK.continuousAt
      ((hCenter z).trans hc.symm)).mp ((hEq z).trans hKL.symm)

theorem sphereLiftStalk_equiv_fin {r s : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    (hDiv : ∀ x y, evalRatFuncSphere r y = evalRatFuncSphere s x →
      sphereLocalDegree r y ∣ sphereLocalDegree s x) (x : (OnePoint ℂ)) :
    Nonempty (Fin (RatFunc.ratDegree r) ≃
      ((sphereLiftPresheaf (evalRatFuncSphere r) (evalRatFuncSphere s)).stalk x : Type)) := by
  classical
  let R := evalRatFuncSphere r
  let S := evalRatFuncSphere s
  let P := sphereLiftLocalPredicate R S
  let F := sphereLiftPresheaf R S
  let Y := {y : (OnePoint ℂ) // R y = S x}
  let Z (y : Y) := {ζ : ℂ // ζ ^ sphereLocalDegree r y = 1}
  let E (y : Y) := (sphereLiftStalk_fiber_equiv hr hs x y (hDiv x y y.property)).some
  let e : (Σ y : Y, Z y) ≃ (F.stalk x : Type) :=
    (Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (fun g ↦ TopCat.stalkToFiber P x g))
  let f := evalRat_finite_fiber r.isCoprime_num_denom hr (S x)
  let : Fintype Y := f.fintype
  let (y : Y) : NeZero (sphereLocalDegree r y) := ⟨(sphereLocalDegree_pos hr y).ne'⟩
  have hZ (y : Y) : Nonempty (rootsOfUnity (sphereLocalDegree r y) ℂ ≃ Z y) := by
    refine ⟨(rootsOfUnityEquivNthRoots ℂ _).trans (Equiv.subtypeEquivRight fun ζ ↦ ?_)⟩
    exact Polynomial.mem_nthRoots (sphereLocalDegree_pos hr y)
  let (y : Y) : Fintype (Z y) := @Fintype.ofEquiv _ _ (Fintype.ofFinite _) (hZ y).some
  have hCard (y : Y) : Fintype.card (Z y) = sphereLocalDegree r y := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (hZ y).some, Complex.card_rootsOfUnity]
  have hTotal := finsum_sphereLocalDegree_fiber hr (S x)
  rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ f] at hTotal
  have hSize : Fintype.card (Σ y : Y, Z y) = RatFunc.ratDegree r := by
    rw [Fintype.card_sigma]
    simp_rw [hCard]
    rw [← hTotal]
    exact (Finset.sum_subtype f.toFinset (fun _ ↦ f.mem_toFinset) _).symm
  exact ⟨(Fintype.equivFinOfCardEq hSize).symm.trans e⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function TopCat TopologicalSpace
open scoped Manifold ContDiff

local instance sphereGlobalLiftChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- A lift through a specified point extends over the sphere when divisibility
of local degrees holds at every compatible pair of points. -/
theorem exists_holomorphic_sphereLift_of_localDegree_dvd [SimplyConnectedSpace (OnePoint ℂ)]
    {r s : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    (hDiv : ∀ x y, evalRatFuncSphere r y = evalRatFuncSphere s x →
      sphereLocalDegree r y ∣ sphereLocalDegree s x) {x y : OnePoint ℂ}
    (hVal : evalRatFuncSphere r y = evalRatFuncSphere s x) :
    ∃ H : OnePoint ℂ → OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H ∧ H x = y ∧
      evalRatFuncSphere r ∘ H = evalRatFuncSphere s := by
  let R := evalRatFuncSphere r
  let S := evalRatFuncSphere s
  let F := sphereLiftPresheaf R S
  let : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  have hBij := germ_bijective_of_equiv_fin F (RatFunc.ratDegree r)
    (fun z ↦ (sphereLiftStalk_equiv_fin hr hs hDiv z).some) (sphereLift_germ_injective (R := R) (S := S))
  let e := (sphereLiftStalk_fiber_equiv hr hs x ⟨y, hVal⟩ (hDiv x y hVal)).some
  let g := e ⟨1, one_pow _⟩
  exact exists_global_sphereLift_of_stalk_bijective x y
    ⟨g.val, congrArg Subtype.val g.property⟩ hBij

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set Filter Polynomial
open scoped Manifold ContDiff Topology

local instance orbifoldLiftChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem exists_rational_sphere_model {H : OnePoint ℂ → OnePoint ℂ}
    (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hNonconstant : ∃ x y, H x ≠ H y) :
    ∃ r : RatFunc ℂ, 0 < RatFunc.ratDegree r ∧ evalRatFuncSphere r = H := by
  obtain ⟨P,Q,hC,hd,hE⟩ := exists_polynomials_of_holomorphic_sphere hH hNonconstant
  have hQ := polynomialFraction_denom_ne_zero hC hd
  let r := polynomialFraction P Q
  exact ⟨r, by rwa [RatFunc.ratDegree_def, polynomialFraction_degree hC hQ],
    (hE.trans (evalRat_eq_evalRatFuncSphere hC hd hQ)).symm⟩

theorem exists_rational_sphereLift_of_localDegree_dvd [SimplyConnectedSpace (OnePoint ℂ)]
    {r s : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    (hDiv : ∀ x y, evalRatFuncSphere r y = evalRatFuncSphere s x →
      sphereLocalDegree r y ∣ sphereLocalDegree s x) {x y : OnePoint ℂ}
    (hVal : evalRatFuncSphere r y = evalRatFuncSphere s x) :
    ∃ h : RatFunc ℂ, 0 < RatFunc.ratDegree h ∧ evalRatFuncSphere h x = y ∧
      evalRatFuncSphere r ∘ evalRatFuncSphere h = evalRatFuncSphere s := by
  obtain ⟨H, hH, hc, he⟩ := exists_holomorphic_sphereLift_of_localDegree_dvd hr hs hDiv hVal
  have hSurj := evalRatFuncSphere_surjective_of_degree_pos hs
  obtain ⟨a, ha⟩ := hSurj OnePoint.infty
  obtain ⟨b, hb⟩ := hSurj (OnePoint.some 0)
  have hDiff : H a ≠ H b := by
    intro h
    have hh := congrArg (evalRatFuncSphere r) h
    rw [← comp_apply (f := evalRatFuncSphere r) (g := H),
      ← comp_apply (f := evalRatFuncSphere r) (g := H), he, ha, hb] at hh
    exact OnePoint.infty_ne_coe 0 hh
  obtain ⟨q, hq, rfl⟩ := exists_rational_sphere_model hH ⟨a, b, hDiff⟩
  exact ⟨q, hq, hc, he⟩

theorem ratComp_eq_of_sphere_comp_eq {r s t : RatFunc ℂ} (hs : 0 < RatFunc.ratDegree s)
    (h : evalRatFuncSphere r ∘ evalRatFuncSphere s = evalRatFuncSphere t) :
    RatFunc.ratComp r s = t := by
  apply injective_evalRatFuncSphere
  rwa [evalRatFuncSphere_ratComp _ _ hs.ne']

/-- Pulling the target cover back through the projection produces the source cover
and a common rational lift of the two dynamical maps. -/
theorem exists_lifted_orbifold_semiconj [SimplyConnectedSpace (OnePoint ℂ)]
    {u g f θ₂ : RatFunc ℂ} {ν μ : OnePoint ℂ → ℕ}
    (hu : 0 < RatFunc.ratDegree u) (hg : 0 < RatFunc.ratDegree g)
    (hθ₂ : 0 < RatFunc.ratDegree θ₂)
    (hSemi : Semiconj (evalRatFuncSphere u) (evalRatFuncSphere g) (evalRatFuncSphere f))
    (hFixed : sphereWeightPullback g ν = ν)
    (hU : ∀ x, μ (evalRatFuncSphere u x) = ν x * sphereLocalDegree u x)
    (hθ₂Cov : ∀ z, sphereLocalDegree θ₂ z = μ (evalRatFuncSphere θ₂ z)) :
    ∃ θ₁ F : RatFunc ℂ,
      0 < RatFunc.ratDegree θ₁ ∧ RatFunc.ratDegree F = RatFunc.ratDegree g ∧
      evalRatFuncSphere u ∘ evalRatFuncSphere θ₁ = evalRatFuncSphere θ₂ ∧
      Semiconj (evalRatFuncSphere θ₁) (evalRatFuncSphere F) (evalRatFuncSphere g) ∧
      Semiconj (evalRatFuncSphere θ₂) (evalRatFuncSphere F) (evalRatFuncSphere f) ∧
      ∀ z, sphereLocalDegree θ₁ z = ν (evalRatFuncSphere θ₁ z) := by
  let x : OnePoint ℂ := OnePoint.infty
  obtain ⟨y, hy⟩ := evalRatFuncSphere_surjective_of_degree_pos hu (evalRatFuncSphere θ₂ x)
  have hDivU (a b : OnePoint ℂ) (h : evalRatFuncSphere u b = evalRatFuncSphere θ₂ a) :
      sphereLocalDegree u b ∣ sphereLocalDegree θ₂ a := by
    rw [hθ₂Cov, ← h, hU]
    exact dvd_mul_left _ _
  obtain ⟨θ₁,hθ₁,_,hEq⟩ := exists_rational_sphereLift_of_localDegree_dvd hu hθ₂ hDivU hy
  have hPoint (z : OnePoint ℂ) : evalRatFuncSphere u (evalRatFuncSphere θ₁ z) =
      evalRatFuncSphere θ₂ z := congrFun hEq z
  have hθ₁Cov (z : OnePoint ℂ) : sphereLocalDegree θ₁ z = ν (evalRatFuncSphere θ₁ z) := by
    have h := sphereLocalDegree_ratComp_eq_mul hu hθ₁ z
    rw [ratComp_eq_of_sphere_comp_eq hθ₁ hEq, hθ₂Cov, ← hPoint, hU, mul_comm (ν _)] at h
    exact (Nat.eq_of_mul_eq_mul_left (sphereLocalDegree_pos hu _) h).symm
  let k := RatFunc.ratComp g θ₁
  have hk : 0 < RatFunc.ratDegree k := by
    change 0 < RatFunc.ratDegree (RatFunc.ratComp g θ₁)
    rw [RatFunc.ratDegree_ratComp_eq_mul _ hθ₁.ne']
    exact Nat.mul_pos hg hθ₁
  have hkEq := evalRatFuncSphere_ratComp g θ₁ hθ₁.ne'
  have hDivK (a b : OnePoint ℂ) (h : evalRatFuncSphere θ₁ b = evalRatFuncSphere k a) :
      sphereLocalDegree θ₁ b ∣ sphereLocalDegree k a := by
    rw [hθ₁Cov, h, hkEq, comp_apply, show k = RatFunc.ratComp g θ₁ from rfl,
      sphereLocalDegree_ratComp_eq_mul hg hθ₁, hθ₁Cov]
    apply (sphereWeightPullback_dvd_iff hg ν _ _).mp
    rw [hFixed]
  obtain ⟨w, hw⟩ := evalRatFuncSphere_surjective_of_degree_pos hθ₁ (evalRatFuncSphere k x)
  obtain ⟨F, hF, _, hFEq⟩ := exists_rational_sphereLift_of_localDegree_dvd hθ₁ hk hDivK hw
  have hSemi₁ : Semiconj (evalRatFuncSphere θ₁) (evalRatFuncSphere F) (evalRatFuncSphere g) :=
    congrFun (hFEq.trans hkEq)
  have hFDeg : RatFunc.ratDegree F = RatFunc.ratDegree g := by
    have h := congrArg RatFunc.ratDegree (ratComp_eq_of_sphere_comp_eq hF hFEq)
    rw [RatFunc.ratDegree_ratComp_eq_mul _ hF.ne', show k = RatFunc.ratComp g θ₁ from rfl,
      RatFunc.ratDegree_ratComp_eq_mul _ hθ₁.ne', mul_comm (RatFunc.ratDegree g)] at h
    exact Nat.eq_of_mul_eq_mul_left hθ₁ h
  refine ⟨θ₁,F,hθ₁,hFDeg,hEq,hSemi₁,fun z ↦ ?_,hθ₁Cov⟩
  rw [← hPoint, ← hPoint, hSemi₁ z]
  exact hSemi _

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set TopCat
open scoped Topology Manifold ContDiff

local instance sphericalDeckChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


theorem exists_regular_value_sphere {r : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) :
    ∃ c : (OnePoint ℂ), ∀ z, evalRatFuncSphere r z = c → sphereLocalDegree r z = 1 := by
  let B := evalRatFuncSphere r '' {z | sphereLocalDegree r z ≠ 1}
  obtain ⟨c, hc⟩ := ((finite_sphereLocalDegree_ne_one hr).image (evalRatFuncSphere r)).exists_notMem
  exact ⟨c, fun z hz ↦ not_not.mp fun h ↦ hc ⟨z, h, hz⟩⟩

/-- Two sphere lifts which meet at an unramified point coincide globally. -/
theorem sphereLift_eq_of_eq_at_regular [SimplyConnectedSpace (OnePoint ℂ)]
    {r s : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    {H K : (OnePoint ℂ) → (OnePoint ℂ)} (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hK : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω K)
    (hRH : evalRatFuncSphere r ∘ H = evalRatFuncSphere s)
    (hRK : evalRatFuncSphere r ∘ K = evalRatFuncSphere s)
    {x : (OnePoint ℂ)} (he : H x = K x) (hOne : sphereLocalDegree r (H x) = 1) : H = K := by
  let y : {y : (OnePoint ℂ) // evalRatFuncSphere r y = evalRatFuncSphere s x} := ⟨H x, congrFun hRH x⟩
  have hDiv : sphereLocalDegree r y ∣ sphereLocalDegree s x := by
    change sphereLocalDegree r (H x) ∣ sphereLocalDegree s x
    simp [hOne]
  let e := (sphereLiftStalk_fiber_equiv hr hs x y hDiv).some
  have hRH' : evalRatFuncSphere r ∘ H =ᶠ[𝓝 x] evalRatFuncSphere s := hRH.eventuallyEq
  have hRK' : evalRatFuncSphere r ∘ K =ᶠ[𝓝 x] evalRatFuncSphere s := hRK.eventuallyEq
  obtain ⟨a, ha⟩ := exists_stalk_of_sphereLift (hH x) hRH'
  obtain ⟨b, hb⟩ := exists_stalk_of_sphereLift (hK x) hRK'
  let a' : {g // TopCat.stalkToFiber (sphereLiftLocalPredicate (evalRatFuncSphere r)
      (evalRatFuncSphere s)) x g = y} := ⟨a, Subtype.ext ha.value.symm⟩
  let b' : {g // TopCat.stalkToFiber (sphereLiftLocalPredicate (evalRatFuncSphere r)
      (evalRatFuncSphere s)) x g = y} := ⟨b, Subtype.ext (hb.value.symm.trans he.symm)⟩
  have hRoots (z : {ζ : ℂ // ζ ^ sphereLocalDegree r y = 1}) : z.val = 1 := by
    simpa [y, hOne] using z.property
  have hab : a = b := congrArg Subtype.val (e.symm.injective
    (Subtype.ext ((hRoots (e.symm a')).trans (hRoots (e.symm b')).symm)))
  have hEq := contMDiffOn_sphere_eqOn_of_eventuallyEq isOpen_univ isPreconnected_univ
    hH.contMDiffOn hK.contMDiffOn (mem_univ x) ((ha.eq_iff hb).mp hab)
  exact funext fun z ↦ hEq (mem_univ z)

/-- Every compatible pair of points is related by a degree-one deck map of the cover. -/
theorem exists_sphereDeck_of_same_image [SimplyConnectedSpace (OnePoint ℂ)] {θ : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) {μ : (OnePoint ℂ) → ℕ}
    (hCov : ∀ z, sphereLocalDegree θ z = μ (evalRatFuncSphere θ z))
    {x y : (OnePoint ℂ)} (he : evalRatFuncSphere θ y = evalRatFuncSphere θ x) :
    ∃ m : RatFunc ℂ, RatFunc.ratDegree m = 1 ∧ evalRatFuncSphere m x = y ∧
      evalRatFuncSphere θ ∘ evalRatFuncSphere m = evalRatFuncSphere θ := by
  have hdvd (a b : (OnePoint ℂ)) (h : evalRatFuncSphere θ b = evalRatFuncSphere θ a) :
      sphereLocalDegree θ b ∣ sphereLocalDegree θ a := by rw [hCov, h, ← hCov]
  obtain ⟨m, hm, hme, hcomp⟩ := exists_rational_sphereLift_of_localDegree_dvd hθ hθ hdvd he
  have h := congrArg RatFunc.ratDegree (ratComp_eq_of_sphere_comp_eq hm hcomp)
  rw [RatFunc.ratDegree_ratComp_eq_mul _ hm.ne'] at h
  exact ⟨m, Nat.eq_of_mul_eq_mul_left hθ (h.trans (mul_one _).symm), hme, hcomp⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set Polynomial
open scoped Polynomial

theorem ratFuncConj_num_denom (g : RatFunc ℂ) :
    (ratFuncConj g).num = g.num.map (starRingEnd ℂ) ∧
      (ratFuncConj g).denom = g.denom.map (starRingEnd ℂ) := by
  have h := polynomialFraction_num_denom (conj_isCoprime g.isCoprime_num_denom)
    ((RatFunc.monic_denom g).map (starRingEnd ℂ))
  change (polynomialFraction (g.num.map (starRingEnd ℂ)) (g.denom.map (starRingEnd ℂ))).num = _ ∧
    (polynomialFraction (g.num.map (starRingEnd ℂ)) (g.denom.map (starRingEnd ℂ))).denom = _ at h
  have hg : polynomialFraction g.num g.denom = g := RatFunc.num_div_denom g
  rw [← ratFuncConj_polynomialFraction, hg] at h
  exact h

theorem ratDegree_ratFuncConj (g : RatFunc ℂ) : RatFunc.ratDegree (ratFuncConj g) = RatFunc.ratDegree g := by
  obtain ⟨hP, hQ⟩ := ratFuncConj_num_denom g
  rw [RatFunc.ratDegree_def, hP, hQ, conj_natDegree, conj_natDegree, RatFunc.ratDegree_def]

theorem sphereLocalDegree_ratFuncConj {g : RatFunc ℂ} (hg : 0 < RatFunc.ratDegree g)
    (z : OnePoint ℂ) : sphereLocalDegree (ratFuncConj g) (sphereConj z) = sphereLocalDegree g z := by
  have hEval := evalRatFuncSphere_conj hg.ne' z
  obtain ⟨hP, hQ⟩ := ratFuncConj_num_denom g
  have hFiber (y : OnePoint ℂ) : sphereFiberPolynomial (ratFuncConj g) (sphereConj y) =
      (sphereFiberPolynomial g y).map (starRingEnd ℂ) := by
    cases y with
    | infty => exact hQ
    | coe a =>
      change (ratFuncConj g).num - C ((starRingEnd ℂ) a) * (ratFuncConj g).denom =
        (g.num - C a * g.denom).map (starRingEnd ℂ)
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hP, hQ]
  cases z with
  | infty =>
    change RatFunc.ratDegree (ratFuncConj g) -
        (sphereFiberPolynomial (ratFuncConj g) (evalRatFuncSphere (ratFuncConj g) (sphereConj OnePoint.infty))).natDegree =
      RatFunc.ratDegree g - (sphereFiberPolynomial g (evalRatFuncSphere g OnePoint.infty)).natDegree
    rw [ratDegree_ratFuncConj, hEval, hFiber, conj_natDegree]
  | coe a =>
    change (sphereFiberPolynomial (ratFuncConj g)
      (evalRatFuncSphere (ratFuncConj g) (sphereConj (OnePoint.some a)))).rootMultiplicity
        ((starRingEnd ℂ) a) = (sphereFiberPolynomial g (evalRatFuncSphere g (OnePoint.some a))).rootMultiplicity a
    rw [hEval, hFiber]
    exact (eq_rootMultiplicity_map (LeftInverse.injective starRingEnd_self_apply) a).symm

theorem sphereConj_involute : Involutive sphereConj := sphereConj_involutive

open Function Filter
open scoped Topology Manifold ContDiff

local instance conjugateDegreeChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem contMDiff_symm_of_sphere_homeomorph (e : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm :=
  exists_analytic_inverse_of_analytic_homeomorph_sphere e he

theorem exists_root_mul_of_equal_powers {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hn : 0 < n) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ w in 𝓝 a, f w ^ n = g w ^ n) :
    ∃ ξ : ℂ, ξ ^ n = 1 ∧ f =ᶠ[𝓝 a] (fun w ↦ ξ * g w) :=
  exists_eventuallyEq_root_mul_of_pow hn hf hg h

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set
open scoped Topology Manifold ContDiff

local instance reflectionLiftChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


theorem exists_regular_value_sphereRealLocus {r : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) :
    ∃ c ∈ sphereRealLocus, ∀ z, evalRatFuncSphere r z = c → sphereLocalDegree r z = 1 := by
  let realPt : ℝ → (OnePoint ℂ) := fun x ↦ OnePoint.some (x : ℂ)
  have hRealInj : Injective realPt := OnePoint.coe_injective.comp Complex.ofReal_injective
  have hB := (finite_sphereLocalDegree_ne_one hr).image (evalRatFuncSphere r)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (infinite_range_of_injective hRealInj).exists_notMem_finite hB
  have hReal : realPt a ∈ sphereRealLocus := by
    change OnePoint.some ((starRingEnd ℂ) (a : ℂ)) = OnePoint.some (a : ℂ)
    simp
  exact ⟨realPt a, hReal, fun z hz ↦ not_not.mp fun h ↦ ha ⟨z, h, hz⟩⟩

/-- A conjugation-invariant weight function gives an involutive lift of conjugation
with a fixed point above a regular real value. -/
theorem exists_sphereReflectionLift [SimplyConnectedSpace (OnePoint ℂ)] {θ : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) {ν : (OnePoint ℂ) → ℕ} (hSym : ∀ z, ν (sphereConj z) = ν z)
    (hCov : ∀ z, sphereLocalDegree θ z = ν (evalRatFuncSphere θ z)) :
    ∃ m : RatFunc ℂ, RatFunc.ratDegree m = 1 ∧
      let T := evalRatFuncSphere m ∘ sphereConj
      Involutive T ∧ Semiconj (evalRatFuncSphere θ) T sphereConj ∧ ∃ x, T x = x := by
  let C := ratFuncConj θ
  let Θ := evalRatFuncSphere θ
  have hC : 0 < RatFunc.ratDegree C := by rwa [ratDegree_ratFuncConj]
  have hCC (z : (OnePoint ℂ)) : evalRatFuncSphere C z = sphereConj (Θ (sphereConj z)) := by
    have h := evalRatFuncSphere_conj hθ.ne' (sphereConj z)
    rwa [sphereConj_involute z] at h
  have hCDeg (z : (OnePoint ℂ)) : sphereLocalDegree C z = sphereLocalDegree θ (sphereConj z) := by
    have h := sphereLocalDegree_ratFuncConj hθ (sphereConj z)
    rwa [sphereConj_involute z] at h
  obtain ⟨c, hc, hReg⟩ := exists_regular_value_sphereRealLocus hθ
  obtain ⟨p, hp⟩ := evalRatFuncSphere_surjective_of_degree_pos hθ c
  change Θ p = c at hp
  have hDiv (a b : (OnePoint ℂ)) (he : Θ b = evalRatFuncSphere C a) :
      sphereLocalDegree θ b ∣ sphereLocalDegree C a := by
    rw [hCDeg, hCov b]
    change ν (Θ b) ∣ sphereLocalDegree θ (sphereConj a)
    rw [he, hCC, hSym]
    exact dvd_of_eq (hCov _).symm
  have hVal : Θ p = evalRatFuncSphere C (sphereConj p) := by
    rw [hCC, sphereConj_involute, hp]
    exact hc.symm
  obtain ⟨m, hm, hmp, hEq⟩ := exists_rational_sphereLift_of_localDegree_dvd hθ hC hDiv hVal
  let T := evalRatFuncSphere m ∘ sphereConj
  have hFix : T p = p := hmp
  have hSemi : Semiconj Θ T sphereConj := fun z ↦
    (congrFun hEq (sphereConj z)).trans (evalRatFuncSphere_conj hθ.ne' z)
  have hMconj : 0 < RatFunc.ratDegree (ratFuncConj m) := by rwa [ratDegree_ratFuncConj]
  have hHolo : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (T ∘ T) := by
    have hT2 : T ∘ T = evalRatFuncSphere m ∘ evalRatFuncSphere (ratFuncConj m) := by
      funext z
      have h := evalRatFuncSphere_conj hm.ne' (sphereConj z)
      rw [sphereConj_involute z] at h
      exact congrArg (evalRatFuncSphere m) h.symm
    rw [hT2]
    exact (SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hm).comp
      (SphereCoordinates.contMDiff_evalRat (ratFuncConj m).isCoprime_num_denom hMconj)
  have hComp : Θ ∘ (T ∘ T) = Θ := by
    funext z
    exact (hSemi (T z)).trans ((congrArg sphereConj (hSemi z)).trans (sphereConj_involute (Θ z)))
  have hFix2 : (T ∘ T) p = id p := by simp [comp_apply, hFix]
  have hInvEq := sphereLift_eq_of_eq_at_regular hθ hθ hHolo contMDiff_id hComp rfl
    hFix2 (hReg _ ((congrArg Θ hFix2).trans hp))
  have hInv : Involutive T := congrFun hInvEq
  have hInj : Injective (evalRatFuncSphere m) := by
    intro a b hab
    apply sphereConj_involute.injective
    apply hInv.injective
    change evalRatFuncSphere m (sphereConj (sphereConj a)) = evalRatFuncSphere m (sphereConj (sphereConj b))
    rwa [sphereConj_involute, sphereConj_involute]
  exact ⟨m, ratDegree_eq_one_of_injective_sphere m hm.ne' hInj, hInv, hSemi, p, hFix⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set
open scoped Topology Manifold ContDiff

local instance sphericalDeckGroupChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


/-- Biholomorphic permutations preserving a spherical rational map. -/
def sphereDeckGroup (θ : RatFunc ℂ) : Subgroup (Equiv.Perm (OnePoint ℂ)) where
  carrier := {m | (∀ z, evalRatFuncSphere θ (m z) = evalRatFuncSphere θ z) ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m.symm}
  one_mem' := ⟨fun _ ↦ rfl, contMDiff_id, contMDiff_id⟩
  mul_mem' ha hb := ⟨fun z ↦ (ha.1 _).trans (hb.1 z), ha.2.1.comp hb.2.1, hb.2.2.comp ha.2.2⟩
  inv_mem' {m} hm := ⟨fun z ↦ by simpa using (hm.1 (m.symm z)).symm, hm.2.2, hm.2.1⟩

theorem sphereDeckGroup.contMDiff {θ : RatFunc ℂ} (m : sphereDeckGroup θ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : (OnePoint ℂ) ↦ m • z) := m.property.2.1

theorem sphereDeckGroup.projection {θ : RatFunc ℂ} (m : sphereDeckGroup θ) (z : (OnePoint ℂ)) :
    evalRatFuncSphere θ (m • z) = evalRatFuncSphere θ z := m.property.1 z

theorem sphereDeckGroup.ext {θ : RatFunc ℂ} {m n : sphereDeckGroup θ}
    (h : ∀ z : (OnePoint ℂ), m • z = n • z) : m = n := Subtype.ext (Equiv.ext h)

theorem sphereDeckGroup.exists_transitive [SimplyConnectedSpace (OnePoint ℂ)] {θ : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) {μ : (OnePoint ℂ) → ℕ}
    (hCov : ∀ z, sphereLocalDegree θ z = μ (evalRatFuncSphere θ z))
    {x y : (OnePoint ℂ)} (he : evalRatFuncSphere θ y = evalRatFuncSphere θ x) :
    ∃ m : sphereDeckGroup θ, m • x = y := by
  obtain ⟨d, hd, heval, hLift⟩ := exists_sphereDeck_of_same_image hθ hCov he
  have hd' : 0 < RatFunc.ratDegree d := by omega
  have hD := SphereCoordinates.contMDiff_evalRat d.isCoprime_num_denom hd'
  let e : Equiv.Perm (OnePoint ℂ) := Equiv.ofBijective (evalRatFuncSphere d)
    ⟨injective_evalRatFuncSphere_of_ratDegree_one hd, evalRatFuncSphere_surjective_of_degree_pos hd'⟩
  let E := e.toHomeomorphOfContinuousOpen hD.continuous
    (isOpenMap_evalRat d.isCoprime_num_denom hd')
  have hInv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm := contMDiff_symm_of_sphere_homeomorph E hD
  exact ⟨⟨e, congrFun hLift, hD, hInv⟩, heval⟩

theorem sphereDeckGroup.finite [SimplyConnectedSpace (OnePoint ℂ)] {θ : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) : Finite (sphereDeckGroup θ) := by
  obtain ⟨c, hReg⟩ := exists_regular_value_sphere hθ
  obtain ⟨x, hx⟩ := evalRatFuncSphere_surjective_of_degree_pos hθ c
  let : Fintype {y : (OnePoint ℂ) // evalRatFuncSphere θ y = c} :=
    (evalRat_finite_fiber θ.isCoprime_num_denom hθ c).fintype
  let f (m : sphereDeckGroup θ) : {y : (OnePoint ℂ) // evalRatFuncSphere θ y = c} :=
    ⟨m • x, (sphereDeckGroup.projection m x).trans hx⟩
  refine Finite.of_injective f fun m n he ↦ ?_
  have h := sphereLift_eq_of_eq_at_regular hθ hθ (sphereDeckGroup.contMDiff m) (sphereDeckGroup.contMDiff n)
    (funext (sphereDeckGroup.projection m)) (funext (sphereDeckGroup.projection n))
    (congrArg Subtype.val he) (hReg _ (f m).property)
  exact sphereDeckGroup.ext (congrFun h)

theorem sphereDeckGroup.exists_fixedPoint {θ : RatFunc ℂ} (m : sphereDeckGroup θ) :
    ∃ z : (OnePoint ℂ), m • z = z := by
  have hInj : Injective (fun z : (OnePoint ℂ) ↦ m • z) := m.val.injective
  obtain ⟨d, _, hd⟩ := exists_rational_sphere_model (sphereDeckGroup.contMDiff m)
    ⟨OnePoint.infty, OnePoint.some 0, hInj.ne (OnePoint.infty_ne_coe 0)⟩
  obtain ⟨z, hz⟩ := exists_fixedPoint_evalRat d.isCoprime_num_denom d.denom_ne_zero
  exact ⟨z, (congrFun hd z).symm.trans hz⟩

/-- Lifts with the same projection differ by a unique deck transformation if
the second lift is surjective. -/
theorem existsUnique_sphereDeck_of_projection_eq [SimplyConnectedSpace (OnePoint ℂ)]
    {θ : RatFunc ℂ} (hθ : 0 < RatFunc.ratDegree θ) {μ : (OnePoint ℂ) → ℕ}
    (hCov : ∀ z, sphereLocalDegree θ z = μ (evalRatFuncSphere θ z))
    {H K : (OnePoint ℂ) → (OnePoint ℂ)} (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hK : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω K)
    (hKSurj : Surjective K) (hEq : evalRatFuncSphere θ ∘ H = evalRatFuncSphere θ ∘ K) :
    ∃! m : sphereDeckGroup θ, ∀ z, H z = m • K z := by
  let Θ := evalRatFuncSphere θ
  have hSurj : Surjective (Θ ∘ K) := (evalRatFuncSphere_surjective_of_degree_pos hθ).comp hKSurj
  obtain ⟨c, hReg⟩ := exists_regular_value_sphere hθ
  obtain ⟨x, hx⟩ := hSurj c
  obtain ⟨a, ha⟩ := hSurj OnePoint.infty
  obtain ⟨b, hb⟩ := hSurj (OnePoint.some 0)
  have hD : (Θ ∘ K) a ≠ (Θ ∘ K) b := fun he ↦ OnePoint.infty_ne_coe 0 (ha.symm.trans (he.trans hb))
  have hΘ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Θ := SphereCoordinates.contMDiff_evalRat θ.isCoprime_num_denom hθ
  obtain ⟨q, hq, hqEq⟩ := exists_rational_sphere_model (hΘ.comp hK) ⟨a,b,hD⟩
  obtain ⟨d, hd⟩ := sphereDeckGroup.exists_transitive hθ hCov (congrFun hEq x)
  let L (z : (OnePoint ℂ)) := d • K z
  have hL : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L := (sphereDeckGroup.contMDiff d).comp hK
  have hLComp : Θ ∘ L = evalRatFuncSphere q :=
    (funext fun z ↦ sphereDeckGroup.projection d (K z)).trans hqEq.symm
  have hHx : Θ (H x) = c := (congrFun hEq x).trans hx
  have hHL := sphereLift_eq_of_eq_at_regular hθ hq hH hL (hEq.trans hqEq.symm) hLComp
    hd.symm (hReg _ hHx)
  refine ⟨d, congrFun hHL, fun m hm ↦ sphereDeckGroup.ext fun z ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hKSurj z
  exact (hm v).symm.trans (congrFun hHL v)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set
open scoped Topology Manifold ContDiff ENNReal

local instance coprimeDeckChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- A germ preserving a ramified map is determined by its derivative. -/
theorem deriv_pow_one_and_germ_eq_id_of_preserves {P V : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hn : 0 < n) (hP : AnalyticAt ℂ P a) (hV : AnalyticAt ℂ V a) (hVa : V a = a)
    (hOrder : analyticOrderAt (P · - P a) a = (n : ℕ∞)) (hPV : P ∘ V =ᶠ[𝓝 a] P) :
    deriv V a ^ n = 1 ∧ (deriv V a = 1 → V =ᶠ[𝓝 a] id) := by
  obtain ⟨u, hu, _, hu', hPu⟩ := exists_local_power_coordinate_of_order hP hOrder
  have hVT : Tendsto V (𝓝 a) (𝓝 a) := by simpa only [hVa] using hV.continuousAt.tendsto
  have hPow : ∀ᶠ z in 𝓝 a, u (V z) ^ n = u z ^ n := by
    filter_upwards [hVT.eventually hPu, hPu, hPV] with z h₁ h₂ h₃
    change P (V z) = P z at h₃
    rw [h₁, h₂] at h₃
    exact add_left_cancel h₃
  have huV : AnalyticAt ℂ u (V a) := by rwa [hVa]
  obtain ⟨ζ, hζ, hEq⟩ := exists_root_mul_of_equal_powers hn (huV.comp hV) hu hPow
  have hD₁ := (huV.differentiableAt.hasDerivAt.comp a hV.differentiableAt.hasDerivAt).deriv
  have hD₂ := (hu.differentiableAt.hasDerivAt.const_mul ζ).deriv
  have hd := hEq.deriv_eq
  change deriv (u ∘ V) a = _ at hd
  rw [hD₁, hD₂, hVa, mul_comm ζ] at hd
  have hV' := mul_left_cancel₀ hu' hd
  refine ⟨hV' ▸ hζ, fun h ↦ ?_⟩
  have hζ' := hV'.symm.trans h
  rw [hζ'] at hEq
  let k := hu.hasStrictDerivAt.localInverse _ _ _ hu'
  have hk : ∀ᶠ z in 𝓝 a, k (u z) = z := hu.hasStrictDerivAt.eventually_left_inverse hu'
  filter_upwards [hEq, hk, hVT.eventually hk] with z hz h₁ h₂
  rw [one_mul] at hz
  exact h₂.symm.trans ((congrArg k hz).trans h₁)

/-- A holomorphic map fixing one point and preserving two maps with coprime
local degrees there must be the identity. -/
theorem sphereLift_eq_id_of_coprime_localDegrees [SimplyConnectedSpace (OnePoint ℂ)]
    {r s : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    {M : OnePoint ℂ → OnePoint ℂ} (hM : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω M)
    (hR : evalRatFuncSphere r ∘ M = evalRatFuncSphere r)
    (hS : evalRatFuncSphere s ∘ M = evalRatFuncSphere s)
    {p : OnePoint ℂ} (hp : M p = p)
    (hC : Nat.Coprime (sphereLocalDegree r p) (sphereLocalDegree s p)) : M = id := by
  let V := sphereDegreeGerm M p
  let a := sphereDegreeChart p p
  have hV := analyticAt_sphereDegreeGerm_of_contMDiffAt (hM p)
  have hVa : V a = a := by rw [show V a = sphereDegreeChart (M p) (M p) from sphereDegreeGerm_center M p, hp]
  have hPow (q : RatFunc ℂ) (hq : 0 < RatFunc.ratDegree q)
      (hQ : evalRatFuncSphere q ∘ M = evalRatFuncSphere q) :
      deriv V a ^ sphereLocalDegree q p = 1 ∧ (deriv V a = 1 → V =ᶠ[𝓝 a] id) := by
    have hCont : Continuous (evalRatFuncSphere q) :=
      SphereCoordinates.continuous_evalRat q.isCoprime_num_denom hq
    have hChart := (sphereDegreeGerm_lift_iff (hM p).continuousAt hCont.continuousAt
      hCont.continuousAt (congrFun hQ p)).mpr hQ.eventuallyEq
    rw [hp] at hChart
    exact deriv_pow_one_and_germ_eq_id_of_preserves (sphereLocalDegree_pos hq p)
      (analyticAt_sphereDegreeGerm hq p) hV hVa (sphereLocalDegree_eq_analyticOrder hq p) hChart
  have h₁ := (hPow r hr hR).1
  have h₂ := (hPow s hs hS).1
  have hDiv : orderOf (deriv V a) ∣ 1 := hC.gcd_eq_one ▸ Nat.dvd_gcd
    ((orderOf_dvd_iff_pow_eq_one).mpr h₁) ((orderOf_dvd_iff_pow_eq_one).mpr h₂)
  have hD : deriv V a = 1 := by
    simpa only [pow_one] using (orderOf_dvd_iff_pow_eq_one.mp hDiv)
  have hIdChart : sphereDegreeGerm id p =ᶠ[𝓝 a] id := by
    exact Eventually.of_forall fun z ↦ (sphereDegreeChart p).right_inv (by rw [sphereDegreeChart_target]; trivial)
  have hEv := (sphereDegreeGerm_eventuallyEq_iff (hM p).continuousAt continuousAt_id hp).mp
    (((hPow r hr hR).2 hD).trans hIdChart.symm)
  have hEq := contMDiffOn_sphere_eqOn_of_eventuallyEq isOpen_univ isPreconnected_univ
    hM.contMDiffOn contMDiff_id.contMDiffOn (mem_univ p) hEv
  exact funext fun z ↦ hEq (mem_univ z)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Function

/-- A lift of a minimal map through a spherical orbifold cover has local degree
coprime to the covering degree at each point. -/
theorem coprime_sphereLocalDegree_of_minimal_lift {θ G f : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) (hG : 0 < RatFunc.ratDegree G)
    (hf : 0 < RatFunc.ratDegree f)
    {ν : OnePoint ℂ → ℕ} (hFixed : sphereWeightPullback f ν = ν)
    (hCover : ∀ x, sphereLocalDegree θ x = ν (evalRatFuncSphere θ x))
    (hSemi : Semiconj (evalRatFuncSphere θ) (evalRatFuncSphere G) (evalRatFuncSphere f))
    (x : OnePoint ℂ) : Nat.Coprime (sphereLocalDegree θ x) (sphereLocalDegree G x) := by
  let y := evalRatFuncSphere θ x
  let a := ν (evalRatFuncSphere f y)
  let b := sphereLocalDegree f y
  let d := a.gcd b
  let m := sphereLocalDegree θ x
  let n := sphereLocalDegree G x
  have hFixedY := congrFun hFixed y
  change a / d = ν y at hFixedY
  have hm : m = a / d := (hCover x).trans hFixedY.symm
  have ha : d * m = a := by rw [hm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hLoc := sphereLocalDegree_semiconj hθ hG hf hSemi x
  rw [hCover (evalRatFuncSphere G x), hSemi x] at hLoc
  change b * m = a * n at hLoc
  have hb : b = d * n := by
    apply Nat.eq_of_mul_eq_mul_right (sphereLocalDegree_pos hθ x)
    change b * m = (d * n) * m
    rw [hLoc, ← ha]
    ac_rfl
  change m.gcd n = 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a (sphereLocalDegree_pos hf y))
  change d * m.gcd n = d * 1
  rw [← Nat.gcd_mul_left, ha, ← hb, mul_one]

end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Function

/-- A common iterate commutes with the finite deck action and a lift whose
equivariance differs by a deck transformation. -/
theorem exists_iterate_commute_deck_and_twist {G X : Type*} [Group G] [Finite G] [MulAction G X]
    {F T : X → X} (σ : G ≃* G) (a : G)
    (hDeck : ∀ g x, F (g • x) = σ g • F x) (hTwist : ∀ x, F (T x) = a • T (F x)) :
    ∃ n : ℕ, 0 < n ∧ (∀ g : G, Function.Commute F^[n] (g • ·)) ∧ Function.Commute F^[n] T := by
  let τ : Equiv.Perm (G × Bool) :=
    { toFun := fun (g, b) ↦ (if b then σ g * a else σ g, b)
      invFun := fun (g, b) ↦ (σ.symm (if b then g * a⁻¹ else g), b)
      left_inv := by rintro ⟨g, b⟩; cases b <;> simp
      right_inv := by rintro ⟨g, b⟩; cases b <;> simp }
  let C (y : G × Bool) (x : X) := y.1 • (if y.2 then T x else x)
  have hStep (y : G × Bool) (x : X) : F (C y x) = C (τ y) (F x) := by
    obtain ⟨g, b⟩ := y
    cases b <;> simp [C, τ, hDeck, hTwist, mul_smul]
  have hIter (n : ℕ) (y : G × Bool) (x : X) : F^[n] (C y x) = C (τ^[n] y) (F^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, hStep, iterate_succ_apply', iterate_succ_apply']
  let n := orderOf τ
  have hDone (y : G × Bool) : τ^[n] y = y := by
    rw [← Equiv.Perm.coe_pow, show τ ^ n = 1 from pow_orderOf_eq_one τ]
    rfl
  refine ⟨n, orderOf_pos τ, ⟨fun g x ↦ ?_, fun x ↦ ?_⟩⟩
  · simpa [hDone, C] using hIter n (g, false) x
  · simpa [hDone, C] using hIter n (1, true) x

end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function
open scoped Manifold ContDiff

local instance sphericalDeckDynamicsChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


/-- A lift coprime to the covering degrees acts on the deck group by automorphisms. -/
theorem exists_sphereDeck_automorphism [SimplyConnectedSpace (OnePoint ℂ)] {θ F f : RatFunc ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) (hF : 0 < RatFunc.ratDegree F)
    {μ : (OnePoint ℂ) → ℕ} (hCov : ∀ z, sphereLocalDegree θ z = μ (evalRatFuncSphere θ z))
    (hSemi : Semiconj (evalRatFuncSphere θ) (evalRatFuncSphere F) (evalRatFuncSphere f))
    (hC : ∀ z, Nat.Coprime (sphereLocalDegree θ z) (sphereLocalDegree F z)) :
    ∃ σ : sphereDeckGroup θ ≃* sphereDeckGroup θ,
      ∀ a z, evalRatFuncSphere F (a • z) = σ a • evalRatFuncSphere F z := by
  let G := sphereDeckGroup θ
  let Φ := evalRatFuncSphere F
  let Θ := evalRatFuncSphere θ
  have hΦ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ := SphereCoordinates.contMDiff_evalRat F.isCoprime_num_denom hF
  have hSurj := evalRatFuncSphere_surjective_of_degree_pos hF
  have hDeck (a : G) : ∃! b : G, ∀ z, Φ (a • z) = b • Φ z := by
    apply existsUnique_sphereDeck_of_projection_eq hθ hCov (hΦ.comp (sphereDeckGroup.contMDiff a)) hΦ hSurj
    funext z
    exact (hSemi (a • z)).trans
      ((congrArg (evalRatFuncSphere f) (sphereDeckGroup.projection a z)).trans (hSemi z).symm)
  let q (a : G) : G := (hDeck a).exists.choose
  have hq (a : G) (z : (OnePoint ℂ)) : Φ (a • z) = q a • Φ z := (hDeck a).exists.choose_spec z
  let φ : G →* G :=
    { toFun := q
      map_one' := sphereDeckGroup.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := hSurj z
        simpa only [one_smul] using (hq (1 : G) x).symm
      map_mul' := fun a b ↦ sphereDeckGroup.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := hSurj z
        calc
          q (a * b) • Φ x = Φ ((a * b) • x) := (hq (a * b) x).symm
          _ = (q a * q b) • Φ x := by rw [mul_smul, hq a, hq b, mul_smul] }
  have hInj : Injective φ := (injective_iff_map_eq_one φ).mpr fun a ha ↦ by
    obtain ⟨z, hz⟩ := sphereDeckGroup.exists_fixedPoint a
    have hθa : Θ ∘ (fun p ↦ a • p) = Θ := funext (sphereDeckGroup.projection a)
    have hΦa : Φ ∘ (fun p ↦ a • p) = Φ := by
      funext p
      change Φ (a • p) = Φ p
      exact (hq a p).trans (show (φ a : G) • Φ p = Φ p by rw [ha, one_smul])
    exact sphereDeckGroup.ext fun p ↦ (congrFun
      (sphereLift_eq_id_of_coprime_localDegrees hθ hF (sphereDeckGroup.contMDiff a) hθa hΦa hz (hC z)) p).trans
      (one_smul G p).symm
  let : Finite G := sphereDeckGroup.finite hθ
  exact ⟨MulEquiv.ofBijective φ ⟨hInj, Finite.injective_iff_surjective.mp hInj⟩, hq⟩

/-- The lift of real dynamics commutes with the reflection up to a deck map. -/
theorem exists_sphereDeck_reflection_twist [SimplyConnectedSpace (OnePoint ℂ)]
    {u g θ₁ θ₂ F m : RatFunc ℂ} {μ : (OnePoint ℂ) → ℕ}
    (hg : 0 < RatFunc.ratDegree g) (hθ₂ : 0 < RatFunc.ratDegree θ₂)
    (hF : 0 < RatFunc.ratDegree F) (hm : 0 < RatFunc.ratDegree m)
    (hCov : ∀ z, sphereLocalDegree θ₂ z = μ (evalRatFuncSphere θ₂ z))
    (hReal : ratFuncConj g = g)
    (hU : evalRatFuncSphere u ∘ evalRatFuncSphere θ₁ = evalRatFuncSphere θ₂)
    (hG : Semiconj (evalRatFuncSphere θ₁) (evalRatFuncSphere F) (evalRatFuncSphere g))
    (hT : Semiconj (evalRatFuncSphere θ₁) (evalRatFuncSphere m ∘ sphereConj) sphereConj) :
    let T := evalRatFuncSphere m ∘ sphereConj
    ∃ a : sphereDeckGroup θ₂, ∀ z, evalRatFuncSphere F (T z) = a • T (evalRatFuncSphere F z) := by
  dsimp only
  let T := evalRatFuncSphere m ∘ sphereConj
  let Φ := evalRatFuncSphere F
  let H := Φ ∘ evalRatFuncSphere m
  let K := evalRatFuncSphere m ∘ evalRatFuncSphere (ratFuncConj F)
  have hConjF : 0 < RatFunc.ratDegree (ratFuncConj F) := by rwa [ratDegree_ratFuncConj]
  have hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H :=
    (SphereCoordinates.contMDiff_evalRat F.isCoprime_num_denom hF).comp
      (SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hm)
  have hK : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω K :=
    (SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hm).comp
      (SphereCoordinates.contMDiff_evalRat (ratFuncConj F).isCoprime_num_denom hConjF)
  have hKSurj : Surjective K := (evalRatFuncSphere_surjective_of_degree_pos hm).comp
    (evalRatFuncSphere_surjective_of_degree_pos hConjF)
  have hH' (z : (OnePoint ℂ)) : H (sphereConj z) = Φ (T z) := rfl
  have hK' (z : (OnePoint ℂ)) : K (sphereConj z) = T (Φ z) :=
    congrArg (evalRatFuncSphere m) (evalRatFuncSphere_conj hF.ne' z)
  have hProj : evalRatFuncSphere θ₂ ∘ H = evalRatFuncSphere θ₂ ∘ K := by
    rw [← hU]
    funext z
    obtain ⟨x, rfl⟩ := sphereConj_involute.surjective z
    change evalRatFuncSphere u (evalRatFuncSphere θ₁ (H (sphereConj x))) =
      evalRatFuncSphere u (evalRatFuncSphere θ₁ (K (sphereConj x)))
    rw [hH', hK', hG (T x), hT x, hT (Φ x), hG x]
    apply congrArg (evalRatFuncSphere u)
    have he := evalRatFuncSphere_conj hg.ne' (evalRatFuncSphere θ₁ x)
    rwa [hReal] at he
  obtain ⟨a, ha⟩ := (existsUnique_sphereDeck_of_projection_eq hθ₂ hCov hH hK hKSurj hProj).exists
  exact ⟨a, fun z ↦ (hH' z).symm.trans ((ha (sphereConj z)).trans (congrArg (a • ·) (hK' z)))⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set Topology
open scoped Topology Manifold ContDiff ENNReal

local instance sphericalFactorChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


/-- Analyticity descends through a holomorphic map of positive finite order. -/
theorem analyticAt_of_analytic_comp_of_order {P L : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hn : 0 < n) (hP : AnalyticAt ℂ P a) (hPL : AnalyticAt ℂ (L ∘ P) a)
    (hOrder : analyticOrderAt (P · - P a) a = (n : ℕ∞)) : AnalyticAt ℂ L (P a) := by
  obtain ⟨u, hu, hu0, hu', hPu⟩ := exists_local_power_coordinate_of_order hP hOrder
  let k := hu.hasStrictDerivAt.localInverse _ _ _ hu'
  have hk : AnalyticAt ℂ k 0 := by simpa only [hu0] using hu.analyticAt_localInverse hu'
  have hk0 : k 0 = a := by
    simpa only [hu0] using (show k (u a) = a from
      (show k ∘ u =ᶠ[𝓝 a] id from hu.hasStrictDerivAt.eventually_left_inverse hu').eq_of_nhds)
  have hkT : Tendsto k (𝓝 0) (𝓝 a) := by simpa only [hk0] using hk.continuousAt.tendsto
  let g := (L ∘ P) ∘ k
  have hg : AnalyticAt ℂ g 0 := (show AnalyticAt ℂ (L ∘ P) (k 0) by rwa [hk0]).comp hk
  have hRight : ∀ᶠ w in 𝓝 (0 : ℂ), u (k w) = w := by
    simpa only [hu0] using hu.hasStrictDerivAt.eventually_right_inverse hu'
  have hForm : ∀ᶠ w in 𝓝 (0 : ℂ), g w = L (P a + w ^ n) := by
    filter_upwards [hkT.eventually hPu, hRight] with w hw hkw
    change L (P (k w)) = _
    rw [hw, hkw]
  have hInv (ζ : ℂ) (hζ : ζ ^ n = 1) : (fun w ↦ g (ζ * w)) =ᶠ[𝓝 0] g := by
    have hT : Tendsto (ζ * ·) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have hC : ContinuousAt (ζ * ·) (0 : ℂ) := continuousAt_const.mul continuousAt_id
      simpa only [mul_zero] using hC.tendsto
    filter_upwards [hT.eventually hForm, hForm] with w h₁ h₂
    rw [h₁, h₂, mul_pow, hζ, one_mul]
  obtain ⟨G, hG, _, hEq⟩ := exists_analytic_factor_pow hg hn hInv
  have hEv : (fun w : ℂ ↦ L (P a + w)) =ᶠ[𝓝 0] G := by
    let : NeZero n := ⟨hn.ne'⟩
    have hMap : Filter.map (fun z : ℂ ↦ z ^ n) (𝓝 0) = 𝓝 0 := by
      simpa only [zero_pow hn.ne'] using (Complex.isOpenQuotientMap_pow n).isOpenMap.map_nhds_eq
        ((continuous_id.pow n).continuousAt (x := (0 : ℂ)))
    rw [← hMap]
    exact (hEq.trans hForm).symm
  have hSub : AnalyticAt ℂ (fun w : ℂ ↦ w - P a) (P a) := analyticAt_id.sub analyticAt_const
  have hGa : AnalyticAt ℂ G ((fun w : ℂ ↦ w - P a) (P a)) := by simpa only [sub_self] using hG
  have hTow : Tendsto (fun w : ℂ ↦ w - P a) (𝓝 (P a)) (𝓝 0) := by
    simpa only [sub_self] using hSub.continuousAt.tendsto
  have hCompose : AnalyticAt ℂ (G ∘ fun w : ℂ ↦ w - P a) (P a) :=
    AnalyticAt.comp (f := fun w : ℂ ↦ w - P a) hGa hSub
  apply hCompose.congr
  filter_upwards [hTow.eventually hEv] with w hw
  change L (P a + (w - P a)) = _ at hw
  rw [add_comm, sub_add_cancel] at hw
  exact hw.symm

theorem contMDiffAt_of_analyticAt_sphereDegreeGerm {H : (OnePoint ℂ) → (OnePoint ℂ)} {x : (OnePoint ℂ)}
    (hC : ContinuousAt H x) (hA : AnalyticAt ℂ (sphereDegreeGerm H x) (sphereDegreeChart x x)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H x := by
  obtain ⟨K, hK, hCenter, hEq⟩ := sphereLift_of_coordinate hA (sphereDegreeGerm_center H x)
  exact hK.congr_of_eventuallyEq
    ((sphereDegreeGerm_eventuallyEq_iff hC hK.continuousAt hCenter.symm).mp hEq.symm)

/-- A nonconstant spherical rational map identifies exactly the fibers needed
for a rational factor whenever the other rational map is constant on them. -/
theorem exists_rational_sphere_factor_of_constant_on_fibers {r s : RatFunc ℂ}
    (hr : 0 < RatFunc.ratDegree r) (hs : 0 < RatFunc.ratDegree s)
    (hFib : ∀ x y, evalRatFuncSphere r x = evalRatFuncSphere r y →
      evalRatFuncSphere s x = evalRatFuncSphere s y) :
    ∃ h : RatFunc ℂ, 0 < RatFunc.ratDegree h ∧
      evalRatFuncSphere h ∘ evalRatFuncSphere r = evalRatFuncSphere s := by
  let R := evalRatFuncSphere r
  let S := evalRatFuncSphere s
  have hRSurj := evalRatFuncSphere_surjective_of_degree_pos hr
  let H (z : (OnePoint ℂ)) := S ((hRSurj z).choose)
  have hComp : H ∘ R = S := funext fun z ↦ hFib _ z (hRSurj (R z)).choose_spec
  have hR : Continuous R := SphereCoordinates.continuous_evalRat r.isCoprime_num_denom hr
  have hS : Continuous S := SphereCoordinates.continuous_evalRat s.isCoprime_num_denom hs
  have hQ := (isOpenMap_evalRat r.isCoprime_num_denom hr).isQuotientMap hR hRSurj
  have hH : Continuous H := hQ.continuous_iff.mpr (hComp.symm ▸ hS)
  have hHol : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H := by
    intro y
    obtain ⟨x, rfl⟩ := hRSurj y
    apply contMDiffAt_of_analyticAt_sphereDegreeGerm hH.continuousAt
    have hG := sphereDegreeGerm_comp_of_continuousAt H R (x := x) hR.continuousAt
    rw [hComp] at hG
    have hAna := (analyticAt_sphereDegreeGerm hs x).congr hG
    have h := analyticAt_of_analytic_comp_of_order (sphereLocalDegree_pos hr x)
      (analyticAt_sphereDegreeGerm hr x) hAna (sphereLocalDegree_eq_analyticOrder hr x)
    rwa [sphereDegreeGerm_center] at h
  have hHSurj : Surjective H := by
    apply Surjective.of_comp (g := R)
    rw [hComp]
    exact evalRatFuncSphere_surjective_of_degree_pos hs
  obtain ⟨a, ha⟩ := hHSurj OnePoint.infty
  obtain ⟨b, hb⟩ := hHSurj (OnePoint.some 0)
  have hNe : H a ≠ H b := by rw [ha, hb]; exact OnePoint.infty_ne_coe 0
  obtain ⟨h, hh, he⟩ := exists_rational_sphere_model hHol ⟨a,b,hNe⟩
  exact ⟨h, hh, he.symm ▸ hComp⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set IsManifold
open scoped Topology Manifold ContDiff

local instance reflectionNormalizerChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance reflectionNormalizerManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold


theorem contMDiffAt_sphere_eventuallyEq_of_frequentlyEq {H K : (OnePoint ℂ) → (OnePoint ℂ)} {p : (OnePoint ℂ)}
    (hH : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H p) (hK : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω K p)
    (hEq : ∃ᶠ z in 𝓝[≠] p, H z = K z) : H =ᶠ[𝓝 p] K := by
  have hCenter : H p = K p := by
    by_contra hn
    exact hEq (nhdsWithin_le_nhds ((hH.continuousAt.ne_iff_eventually_ne hK.continuousAt).mp hn))
  rcases (analyticAt_sphereDegreeGerm_of_contMDiffAt hH).eventually_eq_or_eventually_ne
    (analyticAt_sphereDegreeGerm_of_contMDiffAt hK) with he | hn
  · exact (sphereDegreeGerm_eventuallyEq_iff hH.continuousAt hK.continuousAt hCenter).mp he
  let a := sphereDegreeChart p
  have hp := mem_sphereDegreeChart p
  have ht : Tendsto a (𝓝[≠] p) (𝓝[≠] a p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(a.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (a.open_source.mem_nhds hp)] with z hz hza
    exact fun h ↦ hz (a.injOn hza hp h)
  exfalso
  apply hEq
  filter_upwards [ht.eventually hn, nhdsWithin_le_nhds (a.open_source.mem_nhds hp)] with z hz hza
  change sphereDegreeChart (H p) (H (a.symm (a z))) ≠
    sphereDegreeChart (K p) (K (a.symm (a z))) at hz
  rw [← hCenter, a.left_inv hza] at hz
  exact fun h ↦ hz (congrArg (sphereDegreeChart (H p)) h)

theorem sphereConj_comp_eval_comp_sphereConj {r : RatFunc ℂ} (hr : 0 < RatFunc.ratDegree r) :
    sphereConj ∘ evalRatFuncSphere r ∘ sphereConj = evalRatFuncSphere (ratFuncConj r) := by
  funext z
  have h := evalRatFuncSphere_conj hr.ne' (sphereConj z)
  rw [sphereConj_involute] at h
  exact h.symm

theorem contMDiff_sphereConj_comp_surjective_comp_sphereConj {H : (OnePoint ℂ) → (OnePoint ℂ)}
    (hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hSurj : Surjective H) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConj ∘ H ∘ sphereConj) := by
  obtain ⟨a, ha⟩ := hSurj OnePoint.infty
  obtain ⟨b, hb⟩ := hSurj (OnePoint.some 0)
  have hDiff : H a ≠ H b := by rw [ha, hb]; exact OnePoint.infty_ne_coe 0
  obtain ⟨r, hr, rfl⟩ := exists_rational_sphere_model hH ⟨a, b, hDiff⟩
  have hr' : 0 < RatFunc.ratDegree (ratFuncConj r) := by rwa [ratDegree_ratFuncConj]
  rw [sphereConj_comp_eval_comp_sphereConj hr]
  exact SphereCoordinates.contMDiff_evalRat (ratFuncConj r).isCoprime_num_denom hr'

/-- Schwarz reflection forces the lifted reflection to normalize the deck group
when each deck translate of its fixed locus meets the fixed locus. -/
theorem sphereReflection_normalizes_deck_of_intersections [SimplyConnectedSpace (OnePoint ℂ)]
    {θ m : RatFunc ℂ} {γ : ℝ → ℂ}
    (hθ : 0 < RatFunc.ratDegree θ) (hm : 0 < RatFunc.ratDegree m) (hγ : IsAnalyticJordanCurve γ)
    (hInv : Involutive (evalRatFuncSphere m ∘ sphereConj))
    (hFix : ∀ p, (evalRatFuncSphere m ∘ sphereConj) p = p →
      evalRatFuncSphere θ p ∈ OnePoint.some '' range γ)
    (hNonisol : ∀ p, (evalRatFuncSphere m ∘ sphereConj) p = p →
      ∃ᶠ z in 𝓝[≠] p, (evalRatFuncSphere m ∘ sphereConj) z = z)
    (hMeet : ∀ a : sphereDeckGroup θ, ∃ p,
      (evalRatFuncSphere m ∘ sphereConj) p = p ∧ (evalRatFuncSphere m ∘ sphereConj) (a • p) = a • p) :
    ∀ a : sphereDeckGroup θ, ∃ b : sphereDeckGroup θ,
      ∀ z, (evalRatFuncSphere m ∘ sphereConj) (a • z) = b • (evalRatFuncSphere m ∘ sphereConj) z := by
  let T := evalRatFuncSphere m ∘ sphereConj
  have hInvol : Involutive T := hInv
  let Θ := evalRatFuncSphere θ
  let H := sphereConj ∘ Θ ∘ T
  have hΘ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Θ := SphereCoordinates.contMDiff_evalRat θ.isCoprime_num_denom hθ
  have hM : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (evalRatFuncSphere m) :=
    SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hm
  have hH : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H := contMDiff_sphereConj_comp_surjective_comp_sphereConj
    (hΘ.comp hM) ((evalRatFuncSphere_surjective_of_degree_pos hθ).comp
      (evalRatFuncSphere_surjective_of_degree_pos hm))
  obtain ⟨U, S, _, hU, hS, hSchwarz⟩ := exists_schwarzFunction hγ
  let e := SphereCoordinates.chart false
  let B := e.symm ∘ S ∘ e ∘ Θ
  have heAtlas : e ∈ maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) := subset_maximalAtlas (mem_range_self false)
  have hBEq {p : (OnePoint ℂ)} (hp : T p = p) : H p = B p := by
    obtain ⟨v, hv, he⟩ := hFix p hp
    change OnePoint.some v = Θ p at he
    change sphereConj (Θ (T p)) = OnePoint.some (S (e (Θ p)))
    rw [hp, ← he, show e (OnePoint.some v) = v from rfl, hSchwarz v hv]
    rfl
  have hNear (p : (OnePoint ℂ)) (hp : T p = p) : H =ᶠ[𝓝 p] B := by
    obtain ⟨v, hv, he⟩ := hFix p hp
    change OnePoint.some v = Θ p at he
    have hSrc : Θ p ∈ e.source := he ▸ OnePoint.coe_ne_infty v
    have heHol := (contMDiffAt_of_mem_maximalAtlas heAtlas hSrc).comp p (hΘ p)
    have hSAt : AnalyticAt ℂ S (e (Θ p)) := by
      rw [← he, show e (OnePoint.some v) = v from rfl]
      exact hS v (hU hv)
    have hSComp := (contMDiffAt_iff_contDiffAt.mpr hSAt.contDiffAt).comp p heHol
    have hTarget (w : ℂ) : w ∈ e.target := by rw [SphereCoordinates.chart_target]; trivial
    have hB := (contMDiffAt_symm_of_mem_maximalAtlas heAtlas (hTarget _)).comp p hSComp
    exact contMDiffAt_sphere_eventuallyEq_of_frequentlyEq (hH p) hB ((hNonisol p hp).mono fun _ hz ↦ hBEq hz)
  have hHDeck (a : sphereDeckGroup θ) : H ∘ (a • ·) = H := by
    obtain ⟨p, hx, hy⟩ := hMeet a
    have hEv : H ∘ (a • ·) =ᶠ[𝓝 p] H := by
      have h := ((sphereDeckGroup.contMDiff a p).continuousAt.tendsto).eventually (hNear (a • p) hy)
      filter_upwards [h, hNear p hx] with z hz hz'
      have hb : B (a • z) = B z := congrArg (e.symm ∘ S ∘ e) (sphereDeckGroup.projection a z)
      exact hz.trans (hb.trans hz'.symm)
    have hE := contMDiffOn_sphere_eqOn_of_eventuallyEq isOpen_univ isPreconnected_univ
      (hH.comp (sphereDeckGroup.contMDiff a)).contMDiffOn hH.contMDiffOn (mem_univ p) hEv
    exact funext fun z ↦ hE (mem_univ z)
  have hD (a : sphereDeckGroup θ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : (OnePoint ℂ) ↦ T (a • T z)) := by
    have hL := contMDiff_sphereConj_comp_surjective_comp_sphereConj
      ((sphereDeckGroup.contMDiff a).comp hM)
      (a.val.surjective.comp (evalRatFuncSphere_surjective_of_degree_pos hm))
    exact hM.comp hL
  intro a
  let k : Equiv.Perm (OnePoint ℂ) := ⟨T, T, hInv, hInv⟩
  let b : Equiv.Perm (OnePoint ℂ) := k * a.val * k
  have hProj (z : (OnePoint ℂ)) : Θ (b z) = Θ z := by
    apply sphereConj_involute.injective
    have he := congrFun (hHDeck a) (T z)
    change sphereConj (Θ (T (a • T z))) = sphereConj (Θ (T (T z))) at he
    rwa [hInvol] at he
  refine ⟨⟨b, hProj, hD a, hD a⁻¹⟩, fun z ↦ ?_⟩
  change T (a • z) = T (a • T (T z))
  rw [hInvol]

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped Manifold ContDiff

local instance reflectionDescentChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


/-- A lifted reflection that normalizes the deck group forces the projected
real locus to be a circle. -/
theorem isCircle_of_sphereReflection_normalizes_deck [SimplyConnectedSpace (OnePoint ℂ)]
    {u θ₁ θ₂ m : RatFunc ℂ} {γ : ℝ → ℂ} {μ : (OnePoint ℂ) → ℕ}
    (hγ : IsAnalyticJordanCurve γ) (hθ₁ : 0 < RatFunc.ratDegree θ₁)
    (hθ₂ : 0 < RatFunc.ratDegree θ₂) (hm : 0 < RatFunc.ratDegree m)
    (hU : evalRatFuncSphere u ∘ evalRatFuncSphere θ₁ = evalRatFuncSphere θ₂)
    (hOval : SurjOn (evalRatFuncSphere u) sphereRealLocus (OnePoint.some '' range γ))
    (hCov : ∀ z, sphereLocalDegree θ₂ z = μ (evalRatFuncSphere θ₂ z))
    (hInv : Involutive (evalRatFuncSphere m ∘ sphereConj))
    (hSemi : Semiconj (evalRatFuncSphere θ₁) (evalRatFuncSphere m ∘ sphereConj) sphereConj)
    (hNorm : ∀ a : sphereDeckGroup θ₂, ∃ b : sphereDeckGroup θ₂,
      ∀ z, (evalRatFuncSphere m ∘ sphereConj) (a • z) = b • (evalRatFuncSphere m ∘ sphereConj) z) :
    IsCircle (range γ) := by
  let T := evalRatFuncSphere m ∘ sphereConj
  have hInvol : Involutive T := hInv
  let Θ := evalRatFuncSphere θ₂
  have hU' (z : (OnePoint ℂ)) : evalRatFuncSphere u (evalRatFuncSphere θ₁ z) = Θ z := congrFun hU z
  have hSemi' : Semiconj (evalRatFuncSphere θ₁) T sphereConj := hSemi
  let S := sphereConj ∘ Θ ∘ T
  have hConjM : 0 < RatFunc.ratDegree (ratFuncConj m) := by rwa [ratDegree_ratFuncConj]
  have hConjΘ : 0 < RatFunc.ratDegree (ratFuncConj θ₂) := by rwa [ratDegree_ratFuncConj]
  have hSFormula : S = evalRatFuncSphere (ratFuncConj θ₂) ∘ evalRatFuncSphere (ratFuncConj m) := by
    funext z
    have h₁ := evalRatFuncSphere_conj hm.ne' (sphereConj z)
    have h₂ := evalRatFuncSphere_conj hθ₂.ne' (T z)
    rw [sphereConj_involute z] at h₁
    change sphereConj (Θ (T z)) = _
    rw [← h₂]
    exact congrArg (evalRatFuncSphere (ratFuncConj θ₂)) h₁.symm
  have hS : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω S := hSFormula.symm ▸
    (SphereCoordinates.contMDiff_evalRat (ratFuncConj θ₂).isCoprime_num_denom hConjΘ).comp
      (SphereCoordinates.contMDiff_evalRat (ratFuncConj m).isCoprime_num_denom hConjM)
  have hΘSurj := evalRatFuncSphere_surjective_of_degree_pos hθ₂
  have hSSurj : Surjective S := sphereConj_involute.surjective.comp (hΘSurj.comp hInv.surjective)
  obtain ⟨a, ha⟩ := hSSurj OnePoint.infty
  obtain ⟨b, hb⟩ := hSSurj (OnePoint.some 0)
  have hDifferent : S a ≠ S b := by rw [ha, hb]; exact OnePoint.infty_ne_coe 0
  obtain ⟨s, hs, hsEq⟩ := exists_rational_sphere_model hS ⟨a,b,hDifferent⟩
  have hFiber (x y : (OnePoint ℂ)) (he : Θ x = Θ y) : evalRatFuncSphere s x = evalRatFuncSphere s y := by
    obtain ⟨g, hg⟩ := sphereDeckGroup.exists_transitive hθ₂ hCov he
    obtain ⟨k, hk⟩ := hNorm g
    change ∀ z, T (g • z) = k • T z at hk
    rw [hsEq, ← hg]
    change sphereConj (Θ (T (g • y))) = sphereConj (Θ (T y))
    rw [hk]
    exact congrArg sphereConj (sphereDeckGroup.projection k (T y))
  obtain ⟨h, hh, hhC⟩ := exists_rational_sphere_factor_of_constant_on_fibers hθ₂ hs hFiber
  let A := sphereConj ∘ evalRatFuncSphere h
  have hA (z : (OnePoint ℂ)) : A (Θ z) = Θ (T z) := by
    change sphereConj (evalRatFuncSphere h (Θ z)) = Θ (T z)
    have he := congrFun (hhC.trans hsEq) z
    change evalRatFuncSphere h (Θ z) = sphereConj (Θ (T z)) at he
    rw [he, sphereConj_involute]
  have hAInv : Involutive A := by
    intro z
    obtain ⟨x, rfl⟩ := hΘSurj z
    rw [hA, hA, hInvol]
  have hInj : Injective (evalRatFuncSphere h) := hAInv.injective.of_comp
  have hDegree := ratDegree_eq_one_of_injective_sphere h hh.ne' hInj
  refine isCircle_of_linear_schwarz_function hγ (P := h.num) (Q := h.denom) hDegree.le fun t ↦ ?_
  obtain ⟨v, hv, hvt⟩ := hOval ⟨γ t, mem_range_self t, rfl⟩
  obtain ⟨z, hz⟩ := evalRatFuncSphere_surjective_of_degree_pos hθ₁ v
  have hvFix : sphereConj v = v := hv
  have hΘz : Θ z = OnePoint.some (γ t) := (congrFun hU z).symm.trans
    ((congrArg (evalRatFuncSphere u) hz).trans hvt)
  have hΘTz : Θ (T z) = Θ z := by
    rw [← hU' (T z), ← hU' z, hSemi' z, hz, hvFix]
  change evalRatFuncSphere h (OnePoint.some (γ t)) = sphereConj (OnePoint.some (γ t))
  rw [← hΘz]
  exact (congrFun (hhC.trans hsEq) z).trans (congrArg sphereConj hΘTz)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Polynomial
open scoped Polynomial

/-- A degree-one reflection exchanging zero and infinity is inversion in a
circle centered at zero. -/
theorem exists_positive_coeff_of_reflection_swaps_zero_infty {m : RatFunc ℂ}
    (hm : RatFunc.ratDegree m = 1)
    (hZero : (evalRatFuncSphere m ∘ sphereConj) (OnePoint.some 0) = OnePoint.infty)
    (hInfty : (evalRatFuncSphere m ∘ sphereConj) OnePoint.infty = OnePoint.some 0)
    (hFix : ∃ p, (evalRatFuncSphere m ∘ sphereConj) p = p) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ≠ 0 →
      (evalRatFuncSphere m ∘ sphereConj) (OnePoint.some z) =
        OnePoint.some ((c : ℂ) / (starRingEnd ℂ) z) := by
  let P := m.num
  let Q := m.denom
  have hDeg : max P.natDegree Q.natDegree = 1 := hm
  have hZero' : evalRat P Q (OnePoint.some 0) = OnePoint.infty := by
    change evalRat P Q (OnePoint.some ((starRingEnd ℂ) (0 : ℂ))) = OnePoint.infty at hZero
    simpa only [map_zero] using hZero
  have hInfty' : evalRat P Q OnePoint.infty = OnePoint.some 0 := hInfty
  have hQ0 : Q.eval 0 = 0 := by
    by_contra h
    have h' : OnePoint.some (P.eval 0 / Q.eval 0) = OnePoint.infty :=
      (if_neg h).symm.trans hZero'
    exact OnePoint.coe_ne_infty _ h'
  obtain ⟨q, b, hQ⟩ := exists_eq_X_add_C_of_natDegree_le_one
    ((le_max_right _ _).trans hDeg.le : Q.natDegree ≤ 1)
  have hb : b = 0 := by simpa [hQ] using hQ0
  have hQ' : Q = C q * X := by simpa [hb] using hQ
  have hq : q ≠ 0 := fun h ↦ m.denom_ne_zero (show Q = 0 by simp [hQ', h])
  have hQDeg : Q.natDegree = 1 := by
    rw [hQ', natDegree_C_mul hq, natDegree_X]
  have hP0 : P.natDegree = 0 := by
    by_contra h
    have hP1 : P.natDegree = 1 := by
      have hLe : P.natDegree ≤ 1 := (le_max_left _ _).trans hDeg.le
      omega
    have hPNe : P ≠ 0 := by intro he; simp [he] at hP1
    change (if Q.natDegree < P.natDegree then OnePoint.infty else
        if P.natDegree = Q.natDegree then OnePoint.some (P.leadingCoeff / Q.leadingCoeff)
        else OnePoint.some 0) = OnePoint.some 0 at hInfty'
    rw [hQDeg, hP1, if_neg (lt_irrefl _), if_pos rfl] at hInfty'
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hPNe)
      (leadingCoeff_ne_zero.mpr m.denom_ne_zero) (OnePoint.coe_injective hInfty')
  let a := P.coeff 0
  have hP : P = C a := by
    simpa only [hP0, a] using eq_C_of_natDegree_le_zero hP0.le
  have hForm (z : ℂ) (hz : z ≠ 0) :
      (evalRatFuncSphere m ∘ sphereConj) (OnePoint.some z) =
        OnePoint.some ((a/q) / (starRingEnd ℂ) z) := by
    let w := (starRingEnd ℂ) z
    have hw : w ≠ 0 := fun h ↦ hz ((LeftInverse.injective starRingEnd_self_apply)
      (h.trans (map_zero (starRingEnd ℂ)).symm))
    change evalRat P Q (OnePoint.some w) = _
    rw [hP, hQ']
    change (if (C q * X).eval w = 0 then OnePoint.infty else
      OnePoint.some ((C a).eval w / (C q * X).eval w)) = _
    rw [eval_mul, eval_C, eval_C, eval_X, if_neg (mul_ne_zero hq hw)]
    exact congrArg OnePoint.some (div_div a q w).symm
  obtain ⟨p, hp⟩ := hFix
  have hpFin : p ≠ OnePoint.infty := by
    rintro rfl
    exact OnePoint.coe_ne_infty _ (hInfty.symm.trans hp)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hpFin
  have hz : z ≠ 0 := by
    rintro rfl
    exact OnePoint.infty_ne_coe _ (hZero.symm.trans hp)
  have hw : (starRingEnd ℂ) z ≠ 0 := fun h ↦ hz ((LeftInverse.injective starRingEnd_self_apply)
    (h.trans (map_zero (starRingEnd ℂ)).symm))
  have hCoeff : a/q = (Complex.normSq z : ℂ) := by
    have h := (div_eq_iff hw).mp (OnePoint.coe_injective ((hForm z hz).symm.trans hp))
    exact h.trans (Complex.mul_conj z)
  exact ⟨Complex.normSq z, Complex.normSq_pos.mpr hz, fun w hw ↦ by rw [hForm w hw, hCoeff]⟩

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Set Function Polynomial
open scoped Polynomial

/-- A rational map commuting with a loxodromic dilation has degree at most one. -/
theorem ratDegree_le_one_of_commute_scaling {f : RatFunc ℂ} {c : ℂ} (hc : c ≠ 0)
    (hcNorm : ‖c‖ ≠ 1) (hComm : Function.Commute (evalRatFuncSphere f) (OnePoint.map (c * ·))) :
    RatFunc.ratDegree f ≤ 1 := by
  let F := evalRatFuncSphere f
  let P := f.num
  let Q := f.denom
  have hExc : ({z : ℂ | Q.IsRoot z} ∪ {0}).Finite :=
    (Q.finite_setOfPred_isRoot f.denom_ne_zero).union (finite_singleton _)
  obtain ⟨x, hx⟩ := hExc.exists_notMem
  have hx₀ : x ≠ 0 := fun h ↦ hx (Or.inr h)
  have hQx : Q.eval x ≠ 0 := fun h ↦ hx (Or.inl h)
  let y := P.eval x / Q.eval x
  have hOrbit (n : ℕ) : F (OnePoint.some (c ^ n * x)) = OnePoint.some (c ^ n * y) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact if_neg (show f.denom.eval x ≠ 0 from hQx)
    | succ n ih =>
      rw [pow_succ', mul_assoc c, mul_assoc c]
      change F (OnePoint.map (c * ·) (OnePoint.some (c ^ n * x))) =
        OnePoint.map (c * ·) (OnePoint.some (c ^ n * y))
      exact (hComm (OnePoint.some (c ^ n * x))).trans (congrArg (OnePoint.map (c * ·)) ih)
  let A := P - C (y / x) * X * Q
  have hRoot (n : ℕ) : A.IsRoot (c ^ n * x) := by
    have hQ : Q.eval (c ^ n * x) ≠ 0 := by
      intro hz
      have hh := hOrbit n
      rw [show F (OnePoint.some (c ^ n * x)) = OnePoint.infty from if_pos hz] at hh
      exact OnePoint.infty_ne_coe _ hh
    have hEq : P.eval (c ^ n * x) / Q.eval (c ^ n * x) = c ^ n * y :=
      OnePoint.coe_injective ((if_neg hQ : F (OnePoint.some (c ^ n * x)) =
        OnePoint.some (P.eval (c ^ n * x) / Q.eval (c ^ n * x))).symm.trans (hOrbit n))
    change A.eval (c ^ n * x) = 0
    simp only [A, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero]
    rw [(div_eq_iff hQ).mp hEq]
    have hxy : (y / x) * (c ^ n * x) = c ^ n * y := by field_simp
    rw [hxy]
  have hA : A = 0 := by
    by_contra hne
    have hInj : Injective (fun n : ℕ ↦ c ^ n * x) := by
      intro n m hEq
      have hPow := congrArg norm (mul_right_cancel₀ hx₀ hEq)
      simp only [norm_pow] at hPow
      exact pow_right_injective₀ (norm_pos_iff.mpr hc) hcNorm hPow
    exact ((infinite_range_of_injective hInj).mono (range_subset_iff.mpr hRoot)).not_finite
      (A.finite_setOfPred_isRoot hne)
  have hP : P = C (y / x) * X * Q := sub_eq_zero.mp hA
  have hDvd : Q ∣ P := by rw [hP]; exact dvd_mul_left _ _
  have hQD : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit (f.isCoprime_num_denom.symm.isUnit_of_dvd hDvd)
  have hPD : P.natDegree ≤ 1 := by
    rw [hP]
    calc
      _ ≤ (C (y / x) * X).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ (X : ℂ[X]).natDegree + Q.natDegree := Nat.add_le_add_right (natDegree_C_mul_le _ _) _
      _ = 1 := by simp [hQD]
  change max P.natDegree Q.natDegree ≤ 1
  rw [hQD, max_zero]
  exact hPD

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped Manifold ContDiff

local instance dynamicsCoordinatesChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem exists_sphereEquiv_zero_to_infty {p q : OnePoint ℂ} (h : p ≠ q) :
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      e (OnePoint.some 0) = p ∧ e OnePoint.infty = q := by
  obtain ⟨r, hr⟩ := ((finite_singleton q).insert p).exists_notMem
  obtain ⟨e, h₀, _, hInf⟩ := exists_sphereEquiv_to_three
    (fun he : p = r ↦ hr (he ▸ mem_insert p _)) h
    (fun he : r = q ↦ hr (he.symm ▸ mem_insert_of_mem _ (mem_singleton q)))
  exact ⟨e, h₀, hInf⟩

theorem exists_rational_sphere_iterate {f : RatFunc ℂ} (hf : 0 < RatFunc.ratDegree f) (n : ℕ) :
    ∃ g : RatFunc ℂ, RatFunc.ratDegree g = RatFunc.ratDegree f ^ n ∧
      evalRatFuncSphere g = (evalRatFuncSphere f)^[n] := by
  induction n with
  | zero => exact ⟨RatFunc.X, RatFunc.ratDegree_X, evalRatFuncSphere_X⟩
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hPos : 0 < RatFunc.ratDegree g := hg ▸ pow_pos hf _
    refine ⟨RatFunc.ratComp f g, ?_, ?_⟩
    · rw [RatFunc.ratDegree_ratComp_eq_mul _ hPos.ne', hg, pow_succ']
    · rw [evalRatFuncSphere_ratComp _ _ hPos.ne', he, iterate_succ']

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Function Set
open scoped Manifold ContDiff

local instance disjointReflectionsChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace


theorem exists_degree_one_model_of_conjugate_reflection {e : Equiv.Perm (OnePoint ℂ)}
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) (he' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e.symm)
    {m : RatFunc ℂ} (hm : RatFunc.ratDegree m = 1) :
    ∃ r : RatFunc ℂ, RatFunc.ratDegree r = 1 ∧
      evalRatFuncSphere r ∘ sphereConj = e.symm ∘ (evalRatFuncSphere m ∘ sphereConj) ∘ e := by
  let C := sphereConj ∘ e ∘ sphereConj
  let B := e.symm ∘ evalRatFuncSphere m ∘ C
  have hmPos : 0 < RatFunc.ratDegree m := by omega
  have hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω B := he'.comp
    ((SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hmPos).comp
      (contMDiff_sphereConj_comp_surjective_comp_sphereConj he e.surjective))
  have hI : Injective B := e.symm.injective.comp
    ((injective_evalRatFuncSphere_of_ratDegree_one hm).comp
      (sphereConj_involute.injective.comp (e.injective.comp sphereConj_involute.injective)))
  obtain ⟨r, hr, hR⟩ := exists_rational_sphere_model hB
    ⟨OnePoint.infty, OnePoint.some 0, hI.ne (OnePoint.infty_ne_coe 0)⟩
  refine ⟨r, ratDegree_eq_one_of_injective_sphere r hr.ne' (hR.symm ▸ hI), ?_⟩
  rw [hR]
  funext z
  change e.symm (evalRatFuncSphere m (sphereConj (e (sphereConj (sphereConj z))))) = _
  rw [sphereConj_involute]
  rfl

/-- Two spherical reflections with nonempty disjoint fixed loci have a product
conjugate to a positive dilation of scale different from one. -/
theorem exists_scaling_conjugate_of_disjoint_reflections {m n : RatFunc ℂ}
    (hm : RatFunc.ratDegree m = 1) (hn : RatFunc.ratDegree n = 1)
    (hT : Involutive (evalRatFuncSphere m ∘ sphereConj))
    (hS : Involutive (evalRatFuncSphere n ∘ sphereConj))
    (hFixT : ∃ p, (evalRatFuncSphere m ∘ sphereConj) p = p)
    (hFixS : ∃ p, (evalRatFuncSphere n ∘ sphereConj) p = p)
    (hDisj : ∀ p, (evalRatFuncSphere m ∘ sphereConj) p = p →
      (evalRatFuncSphere n ∘ sphereConj) p ≠ p) :
    ∃ (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω) (c : ℂ), c ≠ 0 ∧ ‖c‖ ≠ 1 ∧
      e.symm ∘ (evalRatFuncSphere m ∘ sphereConj) ∘ (evalRatFuncSphere n ∘ sphereConj) ∘ e =
        OnePoint.map (c * ·) := by
  let T := evalRatFuncSphere m ∘ sphereConj
  let S := evalRatFuncSphere n ∘ sphereConj
  have hTi : Involutive T := hT
  have hSi : Involutive S := hS
  let L := T ∘ S
  have hmPos : 0 < RatFunc.ratDegree m := by omega
  have hnPos : 0 < RatFunc.ratDegree n := by omega
  have hL : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L :=
    (SphereCoordinates.contMDiff_evalRat m.isCoprime_num_denom hmPos).comp
      (contMDiff_sphereConj_comp_surjective_comp_sphereConj
        (SphereCoordinates.contMDiff_evalRat n.isCoprime_num_denom hnPos)
        (evalRatFuncSphere_surjective_of_degree_pos hnPos))
  have hInj : Injective L := hTi.injective.comp hSi.injective
  obtain ⟨r, _, hR⟩ := exists_rational_sphere_model hL
    ⟨OnePoint.infty, OnePoint.some 0, hInj.ne (OnePoint.infty_ne_coe 0)⟩
  obtain ⟨p, hp⟩ := exists_fixedPoint_evalRat r.isCoprime_num_denom r.denom_ne_zero
  have hpL : T (S p) = p := (congrFun hR p).symm.trans hp
  let q := T p
  have hSq : S p = q := (hTi (S p)).symm.trans (congrArg T hpL)
  have hTp : T q = p := hTi p
  have hSp : S q = p := hSq ▸ hSi p
  have hpq : p ≠ q := by
    intro he
    exact hDisj p he.symm (hSq.trans he.symm)
  obtain ⟨e, he0, heInf⟩ := exists_sphereEquiv_zero_to_infty hpq
  obtain ⟨m', hm', hmEq⟩ := exists_degree_one_model_of_conjugate_reflection e.contMDiff e.symm.contMDiff hm
  obtain ⟨n', hn', hnEq⟩ := exists_degree_one_model_of_conjugate_reflection e.contMDiff e.symm.contMDiff hn
  let T' := evalRatFuncSphere m' ∘ sphereConj
  let S' := evalRatFuncSphere n' ∘ sphereConj
  have hT' (z : (OnePoint ℂ)) : T' z = e.symm (T (e z)) := congrFun hmEq z
  have hS' (z : (OnePoint ℂ)) : S' z = e.symm (S (e z)) := congrFun hnEq z
  have hp' : e.symm p = OnePoint.some 0 := (congrArg e.symm he0.symm).trans (e.symm_apply_apply _)
  have hq' : e.symm q = OnePoint.infty := (congrArg e.symm heInf.symm).trans (e.symm_apply_apply _)
  have hT₀ : T' (OnePoint.some 0) = OnePoint.infty := by rw [hT', he0, ← show q = T p from rfl, hq']
  have hTInf : T' OnePoint.infty = OnePoint.some 0 := by rw [hT', heInf, hTp, hp']
  have hS₀ : S' (OnePoint.some 0) = OnePoint.infty := by rw [hS', he0, hSq, hq']
  have hSInf : S' OnePoint.infty = OnePoint.some 0 := by rw [hS', heInf, hSp, hp']
  obtain ⟨x, hx⟩ := hFixT
  obtain ⟨y, hy⟩ := hFixS
  have hx' : T' (e.symm x) = e.symm x := by rw [hT', e.apply_symm_apply]; exact congrArg e.symm hx
  have hy' : S' (e.symm y) = e.symm y := by rw [hS', e.apply_symm_apply]; exact congrArg e.symm hy
  obtain ⟨a, ha, hTA⟩ := exists_positive_coeff_of_reflection_swaps_zero_infty hm' hT₀ hTInf ⟨e.symm x, hx'⟩
  obtain ⟨b, hb, hSB⟩ := exists_positive_coeff_of_reflection_swaps_zero_infty hn' hS₀ hSInf ⟨e.symm y, hy'⟩
  change ∀ z : ℂ, z ≠ 0 → T' (OnePoint.some z) = OnePoint.some ((a : ℂ) / (starRingEnd ℂ) z) at hTA
  change ∀ z : ℂ, z ≠ 0 → S' (OnePoint.some z) = OnePoint.some ((b : ℂ) / (starRingEnd ℂ) z) at hSB
  have hab : a ≠ b := by
    intro he
    have hSame (z : (OnePoint ℂ)) : T' z = S' z := by
      cases z with
      | infty => exact hTInf.trans hSInf.symm
      | coe z =>
        by_cases hz : z = 0
        · exact hz.symm ▸ hT₀.trans hS₀.symm
        · rw [hTA z hz, hSB z hz, he]
    apply hDisj x hx
    apply e.symm.injective
    have heq := (hS' (e.symm x)).symm.trans ((hSame (e.symm x)).symm.trans hx')
    rw [e.apply_symm_apply] at heq
    exact heq
  let c : ℂ := (↑(a / b) : ℂ)
  have hc : 0 < a / b := div_pos ha hb
  refine ⟨e, c, Complex.ofReal_ne_zero.mpr hc.ne', ?_, ?_⟩
  · rw [show ‖c‖ = a / b by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]]
    exact fun h ↦ hab ((div_eq_iff hb.ne').mp h |>.trans (one_mul b))
  · funext z
    have hEval : T' (S' z) = OnePoint.map (c * ·) z := by
      cases z with
      | infty => rw [hSInf, hT₀]; rfl
      | coe z =>
        by_cases hz : z = 0
        · subst z
          rw [hS₀, hTInf]
          exact congrArg OnePoint.some (mul_zero c).symm
        · have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
          have hz' : (starRingEnd ℂ) z ≠ 0 := fun h ↦ hz
            ((LeftInverse.injective starRingEnd_self_apply) (h.trans (map_zero (starRingEnd ℂ)).symm))
          rw [hSB z hz, hTA _ (div_ne_zero hbC hz')]
          apply congrArg OnePoint.some
          change (a : ℂ) / (starRingEnd ℂ) ((b : ℂ) / (starRingEnd ℂ) z) = c * z
          rw [map_div₀, Complex.conj_ofReal, starRingEnd_self_apply, show c = (a : ℂ) / (b : ℂ) from Complex.ofReal_div _ _]
          field_simp
    rw [hT', hS', e.apply_symm_apply] at hEval
    exact hEval

/-- Commuting reflections with fixed points must intersect if the rational map
commuting with both has degree at least two. -/
theorem exists_intersection_of_reflections_commuting_nonlinear {m n f : RatFunc ℂ}
    (hm : RatFunc.ratDegree m = 1) (hn : RatFunc.ratDegree n = 1) (hf : 2 ≤ RatFunc.ratDegree f)
    (hT : Involutive (evalRatFuncSphere m ∘ sphereConj))
    (hS : Involutive (evalRatFuncSphere n ∘ sphereConj))
    (hFixT : ∃ p, (evalRatFuncSphere m ∘ sphereConj) p = p)
    (hFixS : ∃ p, (evalRatFuncSphere n ∘ sphereConj) p = p)
    (hFT : Function.Commute (evalRatFuncSphere f) (evalRatFuncSphere m ∘ sphereConj))
    (hFS : Function.Commute (evalRatFuncSphere f) (evalRatFuncSphere n ∘ sphereConj)) :
    ∃ p, (evalRatFuncSphere m ∘ sphereConj) p = p ∧ (evalRatFuncSphere n ∘ sphereConj) p = p := by
  by_contra! hDisj
  obtain ⟨e, c, hc, hcNorm, hScale⟩ :=
    exists_scaling_conjugate_of_disjoint_reflections hm hn hT hS hFixT hFixS hDisj
  let F := evalRatFuncSphere f
  let T := evalRatFuncSphere m ∘ sphereConj
  let S := evalRatFuncSphere n ∘ sphereConj
  let D := OnePoint.map (c * ·)
  let G := e.symm ∘ F ∘ e
  have hf' : 0 < RatFunc.ratDegree f := by omega
  have hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G := e.symm.contMDiff.comp
    ((SphereCoordinates.contMDiff_evalRat f.isCoprime_num_denom hf').comp e.contMDiff)
  have hGS : Surjective G := e.symm.surjective.comp
    ((evalRatFuncSphere_surjective_of_degree_pos hf').comp e.surjective)
  obtain ⟨a, ha⟩ := hGS OnePoint.infty
  obtain ⟨b, hb⟩ := hGS (OnePoint.some 0)
  have hDiff : G a ≠ G b := by rw [ha, hb]; exact OnePoint.infty_ne_coe 0
  obtain ⟨g, hg, hgEq⟩ := exists_rational_sphere_model hG ⟨a,b,hDiff⟩
  have hD (z : (OnePoint ℂ)) : e (D z) = T (S (e z)) := by
    have he := congrArg e (congrFun hScale z).symm
    change e (D z) = e (e.symm (T (S (e z)))) at he
    rwa [e.apply_symm_apply] at he
  have hE (z : (OnePoint ℂ)) : e (G z) = F (e z) := e.apply_symm_apply _
  have hCom : Function.Commute G D := by
    intro z
    apply e.injective
    change e (G (D z)) = e (D (G z))
    rw [hE, hD, hD, hE]
    exact (hFT (S (e z))).trans (congrArg T (hFS (e z)))
  have hgLe := ratDegree_le_one_of_commute_scaling hc hcNorm (hgEq.symm ▸ hCom)
  have hgOne : RatFunc.ratDegree g = 1 := by omega
  have hGI : Injective G := hgEq ▸ injective_evalRatFuncSphere_of_ratDegree_one hgOne
  have hFI : Injective F := by
    intro x y he
    have hEqual : G (e.symm x) = G (e.symm y) := by
      apply e.injective
      change e (G (e.symm x)) = e (G (e.symm y))
      rwa [hE, hE, e.apply_symm_apply, e.apply_symm_apply]
    exact e.symm.injective (hGI hEqual)
  have := ratDegree_eq_one_of_injective_sphere f hf'.ne' hFI
  omega

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set Polynomial
open scoped Topology Manifold ContDiff

local instance sphericalDisproofChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

/-- Non-isolation of the fixed locus of a spherical reflection suffices for
the final dynamical argument once the Schwarz graph is uniformized. -/
theorem disproof_of_uniformization_and_reflection_nonisolated [SimplyConnectedSpace (OnePoint ℂ)]
    (hUnif : ComplexCurveUniformization)
    (hAccum : ∀ (m : RatFunc ℂ), RatFunc.ratDegree m = 1 →
      let T := evalRatFuncSphere m ∘ sphereConj
      Involutive T → ∀ p, T p = p → ∃ᶠ z in 𝓝[≠] p, T z = z) :
    ¬ (type_of% @OMA.S_mo_116040.main) := by
  rintro ⟨P,Q,γ,hC,hd,hγ,hNot,hF,t,hJ⟩
  obtain ⟨u,g,f,θ₂,ν,μ,hu,hg,hf,hθ₂,_,hSemi,hReal,_,_,hOval,_,hν,hμ,hSym,hU,hCov⟩ :=
    exists_spherical_orbifolds_of_julia hUnif hC hd hγ hNot hF t hJ
  have hg' : 0 < RatFunc.ratDegree g := by omega
  have hf' : 0 < RatFunc.ratDegree f := by omega
  obtain ⟨θ₁,F,hθ₁,hFdeg,hΘ,hSemi₁,hSemi₂,hCov₁⟩ :=
    exists_lifted_orbifold_semiconj (by omega : 0 < RatFunc.ratDegree u) hg' hθ₂ hSemi hν hU hCov
  obtain ⟨m,hm,hInv,hTSemi,p,hp⟩ := exists_sphereReflectionLift hθ₁ hSym hCov₁
  let T := evalRatFuncSphere m ∘ sphereConj
  let Φ := evalRatFuncSphere F
  have hFPos : 0 < RatFunc.ratDegree F := by omega
  have hmPos : 0 < RatFunc.ratDegree m := by omega
  obtain ⟨σ,hσ⟩ := exists_sphereDeck_automorphism hθ₂ hFPos hCov hSemi₂
    (coprime_sphereLocalDegree_of_minimal_lift hθ₂ hFPos hf' hμ hCov hSemi₂)
  obtain ⟨a,ha⟩ := exists_sphereDeck_reflection_twist hg' hθ₂ hFPos hmPos hCov hReal hΘ hSemi₁ hTSemi
  let : Finite (sphereDeckGroup θ₂) := sphereDeckGroup.finite hθ₂
  obtain ⟨n,hn,hND,hNT⟩ := exists_iterate_commute_deck_and_twist σ a hσ ha
  obtain ⟨k,hk,hkEq⟩ := exists_rational_sphere_iterate hFPos n
  have hKDeg : 2 ≤ RatFunc.ratDegree k := by
    rw [hk]
    exact (by omega : 2 ≤ RatFunc.ratDegree F).trans (Nat.le_self_pow hn.ne' _)
  have hNT' : Function.Commute (evalRatFuncSphere k) T := hkEq.symm ▸ hNT
  have hND' (b : sphereDeckGroup θ₂) : Function.Commute (evalRatFuncSphere k) (b • ·) := hkEq.symm ▸ hND b
  have hFix (z : OnePoint ℂ) (hz : T z = z) : evalRatFuncSphere θ₂ z ∈ OnePoint.some '' range γ := by
    have hR : evalRatFuncSphere θ₁ z ∈ sphereRealLocus := by
      change sphereConj (evalRatFuncSphere θ₁ z) = evalRatFuncSphere θ₁ z
      exact (hTSemi z).symm.trans (congrArg (evalRatFuncSphere θ₁) hz)
    rw [← congrFun hΘ z]
    exact hOval.mapsTo hR
  have hMeet (b : sphereDeckGroup θ₂) : ∃ z, T z = z ∧ T (b • z) = b • z := by
    obtain ⟨s,hs,hsEq⟩ := exists_degree_one_model_of_conjugate_reflection
      (sphereDeckGroup.contMDiff b) (sphereDeckGroup.contMDiff b⁻¹) hm
    let S := evalRatFuncSphere s ∘ sphereConj
    have hSe (z : OnePoint ℂ) : S z = b⁻¹ • T (b • z) := congrFun hsEq z
    have hSInv : Involutive S := by
      intro z
      rw [hSe (S z), hSe z, smul_inv_smul, show T (T (b • z)) = b • z from hInv (b • z), inv_smul_smul]
    have hSFix : ∃ z, S z = z := by
      refine ⟨b⁻¹ • p, ?_⟩
      rw [hSe, smul_inv_smul, show T p = p from hp]
    have hCommS : Function.Commute (evalRatFuncSphere k) S := by
      intro z
      rw [hSe, hSe, hND' b⁻¹, hNT', hND' b]
    obtain ⟨z,hz,hSz⟩ := exists_intersection_of_reflections_commuting_nonlinear hm hs hKDeg
      hInv hSInv ⟨p,hp⟩ hSFix hNT' hCommS
    have hSz' : S z = z := hSz
    rw [hSe] at hSz'
    refine ⟨z,hz,?_⟩
    simpa only [smul_inv_smul] using congrArg (b • ·) hSz'
  have hNorm := sphereReflection_normalizes_deck_of_intersections hθ₂ hmPos hγ hInv
    hFix (hAccum m hm hInv) hMeet
  exact hNot (isCircle_of_sphereReflection_normalizes_deck hγ hθ₁ hθ₂ hmPos hΘ
    hOval.surjOn hCov hInv hTSemi hNorm)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

noncomputable section

open Filter Function Set Polynomial
open scoped Topology Manifold ContDiff Polynomial

local instance reflectionAccumulationChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

theorem sphereReflection_fixed_frequently (m : RatFunc ℂ)
    (hm : RatFunc.ratDegree m = 1) (hInv : Involutive (evalRatFuncSphere m ∘ sphereConj))
    (p : OnePoint ℂ) (hp : (evalRatFuncSphere m ∘ sphereConj) p = p) :
    ∃ᶠ z in 𝓝[≠] p, (evalRatFuncSphere m ∘ sphereConj) z = z := by
  let T := evalRatFuncSphere m ∘ sphereConj
  by_cases h : ∃ q, T q ≠ q
  · obtain ⟨q, hq⟩ := h
    obtain ⟨e, h0, hInf⟩ := exists_sphereEquiv_zero_to_infty hq.symm
    obtain ⟨s, hs, hsEq⟩ := exists_degree_one_model_of_conjugate_reflection
      e.contMDiff e.symm.contMDiff hm
    let S := evalRatFuncSphere s ∘ sphereConj
    have hS (z : OnePoint ℂ) : S z = e.symm (T (e z)) := congrFun hsEq z
    have hS₀ : S (OnePoint.some 0) = OnePoint.infty := by rw [hS, h0, ← hInf, e.symm_apply_apply]
    have hSInf : S OnePoint.infty = OnePoint.some 0 := by
      rw [hS, hInf, show T (T q) = q from hInv q, ← h0, e.symm_apply_apply]
    have hp' : S (e.symm p) = e.symm p := by
      rw [hS, e.apply_symm_apply, show T p = p from hp]
    obtain ⟨c, _, hForm⟩ := exists_positive_coeff_of_reflection_swaps_zero_infty
      hs hS₀ hSInf ⟨e.symm p, hp'⟩
    change ∀ z : ℂ, z ≠ 0 → S (OnePoint.some z) =
      OnePoint.some ((c : ℂ) / (starRingEnd ℂ) z) at hForm
    have hFin : e.symm p ≠ OnePoint.infty := by
      intro he
      rw [he, hSInf] at hp'
      exact OnePoint.coe_ne_infty _ hp'
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hFin
    rw [← hz] at hp'
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [hS₀] at hp'
      exact OnePoint.infty_ne_coe _ hp'
    have hNorm : (c : ℂ) = Complex.normSq z := by
      rw [hForm z hz0] at hp'
      have hn : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
      exact ((div_eq_iff hn).mp (OnePoint.coe_injective hp')).trans (Complex.mul_conj z)
    let w (t : ℝ) := z * circleMap 0 1 t
    have hwc : Continuous w := by dsimp [w, circleMap]; fun_prop
    have hw0 : w 0 = z := by simp [w, circleMap]
    have hFix (t : ℝ) : S (OnePoint.some (w t)) = OnePoint.some (w t) := by
      have hN : ‖w t‖ = ‖z‖ := by simp [w]
      have hn : w t ≠ 0 := norm_ne_zero_iff.mp (hN ▸ norm_ne_zero_iff.mpr hz0)
      rw [hForm _ hn]
      apply congrArg OnePoint.some
      rw [div_eq_iff (show (starRingEnd ℂ) (w t) ≠ 0 by simpa using hn),
        Complex.mul_conj, hNorm, ← Complex.sq_norm z, ← Complex.sq_norm (w t), hN]
    have hTend : Tendsto (OnePoint.some ∘ w) (𝓝[≠] 0) (𝓝[≠] (e.symm p)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← hz, ← hw0]
        exact (OnePoint.continuous_coe.comp hwc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · rw [← hz]
        have hi : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Ioo (-Real.pi) Real.pi :=
          nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
        filter_upwards [hi, self_mem_nhdsWithin] with t ht ht0
        intro he
        apply ht0
        change OnePoint.some (w t) = OnePoint.some z at he
        rw [← hw0] at he
        exact eq_of_circleMap_eq one_ne_zero (by
          rw [sub_zero, abs_lt]
          exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)
          (mul_left_cancel₀ hz0 (OnePoint.coe_injective he))
    have hTow : Tendsto e (𝓝[≠] (e.symm p)) (𝓝[≠] p) := by
      change Tendsto e.toHomeomorph _ _
      exact ((e.toHomeomorph.map_punctured_nhds_eq (e.symm p)).trans
        (congrArg (fun x ↦ 𝓝[≠] x) (e.apply_symm_apply p))).le
    have hFreq : ∃ᶠ u in 𝓝[≠] (e.symm p), S u = u := hTend.frequently (Frequently.of_forall hFix)
    exact hTow.frequently (hFreq.mono fun u hu ↦
      e.symm.injective ((hS u).symm.trans hu |>.trans (e.symm_apply_apply u).symm))
  · exact Frequently.of_forall fun q ↦ not_ne_iff.mp (fun hq ↦ h ⟨q, hq⟩)

end
end OMA.S_mo_116040

namespace OMA.S_mo_116040

open Set

theorem disproof_of_uniformization (hUnif : ComplexCurveUniformization) :
    ¬ (type_of% @OMA.S_mo_116040.main) := by
  rintro ⟨P,Q,γ,hC,hd,hγ,hNot,hF,t,hJ⟩
  obtain ⟨V,S,r,hV,hVconn,hTrace,hS,hEq,hr,hr₂⟩ := exists_schwarzReflection_neighborhood hγ
  let : SimplyConnectedSpace (OnePoint ℂ) :=
    (schwarzGraph_sphere_cover_of_julia hUnif hC hd hγ hF hV hVconn hS hTrace hEq r hr hr₂ t hJ).1
  exact disproof_of_uniformization_and_reflection_nonisolated hUnif sphereReflection_fixed_frequently
    ⟨P,Q,γ,hC,hd,hγ,hNot,hF,t,hJ⟩

end OMA.S_mo_116040

noncomputable section

namespace TauCeti

open Complex Filter InnerProductSpace Metric MeasureTheory Real

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Complex/Poisson/Basic.lean#L45
/-- The Poisson kernel is nonnegative when its pole `w` is no farther from the center `c` than
the evaluation point `z`; in particular for a pole in the closed disk and `z` on its boundary
circle. -/
theorem poissonKernel_nonneg {c w z : ℂ} (h : ‖w - c‖ ≤ ‖z - c‖) : 0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  exact div_nonneg (sub_nonneg.2 (by gcongr)) (by positivity)

/-- Away from its pole, the Poisson kernel is continuous as a function of the evaluation point. -/
theorem continuousOn_poissonKernel {c w : ℂ} {s : Set ℂ} (hw : w ∉ s) :
    ContinuousOn (poissonKernel c w) s := by
  rw [funext (poissonKernel_def c w)]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
  simpa [sub_eq_zero] using ne_of_mem_of_not_mem hz hw

/-- For a pole `w` in the closed disk and a boundary point `y` at distance at least `d > 0` from
`w`, the Poisson kernel is at most `(R ^ 2 - ‖w - c‖ ^ 2) / d ^ 2`. For fixed `d` this bound
tends to zero as `w` approaches the circle. -/
theorem poissonKernel_le_of_le_dist {c w y : ℂ} {R d : ℝ}
    (hd : 0 < d) (hw : w ∈ closedBall c |R|) (hy : y ∈ sphere c |R|) (hdist : d ≤ dist w y) :
    poissonKernel c w y ≤ (R ^ 2 - ‖w - c‖ ^ 2) / d ^ 2 := by
  rw [poissonKernel_def, mem_sphere_iff_norm.1 hy, sq_abs, sub_sub_sub_cancel_right,
    ← dist_eq_norm y w, dist_comm y w]
  refine div_le_div_of_nonneg_left (sub_nonneg.2 ?_) (by positivity) (by gcongr)
  rw [← sq_abs R]
  gcongr
  exact mem_closedBall_iff_norm.1 hw

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Complex/Poisson/Integral.lean#L36
/-- The Poisson average of real boundary data on the circle of radius `R` centered at `c`. -/
def planarPoissonIntegral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  circleAverage (poissonKernel c w • g) c R

/-- The Poisson integral agrees with the usual circle average of the Poisson kernel times the
boundary data. -/
theorem planarPoissonIntegral_def (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) :
    planarPoissonIntegral g c R w = circleAverage (poissonKernel c w • g) c R := by
  rw [planarPoissonIntegral]

/-- The Poisson integral of zero boundary data is zero. -/
@[simp] theorem planarPoissonIntegral_zero (c : ℂ) (R : ℝ) (w : ℂ) :
    planarPoissonIntegral (fun _ ↦ 0) c R w = 0 := by
  have h : poissonKernel c w • (fun _ : ℂ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext z
    simp
  rw [planarPoissonIntegral_def, h]
  exact circleAverage_const (0 : ℝ) c R

/-- The Poisson integral is additive in circle-integrable boundary data away from the circle. -/
theorem planarPoissonIntegral_add {g₁ g₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg₁ : CircleIntegrable g₁ c R) (hg₂ : CircleIntegrable g₂ c R)
    (hw : w ∉ sphere c |R|) :
    planarPoissonIntegral (g₁ + g₂) c R w =
      planarPoissonIntegral g₁ c R w + planarPoissonIntegral g₂ c R w := by
  have hK := continuousOn_poissonKernel (c := c) hw
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def, planarPoissonIntegral_def]
  convert circleAverage_add (hg₁.continuousOn_smul hK) (hg₂.continuousOn_smul hK) using 1
  congr 1
  ext z
  simp [Pi.mul_apply, mul_add]

/-- The Poisson integral commutes with real scalar multiplication. -/
@[simp] theorem planarPoissonIntegral_smul (a : ℝ) (g : ℂ → ℝ) (c : ℂ) (R : ℝ)
    (w : ℂ) : planarPoissonIntegral (a • g) c R w =
      a • planarPoissonIntegral g c R w := by
  simpa [planarPoissonIntegral_def, smul_comm] using
    (circleAverage_smul (a := a) (f := poissonKernel c w • g) (c := c) (R := R))

/-- The planar Poisson integral of circle-integrable data is harmonic in the open disk. -/
theorem harmonicOnNhd_planarPoissonIntegral {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hg : CircleIntegrable g c R) :
    HarmonicOnNhd (planarPoissonIntegral g c R) (ball c R) := by
  let g₀ : ℂ → ℝ := fun z ↦ g (z + c)
  have hg₀ : CircleIntegrable g₀ 0 R := by
    have hmap : (fun θ : ℝ ↦ g₀ (circleMap 0 R θ)) =
        (fun θ : ℝ ↦ g (circleMap c R θ)) := by
      funext θ
      simp only [g₀, circleMap, zero_add]
      congr 1
      ring
    simpa only [CircleIntegrable, hmap] using hg
  have hgc : CircleIntegrable (fun ζ ↦ (g₀ ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg₀ ⊢
    exact Complex.ofRealCLM.integrable_comp hg₀
  let F : ℂ → ℂ := fun w ↦ circleAverage
    (fun ζ ↦ herglotzRieszKernel 0 w ζ • (g₀ ζ : ℂ)) 0 R
  have hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  have htrans (z : ℂ) :
      planarPoissonIntegral g c R z = planarPoissonIntegral g₀ 0 R (z - c) := by
    rw [planarPoissonIntegral_def, ← circleAverage_map_add_const]
    simp only [planarPoissonIntegral_def, g₀]
    congr 1
    funext ζ
    simp [poissonKernel_def]
  intro w hw
  have hw₀ : w - c ∈ ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have heq : (planarPoissonIntegral g c R) =ᶠ[nhds w]
      fun z ↦ (F (z - c)).re := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have hz₀ : z - c ∈ ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [htrans, planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
    exact (re_circleAverage_herglotzRieszKernel_smul hg₀ hz₀).symm
  have hFa : AnalyticAt ℂ (fun z ↦ F (z - c)) w := by
    convert (hF (w - c) hw₀).comp_sub c using 1; simp
  exact (harmonicAt_congr_nhds heq).2 hFa.harmonicAt_re

/-- The Poisson integral preserves constant boundary data at every point inside the disk. In
particular, the Poisson kernel has circle average one there. -/
@[simp] theorem planarPoissonIntegral_const {c : ℂ} {R : ℝ} {w : ℂ}
    (hw : w ∈ ball c |R|) (a : ℝ) :
    planarPoissonIntegral (fun _ : ℂ ↦ a) c R w = a := by
  have hc : HarmonicOnNhd (fun _ : ℂ ↦ a) (closedBall c |R|) :=
    fun _ _ ↦ harmonicAt_const a
  rw [planarPoissonIntegral_def]
  simpa only [circleAverage_abs_radius] using hc.circleAverage_poissonKernel_smul hw

/-- The Poisson kernel has circle average one at every point inside the disk. -/
@[simp] theorem circleAverage_poissonKernel {c : ℂ} {R : ℝ} {w : ℂ} (hw : w ∈ ball c |R|) :
    circleAverage (poissonKernel c w) c R = 1 := by
  have hK : poissonKernel c w • (fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel c w := by
    ext y
    simp
  simpa only [planarPoissonIntegral_def, hK] using planarPoissonIntegral_const hw 1

/-- Inside the disk, subtracting a constant from the Poisson integral subtracts it from the
boundary data under the kernel. -/
theorem planarPoissonIntegral_sub_const {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg : CircleIntegrable g c R) (hw : w ∈ ball c |R|) (a : ℝ) :
    planarPoissonIntegral g c R w - a =
      circleAverage (fun y ↦ poissonKernel c w y * (g y - a)) c R := by
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hgK : CircleIntegrable (poissonKernel c w • g) c R := hg.continuousOn_smul hK
  have haK : CircleIntegrable (poissonKernel c w • fun _ : ℂ ↦ a) c R :=
    continuousOn_const.circleIntegrable'.continuousOn_smul hK
  conv_lhs => rw [← planarPoissonIntegral_const hw a]
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def, ← circleAverage_sub hgK haK]
  congr 1
  ext y
  simp [mul_sub]

/-- The Poisson integral preserves order between circle-integrable boundary data in the disk. -/
theorem planarPoissonIntegral_mono {g₁ g₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg₁ : CircleIntegrable g₁ c R) (hg₂ : CircleIntegrable g₂ c R)
    (hw : w ∈ ball c |R|)
    (hle : ∀ z ∈ sphere c |R|, g₁ z ≤ g₂ z) :
    planarPoissonIntegral g₁ c R w ≤ planarPoissonIntegral g₂ c R w := by
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hpoint : ∀ z ∈ sphere c |R|,
      (poissonKernel c w • g₁) z ≤ (poissonKernel c w • g₂) z := by
    intro z hz
    exact mul_le_mul_of_nonneg_left (hle z hz)
      (poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans (mem_sphere_iff_norm.1 hz).ge))
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def]
  exact circleAverage_mono (hg₁.continuousOn_smul hK) (hg₂.continuousOn_smul hK) hpoint

/-- The approximate-identity estimate behind boundary recovery: on the arc where the data are
`eps`-close to `g z`, the integrand is controlled by the kernel times `eps`; on the remaining arc,
at distance at least `delta` from `z`, the far-field kernel bound and a global bound `C` on the
data apply. -/
private theorem abs_poissonKernel_mul_sub_le {g : ℂ → ℝ} {c w y z : ℂ} {R C eps delta : ℝ}
    (hdelta : 0 < delta) (heps : 0 ≤ eps) (hw : w ∈ ball c |R|) (hy : y ∈ sphere c |R|)
    (hwz : dist w z ≤ delta / 2) (hC : |g y - g z| ≤ C)
    (hnear : dist y z < delta → |g y - g z| < eps) :
    |poissonKernel c w y * (g y - g z)| ≤
      eps * poissonKernel c w y + (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 * C := by
  have hK : 0 ≤ poissonKernel c w y :=
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans (mem_sphere_iff_norm.1 hy).ge)
  have hB : 0 ≤ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 := by
    have hwc : ‖w - c‖ < |R| := mem_ball_iff_norm.mp hw
    exact div_nonneg (by nlinarith [norm_nonneg (w - c), sq_abs R]) (sq_nonneg _)
  rw [abs_mul, abs_of_nonneg hK]
  by_cases hyz : dist y z < delta
  · rw [mul_comm eps]
    exact (mul_le_mul_of_nonneg_left (hnear hyz).le hK).trans
      (le_add_of_nonneg_right (mul_nonneg hB ((abs_nonneg _).trans hC)))
  · have hKle : poissonKernel c w y ≤ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 :=
      poissonKernel_le_of_le_dist (half_pos hdelta) (ball_subset_closedBall hw) hy (by
        linarith [dist_triangle y w z, dist_comm y w])
    exact (mul_le_mul hKle hC (abs_nonneg _) hB).trans
      (le_add_of_nonneg_left (mul_nonneg heps hK))

/-- The Poisson integral of continuous boundary data converges to the prescribed value when its
argument approaches a boundary point through the open disk. -/
theorem tendsto_planarPoissonIntegral {g : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hg : ContinuousOn g (sphere c |R|)) (hz : z ∈ sphere c |R|) :
    Tendsto (planarPoissonIntegral g c R) (nhdsWithin z (ball c |R|)) (nhds (g z)) := by
  -- Compactness of the boundary gives both a global bound and a uniform local estimate for `g`.
  obtain ⟨C, hC⟩ := (isCompact_sphere c |R|).exists_bound_of_continuousOn
    (hg.sub continuousOn_const)
  have hgunif := (isCompact_sphere c |R|).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hgunif
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨delta, hdelta, hdelta_g⟩ := hgunif (eps / 2) (half_pos heps)
  -- This far-field bound tends to zero as the pole approaches the boundary point.
  let B : ℂ → ℝ := fun w ↦ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2
  have hBz : B z = 0 := by
    have hznorm : ‖z - c‖ = |R| := by simpa [mem_sphere, dist_eq_norm] using hz
    simp [B, hznorm]
  have hBlim : Tendsto (fun w ↦ B w * C) (nhdsWithin z (ball c |R|)) (nhds 0) := by
    have hcont : Continuous (fun w ↦ B w * C) := by
      dsimp [B]
      fun_prop
    simpa [hBz] using (hcont.tendsto z).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ w in nhdsWithin z (ball c |R|), B w * C < eps / 2 :=
    hBlim.eventually_lt_const (half_pos heps)
  have hnear : ∀ᶠ w in nhdsWithin z (ball c |R|), dist w z ≤ delta / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds z (half_pos hdelta))
  filter_upwards [self_mem_nhdsWithin, hsmall, hnear] with w hw hwsmall hwnear
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hdiff_i : CircleIntegrable (fun y ↦ poissonKernel c w y * (g y - g z)) c R :=
    (hK.mul (hg.sub continuousOn_const)).circleIntegrable'
  -- Positivity and mass one turn the pointwise majorant into the required integral estimate.
  rw [Real.dist_eq, planarPoissonIntegral_sub_const hg.circleIntegrable' hw]
  calc
    |circleAverage (fun y ↦ poissonKernel c w y * (g y - g z)) c R| ≤
        circleAverage (fun y ↦ |poissonKernel c w y * (g y - g z)|) c R :=
      abs_circleAverage_le_circleAverage_abs
    _ ≤ circleAverage (fun y ↦ eps / 2 * poissonKernel c w y + B w * C) c R :=
      circleAverage_mono hdiff_i.fun_abs (by fun_prop) fun y hy ↦
        abs_poissonKernel_mul_sub_le hdelta (half_pos heps).le hw hy hwnear
          (by simpa using hC y hy) (by simpa [Real.dist_eq] using hdelta_g y hy z hz)
    _ = eps / 2 + B w * C := by
      have hmass := circleAverage_fun_smul (a := eps / 2) (f := poissonKernel c w) (c := c) (R := R)
      simp only [smul_eq_mul, circleAverage_poissonKernel hw, mul_one] at hmass
      rw [circleAverage_fun_add (by fun_prop) (by fun_prop), circleAverage_const, hmass]
    _ < eps := by linarith

/-- Continuous real boundary data on a circle have a harmonic extension to the disk. -/
theorem exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    {g : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (sphere c r)) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball c r) ∧ ContinuousOn H (closedBall c r) ∧
      Set.EqOn H g (sphere c r) := by
  classical
  let H (w : ℂ) := if w ∈ ball c r then planarPoissonIntegral g c r w else g w
  have hg' : ContinuousOn g (sphere c |r|) := by rwa [abs_of_pos hr]
  have hHarm : HarmonicOnNhd H (ball c r) := fun w hw ↦
    (harmonicAt_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun _ hz ↦ if_pos hz)).2 (harmonicOnNhd_planarPoissonIntegral hg'.circleIntegrable' w hw)
  have heq : Set.EqOn H g (sphere c r) := fun w hw ↦
    if_neg (Set.disjoint_left.mp sphere_disjoint_ball hw)
  refine ⟨H, hHarm, fun w hw ↦ ?_, heq⟩
  by_cases hwb : w ∈ ball c r
  · exact (hHarm.continuousOn.continuousAt (isOpen_ball.mem_nhds hwb)).continuousWithinAt
  · have hws : w ∈ sphere c r := closedBall_sdiff_ball (x := c) (ε := r) ▸ ⟨hw, hwb⟩
    have hUnion : ball c r ∪ sphere c r = closedBall c r := by
      rw [← closedBall_sdiff_ball (x := c) (ε := r),
        Set.union_sdiff_cancel ball_subset_closedBall]
    rw [← hUnion, continuousWithinAt_union, ContinuousWithinAt, heq hws]
    refine ⟨?_, ?_⟩
    · have ht := tendsto_planarPoissonIntegral hg' (show w ∈ sphere c |r| by
        rwa [abs_of_pos hr])
      rw [abs_of_pos hr] at ht
      exact ht.congr'
        (eventually_of_mem self_mem_nhdsWithin fun _ hz ↦ (if_pos hz).symm)
    · exact (hg w hws).congr heq (heq hws)

end TauCeti

end

noncomputable section

namespace TauCeti

open Complex Filter Function InnerProductSpace Metric Set Topology Real

/-- Continuous planar functions satisfying the circle sub-mean inequality at arbitrarily
small positive radii at each point. -/
structure SubharmonicOn (u : ℂ → ℝ) (U : Set ℂ) : Prop where
  continuousOn : ContinuousOn u U
  frequently_le_circleAverage : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, u x ≤ circleAverage u x r

variable {u v w h : ℂ → ℝ} {U V : Set ℂ}

theorem SubharmonicOn.mono (hu : SubharmonicOn u U) (hVU : V ⊆ U) : SubharmonicOn u V :=
  ⟨hu.continuousOn.mono hVU, fun x hx ↦ hu.frequently_le_circleAverage x (hVU hx)⟩

theorem _root_.InnerProductSpace.HarmonicOnNhd.subharmonicOn (hu : HarmonicOnNhd u U) :
    SubharmonicOn u U := by
  refine ⟨hu.continuousOn, fun x hx ↦ Eventually.frequently ?_⟩
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_setOfPred_harmonicAt (f := u)).mem_nhds (hu x hx))
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hr' : closedBall x |r| ⊆ {y | HarmonicAt u y} := by
    rw [abs_of_pos hr.1]
    exact (closedBall_subset_closedBall hr.2.le).trans hball
  exact ((show HarmonicOnNhd u (closedBall x |r|) from fun y hy ↦ hr' hy).circleAverage_eq).ge

theorem SubharmonicOn.congr (hu : SubharmonicOn u U) (hU : IsOpen U) (h : EqOn v u U) :
    SubharmonicOn v U := by
  refine ⟨hu.continuousOn.congr h, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine ((hu.frequently_le_circleAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨hr, hrad⟩ ↦ ?_
  have hrU : sphere x |r| ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall (by simpa [abs_of_pos hrad.1]
      using hrad.2.le)).trans hεU)
  rwa [h hx, circleAverage_congr_sphere (h.mono hrU)]

theorem subharmonicOn_of_locally_subharmonicOn
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ SubharmonicOn u (U ∩ V)) : SubharmonicOn u U := by
  refine ⟨continuousOn_of_locally_continuousOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨V, hV, hxV, hu⟩ := h x hx
    exact ⟨V, hV, hxV, hu.continuousOn⟩
  · obtain ⟨V, -, hxV, hu⟩ := h x hx
    exact hu.frequently_le_circleAverage x ⟨hx, hxV⟩

theorem SubharmonicOn.frequently_le_circleAverage_of_le (hv : SubharmonicOn v U)
    (hU : IsOpen U) (hw : ContinuousOn w U) (hvw : ∀ y ∈ U, v y ≤ w y)
    {x : ℂ} (hx : x ∈ U) (hwx : w x = v x) :
    ∃ᶠ r in 𝓝[>] 0, w x ≤ circleAverage w x r := by
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine ((hv.frequently_le_circleAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨hr, hrad⟩ ↦ ?_
  have hrU : sphere x |r| ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall (by simpa [abs_of_pos hrad.1]
      using hrad.2.le)).trans hεU)
  rw [hwx]
  exact hr.trans (circleAverage_mono (hv.continuousOn.mono hrU).circleIntegrable'
    (hw.mono hrU).circleIntegrable' fun y hy ↦ hvw y (hrU hy))

theorem SubharmonicOn.sup (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) (hU : IsOpen U) :
    SubharmonicOn (u ⊔ v) U := by
  have huv := hu.continuousOn.sup hv.continuousOn
  refine ⟨huv, fun x hx ↦ ?_⟩
  rcases le_total (v x) (u x) with h | h
  · exact hu.frequently_le_circleAverage_of_le hU huv (fun _ _ ↦ le_sup_left) hx (sup_eq_left.2 h)
  · exact hv.frequently_le_circleAverage_of_le hU huv (fun _ _ ↦ le_sup_right) hx (sup_eq_right.2 h)

theorem SubharmonicOn.const_smul (hu : SubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOn (c • u) U := by
  refine ⟨hu.continuousOn.const_smul c, fun x hx ↦ (hu.frequently_le_circleAverage x hx).mono
    fun r hr ↦ ?_⟩
  rw [circleAverage_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hr hc

theorem SubharmonicOn.sub_harmonicOnNhd (hu : SubharmonicOn u U) (hh : HarmonicOnNhd h U)
    (hU : IsOpen U) : SubharmonicOn (u - h) U := by
  refine ⟨hu.continuousOn.sub hh.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine ((hu.frequently_le_circleAverage x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono
    fun r ⟨hr, hrad⟩ ↦ ?_
  have hrU : closedBall x |r| ⊆ U := by
    rw [abs_of_pos hrad.1]
    exact (closedBall_subset_closedBall hrad.2.le).trans hεU
  have hint {f : ℂ → ℝ} (hf : ContinuousOn f U) : CircleIntegrable f x r :=
    (hf.mono (sphere_subset_closedBall.trans hrU)).circleIntegrable'
  rw [circleAverage_sub (hint hu.continuousOn) (hint hh.continuousOn), (hh.mono hrU).circleAverage_eq]
  exact sub_le_sub_right hr _

private theorem circleAverage_sq_norm (x : ℂ) (r : ℝ) :
    circleAverage (fun z ↦ ‖z‖ ^ 2) x r = ‖x‖ ^ 2 + r ^ 2 := by
  let g (z : ℂ) : ℝ := ((2 * starRingEnd ℂ x) * (z - x)).re
  have hg : HarmonicOnNhd g (closedBall x |r|) := fun z _ ↦
    (show AnalyticAt ℂ (fun w ↦ (2 * starRingEnd ℂ x) * (w - x)) z by fun_prop).harmonicAt_re
  have hEq : EqOn (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z ↦ (‖x‖ ^ 2 + r ^ 2) + g z)
      (sphere x |r|) := by
    intro z hz
    have hdist := mem_sphere_iff_norm.mp hz
    have hexpand := Complex.normSq_add (z - x) x
    rw [sub_add_cancel, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hdist, sq_abs] at hexpand
    change ‖z‖ ^ 2 = ‖x‖ ^ 2 + r ^ 2 + g z
    rw [hexpand]
    simp only [g, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    ring
  rw [circleAverage_congr_sphere hEq, circleAverage_fun_add
    (circleIntegrable_const _ _ _) (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable',
    circleAverage_const, hg.circleAverage_eq]
  simp [g]

theorem SubharmonicOn.le_of_le_frontier (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : SubharmonicOn u U) (huc : ContinuousOn u (closure U)) (hh : HarmonicOnNhd h U)
    (hhc : ContinuousOn h (closure U)) (hle : ∀ x ∈ frontier U, u x ≤ h x) :
    ∀ x ∈ closure U, u x ≤ h x := by
  intro x hx
  by_contra! hlt
  let w := u - h
  have hw := hu.sub_harmonicOnNhd hh hU
  have hwc := huc.sub hhc
  have hwx : 0 < w x := sub_pos.mpr hlt
  have hc := hUb.isCompact_closure
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun z : ℂ ↦ ‖z‖ ^ 2) (closure U) by fun_prop)
  have hB' (z : ℂ) (hz : z ∈ closure U) : ‖z‖ ^ 2 ≤ B :=
    (le_abs_self _).trans (hB z hz)
  let a := w x / (2 * (max B 0 + 1))
  have ha : 0 < a := div_pos hwx (by positivity)
  have haB : a * B < w x := by
    calc
      a * B ≤ a * max B 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le
      _ < a * (2 * (max B 0 + 1)) := mul_lt_mul_of_pos_left
        (by linarith [le_max_right B 0]) ha
      _ = w x := div_mul_cancel₀ _ (by positivity)
  let f (z : ℂ) := w z + a * ‖z‖ ^ 2
  have hf : ContinuousOn f (closure U) :=
    hwc.add (show ContinuousOn (fun z : ℂ ↦ a * ‖z‖ ^ 2) (closure U) by fun_prop)
  obtain ⟨z, hz, hzmax⟩ := hc.exists_isMaxOn ⟨x, hx⟩ hf
  have hzU : z ∈ U := by
    by_contra hn
    have hwz : w z ≤ 0 := sub_nonpos.mpr (hle z (hU.frontier_eq ▸ ⟨hz, hn⟩))
    have hfx : w x ≤ f x := le_add_of_nonneg_right (by positivity)
    have hfz : f z ≤ a * B :=
      (add_le_of_nonpos_left hwz).trans (mul_le_mul_of_nonneg_left (hB' z hz) ha.le)
    exact (hfx.trans ((hzmax hx).trans hfz)).not_gt haB
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hzU)
  obtain ⟨r, hr, hrad⟩ :=
    ((hw.frequently_le_circleAverage z hzU).and_eventually (Ioo_mem_nhdsGT hε)).exists
  have hrU : sphere z |r| ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall (by simpa [abs_of_pos hrad.1]
      using hrad.2.le)).trans hεU)
  have hi : CircleIntegrable (fun y : ℂ ↦ a * ‖y‖ ^ 2) z r := by fun_prop
  have hMean : circleAverage f z r ≤ f z :=
    circleAverage_mono_on_of_le_circle (hf.mono (hrU.trans subset_closure)).circleIntegrable'
      fun y hy ↦ hzmax (subset_closure (hrU hy))
  have hBump : circleAverage (fun y : ℂ ↦ a * ‖y‖ ^ 2) z r =
      a * (‖z‖ ^ 2 + r ^ 2) := by
    rw [← smul_eq_mul, ← circleAverage_sq_norm z r, ← circleAverage_fun_smul]
    rfl
  rw [show f = fun y ↦ w y + a * ‖y‖ ^ 2 from rfl,
    circleAverage_fun_add (hw.continuousOn.mono hrU).circleIntegrable' hi, hBump] at hMean
  have hp : 0 < a * r ^ 2 := mul_pos ha (pow_pos hrad.1 _)
  change _ ≤ w z + a * ‖z‖ ^ 2 at hMean
  linarith

theorem SubharmonicOn.le_of_le_sphere {c : ℂ} {r : ℝ} (hu : SubharmonicOn u (ball c r))
    (huc : ContinuousOn u (closedBall c r)) (hh : HarmonicOnNhd h (ball c r))
    (hhc : ContinuousOn h (closedBall c r)) (hle : ∀ z ∈ sphere c r, u z ≤ h z) :
    ∀ z ∈ closedBall c r, u z ≤ h z := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [closedBall_eq_empty.mpr hr]
  · simpa using hle
  · have hc := closure_ball c hr.ne'
    have hf : frontier (ball c r) = sphere c r := by
      rw [isOpen_ball.frontier_eq, hc, closedBall_sdiff_ball]
    rw [← hc] at huc hhc ⊢
    exact hu.le_of_le_frontier isOpen_ball isBounded_ball huc hh hhc (hf.symm ▸ hle)

end TauCeti

end

noncomputable section

open Complex Filter Function InnerProductSpace Metric Real Set Topology

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/Compactness/LocalComparison.lean#L43
variable {X ι R : Type*} [TopologicalSpace X]

section MonoidWithZero

variable [MonoidWithZero R]
  {s : Set X} {u : ι → X → R} {l : Filter ι}

/-- Eventual two-sided comparisons to each neighbourhood's centre propagate between any two
points of a preconnected set, without a sign assumption on the values. -/
theorem IsPreconnected.exists_eventually_le_mul_of_locally
    [PartialOrder R] [PosMulStrictMono R]
    (hs : IsPreconnected s)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, u i y ≤ C * u i x ∧ u i x ≤ C * u i y)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ C : R, 0 < C ∧ ∀ᶠ i in l, u i x ≤ C * u i y := by
  let P (a b : X) := ∃ C : R, 0 < C ∧ ∀ᶠ i in l, u i a ≤ C * u i b
  refine hs.induction₂' P (fun a ha ↦ ?_) (fun a b c _ _ _ ↦ ?_) hx hy
  · obtain ⟨V, hV, C, hC, h⟩ := hloc a ha
    filter_upwards [hV] with b hb
    exact ⟨⟨C, hC, h.mono fun i hi ↦ (hi b hb).2⟩,
      ⟨C, hC, h.mono fun i hi ↦ (hi b hb).1⟩⟩
  · rintro ⟨A, hA, hab⟩ ⟨B, hB, hbc⟩
    refine ⟨A * B, ?_, ?_⟩
    · exact mul_pos hA hB
    · filter_upwards [hab, hbc] with i hi hj
      simpa only [mul_assoc] using hi.trans (mul_le_mul_of_nonneg_left hj hA.le)

/-- Eventual two-sided comparisons to each neighbourhood's centre propagate from a base point
where the values are eventually nonnegative. The comparison factor and the set of indices can
both be chosen uniformly over a compact subset. -/
theorem IsPreconnected.exists_eventually_forall_le_mul_of_locally
    [LinearOrder R] [PosMulStrictMono R] [MulPosMono R]
    (hs : IsPreconnected s) {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s)
    {p : X} (hp : p ∈ s) (hbase : ∀ᶠ i in l, 0 ≤ u i p)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, u i y ≤ C * u i x ∧ u i x ≤ C * u i y) :
    ∃ C : R, 1 ≤ C ∧ ∀ᶠ i in l, ∀ x ∈ K, u i x ≤ C * u i p ∧ u i p ≤ C * u i x := by
  -- Carry the comparison constant as an atTop coordinate so compactness chooses one constant
  -- and one set of indices in l for all of K. Enlarging the constant preserves both bounds
  -- because hbase gives u i p ≥ 0 and the reverse comparison gives u i x ≥ 0 (hy0 below).
  let Q (t : R × ι) (x : K) := u t.2 x ≤ t.1 * u t.2 p ∧ u t.2 p ≤ t.1 * u t.2 x
  have hnear (x : K) : ∀ᶠ z : (R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝 x, Q z.1 z.2 := by
    obtain ⟨V, hV, A, hA, hlocal⟩ := hloc x (hKs x.property)
    obtain ⟨B, _, hxp⟩ := hs.exists_eventually_le_mul_of_locally hloc (hKs x.property) hp
    obtain ⟨D, hD, hpx⟩ := hs.exists_eventually_le_mul_of_locally hloc hp (hKs x.property)
    have hV' : ∀ᶠ y : K in 𝓝 x, (y : X) ∈ V := by
      have h := nhdsWithin_mono (x : X) hKs hV
      rwa [nhdsWithin_eq_map_subtype_coe x.property] at h
    have hC := eventually_ge_atTop (max (A * B) (D * A))
    filter_upwards [(hC.prod_mk (hbase.and (hlocal.and (hxp.and hpx)))).prod_mk hV'] with t ht
    obtain ⟨⟨hCt, hp0, hloc', hxp', hpx'⟩, hty⟩ := ht
    obtain ⟨hyx, hxy⟩ := hloc' t.2 hty
    have hforward : u t.1.2 t.2 ≤ (A * B) * u t.1.2 p := by
      rw [mul_assoc]
      exact hyx.trans (mul_le_mul_of_nonneg_left hxp' hA.le)
    have hback : u t.1.2 p ≤ (D * A) * u t.1.2 t.2 := by
      rw [mul_assoc]
      exact hpx'.trans (mul_le_mul_of_nonneg_left hxy hD.le)
    have hDA : 0 < D * A := mul_pos hD hA
    have hy0 : 0 ≤ u t.1.2 t.2 := le_of_not_gt fun hy ↦
      (mul_neg_of_pos_of_neg hDA hy).not_ge (hp0.trans hback)
    exact ⟨hforward.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hCt) hp0),
      hback.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hCt) hy0)⟩
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hAll : ∀ᶠ t : (R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝ˢ (univ : Set K), Q t.1 t.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ ↦ hnear x
  have hAll' : ∀ᶠ t in atTop ×ˢ l, ∀ x : K, Q t x :=
    hAll.curry.mono fun _ ht x ↦ ht.self_of_nhdsSet x (mem_univ x)
  obtain ⟨_, hC, _, hi, h⟩ := eventually_prod_iff.1 hAll'
  obtain ⟨C, hC1, hC'⟩ := ((eventually_ge_atTop (1 : R)).and hC).exists
  exact ⟨C, hC1, hi.mono fun _ hi' x hx ↦ h hC' hi' ⟨x, hx⟩⟩

end MonoidWithZero

namespace TauCeti

private theorem planar_harnack_local {u : ℂ → ℝ} {a z : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (closedBall a r)) (hnonneg : ∀ y ∈ closedBall a r, 0 ≤ u y)
    (hz : z ∈ ball a (r / 2)) : u z ≤ 4 * u a ∧ u a ≤ 4 * u z := by
  have hz' := ball_subset_ball (half_le_self hr.le) hz
  have hnz : 0 ≤ u z := hnonneg z (ball_subset_closedBall hz')
  have hzabs : z ∈ ball a |r| := by rwa [abs_of_pos hr]
  have huc : ContinuousOn u (sphere a |r|) := by
    rw [abs_of_pos hr]
    exact hu.continuousOn.mono sphere_subset_closedBall
  have hcenter := (show HarmonicOnNhd u (closedBall a |r|) by rwa [abs_of_pos hr]).circleAverage_eq
  have hvalue := hu.circleAverage_poissonKernel_smul hz'
  have hbounds (y : ℂ) (hy : y ∈ sphere a |r|) :
      (1 / 3 : ℝ) ≤ poissonKernel a z y ∧ poissonKernel a z y ≤ 4 := by
    have hy' : ‖y - a‖ = r := by simpa [abs_of_pos hr] using mem_sphere_iff_norm.mp hy
    have hd : ‖z - a‖ < r / 2 := mem_ball_iff_norm.mp hz
    have hUpper : ‖y - z‖ ≤ 3 * r / 2 := by
      have h := norm_sub_le (y - a) (z - a)
      rw [sub_sub_sub_cancel_right, hy'] at h
      linarith
    have hLower : r / 2 ≤ ‖y - z‖ := by
      have h := norm_sub_norm_le (y - a) (z - a)
      rw [sub_sub_sub_cancel_right, hy'] at h
      linarith
    have hden : 0 < ‖y - z‖ ^ 2 := pow_pos ((half_pos hr).trans_le hLower) _
    rw [poissonKernel_def, sub_sub_sub_cancel_right, hy']
    constructor
    · apply (le_div_iff₀ hden).2
      nlinarith [sq_le_sq' (by linarith : -(3 * r / 2) ≤ ‖y - z‖) hUpper,
        sq_le_sq' (by linarith [norm_nonneg (z - a)] : -(r / 2) ≤ ‖z - a‖) hd.le]
    · apply (div_le_iff₀ hden).2
      nlinarith [sq_le_sq' (by linarith : -‖y - z‖ ≤ r / 2) hLower,
        sq_nonneg ‖z - a‖]
  have hK := continuousOn_poissonKernel (c := a) (Set.disjoint_right.mp sphere_disjoint_ball hzabs)
  have hm (c : ℝ) : circleAverage (fun y ↦ c * u y) a r = c * u a := by
    simpa only [smul_eq_mul, hcenter] using
      (circleAverage_fun_smul (a := c) (f := u) (c := a) (R := r))
  have hi (c : ℝ) : CircleIntegrable (fun y ↦ c * u y) a r :=
    (continuousOn_const.mul huc).circleIntegrable'
  have huv := huc.circleIntegrable'.continuousOn_smul hK
  have h1 := circleAverage_mono (hi (1 / 3)) huv fun y hy ↦
    mul_le_mul_of_nonneg_right (hbounds y hy).1
      (hnonneg y (sphere_subset_closedBall (by simpa [abs_of_pos hr] using hy)))
  have h2 := circleAverage_mono huv (hi 4) fun y hy ↦
    mul_le_mul_of_nonneg_right (hbounds y hy).2
      (hnonneg y (sphere_subset_closedBall (by simpa [abs_of_pos hr] using hy)))
  rw [hm, hvalue] at h1
  rw [hm, hvalue] at h2
  exact ⟨h2, by linarith⟩

/-- A locally uniform limit of real harmonic functions on an open planar set is harmonic. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, HarmonicOnNhd (F i) U) (hlim : TendstoLocallyUniformlyOn F f l U) :
    HarmonicOnNhd f U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
    (closedBall x r) hrU (isCompact_closedBall x r)
  have hsub : sphere x |r| ⊆ U := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall.trans hrU
  have hfc := (hlim.continuousOn (hF.mono fun i hi ↦ hi.continuousOn).frequently).mono hsub
  have heq : f =ᶠ[𝓝 x] planarPoissonIntegral f x r := by
    filter_upwards [ball_mem_nhds x hr] with z hz
    have hz' : z ∈ ball x |r| := by rwa [abs_of_pos hr]
    have hTi : Tendsto (fun i ↦ planarPoissonIntegral (F i) x r z) l (𝓝 (planarPoissonIntegral f x r z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε' := Metric.tendstoUniformlyOn_iff.mp huni (ε / 2) (half_pos hε)
      filter_upwards [hF, hε'] with i hi hdist
      have hFi := (hi.continuousOn.mono hsub).circleIntegrable'
      have hfInt := hfc.circleIntegrable'
      have hεint := circleIntegrable_const (ε / 2) x r
      have hK : z ∉ sphere x |r| := Set.disjoint_right.mp sphere_disjoint_ball hz'
      have hBounds (y : ℂ) (hy : y ∈ sphere x |r|) :=
        abs_lt.mp (Real.dist_eq (f y) (F i y) ▸ (hdist y (by
          rw [← abs_of_pos hr]
          exact sphere_subset_closedBall hy)))
      have h1 := planarPoissonIntegral_mono hfInt (hFi.add hεint) hz' fun y hy ↦ by
        have hb := hBounds y hy
        rw [Pi.add_apply]
        linarith [hb.2]
      have h2 := planarPoissonIntegral_mono hFi (hfInt.add hεint) hz' fun y hy ↦ by
        have hb := hBounds y hy
        rw [Pi.add_apply]
        linarith [hb.1]
      rw [planarPoissonIntegral_add hFi hεint hK, planarPoissonIntegral_const hz'] at h1
      rw [planarPoissonIntegral_add hfInt hεint hK, planarPoissonIntegral_const hz'] at h2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hPi : (fun i ↦ planarPoissonIntegral (F i) x r z) =ᶠ[l] fun i ↦ F i z :=
      hF.mono fun i hi ↦ (hi.mono hrU).circleAverage_poissonKernel_smul hz
    exact tendsto_nhds_unique (hlim.tendsto_at (hrU (ball_subset_closedBall hz)))
      ((tendsto_congr' hPi).mp hTi)
  exact (harmonicAt_congr_nhds heq).2
    (harmonicOnNhd_planarPoissonIntegral hfc.circleIntegrable' x (mem_ball_self hr))

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/PDE/Harnack/Basic.lean#L106
/-- **Harnack's inequality.** Let `K` be a compact subset of a preconnected open set `U`. There
is a constant `C`, depending only on `K` and `U`, such that every function `u` harmonic and
nonnegative on `U` satisfies `u x ≤ C * u y` for all `x, y ∈ K`; that is,
`sup_K u ≤ C * inf_K u`. -/
theorem _root_.IsCompact.harnack_inequality {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℂ → ℝ, HarmonicOnNhd u U → (∀ z ∈ U, 0 ≤ u z) →
      ∀ x ∈ K, ∀ y ∈ K, u x ≤ C * u y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, by simp⟩
  let F := {u : ℂ → ℝ // HarmonicOnNhd u U ∧ ∀ z ∈ U, 0 ≤ u z}
  have hlocal (a : ℂ) (ha : a ∈ U) : ∃ V ∈ 𝓝[U] a, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ u : F in ⊤, ∀ z ∈ V, u.val z ≤ C * u.val a ∧ u.val a ≤ C * u.val z := by
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
    refine ⟨ball a (ε / 2), nhdsWithin_le_nhds (ball_mem_nhds a (half_pos hε)),
      4, by norm_num, eventually_top.2 fun u z hz ↦ ?_⟩
    exact planar_harnack_local hε (u.property.1.mono hεU)
      (fun w hw ↦ u.property.2 w (hεU hw)) hz
  obtain ⟨C, hC, h⟩ := hUc.exists_eventually_forall_le_mul_of_locally
    (u := fun u : F ↦ u.val) (l := ⊤) hK hKU (hKU hx₀)
    (eventually_top.2 fun u ↦ u.property.2 x₀ (hKU hx₀)) hlocal
  have hC₀ := zero_le_one.trans hC
  refine ⟨C * C, mul_nonneg hC₀ hC₀, ?_⟩
  intro u hu h0 x hx y hy
  have hu' := eventually_top.1 h (⟨u, hu, h0⟩ : F)
  rw [mul_assoc]
  exact (hu' x hx).1.trans (mul_le_mul_of_nonneg_left (hu' y hy).2 hC₀)

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/PDE/Harnack/Convergence.lean#L58
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {F : ι → ℂ → ℝ} {U : Set ℂ}

/-- **Harnack's convergence theorem.** Let `F` be a family of functions harmonic on a
preconnected open set `U`, monotone at each point of `U` and bounded above at some point `x₀ ∈ U`.
Then `F` converges locally uniformly on `U` to its pointwise supremum. -/
theorem tendstoLocallyUniformlyOn_iSup_of_monotone (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, HarmonicOnNhd (F i) U) (hmono : ∀ x ∈ U, Monotone fun i ↦ F i x) {x₀ : ℂ}
    (hx₀ : x₀ ∈ U)
    (hbdd : BddAbove (range fun i ↦ F i x₀)) :
    TendstoLocallyUniformlyOn F (fun x ↦ ⨆ i, F i x) atTop U := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK ↦ ?_
  obtain ⟨C, hC, hharnack⟩ :=
    (hK.insert x₀).harnack_inequality hU hUc (insert_subset_iff.2 ⟨hx₀, hKU⟩)
  -- For `m ≤ n`, Harnack's inequality for `F n - F m ≥ 0` compares its values on `K` with its
  -- value at `x₀`.
  have hcomp : ∀ m n, m ≤ n → ∀ x ∈ K, F n x - F m x ≤ C * (F n x₀ - F m x₀) := fun m n hmn x hx ↦
    hharnack (F n - F m) ((hF n).sub (hF m)) (fun z hz ↦ sub_nonneg.2 (hmono z hz hmn)) x
      (mem_insert_of_mem _ hx) x₀ (mem_insert _ _)
  have hlim₀ : Tendsto (fun i ↦ F i x₀) atTop (𝓝 (⨆ i, F i x₀)) :=
    tendsto_atTop_ciSup (hmono x₀ hx₀) hbdd
  -- Every `F n x` with `x ∈ K` lies below `F m x + C * (⨆ i, F i x₀ - F m x₀)`.
  have hupper : ∀ m n, ∀ x ∈ K, F n x ≤ F m x + C * ((⨆ i, F i x₀) - F m x₀) := by
    intro m n x hx
    have h := hcomp m (n ⊔ m) le_sup_right x hx
    have hx₀le : F (n ⊔ m) x₀ ≤ ⨆ i, F i x₀ := le_ciSup hbdd _
    nlinarith [hmono x (hKU hx) (le_sup_left : n ≤ n ⊔ m)]
  have hbddK : ∀ x ∈ K, BddAbove (range fun i ↦ F i x) := fun x hx ↦
    ⟨_, forall_mem_range.2 fun n ↦ hupper (Classical.arbitrary ι) n x hx⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hsmall : ∀ᶠ m in atTop, C * ((⨆ i, F i x₀) - F m x₀) < ε := by
    have : Tendsto (fun m ↦ C * ((⨆ i, F i x₀) - F m x₀)) atTop
        (𝓝 (C * ((⨆ i, F i x₀) - ⨆ i, F i x₀))) :=
      (tendsto_const_nhds.sub hlim₀).const_mul C
    exact this.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall] with m hm x hx
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_ciSup (hbddK x hx) m))]
  linarith [ciSup_le fun n ↦ hupper m n x hx]

/-- **The limit in Harnack's convergence theorem is harmonic.** Let `F` be a family of functions
harmonic on a preconnected open set `U`, monotone at each point of `U` and bounded above at some
point `x₀ ∈ U`. Then its pointwise supremum is harmonic on `U`. -/
theorem harmonicOnNhd_iSup_of_monotone (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, HarmonicOnNhd (F i) U) (hmono : ∀ x ∈ U, Monotone fun i ↦ F i x) {x₀ : ℂ}
    (hx₀ : x₀ ∈ U)
    (hbdd : BddAbove (range fun i ↦ F i x₀)) :
    HarmonicOnNhd (fun x ↦ ⨆ i, F i x) U :=
  harmonicOnNhd_of_tendstoLocallyUniformlyOn hU (.of_forall hF)
    (tendstoLocallyUniformlyOn_iSup_of_monotone hU hUc hF hmono hx₀ hbdd)

/-- A real harmonic function attaining a maximum on a preconnected open planar set is constant. -/
theorem eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen {U : Set ℂ}
    {u : ℂ → ℝ} {a : ℂ} (hU : IsOpen U) (ha : a ∈ U)
    (hUc : IsPreconnected U) (hu : HarmonicOnNhd u U) (hmax : IsMaxOn u U a) :
    EqOn u (Function.const ℂ (u a)) U := by
  intro x hx
  let K : Set ℂ := {x, a}
  have hK : IsCompact K := isCompact_singleton.insert x
  have hKU : K ⊆ U := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr ha⟩
  obtain ⟨C, _, hcomp⟩ := hK.harnack_inequality hU hUc hKU
  have hab := hcomp ((fun _ ↦ u a) - u) ((harmonicOnNhd_const (u a)).sub hu)
    (fun z hz ↦ sub_nonneg.mpr (hmax hz)) x (mem_insert _ _) a
    (mem_insert_of_mem _ (mem_singleton _))
  simp only [Pi.sub_apply, sub_self, mul_zero] at hab
  exact (hmax hx).antisymm (sub_nonpos.mp hab)

end TauCeti

end

noncomputable section

namespace TauCeti

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1117.lean
/-- A nonvanishing analytic germ admits an analytic root of any positive order. -/
private theorem exists_analytic_root {u : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hu : AnalyticAt ℂ u a) (hu0 : u a ≠ 0) (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, (r z) ^ n = u z := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (u a) hn
  have hb0 : b ≠ 0 := by
    intro hzero
    exact hu0 (hb.symm.trans (by simp [hzero, Nat.ne_of_gt hn]))
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ n) b := analyticAt_id.pow n
  have hderiv : deriv (fun z : ℂ => z ^ n) b ≠ 0 := by
    rw [(hasDerivAt_pow n b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (pow_ne_zero _ hb0)
  let R : ℂ → ℂ := hpow.hasStrictDerivAt.localInverse _ _ _ hderiv
  have hR : AnalyticAt ℂ R (u a) := by
    simpa only [hb] using hpow.analyticAt_localInverse hderiv
  have hright : ∀ᶠ x in 𝓝 (u a), (R x) ^ n = x := by
    simpa only [hb] using hpow.hasStrictDerivAt.eventually_right_inverse hderiv
  have heq : ∀ᶠ z in 𝓝 a, (R (u z)) ^ n = u z :=
    hu.continuousAt.tendsto.eventually hright
  refine ⟨fun z => R (u z), hR.comp hu, ?_, heq⟩
  intro hzero
  exact hu0 ((Filter.EventuallyEq.eq_of_nhds heq).symm.trans
    (by simp [hzero, Nat.ne_of_gt hn]))

/-- The local power normal form at a nonconstant analytic germ. -/
private theorem exists_local_power_coordinate {h : ℂ → ℂ} {a : ℂ}
    (hh : AnalyticAt ℂ h a)
    (hnonconstant : ¬ ∀ᶠ z in 𝓝 a, h z = h a) :
    ∃ (n : ℕ) (e : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ e a ∧ e a = 0 ∧
      deriv e a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, h z = h a + (e z) ^ n := by
  have hsub : AnalyticAt ℂ (fun z => h z - h a) a := hh.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, h z - h a = 0 := by
    simpa only [sub_eq_zero] using hnonconstant
  obtain ⟨n, u, hu, hu0, heq⟩ :=
    hsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hcenter := Filter.EventuallyEq.eq_of_nhds heq
    have : u a = 0 := by simpa [hn0] using hcenter.symm
    exact hu0 this
  obtain ⟨r, hr, hr0, hroot⟩ := exists_analytic_root hu hu0 hn
  let e : ℂ → ℂ := fun z => (z - a) * r z
  have he : AnalyticAt ℂ e a := (analyticAt_id.sub analyticAt_const).mul hr
  have he0 : e a = 0 := by simp [e]
  have hederiv : deriv e a = r a := by
    have hd := ((hasDerivAt_id a).sub_const a).fun_mul hr.differentiableAt.hasDerivAt
    simpa [e] using hd.deriv
  refine ⟨n, e, hn, he, he0, hederiv ▸ hr0, ?_⟩
  filter_upwards [heq, hroot] with z hz hzr
  change h z - h a = (z - a) ^ n • u z at hz
  rw [smul_eq_mul] at hz
  calc
    h z = h a + (z - a) ^ n * u z := (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
    _ = h a + (e z) ^ n := by
      change h a + (z - a) ^ n * u z = h a + ((z - a) * r z) ^ n
      rw [mul_pow, hzr]

private theorem map_nhds_analyticAt {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) : Filter.map f (𝓝 a) = 𝓝 (f a) :=
  hf.continuousAt.tendsto.antisymm (hf.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnc)

private theorem map_nhds_nonzero_deriv {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hd : deriv f a ≠ 0) : Filter.map f (𝓝 a) = 𝓝 (f a) := by
  apply map_nhds_analyticAt hf
  intro h
  exact hd ((hasDerivAt_const a (f a)).congr_of_eventuallyEq h).deriv


/-- A locally injective holomorphic germ has a nonvanishing derivative. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) {z : ℂ}
    (hz : z ∈ U) : deriv f z ≠ 0 := by
  have hfz := hf.analyticAt (hU.mem_nhds hz)
  have hUmem : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
    intro h
    have hNear : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∧ f w = f z ∧ w ≠ z := by
      filter_upwards [hUmem.filter_mono nhdsWithin_le_nhds,
        h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw heq hne
      exact ⟨hw, heq, hne⟩
    obtain ⟨w, hw, heq, hne⟩ := hNear.exists
    exact hne (hinj hw hz heq)
  obtain ⟨n, e, hn, he, he0, he', hfEq⟩ := exists_local_power_coordinate hfz hnc
  have hn1 : n = 1 := by
    by_contra hne
    have hgt : 1 < n := by omega
    let V := {w ∈ U | f w = f z + e w ^ n}
    have hV : V ∈ 𝓝 z := hUmem.and hfEq
    have hMap : map e (𝓝 z) = 𝓝 0 := he0 ▸ map_nhds_nonzero_deriv he he'
    have hImg : e '' V ∈ 𝓝 (0 : ℂ) := hMap ▸ image_mem_map hV
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hζne : ζ ≠ 1 := by simpa using hζ.pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero hgt
    have hMul : Tendsto (fun w : ℂ ↦ ζ * w) (𝓝 0) (𝓝 0) := by
      have hm : Continuous (fun w : ℂ ↦ ζ * w) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hm.continuousAt (x := 0)).tendsto
    have hNear : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ e '' V ∧ ζ * w ∈ e '' V ∧ w ≠ 0 := by
      have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ e '' V := nhdsWithin_le_nhds hImg
      have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ζ * w ∈ e '' V :=
        nhdsWithin_le_nhds (hMul.eventually hImg)
      exact h1.and (h2.and self_mem_nhdsWithin)
    obtain ⟨w, ⟨b, hb, hbw⟩, ⟨d, hd, hdw⟩, hw⟩ := hNear.exists
    have hEq : f b = f d := by
      rw [hb.2, hd.2, hbw, hdw, mul_pow, hζ.pow_eq_one, one_mul]
    have hbd := hinj hb.1 hd.1 hEq
    exact hζne (mul_right_cancel₀ hw (by rw [one_mul, ← hdw, ← hbd, hbw]))
  have hEq : f =ᶠ[𝓝 z] (fun w ↦ f z + e w) := by
    filter_upwards [hfEq] with w hw
    simpa [hn1] using hw
  have hfDeriv := (he.differentiableAt.hasDerivAt.const_add (f z)).congr_of_eventuallyEq hEq
  rwa [hfDeriv.deriv]

/-- The inverse of a holomorphic open partial homeomorphism of the plane is holomorphic. -/
theorem OpenPartialHomeomorph.differentiableOn_symm {e : OpenPartialHomeomorph ℂ ℂ}
    (he : DifferentiableOn ℂ e e.source) : DifferentiableOn ℂ e.symm e.target := by
  intro w hw
  exact (e.hasDerivAt_symm hw (deriv_ne_zero_of_injOn he e.open_source e.injOn (e.map_target hw))
    (he.differentiableAt (e.open_source.mem_nhds (e.map_target hw))).hasDerivAt)
      |>.differentiableAt.differentiableWithinAt

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {e e' : OpenPartialHomeomorph X ℂ} {x : X}

open IsManifold

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Complex/Chart.lean#L101
/-- The transition map between two charts of the maximal atlas of a complex curve is holomorphic
on its domain. -/
theorem differentiableOn_symm_trans (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  exact (((contMDiffOn_of_mem_maximalAtlas he').comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
    inter_subset_right).contDiffOn).differentiableOn one_ne_zero

/-- **The transition between two charts of a complex curve is analytic.** The transition map
between two charts of the maximal atlas is analytic at the image of a point common to both chart
domains. -/
theorem analyticAt_symm_trans (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    AnalyticAt ℂ (e' ∘ e.symm) (e x) :=
  (differentiableOn_symm_trans he he').analyticAt <|
    (e.symm ≫ₕ e').open_source.mem_nhds (e.toPartialEquiv.mem_symm_trans_source hx hx')

end TauCeti

end

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/ConnectedComponents.lean#L949
/-- In a preconnected space, let `t` and `t'` be closed sets covering the complement of a set `U`
whose frontier is nonempty, and disjoint on `Uᶜ`. If `t'` misses the frontier of `U`, then it
misses `Uᶜ`. -/
private theorem compl_inter_eq_empty_of_frontier_inter_eq_empty [PreconnectedSpace X] {U : Set X}
    {p : X} (hp : p ∈ frontier U) {t t' : Set X} (ht : IsClosed t) (ht' : IsClosed t')
    (hcov : Uᶜ ⊆ t ∪ t') (hdisj : Uᶜ ∩ (t ∩ t') = ∅) (hft' : frontier U ∩ t' = ∅) :
    Uᶜ ∩ t' = ∅ := by
  -- a point of `t'` in the closure of `U` lies in its interior, as `t'` misses the frontier
  have hint {x : X} (hxt' : x ∈ t') (hxc : x ∈ closure U) : x ∈ interior U :=
    of_not_not fun hxi ↦ (eq_empty_iff_forall_notMem.1 hft') x
      ⟨(⟨hxc, hxi⟩ : x ∈ closure U \ interior U), hxt'⟩
  have hcl : Uᶜ ∩ t' = (interior U)ᶜ ∩ t' := by
    ext x
    exact ⟨fun hx ↦ ⟨fun hxi ↦ hx.1 (interior_subset hxi), hx.2⟩,
      fun hx ↦ ⟨fun hxU ↦ hx.1 (hint hx.2 (subset_closure hxU)), hx.2⟩⟩
  have hop : Uᶜ ∩ t' = (closure U)ᶜ ∩ tᶜ := by
    ext x
    refine ⟨fun hx ↦ ⟨fun hxc ↦ hx.1 (interior_subset (hint hx.2 hxc)), fun hxt ↦ ?_⟩,
      fun hx ↦ ?_⟩
    · exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx.1, hxt, hx.2⟩
    · have hxU : x ∉ U := fun hxU ↦ hx.1 (subset_closure hxU)
      exact ⟨hxU, (hcov hxU).resolve_left hx.2⟩
  have hclo : IsClopen (Uᶜ ∩ t') :=
    ⟨hcl ▸ isOpen_interior.isClosed_compl.inter ht',
      hop ▸ isClosed_closure.isOpen_compl.inter ht.isOpen_compl⟩
  by_contra hne
  have huniv := hclo.eq_univ (Set.nonempty_iff_ne_empty.mpr hne)
  exact (eq_empty_iff_forall_notMem.1 hft') p ⟨hp, (huniv ▸ mem_univ p : p ∈ Uᶜ ∩ t').2⟩

/-- **An open set with preconnected frontier has preconnected complement**, in a preconnected
space.

Openness is needed: in `ℝ` the frontier of `{0}` is `{0}`, while `{0}ᶜ` is disconnected. -/
theorem isPreconnected_compl_of_isPreconnected_frontier [PreconnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hf : IsPreconnected (frontier U)) : IsPreconnected Uᶜ := by
  rcases (frontier U).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rcases frontier_eq_empty_iff.mp h with rfl | rfl
    · simpa using isPreconnected_univ
    · simpa using isPreconnected_empty
  have hfU : frontier U ⊆ Uᶜ := fun x hx ↦ by rw [hU.frontier_eq] at hx; exact hx.2
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a, haU, hat⟩ ⟨b, hbU, hbt'⟩
  by_contra hne
  have hdisj : Uᶜ ∩ (t ∩ t') = ∅ := not_nonempty_iff_eq_empty.1 hne
  have hboth : ¬((frontier U ∩ t).Nonempty ∧ (frontier U ∩ t').Nonempty) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨x, hx⟩ := isPreconnected_closed_iff.1 hf t t' ht ht' (hfU.trans hcov) h1 h2
    exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hfU hx.1, hx.2⟩
  by_cases hft' : (frontier U ∩ t').Nonempty
  · have hft : frontier U ∩ t = ∅ := not_nonempty_iff_eq_empty.1 fun h ↦ hboth ⟨h, hft'⟩
    exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht' ht (by rwa [union_comm]) (by rwa [inter_comm t' t]) hft)) a ⟨haU, hat⟩
  · exact (eq_empty_iff_forall_notMem.1 (compl_inter_eq_empty_of_frontier_inter_eq_empty hp
      ht ht' hcov hdisj (not_nonempty_iff_eq_empty.1 hft'))) b ⟨hbU, hbt'⟩

/-- Let `s` be a closed set and, for each `x ∈ s`, let `V x` be a neighbourhood of `x` whose
punctured version `V x \ {x}` avoids `s`. Removing `s` from an open set `w` and adjoining the
points `x ∈ s` with `V x \ {x} ⊆ w` gives an open set. -/
private theorem isOpen_sdiff_union_setOf {s : Set X} (hs : IsClosed s) {V : X → Set X}
    (hVn : ∀ x ∈ s, V x ∈ 𝓝 x) (hVs : ∀ x ∈ s, V x \ {x} ⊆ sᶜ) {w : Set X} (hw : IsOpen w) :
    IsOpen (w \ s ∪ {x | x ∈ s ∧ V x \ {x} ⊆ w}) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rcases hy with hy | ⟨hys, hyw⟩
  · exact Filter.mem_of_superset ((hw.inter hs.isOpen_compl).mem_nhds hy) subset_union_left
  · refine Filter.mem_of_superset (hVn y hys) fun z hz ↦ ?_
    rcases eq_or_ne z y with rfl | hzy
    · exact Or.inr ⟨hys, hyw⟩
    · exact Or.inl ⟨hyw ⟨hz, hzy⟩, hVs y hys ⟨hz, hzy⟩⟩

/-- **Removing a closed discrete set keeps a space preconnected**, provided each removed point
has arbitrarily small neighbourhoods whose punctured versions are connected.

The hypothesis on the punctured neighbourhoods is what fails in `ℝ`, where removing `0`
disconnects the line. -/
theorem isPreconnected_compl_of_isDiscrete [PreconnectedSpace X] {s : Set X} (hs : IsClosed s)
    (hd : IsDiscrete s) (h : ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) :
    IsPreconnected sᶜ := by
  have hV : ∀ x ∈ s, ∃ V ∈ 𝓝 x, V \ {x} ⊆ sᶜ ∧ IsConnected (V \ {x}) := by
    intro x hx
    obtain ⟨u, hu, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd x hx
    have hxu : x ∈ u := (hus.symm ▸ mem_singleton x : x ∈ u ∩ s).1
    obtain ⟨V, hV, hVu, hc⟩ := h x hx u (hu.mem_nhds hxu)
    refine ⟨V, hV, fun y hy hys ↦ hy.2 ?_, hc⟩
    simpa [← hus] using And.intro (hVu hy.1) hys
  choose! V hVn hVs hVc using hV
  -- The punctured neighbourhood of a removed point lies on one side of a separation of `sᶜ`;
  -- putting the point on that side separates the whole space, so one side is empty.
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hside (x : X) (hx : x ∈ s) : V x \ {x} ⊆ u ∨ V x \ {x} ⊆ v :=
    isPreconnected_iff_subset_of_disjoint.1 (hVc x hx).isPreconnected u v hu hv
      ((hVs x hx).trans hcov) (subset_empty_iff.1 <| hdisj ▸ inter_subset_inter_left _ (hVs x hx))
  have hnot (x : X) (hx : x ∈ s) (hxu : V x \ {x} ⊆ u) (hxv : V x \ {x} ⊆ v) : False := by
    obtain ⟨z, hz⟩ := (hVc x hx).nonempty
    exact (eq_empty_iff_forall_notMem.1 hdisj) z ⟨hVs x hx hz, hxu hz, hxv hz⟩
  -- Extending each side by the removed points whose punctured neighbourhood it contains
  -- separates the whole space.
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
    (isOpen_sdiff_union_setOf hs hVn hVs hu)
    (isOpen_sdiff_union_setOf hs hVn hVs hv)
    (fun y _ ↦ by
      by_cases hys : y ∈ s
      · exact (hside y hys).imp (fun h ↦ Or.inr ⟨hys, h⟩) fun h ↦ Or.inr ⟨hys, h⟩
      · exact (hcov hys).imp (fun h ↦ Or.inl ⟨h, hys⟩) fun h ↦ Or.inl ⟨h, hys⟩)
    (by
      refine eq_empty_iff_forall_notMem.2 fun y ⟨_, hyu, hyv⟩ ↦ ?_
      rcases hyu with hyu | hyu <;> rcases hyv with hyv | hyv
      · exact (eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyu.2, hyu.1, hyv.1⟩
      · exact (hyu.2 hyv.1).elim
      · exact (hyv.2 hyu.1).elim
      · exact hnot y hyu.1 hyu.2 hyv.2) with h | h
  · exact Or.inl fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1
  · exact Or.inr fun y hy ↦ ((h (mem_univ y)).resolve_right fun h' ↦ hy h'.1).1

end TauCeti

namespace Complex.Uniformization

open Complex InnerProductSpace Real

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/PlanarHarmonic.lean#L75
theorem closure_image_ball_eq_image_closedBall {X Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {f : X → Y} {x : X} {s : ℝ} (hs : 0 < s) (hf : ContinuousOn f (closedBall x s)) :
    closure (f '' ball x s) = f '' closedBall x s :=
  subset_antisymm
    (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall x s).image_of_continuousOn hf).isClosed)
    (by rw [← closure_ball x hs.ne'] at hf ⊢; exact hf.image_closure)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/SurfaceHarmonic.lean#L26
/-- Centered holomorphic chart with `closedBall 0 2 ⊆ chart.target`. -/
structure CoordDisc (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] (p : S) where
  /-- Chart. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- Maximal atlas membership. -/
  mem_atlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S
  /-- Center in source. -/
  mem_source : p ∈ chart.source
  /-- Center maps to `0`. -/
  map_center : chart p = 0
  /-- `closedBall 0 2 ⊆ chart.target`. -/
  closedBall_two_subset : closedBall (0 : ℂ) 2 ⊆ chart.target

namespace CoordDisc

section Basic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
variable {p : S} (d : CoordDisc S p)

/-- Open disc of radius `r`. -/
def disc (r : ℝ) : Set S := d.chart.symm '' ball (0 : ℂ) r

/-- Closed disc of radius `r`. -/
def closedDisc (r : ℝ) : Set S := d.chart.symm '' closedBall (0 : ℂ) r

/-- Circle of radius `r`. -/
def circle (r : ℝ) : Set S := d.chart.symm '' sphere (0 : ℂ) r

@[simp]
lemma symm_zero : d.chart.symm 0 = p := by
  rw [← d.map_center, d.chart.left_inv d.mem_source]

lemma closedBall_subset_target {r : ℝ} (hr : r ≤ 2) : closedBall (0 : ℂ) r ⊆ d.chart.target :=
  (closedBall_subset_closedBall hr).trans d.closedBall_two_subset

lemma ball_subset_target {r : ℝ} (hr : r ≤ 2) : ball (0 : ℂ) r ⊆ d.chart.target :=
  ball_subset_closedBall.trans (d.closedBall_subset_target hr)

lemma closedDisc_subset_source {r : ℝ} (hr : r ≤ 2) : d.closedDisc r ⊆ d.chart.source :=
  fun _ ⟨_, hz, h⟩ ↦ h ▸ d.chart.map_target (d.closedBall_subset_target hr hz)

lemma disc_subset_closedDisc (r : ℝ) : d.disc r ⊆ d.closedDisc r :=
  image_mono ball_subset_closedBall

lemma circle_subset_closedDisc (r : ℝ) : d.circle r ⊆ d.closedDisc r :=
  image_mono sphere_subset_closedBall

lemma closedDisc_mono {r s : ℝ} (h : r ≤ s) : d.closedDisc r ⊆ d.closedDisc s :=
  image_mono (closedBall_subset_closedBall h)

lemma disc_subset_source {r : ℝ} (hr : r ≤ 2) : d.disc r ⊆ d.chart.source :=
  (d.disc_subset_closedDisc r).trans (d.closedDisc_subset_source hr)

lemma isOpen_disc {r : ℝ} (hr : r ≤ 2) : IsOpen (d.disc r) :=
  d.chart.symm.isOpen_image_of_subset_source isOpen_ball (d.ball_subset_target hr)

lemma isCompact_closedDisc {r : ℝ} (hr : r ≤ 2) : IsCompact (d.closedDisc r) :=
  (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target hr))

lemma isCompact_circle {r : ℝ} (hr : r ≤ 2) : IsCompact (d.circle r) :=
  (isCompact_sphere (0 : ℂ) r).image_of_continuousOn
    (d.chart.continuousOn_symm.mono
      (sphere_subset_closedBall.trans (d.closedBall_subset_target hr)))

lemma center_mem_disc {r : ℝ} (hr : 0 < r) : p ∈ d.disc r :=
  ⟨0, mem_ball_self hr, d.symm_zero⟩

private lemma mem_symm_image_iff {s : Set ℂ} (hs : s ⊆ d.chart.target) {x : S} :
    x ∈ d.chart.symm '' s ↔ x ∈ d.chart.source ∧ d.chart x ∈ s :=
  ⟨fun ⟨_, hz, h⟩ ↦ h ▸ ⟨d.chart.map_target (hs hz), by rwa [d.chart.right_inv (hs hz)]⟩,
    fun ⟨hx, h⟩ ↦ ⟨d.chart x, h, d.chart.left_inv hx⟩⟩

lemma mem_disc_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.disc r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ < r := by
  rw [disc, d.mem_symm_image_iff (d.ball_subset_target hr), mem_ball_zero_iff]

lemma mem_closedDisc_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.closedDisc r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ ≤ r := by
  rw [closedDisc, d.mem_symm_image_iff (d.closedBall_subset_target hr), mem_closedBall_zero_iff]

lemma mem_circle_iff {r : ℝ} (hr : r ≤ 2) {x : S} :
    x ∈ d.circle r ↔ x ∈ d.chart.source ∧ ‖d.chart x‖ = r := by
  rw [circle, d.mem_symm_image_iff (sphere_subset_closedBall.trans (d.closedBall_subset_target hr)),
    mem_sphere_zero_iff_norm]

lemma chart_eq_zero_iff {x : S} (hx : x ∈ d.chart.source) : d.chart x = 0 ↔ x = p :=
  ⟨fun h ↦ by rw [← d.chart.left_inv hx, h, d.symm_zero], fun h ↦ h ▸ d.map_center⟩

lemma closure_disc [T2Space S] {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    closure (d.disc r) = d.closedDisc r :=
  closure_image_ball_eq_image_closedBall hr0
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target hr2))

lemma frontier_disc [T2Space S] {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    frontier (d.disc r) = d.circle r := by
  rw [(d.isOpen_disc hr2).frontier_eq, d.closure_disc hr0 hr2]
  ext x
  simp only [Set.mem_sdiff, d.mem_closedDisc_iff hr2, d.mem_disc_iff hr2, d.mem_circle_iff hr2]
  grind

end Basic

end CoordDisc

theorem exists_coordDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (p : S) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ d : CoordDisc S p, d.closedDisc 2 ⊆ W := by
  let c := chartAt ℂ p
  have hp := mem_chart_source ℂ p
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.mp <|
    inter_mem ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds
      ((c.left_inv hp).symm ▸ hW)) (c.open_target.mem_nhds (c.map_source hp))
  let s : ℂ := ((r / 2 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  let a := ((Homeomorph.mulLeft₀ s hs0).trans (Homeomorph.addRight (c p))).symm
  let e := c.trans a.toOpenPartialHomeomorph
  have he_atlas : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S :=
    by
    apply e.mem_maximalAtlas_of_contMDiffOn
    · have ha : ContDiff ℂ 1 a := by
        change ContDiff ℂ 1 (fun z ↦ s⁻¹ * (z + -(c p)))
        fun_prop
      exact (ha.contMDiff.contMDiffOn (s := univ)).comp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).mono
          (show e.source ⊆ c.source from inter_subset_left)) (mapsTo_univ _ _)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).comp
        ((by fun_prop : ContDiff ℂ 1 fun z ↦ s * z + c p).contMDiff.contMDiffOn.mono
          inter_subset_left) inter_subset_right
  have hmap {z} (hz : z ∈ closedBall (0 : ℂ) 2) : a.symm z ∈ closedBall (c p) r := by
    rw [mem_closedBall_iff_norm]
    simpa [a, s, abs_of_pos hr] using
      (by nlinarith [mem_closedBall_zero_iff.mp hz] : r / 2 * ‖z‖ ≤ r)
  exact ⟨⟨e, he_atlas, ⟨hp, trivial⟩, by simp [e, a, Homeomorph.addRight],
    fun _ hz ↦ ⟨trivial, (hrsub (hmap hz)).2⟩⟩, fun _ ⟨_, hz, h⟩ ↦ h ▸ (hrsub (hmap hz)).1⟩

theorem isPreconnected_compl_closedDiscrete {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] [ConnectedSpace S] {Z : Set S}
    (hZc : IsClosed Z) (hZd : ∀ z ∈ Z, ∃ V ∈ 𝓝 z, V ∩ Z = {z}) :
    IsPreconnected (Zᶜ : Set S) :=
  TauCeti.isPreconnected_compl_of_isDiscrete hZc
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun z hz ↦
      let ⟨V, hV, hVZ⟩ := hZd z hz
      let ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.mp hV
      ⟨W, hWo, Set.ext fun _ ↦
        ⟨fun ⟨hW, hZ⟩ ↦ hVZ ▸ ⟨hWV hW, hZ⟩, fun h ↦ h ▸ ⟨hzW, hz⟩⟩⟩)
    fun x _ _ hU ↦ by
      obtain ⟨d, hdU⟩ := exists_coordDisc x hU
      have hsub : ball (0 : ℂ) 1 \ {0} ⊆ d.chart.target :=
        sdiff_subset.trans (d.ball_subset_target one_le_two)
      have himg : d.chart.symm '' (ball (0 : ℂ) 1 \ {0}) = d.disc 1 \ {x} := Set.ext fun y ↦ by
        simp only [d.mem_symm_image_iff hsub, Set.mem_sdiff, d.mem_disc_iff one_le_two,
          mem_ball_zero_iff, mem_singleton_iff, and_assoc]
        exact and_congr_right fun hy ↦ and_congr_right fun _ ↦ by rw [d.chart_eq_zero_iff hy]
      have hball : cexp '' {z : ℂ | z.re < 0} = ball (0 : ℂ) 1 \ {0} := Set.ext fun z ↦
        ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨by simpa [Complex.norm_exp] using hw, Complex.exp_ne_zero w⟩,
          fun ⟨h1, h0⟩ ↦ ⟨Complex.log z, by
            simpa [Complex.log_re] using Real.log_neg (norm_pos_iff.mpr h0)
              (mem_ball_zero_iff.mp h1), Complex.exp_log h0⟩⟩
      exact ⟨d.disc 1, (d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos),
        (d.disc_subset_closedDisc 1).trans ((d.closedDisc_mono one_le_two).trans hdU),
        himg ▸ (hball ▸ IsConnected.image ⟨⟨-1, by simp⟩,
          (convex_halfSpace_re_lt 0).isPreconnected⟩
          _ Complex.continuous_exp.continuousOn).image _
          (d.chart.continuousOn_symm.mono hsub)⟩

theorem isPreconnected_compl_closedDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] [T2Space S] [ConnectedSpace S] {p : S} (d : CoordDisc S p)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    IsPreconnected ((d.closedDisc r)ᶜ : Set S) := by
  have hunion : ⋃ s : Ioo r 2, (d.disc s.1)ᶜ = (d.closedDisc r)ᶜ := Set.ext fun x ↦ by
    simp only [mem_iUnion, mem_compl_iff, Subtype.exists, exists_prop]
    refine ⟨fun ⟨s, hs, hxs⟩ hx ↦ hxs (image_mono (closedBall_subset_ball hs.1) hx), fun hx ↦ ?_⟩
    by_cases hxs : x ∈ d.chart.source
    · simp only [d.mem_closedDisc_iff hr2.le, hxs, true_and, not_le] at hx
      exact ⟨min ‖d.chart x‖ ((r + 2) / 2), ⟨by grind, by grind⟩,
        fun h ↦ by grind [(d.mem_disc_iff (by grind)).mp h]⟩
    · exact ⟨(r + 2) / 2, ⟨by grind, by grind⟩, fun h ↦ hxs (d.disc_subset_source (by grind) h)⟩
  exact hunion ▸ isPreconnected_iUnion
    ⟨d.chart.symm 2, mem_iInter.mpr fun ⟨s, _, hs2⟩ h ↦ by
      linarith [show (2 : ℝ) < s by
        simpa [d.chart.right_inv (d.closedBall_two_subset (show (2 : ℂ) ∈ closedBall 0 2 by simp))]
          using ((d.mem_disc_iff hs2.le).mp h).2]⟩
    fun ⟨s, hs1, hs2⟩ ↦ TauCeti.isPreconnected_compl_of_isPreconnected_frontier
      (d.isOpen_disc hs2.le) <| d.frontier_disc (hr0.trans hs1) hs2.le ▸
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 s).image _
          (d.chart.continuousOn_symm.mono
            (sphere_subset_closedBall.trans (d.closedBall_subset_target hs2.le)))

end Complex.Uniformization

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/PlanarHarmonic.lean#L26
theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (g z)) (hg : AnalyticAt ℂ g z) :
    HarmonicAt (u ∘ g) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (g z) hu
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  exact (harmonicAt_congr_nhds <| eventually_of_mem
    (hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g z) hr)) fun _ hw ↦ hFre hw).1
    ((hFa (g z) (mem_ball_self hr)).comp hg).harmonicAt_re

theorem harmonicOnNhd_comp_analyticOnNhd {u : ℂ → ℝ} {g : ℂ → ℂ} {U V : Set ℂ}
    (hu : HarmonicOnNhd u U) (hg : AnalyticOnNhd ℂ g V) (hmap : MapsTo g V U) :
    HarmonicOnNhd (u ∘ g) V :=
  fun z hz ↦ harmonicAt_comp_analyticAt (hu (g z) (hmap hz)) (hg z hz)


theorem subharmonicOn_of_forall_le_harmonic_ball {u : ℂ → ℝ} {U : Set ℂ}
    (huc : ContinuousOn u U)
    (hmaj : ∀ x ∈ U, ∃ R > 0, closedBall x R ⊆ U ∧ ∀ s ∈ Ioo 0 R,
      ∀ H : ℂ → ℝ, HarmonicOnNhd H (ball x s) → ContinuousOn H (closedBall x s) →
        EqOn H u (sphere x s) → u x ≤ H x) :
    TauCeti.SubharmonicOn u U := by
  refine ⟨huc, fun x hx ↦ Eventually.frequently ?_⟩
  obtain ⟨R, hR, hRU, hle⟩ := hmaj x hx
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrU : sphere x r ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall hr.2.le).trans hRU)
  obtain ⟨H, hH, hHc, hHu⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hr.1 (huc.mono hrU)
  have hH' : HarmonicContOnCl H (ball x r) := ⟨hH, closure_ball x hr.1.ne' ▸ hHc⟩
  have hEq := hH'.circleAverage_poissonKernel_smul (mem_ball_self hr.1)
  have hAvg : circleAverage (poissonKernel x x • H) x r = circleAverage u x r := by
    apply circleAverage_congr_sphere
    rw [abs_of_pos hr.1]
    intro z hz
    have hdist := mem_sphere_iff_norm.mp hz
    have hK : poissonKernel x x z = 1 := by
      rw [poissonKernel_def, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, sub_zero,
        div_self (pow_ne_zero _ (hdist.trans_ne hr.1.ne'))]
    simp [hK, hHu hz]
  exact (hle r hr H hH hHc hHu).trans_eq (hEq.symm.trans hAvg)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/PlanarHarmonic.lean#L84
theorem subharmonicOn_comp_biholomorph {u : ℂ → ℝ} {g : OpenPartialHomeomorph ℂ ℂ} {U V : Set ℂ}
    (hg : DifferentiableOn ℂ g g.source) (hV : IsOpen V) (hVg : V ⊆ g.source)
    (hmap : MapsTo g V U) (hu : TauCeti.SubharmonicOn u U) :
    TauCeti.SubharmonicOn (u ∘ g) V := by
  have hgsymm :=
    (TauCeti.OpenPartialHomeomorph.differentiableOn_symm hg).analyticOnNhd g.open_target
  refine subharmonicOn_of_forall_le_harmonic_ball
    (hu.continuousOn.comp (g.continuousOn.mono hVg) hmap) fun x hx ↦ ?_
  obtain ⟨R, hR, hRV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hx)
  refine ⟨R, hR, hRV, fun s hs H hH hHc hHu ↦ ?_⟩
  have hsV := (closedBall_subset_closedBall hs.2.le).trans hRV
  have hsS := hsV.trans hVg
  have hgS := g.continuousOn.mono hsS
  let W := g '' ball x s
  have hWo : IsOpen W :=
    g.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsS)
  have hWc : closure W = g '' closedBall x s := closure_image_ball_eq_image_closedBall hs.1 hgS
  have hWt : closure W ⊆ g.target := hWc ▸ image_subset_iff.mpr (hsS.trans g.mapsTo)
  have hWU : closure W ⊆ U := hWc ▸ image_subset_iff.mpr (hsV.trans hmap)
  have hx0 := mem_closedBall_self (x := x) hs.1.le
  simpa [g.left_inv (hsS hx0)] using (hu.mono (subset_closure.trans hWU)).le_of_le_frontier hWo
    (((isCompact_closedBall x s).image_of_continuousOn hgS).isBounded.subset
      (image_mono ball_subset_closedBall))
    (hu.continuousOn.mono hWU)
    (harmonicOnNhd_comp_analyticOnNhd hH (hgsymm.mono (subset_closure.trans hWt))
      (by rintro _ ⟨y, hy, rfl⟩; rwa [g.left_inv (hsS (ball_subset_closedBall hy))]))
    (hHc.comp (g.continuousOn_symm.mono hWt)
      (hWc ▸ by rintro _ ⟨y, hy, rfl⟩; rwa [g.left_inv (hsS hy)]))
    (fun _ hw ↦ by
      rw [hWo.frontier_eq, hWc] at hw
      obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hw
      simpa [g.left_inv (hsS hy)] using
        (hHu (closedBall_sdiff_ball (x := x) (ε := s) ▸ ⟨hy, fun h ↦ h2 ⟨y, h, rfl⟩⟩)).ge)
    (g x) (hWc ▸ ⟨x, hx0, rfl⟩)

theorem subharmonicOn_norm_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    TauCeti.SubharmonicOn (fun z ↦ ‖f z‖) U := by
  refine ⟨hf.continuousOn.norm, fun z hz ↦ ?_⟩
  let c := starRingEnd ℂ (f z) / (‖f z‖ : ℂ)
  have hc : ‖c‖ ≤ 1 := by simpa [c] using div_le_one_of_le₀ le_rfl (norm_nonneg (f z))
  exact (HarmonicOnNhd.subharmonicOn (u := fun w ↦ (c * f w).re) fun w hw ↦
    (analyticAt_const.mul (hf w hw)).harmonicAt_re).frequently_le_circleAverage_of_le hU
      hf.continuousOn.norm (fun w _ ↦ (Complex.re_le_norm _).trans <|
        norm_mul c (f w) ▸ mul_le_of_le_one_left (norm_nonneg _) hc) hz <| by
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, sq]
    by_cases h : f z = 0 <;> simp [h]

theorem subharmonicOn_le_of_le_sphere_punctured {u : ℂ → ℝ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hu : TauCeti.SubharmonicOn u (ball c r \ {c}))
    (huc : ContinuousOn u (closedBall c r \ {c}))
    (hbdd : ∃ B : ℝ, ∀ z ∈ ball c r \ {c}, u z ≤ B)
    (hsph : ∀ z ∈ sphere c r, u z ≤ M) :
    ∀ z ∈ ball c r \ {c}, u z ≤ M := by
  obtain ⟨B, hB⟩ := hbdd
  intro z hz
  have hnp : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (by simpa using ((show Continuous fun ε : ℝ ↦ M + ε * (Real.log r - Real.log ‖z - c‖) by
      fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  let δ := min (‖z - c‖ / 2) (r * Real.exp ((M - B) / ε))
  have hδ0 : 0 < δ := lt_min (half_pos hnp) (mul_pos hr (Real.exp_pos _))
  have hδz : δ < ‖z - c‖ := (min_le_left _ _).trans_lt (half_lt_self hnp)
  let A := ball c r \ closedBall c δ
  have hAo : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hAc : closure A ⊆ closedBall c r \ ball c δ := closure_minimal
    (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    (isClosed_closedBall.sdiff isOpen_ball)
  have hAs := hAc.trans (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hδ0)))
  have hne : ∀ w ∈ A, w ≠ c := fun _ hw h ↦ hw.2 (h ▸ mem_closedBall_self hδ0.le)
  refine (hu.mono (V := A) fun w hw ↦ ⟨hw.1, hne w hw⟩).le_of_le_frontier
    (h := fun w ↦ M + ε * (Real.log r - Real.log ‖w - c‖))
    hAo (isBounded_ball.subset sdiff_subset) (huc.mono hAs)
    (fun w hw ↦ (harmonicAt_const M).add (((harmonicAt_const _).sub
      ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
        (sub_ne_zero.mpr (hne w hw)))).const_smul))
    (by fun_prop (disch := exact fun w hw ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hAs hw).2)))
    (fun w hw ↦ ?_) z (subset_closure ⟨hz.1, mt mem_closedBall_iff_norm.mp hδz.not_ge⟩)
  obtain ⟨hwc, hwA⟩ := hAo.frontier_eq ▸ hw
  obtain ⟨hwr, hwδ⟩ := hAc hwc
  by_cases hb : w ∈ ball c r
  · have hn : ‖w - c‖ = δ := mem_sphere_iff_norm.mp
      (closedBall_sdiff_ball (x := c) (ε := δ) ▸ ⟨not_not.mp fun h ↦ hwA ⟨hb, h⟩, hwδ⟩)
    have hm := mul_le_mul_of_nonneg_left ((Real.log_le_log hδ0 (min_le_right _ _)).trans_eq
      (by rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp])) hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hm
    rw [hn]; linarith [hB w ⟨hb, (hAs hwc).2⟩]
  · have hws : w ∈ sphere c r := closedBall_sdiff_ball (x := c) (ε := r) ▸ ⟨hwr, hb⟩
    simpa [mem_sphere_iff_norm.mp hws] using hsph w hws

theorem harmonicOnNhd_removable_singularity {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (ball c r \ {c}))
    (hbdd : ∃ B : ℝ, ∀ z ∈ ball c r \ {c}, |u z| ≤ B) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball c r) ∧ EqOn v u (ball c r \ {c}) := by
  obtain ⟨B, hB⟩ := hbdd
  have hρ := half_pos hr
  have hcb : closedBall c (r / 2) \ {c} ⊆ ball c r \ {c} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (half_lt_self hr))
  have hbl := (sdiff_subset_sdiff_left ball_subset_closedBall).trans hcb
  obtain ⟨H, hH, hHc, hHu⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hρ <|
      hu.continuousOn.mono fun z hz ↦ hcb ⟨sphere_subset_closedBall hz,
        fun (h : z = c) ↦ hρ.ne (by simpa [h] using hz)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (r / 2)).exists_bound_of_continuousOn hHc
  have hd := (hu.mono hbl).sub (hH.mono sdiff_subset)
  have hdc := (hu.continuousOn.mono hcb).sub (hHc.mono sdiff_subset)
  have hle := subharmonicOn_le_of_le_sphere_punctured (M := 0) hρ
    (hd.subharmonicOn.sup hd.neg.subharmonicOn (isOpen_ball.sdiff isClosed_singleton))
    (hdc.sup hdc.neg)
    ⟨B + M, fun z hz ↦ by
      simpa only [Pi.sup_apply, Pi.neg_apply, Pi.sub_apply, ← abs_eq_max_neg] using
        (abs_sub (u z) (H z)).trans
          (add_le_add (hB z (hbl hz)) (Real.norm_eq_abs _ ▸ hM z (ball_subset_closedBall hz.1)))⟩
    fun z hz ↦ by simp [hHu hz]
  refine ⟨fun z ↦ if z = c then H c else u z, fun z hz ↦ ?_, fun _ hz ↦ if_neg hz.2⟩
  by_cases hzc : z = c
  · subst hzc
    refine (harmonicAt_congr_nhds <| eventually_of_mem (ball_mem_nhds z hρ) fun w hw ↦ ?_).2
      (hH z (mem_ball_self hρ))
    by_cases hwc : w = z
    · simp [hwc]
    · obtain ⟨h1, h2⟩ : u w ≤ H w ∧ H w ≤ u w := by simpa using hle w ⟨hw, hwc⟩
      exact (if_neg hwc).trans (le_antisymm h1 h2)
  · exact (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ne.mem_nhds hzc)
      fun _ hw ↦ if_neg hw).2 (hu z ⟨hz, hzc⟩)

theorem planarPoissonIntegral_osc_le {g : ℂ → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    (hbounds : ∀ ζ ∈ sphere (0 : ℂ) 1, m ≤ g ζ ∧ g ζ ≤ M)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) (1 / 2 : ℝ))
    (hw₂ : w₂ ∈ sphere (0 : ℂ) (1 / 2 : ℝ)) :
    TauCeti.planarPoissonIntegral g 0 1 w₁ - TauCeti.planarPoissonIntegral g 0 1 w₂ ≤
      (2 / 3 : ℝ) * (M - m) := by
  have hlow : ∀ {f : ℂ → ℝ} (a : ℝ), ContinuousOn f (sphere (0 : ℂ) 1) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, a ≤ f ζ) → ∀ w ∈ sphere (0 : ℂ) (1 / 2 : ℝ),
      (1 / 3 : ℝ) * (circleAverage f 0 1 - a) ≤ TauCeti.planarPoissonIntegral f 0 1 w - a := by
    intro f a hf ha w hw
    have hf' : ContinuousOn f (sphere (0 : ℂ) |(1 : ℝ)|) := by simpa using hf
    have hwb : w ∈ ball (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; norm_num
    rw [TauCeti.planarPoissonIntegral_sub_const hf'.circleIntegrable' hwb a]
    conv_lhs => rw [← circleAverage_const a 0 1, ← circleAverage_sub hf'.circleIntegrable'
      (circleIntegrable_const a 0 1), ← smul_eq_mul, ← circleAverage_smul]
    have hfs := hf'.sub (continuousOn_const (c := a))
    refine circleAverage_mono (continuousOn_const.smul hfs).circleIntegrable'
      ((TauCeti.continuousOn_poissonKernel (disjoint_right.mp sphere_disjoint_ball hwb)).mul
        hfs).circleIntegrable' fun ζ hζ ↦
      mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ha ζ (by simpa using hζ)))
    rw [abs_one] at hζ; rw [mem_sphere_zero_iff_norm] at hζ hw
    have hp : 0 < ‖ζ - w‖ := by linarith [norm_sub_norm_le ζ w]
    rw [poissonKernel_def, sub_zero, sub_zero, hζ, hw,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_sub_le ζ w]
  have h2 := hlow (-M) (hg.const_smul (-1 : ℝ)) (fun ζ hζ ↦ by simpa using (hbounds ζ hζ).2) w₁ hw₁
  simp only [circleAverage_smul, TauCeti.planarPoissonIntegral_smul, smul_eq_mul] at h2
  linarith [hlow m hg (fun ζ hζ ↦ (hbounds ζ hζ).1) w₂ hw₂]

end Complex.Uniformization

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped ContDiff Manifold

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/SurfaceHarmonic.lean#L210
private lemma isOpen_symm_preimage {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S ℂ) {U : Set S} (hU : IsOpen U) :
    IsOpen (e.symm ⁻¹' U ∩ e.target) := by
  rw [inter_comm]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hU

private def poissonExt (g : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ < r then TauCeti.planarPoissonIntegral g 0 r w else g w

private lemma poisson_ball {g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hg : ContinuousOn g (closedBall 0 r)) :
    HarmonicOnNhd (poissonExt g r) (ball 0 r) ∧ ContinuousOn (poissonExt g r) (closedBall 0 r) := by
  have habs := abs_of_pos hr
  have hgs : ContinuousOn g (sphere (0 : ℂ) |r|) := habs.symm ▸ hg.mono sphere_subset_closedBall
  have hH : HarmonicOnNhd (poissonExt g r) (ball 0 r) := fun z hz ↦
    (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      if_pos (mem_ball_zero_iff.mp hw)).2 <|
      TauCeti.harmonicOnNhd_planarPoissonIntegral hgs.circleIntegrable' z
        (hz)
  refine ⟨hH, fun z hz ↦ ?_⟩
  by_cases hlt : ‖z‖ < r
  · exact (hH.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).continuousWithinAt
  · rw [← inter_union_sdiff (closedBall 0 r) (ball 0 r), continuousWithinAt_union]
    refine ⟨?_, ((hg z hz).mono sdiff_subset).congr
      (fun _ hw ↦ if_neg (mt mem_ball_zero_iff.mpr hw.2)) (if_neg hlt)⟩
    rw [ContinuousWithinAt, poissonExt, if_neg hlt]
    exact ((TauCeti.tendsto_planarPoissonIntegral hgs <| by
      rw [habs, mem_sphere_zero_iff_norm]
      exact (mem_closedBall_zero_iff.mp hz).antisymm (not_lt.mp hlt)).mono_left <|
      nhdsWithin_mono _ (habs.symm ▸ inter_subset_right)).congr' <|
      eventually_of_mem self_mem_nhdsWithin fun _ hw ↦
        (if_pos (mem_ball_zero_iff.mp hw.2)).symm

section SurfaceHarmonic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Harmonic in every chart on `U`. -/
def SurfaceHarmonicOn (u : S → ℝ) (U : Set S) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S, HarmonicOnNhd (u ∘ e.symm) (e.symm ⁻¹' U ∩ e.target)

/-- Continuous and subharmonic in every chart on `U`. -/
def SurfaceSubharmonicOn (u : S → ℝ) (U : Set S) : Prop :=
  ContinuousOn u U ∧
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
      TauCeti.SubharmonicOn (u ∘ e.symm) (e.symm ⁻¹' U ∩ e.target)

lemma SurfaceHarmonicOn.mono {u : S → ℝ} {U V : Set S} (hu : SurfaceHarmonicOn u U) (hVU : V ⊆ U) :
    SurfaceHarmonicOn u V :=
  fun e he ↦ (hu e he).mono (inter_subset_inter_left _ (preimage_mono hVU))

lemma SurfaceSubharmonicOn.mono {u : S → ℝ} {U V : Set S} (hu : SurfaceSubharmonicOn u U)
    (hVU : V ⊆ U) : SurfaceSubharmonicOn u V :=
  ⟨hu.1.mono hVU, fun e he ↦ (hu.2 e he).mono (inter_subset_inter_left _ (preimage_mono hVU))⟩

lemma surfaceHarmonicOn_const (c : ℝ) (U : Set S) : SurfaceHarmonicOn (fun _ : S ↦ c) U :=
  fun _ _ ↦ harmonicOnNhd_const c

lemma SurfaceHarmonicOn.add {u v : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) (hv : SurfaceHarmonicOn v U) : SurfaceHarmonicOn (u + v) U :=
  fun e he ↦ (hu e he).add (hv e he)

lemma SurfaceHarmonicOn.sub {u v : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) (hv : SurfaceHarmonicOn v U) : SurfaceHarmonicOn (u - v) U :=
  fun e he ↦ (hu e he).sub (hv e he)

lemma SurfaceHarmonicOn.neg {u : S → ℝ} {U : Set S} (hu : SurfaceHarmonicOn u U) :
    SurfaceHarmonicOn (-u) U :=
  fun e he ↦ (hu e he).neg

lemma SurfaceHarmonicOn.const_smul {u : S → ℝ} {U : Set S} (hu : SurfaceHarmonicOn u U) (c : ℝ) :
    SurfaceHarmonicOn (c • u) U :=
  fun e he ↦ (hu e he).const_smul (c := c)

lemma SurfaceSubharmonicOn.const_smul {u : S → ℝ} {U : Set S}
    (hu : SurfaceSubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    SurfaceSubharmonicOn (c • u) U :=
  ⟨hu.1.const_smul c, fun e he ↦ (hu.2 e he).const_smul hc⟩

lemma SurfaceHarmonicOn.congr {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceHarmonicOn u U) (huv : EqOn v u U) : SurfaceHarmonicOn v U :=
  fun e he z hz ↦ (harmonicAt_congr_nhds <|
    eventually_of_mem ((isOpen_symm_preimage e hU).mem_nhds hz) fun _ hw ↦ huv hw.1).2
    (hu e he z hz)

lemma SurfaceSubharmonicOn.congr {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (huv : EqOn v u U) : SurfaceSubharmonicOn v U :=
  ⟨hu.1.congr huv, fun e he ↦ (hu.2 e he).congr (isOpen_symm_preimage e hU) fun _ hw ↦ huv hw.1⟩

lemma SurfaceSubharmonicOn.sup {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hv : SurfaceSubharmonicOn v U) :
    SurfaceSubharmonicOn (u ⊔ v) U :=
  ⟨hu.1.sup hv.1, fun e he ↦ (hu.2 e he).sup (hv.2 e he) (isOpen_symm_preimage e hU)⟩

theorem surfaceHarmonicOn_of_locally {u : S → ℝ} {U : Set S}
    (hloc : ∀ x ∈ U, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
      x ∈ e.source ∧ HarmonicAt (u ∘ e.symm) (e x)) :
    SurfaceHarmonicOn u U := fun e he z hz ↦
  let ⟨e', he', hx', hh'⟩ := hloc (e.symm z) hz.1
  (harmonicAt_congr_nhds (f₂ := (u ∘ e'.symm) ∘ (e' ∘ e.symm)) <|
    eventually_of_mem ((e.symm.trans e').open_source.mem_nhds ⟨hz.2, hx'⟩) fun w hw ↦ by
      simp only [comp_apply, e'.left_inv (show e.symm w ∈ e'.source from hw.2)]).2 <|
    harmonicAt_comp_analyticAt hh' <| by
      simpa [e.right_inv hz.2] using TauCeti.analyticAt_symm_trans he he' (e.map_target hz.2) hx'

theorem surfaceSubharmonicOn_of_locally {u : S → ℝ} {U : Set S}
    (hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S,
        V ⊆ e.source ∧ TauCeti.SubharmonicOn (u ∘ e.symm) (e '' V)) :
    SurfaceSubharmonicOn u U :=
  ⟨continuousOn_of_locally_continuousOn fun x hx ↦
    let ⟨V, hVo, hxV, _, e, _, hVe, hsub⟩ := hloc x hx
    ⟨V, hVo, hxV, (hsub.continuousOn.comp (e.continuousOn.mono (inter_subset_right.trans hVe))
      fun y hy ↦ ⟨y, hy.2, rfl⟩).congr fun _ hy ↦ by simp [e.left_inv (hVe hy.2)]⟩,
  fun e he ↦ TauCeti.subharmonicOn_of_locally_subharmonicOn fun z hz ↦ by
    obtain ⟨V, hVo, hxV, _, e', he', hVe', hsub'⟩ := hloc (e.symm z) hz.1
    let W := e.symm ⁻¹' V ∩ e.target
    have hWo := isOpen_symm_preimage e hVo
    exact ⟨W, hWo, ⟨hxV, hz.2⟩, ((subharmonicOn_comp_biholomorph
      (TauCeti.differentiableOn_symm_trans he he') hWo (fun _ hw ↦ ⟨hw.2, hVe' hw.1⟩)
      (show MapsTo (e.symm.trans e') W (e' '' V) from fun w hw ↦ ⟨e.symm w, hw.1, rfl⟩)
      hsub').congr hWo fun _ hw ↦ by
        simp only [comp_apply, OpenPartialHomeomorph.trans_apply,
          e'.left_inv (hVe' hw.1)]).mono inter_subset_right⟩⟩

variable [IsManifold 𝓘(ℂ) 1 S]

lemma SurfaceHarmonicOn.continuousOn {u : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) : ContinuousOn u U :=
  continuousOn_of_locally_continuousOn fun x _ ↦
    let c := chartAt ℂ x
    ⟨c.source, c.open_source, mem_chart_source ℂ x,
      ((hu c (IsManifold.chart_mem_maximalAtlas x)).continuousOn.comp
        (c.continuousOn.mono inter_subset_right) fun _ hy ↦
          ⟨by simpa [c.left_inv hy.2] using hy.1, c.map_source hy.2⟩).congr
        fun _ hy ↦ by simp [c.left_inv hy.2]⟩

lemma SurfaceHarmonicOn.subharmonicOn {u : S → ℝ} {U : Set S}
    (hu : SurfaceHarmonicOn u U) : SurfaceSubharmonicOn u U :=
  ⟨hu.continuousOn, fun e he ↦ (hu e he).subharmonicOn⟩

lemma SurfaceSubharmonicOn.sub_harmonicOn {u h : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hh : SurfaceHarmonicOn h U) :
    SurfaceSubharmonicOn (u - h) U :=
  ⟨hu.1.sub hh.continuousOn, fun e he ↦
    (hu.2 e he).sub_harmonicOnNhd (hh e he) (isOpen_symm_preimage e hU)⟩

theorem surfaceSubharmonicOn_of_open_cover {u : S → ℝ} {U : Set S}
    (hcov : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SurfaceSubharmonicOn u V) :
    SurfaceSubharmonicOn u U := surfaceSubharmonicOn_of_locally fun x hx ↦
  let ⟨V, hVo, hxV, hVU, hsub⟩ := hcov x hx
  let c := chartAt ℂ x
  ⟨V ∩ c.source, hVo.inter c.open_source, ⟨hxV, mem_chart_source ℂ x⟩,
    inter_subset_left.trans hVU, c, IsManifold.chart_mem_maximalAtlas x, inter_subset_right,
    (hsub.2 c (IsManifold.chart_mem_maximalAtlas x)).mono fun _ ⟨_, ⟨h1, h2⟩, h3⟩ ↦
      h3 ▸ ⟨by simpa [c.left_inv h2] using h1, c.map_source h2⟩⟩

theorem surfaceHarmonicOn_of_open_cover {u : S → ℝ} {U : Set S}
    (hcov : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SurfaceHarmonicOn u V) :
    SurfaceHarmonicOn u U := surfaceHarmonicOn_of_locally fun x hx ↦
  let ⟨_, _, hxV, _, hh⟩ := hcov x hx
  let c := chartAt ℂ x
  ⟨c, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x,
    hh c (IsManifold.chart_mem_maximalAtlas x) (c x)
      ⟨by simpa [c.left_inv (mem_chart_source ℂ x)] using hxV,
        c.map_source (mem_chart_source ℂ x)⟩⟩

theorem surfaceSubharmonicOn_norm_of_mdifferentiableOn {f : S → ℂ} {U : Set S} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    SurfaceSubharmonicOn (fun x ↦ ‖f x‖) U := surfaceSubharmonicOn_of_locally fun x hx ↦
  let c := chartAt ℂ x
  have hopen := c.isOpen_image_of_subset_source (hU.inter c.open_source) inter_subset_right
  ⟨U ∩ c.source, hU.inter c.open_source, ⟨hx, mem_chart_source ℂ x⟩, inter_subset_left, c,
    IsManifold.chart_mem_maximalAtlas x, inter_subset_right,
    subharmonicOn_norm_of_analyticOnNhd hopen <| DifferentiableOn.analyticOnNhd
      (fun _ ⟨y, ⟨hyU, hyc⟩, h⟩ ↦ h ▸ (mdifferentiableAt_iff_differentiableAt.mp
        (((by rw [c.left_inv hyc]; exact (hf y hyU).mdifferentiableAt (hU.mem_nhds hyU) :
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (c.symm (c y)))).comp (c y)
          (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x)
            (c.map_source hyc)))).differentiableWithinAt) hopen⟩

theorem SurfaceSubharmonicOn.eqOn_const_of_isMaxOn {u : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : SurfaceSubharmonicOn u U)
    {x₀ : S} (hx₀ : x₀ ∈ U) (hmax : ∀ x ∈ U, u x ≤ u x₀) :
    ∀ x ∈ U, u x = u x₀ := by
  have hEo : IsOpen {x ∈ U | u x = u x₀} := isOpen_iff_mem_nhds.mpr fun y ⟨hyU, hyM⟩ ↦ by
    obtain ⟨d, hdU⟩ := exists_coordDisc y (hU.mem_nhds hyU)
    refine mem_of_superset ((d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos))
      fun x hx ↦ ⟨(d.disc_subset_closedDisc 1).trans ((d.closedDisc_mono one_le_two).trans hdU) hx,
        ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ hyM
    · have ⟨hxs, hρ1⟩ := (d.mem_disc_iff one_le_two).mp hx
      let z := d.chart x
      have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ hxy ((d.chart_eq_zero_iff hxs).mp h)
      have hcb : closedBall (0 : ℂ) ‖z‖ ⊆ d.chart.symm ⁻¹' U ∩ d.chart.target := fun w hw ↦
        let hw2 := closedBall_subset_closedBall (by linarith) hw
        ⟨hdU ⟨w, hw2, rfl⟩, d.closedBall_two_subset hw2⟩
      have hvc := (hu.2 d.chart d.mem_atlas).continuousOn.mono hcb
      have ⟨hH, hHc⟩ := poisson_ball hρ0 hvc
      set H := poissonExt (u ∘ d.chart.symm) ‖z‖
      have hHv : ∀ w ∈ sphere (0 : ℂ) ‖z‖, H w = (u ∘ d.chart.symm) w :=
        fun _ hw ↦ if_neg (mem_sphere_zero_iff_norm.mp hw).not_lt
      have hHle : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, H w ≤ u x₀ :=
        hH.subharmonicOn.le_of_le_sphere hHc (harmonicOnNhd_const _) continuousOn_const
          fun w hw ↦ hHv w hw ▸ hmax _ (hcb (sphere_subset_closedBall hw)).1
      have hH0 : H 0 = u x₀ := (hHle 0 (mem_closedBall_self hρ0.le)).antisymm <| by
        simpa [hyM] using ((hu.2 d.chart d.mem_atlas).mono
          (ball_subset_closedBall.trans hcb)).le_of_le_sphere hvc hH hHc
          (fun _ hw ↦ (hHv _ hw).ge) 0 (mem_closedBall_self hρ0.le)
      have hHconst := (TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball
        (mem_ball_self hρ0) isPreconnected_ball hH fun w hw ↦
          (hHle w (ball_subset_closedBall hw)).trans_eq hH0.symm).of_subset_closure hHc
        continuousOn_const ball_subset_closedBall (closure_ball (0 : ℂ) hρ0.ne').ge
      simpa [H, poissonExt, z, d.chart.left_inv hxs, hH0] using
        hHconst (mem_closedBall_zero_iff.mpr le_rfl)
  exact (isPreconnected_iff_subset_of_disjoint.mp hUc {x ∈ U | u x = u x₀} {x ∈ U | u x < u x₀}
    hEo (hu.1.isOpen_inter_preimage hU isOpen_Iio)
    (fun x hx ↦ (hmax x hx).eq_or_lt.imp (And.intro hx) (And.intro hx))
    (eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨_, h1⟩, _, h2⟩ ↦ h2.ne h1)).elim
    (fun h x hx ↦ (h hx).2) fun h ↦ absurd (h hx₀).2 (lt_irrefl _)

theorem SurfaceHarmonicOn.eqOn_const_of_isMinOn {u : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hu : SurfaceHarmonicOn u U)
    {x₀ : S} (hx₀ : x₀ ∈ U) (hmin : ∀ x ∈ U, u x₀ ≤ u x) :
    ∀ x ∈ U, u x = u x₀ :=
  fun x hx ↦ neg_inj.mp <| hu.neg.subharmonicOn.eqOn_const_of_isMaxOn hU hUc hx₀
    (fun y hy ↦ neg_le_neg (hmin y hy)) x hx

/-- Harmonic lift of `v` on `d.disc 1`. -/
def discLift {p : S} (d : CoordDisc S p) (v : S → ℝ) (x : S) : ℝ :=
  @dite _ (x ∈ d.disc 1) (Classical.propDecidable _)
    (fun _ ↦ TauCeti.planarPoissonIntegral (v ∘ d.chart.symm) 0 1 (d.chart x))
    (fun _ ↦ v x)

lemma discLift_eq_of_mem {p : S} (d : CoordDisc S p) (v : S → ℝ) {x : S} (hx : x ∈ d.disc 1) :
    discLift d v x = TauCeti.planarPoissonIntegral (v ∘ d.chart.symm) 0 1 (d.chart x) :=
  dif_pos hx

lemma discLift_eq_of_notMem {p : S} (d : CoordDisc S p) (v : S → ℝ) {x : S} (hx : x ∉ d.disc 1) :
    discLift d v x = v x :=
  dif_neg hx

private lemma continuousOn_sphere_comp {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    ContinuousOn (v ∘ d.chart.symm) (sphere (0 : ℂ) |(1 : ℝ)|) := by
  rw [abs_one]
  exact hv.comp (d.chart.continuousOn_symm.mono
    (sphere_subset_closedBall.trans (d.closedBall_subset_target one_le_two)))
    fun z hz ↦ ⟨z, hz, rfl⟩

private lemma discLift_harmonicOn_ball {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    HarmonicOnNhd (discLift d v ∘ d.chart.symm) (ball (0 : ℂ) 1) := fun z hz ↦
  (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
    simp only [comp_apply, discLift_eq_of_mem d v ⟨w, hw, rfl⟩,
      d.chart.right_inv (d.ball_subset_target one_le_two hw)]).2 <|
    TauCeti.harmonicOnNhd_planarPoissonIntegral (continuousOn_sphere_comp d hv).circleIntegrable'
      z hz

lemma discLift_harmonicOn {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : ContinuousOn v (d.circle 1)) :
    SurfaceHarmonicOn (discLift d v) (d.disc 1) :=
  surfaceHarmonicOn_of_locally fun _ hx ↦
    ⟨d.chart, d.mem_atlas, d.disc_subset_source one_le_two hx,
      discLift_harmonicOn_ball d hv _
        (mem_ball_zero_iff.mpr ((d.mem_disc_iff one_le_two).mp hx).2)⟩

lemma continuousOn_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ} {U : Set S}
    (hv : ContinuousOn v U) (hsub : d.closedDisc 1 ⊆ U) :
    ContinuousOn (discLift d v) U := by
  have hP := (poisson_ball one_pos <| hv.comp
    (d.chart.continuousOn_symm.mono (d.closedBall_subset_target one_le_two))
    fun z hz ↦ hsub ⟨z, hz, rfl⟩).2
  refine (@ContinuousOn.if _ _ _ _ _ _ _ (fun x ↦ x ∈ d.disc 1) (fun _ ↦ Classical.propDecidable _)
    (fun x hx ↦ ?_)
    ((hP.comp (d.chart.continuousOn.mono (d.closedDisc_subset_source one_le_two)) fun _ hx ↦
      mem_closedBall_zero_iff.mpr ((d.mem_closedDisc_iff one_le_two).mp hx).2).mono <| by
      simpa only [ofPred_mem_eq, d.closure_disc one_pos one_le_two] using inter_subset_right)
    (hv.mono inter_subset_left)).congr fun x _ ↦ by
      by_cases h : x ∈ d.disc 1
      · simp [discLift_eq_of_mem d v h, h, poissonExt, ((d.mem_disc_iff one_le_two).mp h).2]
      · simp [discLift_eq_of_notMem d v h, h]
  have ⟨hxs, hxn⟩ := (d.mem_circle_iff one_le_two).mp (d.frontier_disc one_pos one_le_two ▸ hx.2)
  simp [poissonExt, hxn, d.chart.left_inv hxs]

lemma le_discLift {p : S} (d : CoordDisc S p) {v : S → ℝ} {U : Set S}
    (hv : SurfaceSubharmonicOn v U) (hsub : d.closedDisc 1 ⊆ U) (x : S) :
    v x ≤ discLift d v x := by
  by_cases hx : x ∈ d.disc 1
  · have hcb : closedBall (0 : ℂ) 1 ⊆ d.chart.symm ⁻¹' U ∩ d.chart.target := fun z hz ↦
      ⟨hsub ⟨z, hz, rfl⟩, d.closedBall_subset_target one_le_two hz⟩
    have ⟨hxs, hxn⟩ := (d.mem_disc_iff one_le_two).mp hx
    have hvc := (hv.2 d.chart d.mem_atlas).continuousOn.mono hcb
    have ⟨hH, hHc⟩ := poisson_ball one_pos hvc
    simpa [discLift_eq_of_mem d v hx, poissonExt, hxn, d.chart.left_inv hxs] using
      ((hv.2 d.chart d.mem_atlas).mono (ball_subset_closedBall.trans hcb)).le_of_le_sphere
        hvc hH hHc (fun _ hz ↦ by simp [poissonExt, (mem_sphere_zero_iff_norm.mp hz).not_lt])
        (d.chart x) (ball_subset_closedBall (mem_ball_zero_iff.mpr hxn))
  · rw [discLift_eq_of_notMem d v hx]

lemma discLift_mono {p : S} (d : CoordDisc S p) {u v : S → ℝ}
    (hu : ContinuousOn u (d.circle 1)) (hv : ContinuousOn v (d.circle 1))
    (huv : ∀ x, u x ≤ v x) (x : S) : discLift d u x ≤ discLift d v x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d u hx, discLift_eq_of_mem d v hx]
    exact TauCeti.planarPoissonIntegral_mono (continuousOn_sphere_comp d hu).circleIntegrable'
      (continuousOn_sphere_comp d hv).circleIntegrable'
      (by rw [abs_one, mem_ball_zero_iff]; exact ((d.mem_disc_iff one_le_two).mp hx).2)
      fun _ _ ↦ huv _
  · rw [discLift_eq_of_notMem d u hx, discLift_eq_of_notMem d v hx]; exact huv x

lemma surfaceSubharmonicOn_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ}
    {U : Set S} (hU : IsOpen U) (hv : SurfaceSubharmonicOn v U) (hsub : d.closedDisc 1 ⊆ U) :
    SurfaceSubharmonicOn (discLift d v) U :=
  have hcont := continuousOn_discLift d hv.1 hsub
  ⟨hcont, fun e he ↦
    have hce : ContinuousOn (discLift d v ∘ e.symm) (e.symm ⁻¹' U ∩ e.target) :=
      hcont.comp (e.continuousOn_symm.mono inter_subset_right) fun _ hz ↦ hz.1
    ⟨hce, fun z hz ↦ by
      by_cases hzD : e.symm z ∈ d.disc 1
      · exact ((discLift_harmonicOn d (hv.1.mono ((d.circle_subset_closedDisc 1).trans hsub))
          e he).subharmonicOn).frequently_le_circleAverage z ⟨hzD, hz.2⟩
      · exact (hv.2 e he).frequently_le_circleAverage_of_le (isOpen_symm_preimage e hU) hce
          (fun w _ ↦ le_discLift d hv hsub (e.symm w)) hz (discLift_eq_of_notMem d v hzD)⟩⟩

/-- Supremum of a Perron family. -/
def perronSup (ℱ : Set (S → ℝ)) (x : S) : ℝ :=
  sSup ((fun v ↦ v x) '' ℱ)

theorem perron_dichotomy {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U)
    {ℱ : Set (S → ℝ)} (hne : ℱ.Nonempty)
    (hsub : ∀ v ∈ ℱ, SurfaceSubharmonicOn v U)
    (hsup : ∀ v ∈ ℱ, ∀ w ∈ ℱ, v ⊔ w ∈ ℱ)
    (hlift : ∀ v ∈ ℱ, ∀ (p : S) (d : CoordDisc S p), d.closedDisc 1 ⊆ U → discLift d v ∈ ℱ) :
    ((∀ x ∈ U, BddAbove ((fun v ↦ v x) '' ℱ)) ∧ SurfaceHarmonicOn (perronSup ℱ) U) ∨
      (∀ x ∈ U, ¬ BddAbove ((fun v ↦ v x) '' ℱ)) := by
  let P (x : S) := BddAbove ((fun v ↦ v x) '' ℱ)
  have hps {v : ℕ → S → ℝ} (hv : ∀ n, v n ∈ ℱ) (n : ℕ) : partialSups v n ∈ ℱ :=
    (partialSups_apply v n) ▸ Finset.sup'_induction _ _ hsup fun i _ ↦ hv i
  have hc {p : S} {d : CoordDisc S p} (hdU : d.closedDisc 1 ⊆ U) {f} (hf : f ∈ ℱ) :=
    (hsub f hf).1.mono ((d.circle_subset_closedDisc 1).trans hdU)
  have hlift_seq {p : S} {d : CoordDisc S p} (hdU : d.closedDisc 1 ⊆ U) {w : ℕ → S → ℝ}
      (hw : ∀ n, w n ∈ ℱ) (hm : Monotone w) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
      (hb : P (d.chart.symm z₀)) :
      (∀ z ∈ ball (0 : ℂ) 1, BddAbove (range fun n ↦ discLift d (w n) (d.chart.symm z))) ∧
      HarmonicOnNhd (fun z ↦ ⨆ n, discLift d (w n) (d.chart.symm z)) (ball (0 : ℂ) 1) :=
    let hF n := discLift_harmonicOn_ball d (hc hdU (hw n))
    let hM _ _ _ _ h := discLift_mono d (hc hdU (hw _)) (hc hdU (hw _)) (fun y ↦ hm h y) _
    let ⟨M, hM'⟩ := hb
    let hB : BddAbove (range fun n ↦ discLift d (w n) (d.chart.symm z₀)) :=
      ⟨M, forall_mem_range.mpr fun n ↦ hM' ⟨_, hlift _ (hw n) p d hdU, rfl⟩⟩
    ⟨fun _ hz ↦ ((TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone isOpen_ball
        isPreconnected_ball hF hM hz₀ hB).tendsto_at hz).bddAbove_range,
      TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball isPreconnected_ball hF hM hz₀ hB⟩
  have hdisc_bdd {p : S} (d : CoordDisc S p) (hdU : d.closedDisc 1 ⊆ U) {z₁ z₂ : ℂ}
      (h₁ : z₁ ∈ ball (0 : ℂ) 1) (h₂ : z₂ ∈ ball (0 : ℂ) 1)
      (hb : P (d.chart.symm z₁)) : P (d.chart.symm z₂) := by
    by_contra hnot
    choose v hv hvn using show ∀ n : ℕ, ∃ v ∈ ℱ, (n : ℝ) ≤ v (d.chart.symm z₂) from fun n ↦
      let ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := not_bddAbove_iff.mp hnot n; ⟨v, hv, hlt.le⟩
    obtain ⟨M, hM⟩ := (hlift_seq hdU (hps hv) (partialSups v).monotone h₁ hb).1 _ h₂
    obtain ⟨n, hn⟩ := exists_nat_gt M
    exact hn.not_ge <| (hvn n).trans ((le_partialSups v n _).trans
      ((le_discLift d (hsub _ (hps hv n)) hdU _).trans (hM ⟨n, rfl⟩)))
  have hopen {Q : S → Prop} (hQ : ∀ (p : S) (d : CoordDisc S p), d.closedDisc 1 ⊆ U → Q p →
      ∀ z ∈ ball (0 : ℂ) 1, Q (d.chart.symm z)) : IsOpen {x ∈ U | Q x} :=
    isOpen_iff_mem_nhds.mpr fun x ⟨hxU, hxQ⟩ ↦ by
      obtain ⟨d, hdU⟩ := exists_coordDisc x (hU.mem_nhds hxU)
      have hd1 := (d.closedDisc_mono one_le_two).trans hdU
      exact mem_of_superset ((d.isOpen_disc one_le_two).mem_nhds (d.center_mem_disc one_pos))
        fun _ ⟨z, hz, h⟩ ↦ h ▸ ⟨(d.disc_subset_closedDisc 1).trans hd1 ⟨z, hz, rfl⟩,
          hQ x d hd1 hxQ z hz⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases isPreconnected_iff_subset_of_disjoint.mp hUc {x ∈ U | P x} {x ∈ U | ¬ P x}
      (hopen fun _ d hd1 hp _ hz ↦ hdisc_bdd d hd1 h0 hz (by simpa using hp))
      (hopen fun _ d hd1 hp _ hz hbz ↦ hp (by simpa using hdisc_bdd d hd1 hz h0 hbz))
      (fun x hx ↦ (em (P x)).imp (And.intro hx) (And.intro hx))
      (eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨_, h1⟩, _, h2⟩ ↦ h2 h1) with h1 | h2
  · refine .inl ⟨fun x hx ↦ (h1 hx).2, surfaceHarmonicOn_of_locally fun p hp ↦ ?_⟩
    obtain ⟨d, hdU⟩ := exists_coordDisc p (hU.mem_nhds hp)
    have hd1 := (d.closedDisc_mono one_le_two).trans hdU
    obtain ⟨s, -, hs_tend, hs_mem⟩ := exists_seq_tendsto_sSup (hne.image fun v ↦ v p) (h1 hp).2
    choose v hv hvp using hs_mem
    let w := partialSups v
    have hw := hps hv
    let W (z : ℂ) : ℝ := ⨆ n, discLift d (w n) (d.chart.symm z)
    have ⟨hW_t, hW_h⟩ := hlift_seq hd1 hw w.monotone h0 (by simpa using (h1 hp).2)
    have hle_p {u : ℕ → S → ℝ} (hu : ∀ n, u n ∈ ℱ) {z} (hz : z ∈ ball (0 : ℂ) 1) :
        (⨆ n, discLift d (u n) (d.chart.symm z)) ≤ perronSup ℱ (d.chart.symm z) :=
      ciSup_le fun n ↦ le_csSup (h1 ((d.disc_subset_closedDisc 1).trans hd1 ⟨z, hz, rfl⟩)).2
        ⟨_, hlift _ (hu n) p d hd1, rfl⟩
    have hW0 : W 0 = perronSup ℱ p :=
      le_antisymm (by simpa [W] using hle_p hw h0) <|
        le_of_tendsto' hs_tend fun n ↦ (hvp n).symm ▸ (le_partialSups v n p).trans
          ((le_discLift d (hsub _ (hw n)) hd1 p).trans <| by simpa [W] using le_ciSup (hW_t _ h0) n)
    have hW_eq : ∀ z ∈ ball (0 : ℂ) 1, perronSup ℱ (d.chart.symm z) = W z := fun z hz ↦ by
      refine le_antisymm (csSup_le (hne.image _) ?_) (hle_p hw hz)
      rintro _ ⟨v', hv', rfl⟩
      let w' n := w n ⊔ v'
      have hw' n : w' n ∈ ℱ := hsup _ (hw n) _ hv'
      let W' (y : ℂ) : ℝ := ⨆ n, discLift d (w' n) (d.chart.symm y)
      have ⟨hW'_t, hW'_h⟩ := hlift_seq hd1 hw'
        (fun _ _ h q ↦ sup_le_sup_right (w.monotone h q) _) h0 (by simpa using (h1 hp).2)
      have hWW' {y} (hy : y ∈ ball (0 : ℂ) 1) : W y ≤ W' y :=
        ciSup_mono (hW'_t _ hy) fun n ↦
          discLift_mono d (hc hd1 (hw n)) (hc hd1 (hw' n)) (fun _ ↦ le_sup_left) _
      have hW0eq : W 0 = W' 0 := (hWW' h0).antisymm (hW0.symm ▸ by simpa [W'] using hle_p hw' h0)
      have heq0 : W z = W' z := by
        have h := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball h0
          isPreconnected_ball (hW_h.sub hW'_h) (fun y hy ↦ by
            change W y - W' y ≤ W 0 - W' 0; linarith [hWW' hy, hW0eq]) hz
        change W z - W' z = W 0 - W' 0 at h; linarith
      exact ((le_sup_right.trans (le_discLift d (hsub _ (hw' 0)) hd1 _)).trans
        (le_ciSup (hW'_t _ hz) 0)).trans_eq heq0.symm
    refine ⟨d.chart, d.mem_atlas, d.mem_source, ?_⟩
    rw [d.map_center]
    exact (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds h0) hW_eq).2 (hW_h 0 h0)
  · exact .inr fun x hx ↦ (h2 hx).2

end SurfaceHarmonic

end Complex.Uniformization

end

noncomputable section

namespace OMA.S_mo_116040.SphereCoordinates

open Set Function OnePoint
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := chartedSpace

local instance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := isManifold

theorem chart_mem_maximalAtlas (b : Bool) :
    chart b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  IsManifold.subset_maximalAtlas (mem_range_self b)

theorem contMDiff_chart_symm (b : Bool) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (chart b).symm := by
  rw [← contMDiffOn_univ, ← chart_target b]
  exact contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b)

theorem mdifferentiableAt_iff_of_ne_infty {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {f : M → OnePoint ℂ} {x : M} (hx : f x ≠ OnePoint.infty) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x ↔
      ContinuousAt f x ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart ∘ f) x := by
  have hs : f x ∈ (chart false).source := hx
  constructor
  · intro hf
    exact ⟨hf.continuousAt, ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas false) hs)
      |>.mdifferentiableAt (by simp)).comp x hf⟩
  · rintro ⟨hc, hf⟩
    refine ((((contMDiff_chart_symm false _).mdifferentiableAt (by simp)).comp x hf)
      |>.congr_of_eventuallyEq) ?_
    filter_upwards [hc.eventually_mem ((chart false).open_source.mem_nhds hs)] with y hy
    exact (chart false).left_inv hy |>.symm

theorem mdifferentiableAt_coe_comp_iff {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {f : M → ℂ} {x : M} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ (f y : OnePoint ℂ)) x ↔
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  constructor
  · exact fun hf ↦ ((mdifferentiableAt_iff_of_ne_infty
      (f := fun y : M ↦ (f y : OnePoint ℂ)) (x := x) (coe_ne_infty (f x))).mp hf).2
  · exact fun hf ↦ ((contMDiff_chart_symm false (f x)).mdifferentiableAt (by simp)).comp x hf

end OMA.S_mo_116040.SphereCoordinates

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open OMA.S_mo_116040
open scoped Manifold

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/Monodromy.lean#L26
section Cocycle

private def CocycleSpace {S G : Type*} (_U : S → Set S) (_τ : S → S → S → G) : Type _ := S × G

variable {S G : Type*} [TopologicalSpace S] [Group G] {U : S → Set S} {τ : S → S → S → G}

private def cocProj (e : CocycleSpace U τ) : S := Prod.fst (α := S) (β := G) e

private def cocFiber (e : CocycleSpace U τ) : G := Prod.snd (α := S) (β := G) e

private def cocSheet (U : S → Set S) (τ : S → S → S → G) (x : S) (h : G) (z : S) :
    CocycleSpace U τ := ((z, h * (τ x z z)⁻¹) : S × G)

private instance : TopologicalSpace (CocycleSpace U τ) :=
  TopologicalSpace.generateFrom
    {T | ∃ (x : S) (h : G) (W : Set S), IsOpen W ∧ W ⊆ U x ∧ T = cocSheet U τ x h '' W}

end Cocycle

theorem exists_global_section_of_local_action
    {S G Y : Type*} [TopologicalSpace S] [LocallyPathConnectedSpace S] [SimplyConnectedSpace S]
    [Group G] (act : G → Y → Y)
    (mul_act : ∀ g₁ g₂ y, act (g₁ * g₂) y = act g₁ (act g₂ y))
    (U : S → Set S) (hUo : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (s : S → S → Y)
    (hfaith : ∀ x z, z ∈ U x → ∀ g₁ g₂ : G,
      (∀ᶠ w in 𝓝 z, act g₁ (s x w) = act g₂ (s x w)) → g₁ = g₂)
    (hcompat : ∀ x y z, z ∈ U x ∩ U y → ∃ g : G, ∀ᶠ w in 𝓝 z, act g (s x w) = s y w) :
    ∃ F : S → Y, ∀ x : S, ∃ g : G, ∀ᶠ z in 𝓝 x, F z = act g (s x z) := by
  classical
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let τ : S → S → S → G := fun x y z ↦
    if h : z ∈ U x ∩ U y then (hcompat x y z h).choose else 1
  have hτ : ∀ x y z, z ∈ U x ∩ U y → ∀ᶠ w in 𝓝 z, act (τ x y z) (s x w) = s y w :=
    fun x y z hz ↦ by simp only [τ, dif_pos hz]; exact (hcompat x y z hz).choose_spec
  have hloc : ∀ x y z, z ∈ U x ∩ U y → ∀ᶠ w in 𝓝 z, τ x y w = τ x y z := fun x y z hz ↦ by
    filter_upwards [((hUo x).inter (hUo y)).mem_nhds hz, (hτ x y z hz).eventually_nhds] with
      w hw hev
    exact hfaith x w hw.1 _ _ ((hτ x y w hw).and hev |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.symm)
  have hcoc : ∀ x y w z, z ∈ U x → z ∈ U y → z ∈ U w → τ y w z * τ x y z = τ x w z :=
    fun x y w z hx hy hw ↦ hfaith x z hx _ _ <| by
      filter_upwards [hτ x y z ⟨hx, hy⟩, hτ y w z ⟨hy, hw⟩, hτ x w z ⟨hx, hw⟩] with v h1 h2 h3
      rw [mul_act, h1, h2, h3]
  have hopen_sh : ∀ {x h W}, IsOpen W → W ⊆ U x → IsOpen (cocSheet U τ x h '' W) :=
    fun hW hWU ↦ TopologicalSpace.GenerateOpen.basic _ ⟨_, _, _, hW, hWU, rfl⟩
  have hcov : IsCoveringMap (cocProj (U := U) (τ := τ)) := by
    have : Nonempty (S → CocycleSpace U τ) := ⟨fun z ↦ (z, 1)⟩
    refine IsCoveringMap.mk _ _ (fun x ↦ (hUo x).trivializationDiscrete
      (fun i ↦ cocSheet U τ x i '' U x) (U x) (fun i W hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩)
      (fun _ ↦ InjOn.image_of_comp (injOn_id _)) (fun _ _ hy ↦ ⟨_, mem_image_of_mem _ hy, rfl⟩)
      (fun i j hij ↦ ?_) ?_) hxU
    · suffices cocProj ⁻¹' W ∩ cocSheet U τ x i '' U x = cocSheet U τ x i '' W by
        rw [this]; exact hopen_sh hW hWU
      ext e
      exact ⟨by rintro ⟨he, z, _, rfl⟩; exact ⟨z, he, rfl⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨hz, z, hWU hz, rfl⟩⟩
    · have hcont : ContinuousOn (cocSheet U τ x i) (U x) := fun z hz ↦
        ContinuousAt.continuousWithinAt <| TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr <| by
          rintro _ ⟨y, h₂, W₂, hW₂, hW₂U, rfl⟩ ⟨z', hzW, hzeq⟩
          rcases Prod.mk.inj hzeq with ⟨hzz, hfib⟩; subst z'
          have hh₂ : h₂ = i * (τ x y z)⁻¹ := mul_right_cancel (b := (τ y z z)⁻¹) <| by
            rw [hfib, ← hcoc x y z z hz (hW₂U hzW) (hxU z), mul_inv_rev, mul_assoc]
          filter_upwards [(hUo x).mem_nhds hz, hW₂.mem_nhds hzW, hloc x y z ⟨hz, hW₂U hzW⟩] with
            w hwU hwW hwτ
          refine ⟨w, hwW, Prod.ext rfl ?_⟩
          dsimp only [cocSheet]
          rw [hh₂, ← hcoc x y w w hwU (hW₂U hwW) (hxU w), mul_inv_rev, ← mul_assoc, hwτ]
      convert hcont.isOpen_inter_preimage (hUo x) hW using 1
      ext y; exact ⟨fun hy ↦ ⟨hWU hy, hy, mem_image_of_mem _ (hWU hy)⟩, fun h ↦ h.2.1⟩
    · refine disjoint_left.mpr fun _ ⟨y, _, h1⟩ ⟨z, _, h2⟩ ↦ ?_
      rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, hf⟩
      exact hij (mul_right_cancel hf)
    · intro e he
      exact mem_iUnion.mpr ⟨cocFiber e * τ x (cocProj e) (cocProj e),
        cocProj e, he, Prod.ext rfl (mul_inv_cancel_right (cocFiber e) _)⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id S) x₀ (cocSheet U τ x₀ 1 x₀) rfl
  have hproj : ∀ z, cocProj (σ z) = z := congrFun hσ
  refine ⟨fun z ↦ act (cocFiber (σ z)) (s z z), fun x ↦ ⟨cocFiber (σ x), ?_⟩⟩
  have hmem : σ x ∈ cocSheet U τ x (cocFiber (σ x)) '' U x :=
    ⟨x, hxU x, Prod.ext (hproj x).symm (by
      have hself : τ x x x = 1 :=
        mul_left_cancel (a := τ x x x) <| by simpa using hcoc x x x x (hxU x) (hxU x) (hxU x)
      simp [cocSheet, cocFiber, hself])⟩
  filter_upwards [(σ.continuous.continuousAt (x := x)).preimage_mem_nhds
    ((hopen_sh (hUo x) Subset.rfl).mem_nhds hmem)] with z ⟨z', hzU, heq⟩
  have hzz : z' = z := (congrArg cocProj heq).trans (hproj z); subst z'
  have hfib : cocFiber (σ z) = cocFiber (σ x) * (τ x z z)⁻¹ := (congrArg cocFiber heq).symm
  rw [hfib, ← (hτ x z z ⟨hzU, hxU z⟩).self_of_nhds, ← mul_act, inv_mul_cancel_right]

private lemma eqOn_const_of_re_eq_zero {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hφ : DifferentiableOn ℂ φ U) (hre : ∀ z ∈ U, (φ z).re = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : ∀ z ∈ U, φ z = φ z₀ := fun z hz ↦ by
  refine hU.is_const_of_fderiv_eq_zero hUc hφ (fun w hw ↦ ?_) hz hz₀
  have hd := ((hφ w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have h0 := (reCLM.hasFDerivAt.comp w (hd.hasFDerivAt.restrictScalars ℝ)).unique
    ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hw) hre))
  have hd0 : deriv φ w = 0 := Complex.ext
    (by simpa using congrArg (· (1 : ℂ)) h0) (by simpa using congrArg (· I) h0)
  rw [hd.hasFDerivAt.fderiv, hd0]; ext; simp

section SurfaceHelpers

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

private lemma disc1_sub_closed2 {p : S} (d : CoordDisc S p) : d.disc 1 ⊆ d.closedDisc 2 :=
  (d.disc_subset_closedDisc 1).trans (image_mono (closedBall_subset_closedBall (by norm_num)))

private lemma symm_chart {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart.symm (d.chart x) = x :=
  d.chart.left_inv (d.disc_subset_source (by norm_num) hx)

private lemma chart_mem_ball1 {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart x ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hx).2

private lemma chart_ne_zero {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) (hxp : x ≠ p) :
    d.chart x ≠ 0 :=
  fun h ↦ hxp ((d.chart_eq_zero_iff (d.disc_subset_source (by norm_num) hx)).mp h)

private lemma symm_ne_center {p : S} (d : CoordDisc S p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : d.chart.symm z ≠ p := fun h ↦ hz0 <| by
  have := congrArg d.chart h
  rwa [d.chart.right_inv (d.ball_subset_target (by norm_num) hz), d.map_center] at this

private lemma mdiffAt_comp_chart {p : S} (d : CoordDisc S p) {g : ℂ → ℂ} {x : S}
    (hx : x ∈ d.disc 1) (hg : DifferentiableAt ℂ g (d.chart x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ d.chart) x :=
  have hxs := d.disc_subset_source (by norm_num) hx
  (mdifferentiableAt_iff_differentiableAt.mpr hg).comp x
    (((contMDiffOn_of_mem_maximalAtlas d.mem_atlas x hxs).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt (d.chart.open_source.mem_nhds hxs))

private lemma diffAt_comp_symm {p : S} (d : CoordDisc S p) {f : S → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (d.chart.symm z)) :
    DifferentiableAt ℂ (f ∘ d.chart.symm) z :=
  have hzt := d.ball_subset_target (by norm_num) hz
  mdifferentiableAt_iff_differentiableAt.mp <| hf.comp z <|
    ((contMDiffOn_symm_of_mem_maximalAtlas d.mem_atlas z hzt).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt (d.chart.open_target.mem_nhds hzt)

private lemma exists_away_harm [T2Space S] {p : S} {u : S → ℝ}
    (hu : SurfaceHarmonicOn u {p}ᶜ) (x : S) (hxp : x ≠ p) :
    ∃ (dx : CoordDisc S x) (Hx : ℂ → ℂ), dx.closedDisc 2 ⊆ {p}ᶜ ∧
      AnalyticOnNhd ℂ Hx (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (Hx z).re = u (dx.chart.symm z) := by
  obtain ⟨dx, hdx⟩ := exists_coordDisc x (isOpen_ne.mem_nhds hxp)
  obtain ⟨Hx, h1, h2⟩ := ((hu dx.chart dx.mem_atlas).mono fun z hz ↦
    ⟨hdx (disc1_sub_closed2 dx ⟨z, hz, rfl⟩), dx.ball_subset_target (by norm_num) hz⟩
    : HarmonicOnNhd (u ∘ dx.chart.symm) (ball (0 : ℂ) 1)).exists_analyticOnNhd_ball_re_eq
  exact ⟨dx, Hx, hdx, h1, h2⟩

private def pCov [DecidableEq S] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (x : S) : Set S :=
  if h : x = p then d.disc 1 else (dx x h).disc 1

private lemma mem_pCov_self [DecidableEq S] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (x : S) : x ∈ pCov d dx x := by
  dsimp only [pCov]; split_ifs with h
  · exact h ▸ d.center_mem_disc one_pos
  · exact (dx x h).center_mem_disc one_pos

private lemma exists_global_section_cover [DecidableEq S] [T2Space S] [SimplyConnectedSpace S]
    {G Y : Type*} [Group G] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (hdx : ∀ x (h : x ≠ p), (dx x h).closedDisc 2 ⊆ {p}ᶜ)
    (act : G → Y → Y) (mul_act : ∀ g₁ g₂ y, act (g₁ * g₂) y = act g₁ (act g₂ y))
    (one_act : ∀ y, act 1 y = y) (s : S → S → Y)
    (hfaith : ∀ x w, w ∈ pCov d dx x → w ≠ p → ∀ g₁ g₂, act g₁ (s x w) = act g₂ (s x w) → g₁ = g₂)
    (hcompat : ∀ x y z (dz : CoordDisc S z), dz.disc 1 ⊆ (pCov d dx x ∩ pCov d dx y) \ {p} →
      ∃ g, ∀ w ∈ dz.disc 1, act g (s x w) = s y w) :
    ∃ F : S → Y, ∀ x, ∃ g, ∀ᶠ z in 𝓝 x, F z = act g (s x z) := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hUo : ∀ x, IsOpen (pCov d dx x) := fun x ↦ by
    dsimp only [pCov]; split_ifs <;> exact CoordDisc.isOpen_disc _ (by norm_num)
  refine exists_global_section_of_local_action act mul_act (pCov d dx) hUo
    (mem_pCov_self d dx) s (fun x z hz g₁ g₂ hev ↦ ?_) (fun x y z ⟨hzx, hzy⟩ ↦ ?_)
  · obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp (inter_mem hev ((hUo x).mem_nhds hz))
    obtain ⟨dz, hdz⟩ := exists_coordDisc z (hWo.mem_nhds hzW)
    by_cases hzp : z = p
    · subst z
      have hw := hdz (disc1_sub_closed2 dz ⟨1 / 2, by norm_num, rfl⟩)
      exact hfaith x _ (hW hw).2 (symm_ne_center dz (by norm_num) (by norm_num)) _ _ (hW hw).1
    · exact hfaith x z (hW hzW).2 hzp _ _ (hW hzW).1
  · by_cases hzp : z = p
    · subst z
      have hx : x = p := by_contra fun h ↦
        hdx x h (disc1_sub_closed2 _ (by simpa [pCov, h] using hzx)) rfl
      have hy : y = p := by_contra fun h ↦
        hdx y h (disc1_sub_closed2 _ (by simpa [pCov, h] using hzy)) rfl
      subst x y; exact ⟨1, Eventually.of_forall fun _ ↦ one_act _⟩
    · obtain ⟨dz, hdz⟩ := exists_coordDisc z
        ((((hUo x).inter (hUo y)).sdiff isClosed_singleton).mem_nhds ⟨⟨hzx, hzy⟩, hzp⟩)
      obtain ⟨g, hg⟩ := hcompat x y z dz ((disc1_sub_closed2 dz).trans hdz)
      exact ⟨g, eventually_of_mem ((dz.isOpen_disc (by norm_num)).mem_nhds
        (dz.center_mem_disc one_pos)) hg⟩

end SurfaceHelpers

theorem exists_mdifferentiable_norm_eq_exp_neg
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]
    [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hu : SurfaceHarmonicOn u {p}ᶜ)
    (hp_harm : ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, h z = u (d.chart.symm z) + Real.log ‖z‖) :
    ∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ f p = 0 ∧
      ∀ x : S, x ≠ p → ‖f x‖ = Real.exp (-u x) := by
  classical
  obtain ⟨hp_fun, hph, hp_eq⟩ := hp_harm
  obtain ⟨Hp, hHp_an, hHp_re⟩ := hph.exists_analyticOnNhd_ball_re_eq
  change ∀ z ∈ ball (0 : ℂ) 1, (Hp z).re = hp_fun z at hHp_re
  choose dx Hx hdx hAn hRe using exists_away_harm hu
  let s : S → S → ℂ := fun x y ↦
    if h : x = p then d.chart y * Complex.exp (-Hp (d.chart y))
    else Complex.exp (-Hx x h ((dx x h).chart y))
  have hs_mdiff : ∀ x y, y ∈ pCov d dx x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s x) y := by
    intro x y hy; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      simpa only [s, ↓reduceDIte, comp_def] using mdiffAt_comp_chart d hy
        (g := fun z ↦ z * Complex.exp (-Hp z))
        (differentiableAt_id.mul ((hHp_an _ (chart_mem_ball1 d hy)).differentiableAt.neg.cexp))
    · simp only [pCov, dif_neg h] at hy
      simpa only [s, dif_neg h, comp_def] using mdiffAt_comp_chart (dx x h) hy
        (g := fun z ↦ Complex.exp (-Hx x h z))
        ((hAn x h _ (chart_mem_ball1 _ hy)).differentiableAt.neg.cexp)
  have hs_norm : ∀ x y, y ∈ pCov d dx x → y ≠ p → ‖s x y‖ = Real.exp (-u y) := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      have hz1 := chart_mem_ball1 d hy; have hz0 := chart_ne_zero d hy hyp
      simp only [s, ↓reduceDIte, norm_mul, norm_exp, neg_re, hHp_re _ hz1,
        hp_eq _ ⟨hz1, hz0⟩, symm_chart d hy, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (norm_pos_iff.mpr hz0)]
      field_simp [norm_ne_zero_iff.mpr hz0]
    · simp only [pCov, dif_neg h] at hy
      simp only [s, dif_neg h, norm_exp, neg_re, hRe x h _ (chart_mem_ball1 _ hy),
        symm_chart _ hy]
  have hs_ne : ∀ x y, y ∈ pCov d dx x → y ≠ p → s x y ≠ 0 :=
    fun x y hy hyp ↦ norm_ne_zero_iff.mp (hs_norm x y hy hyp ▸ (Real.exp_pos _).ne')
  obtain ⟨f, hf_loc⟩ := exists_global_section_cover d dx hdx
    (fun (c : Circle) (z : ℂ) ↦ (c : ℂ) * z) (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ ↦ by simp) s
    (fun x w hw hwp _ _ h ↦ Subtype.ext (mul_right_cancel₀ (hs_ne x w hw hwp) h))
    (fun x y z dz hD ↦ by
      let φ : ℂ → ℂ := fun ζ ↦ s y (dz.chart.symm ζ) / s x (dz.chart.symm ζ)
      have hφ_d : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
        have hm := hD ⟨ζ, hζ, rfl⟩
        ((diffAt_comp_symm dz hζ (hs_mdiff y _ hm.1.2)).div
          (diffAt_comp_symm dz hζ (hs_mdiff x _ hm.1.1))
          (hs_ne x _ hm.1.1 hm.2)).differentiableWithinAt
      have hφ_n : ∀ ζ ∈ ball (0 : ℂ) 1, ‖φ ζ‖ = 1 := fun ζ hζ ↦ by
        have hm := hD ⟨ζ, hζ, rfl⟩
        simp [φ, hs_norm y _ hm.1.2 hm.2, hs_norm x _ hm.1.1 hm.2]
      have hφ0 := hφ_n 0 (mem_ball_self one_pos)
      refine ⟨⟨φ 0, mem_sphere_zero_iff_norm.mpr hφ0⟩, fun w hw ↦ ?_⟩
      have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hφ_d (mem_ball_self one_pos) (fun ζ hζ ↦ by simp [hφ_n ζ hζ, hφ0])
        (chart_mem_ball1 dz hw)
      change φ 0 * s x w = s y w
      rw [show φ 0 = φ (dz.chart w) from hconst.symm]
      simp [φ, symm_chart dz hw, div_mul_cancel₀ _ (hs_ne x w (hD hw).1.1 (hD hw).2)])
  refine ⟨f, fun x ↦ ?_, ?_, fun x hxp ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hf_loc x
    exact ((mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_const (g : ℂ)).mul differentiableAt_id)).comp x
        (hs_mdiff x x (mem_pCov_self d dx x))).congr_of_eventuallyEq hg
  · obtain ⟨g, hg⟩ := hf_loc p; simpa [s, d.map_center] using hg.self_of_nhds
  · obtain ⟨g, hg⟩ := hf_loc x
    rw [hg.self_of_nhds, norm_mul, Circle.norm_coe, one_mul]
    exact hs_norm x x (mem_pCov_self d dx x) hxp

theorem exists_mdifferentiable_onePoint_re_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]
    [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p) {U : S → ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    (hU : SurfaceHarmonicOn U {p}ᶜ)
    (hp_harm : ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, h z = U (d.chart.symm z) - (lam / z).re) :
    ∃ F : S → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F p = OnePoint.infty ∧
      (∀ x : S, x ≠ p → F x ≠ OnePoint.infty) ∧
      (∀ x : S, x ≠ p → (SphereCoordinates.affineChart (F x)).re = U x) ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          SphereCoordinates.affineChart (F (d.chart.symm z)) = lam / z + g z := by
  classical
  obtain ⟨hp_fun, hph, hp_eq⟩ := hp_harm
  obtain ⟨Hp, hHp_an, hHp_re⟩ := hph.exists_analyticOnNhd_ball_re_eq
  change ∀ z ∈ ball (0 : ℂ) 1, (Hp z).re = hp_fun z at hHp_re
  choose dx Hx hdx hAn hRe using exists_away_harm hU
  let s : S → S → ℂ := fun x y ↦
    if h : x = p then if y = p then 0 else lam / d.chart y + Hp (d.chart y)
    else Hx x h ((dx x h).chart y)
  have hs_re : ∀ x y, y ∈ pCov d dx x → y ≠ p → (s x y).re = U y := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      have hz1 := chart_mem_ball1 d hy; have hz0 := chart_ne_zero d hy hyp
      simp only [s, ↓reduceDIte, if_neg hyp, add_re, hHp_re _ hz1,
        hp_eq _ ⟨hz1, hz0⟩, symm_chart d hy]; ring
    · simp only [pCov, dif_neg h] at hy
      simp only [s, dif_neg h, hRe x h _ (chart_mem_ball1 _ hy), symm_chart _ hy]
  have hs_mdiff : ∀ x y, y ∈ pCov d dx x → y ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s x) y := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      refine (mdiffAt_comp_chart d hy
        (((differentiableAt_const lam).div differentiableAt_id (chart_ne_zero d hy hyp)).add
          (hHp_an _ (chart_mem_ball1 d hy)).differentiableAt)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hyp] with w hwp; simp [s, hwp]
    · simp only [pCov, dif_neg h] at hy
      simpa only [s, dif_neg h, comp_def] using mdiffAt_comp_chart (dx x h) hy
        (hAn x h _ (chart_mem_ball1 _ hy)).differentiableAt
  obtain ⟨f, hf_loc⟩ := exists_global_section_cover d dx hdx
    (fun (t : Multiplicative ℝ) (z : ℂ) ↦ z + ((Multiplicative.toAdd t : ℝ) : ℂ) * I)
    (fun _ _ _ ↦ by simp only [toAdd_mul, ofReal_add]; ring) (fun _ ↦ by simp) s
    (fun _ _ _ _ _ _ h ↦ Multiplicative.toAdd.injective (ofReal_injective
      (mul_right_cancel₀ I_ne_zero (add_left_cancel h))))
    (fun x y z dz hD ↦ by
      let φ : ℂ → ℂ := fun ζ ↦ s y (dz.chart.symm ζ) - s x (dz.chart.symm ζ)
      have hφ_d : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
        have hm := hD ⟨ζ, hζ, rfl⟩
        ((diffAt_comp_symm dz hζ (hs_mdiff y _ hm.1.2 hm.2)).sub
          (diffAt_comp_symm dz hζ (hs_mdiff x _ hm.1.1 hm.2))).differentiableWithinAt
      have hφ_re : ∀ ζ ∈ ball (0 : ℂ) 1, (φ ζ).re = 0 := fun ζ hζ ↦ by
        have hm := hD ⟨ζ, hζ, rfl⟩
        simp [φ, hs_re y _ hm.1.2 hm.2, hs_re x _ hm.1.1 hm.2]
      refine ⟨Multiplicative.ofAdd (φ 0).im, fun w hw ↦ ?_⟩
      have hconst := eqOn_const_of_re_eq_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        hφ_d hφ_re (mem_ball_self one_pos) (dz.chart w) (chart_mem_ball1 dz hw)
      have h0 : φ 0 = ((φ 0).im : ℂ) * I :=
        Complex.ext (by simp [hφ_re 0 (mem_ball_self one_pos)]) (by simp)
      rw [h0] at hconst; simp only [φ, symm_chart dz hw] at hconst
      simp only [toAdd_ofAdd]; linear_combination -hconst)
  have hf_re : ∀ x, x ≠ p → (f x).re = U x := fun x hxp ↦ by
    obtain ⟨g, hg⟩ := hf_loc x; simp [hg.self_of_nhds, hs_re x x (mem_pCov_self d dx x) hxp]
  have hf_mdiff : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hxp ↦ by
    obtain ⟨g, hg⟩ := hf_loc x
    exact ((mdifferentiableAt_iff_differentiableAt.mpr
      (differentiableAt_id.add (differentiableAt_const _))).comp x
        (hs_mdiff x x (mem_pCov_self d dx x) hxp)).congr_of_eventuallyEq hg
  let φ : ℂ → ℂ := fun z ↦ f (d.chart.symm z) - (lam / z + Hp z)
  have hmem : ∀ {w : ℂ}, reCLM w < 0 → Complex.exp w ∈ ball (0 : ℂ) 1 ∧ Complex.exp w ≠ 0 :=
    fun hw ↦ ⟨by simpa [norm_exp] using hw, Complex.exp_ne_zero _⟩
  have hψ_c := eqOn_const_of_re_eq_zero (φ := fun w ↦ φ (Complex.exp w))
    (isOpen_lt reCLM.continuous continuous_const)
    (convex_halfSpace_lt reCLM.isLinear 0).isPreconnected
    (fun w hw ↦ have ⟨h1, h0⟩ := hmem hw
      (((diffAt_comp_symm d h1 (hf_mdiff _ (symm_ne_center d h1 h0))).sub
        (((differentiableAt_const lam).div differentiableAt_id h0).add
          (hHp_an _ h1).differentiableAt)).comp w
        Complex.differentiableAt_exp).differentiableWithinAt)
    (fun w hw ↦ by
      have ⟨h1, h0⟩ := hmem hw
      simp only [φ, sub_re, add_re, hf_re _ (symm_ne_center d h1 h0),
        hHp_re _ h1, hp_eq _ ⟨h1, h0⟩]; ring)
    (z₀ := -1) (by simp)
  let g : ℂ → ℂ := fun z ↦ Hp z + φ (Complex.exp (-1))
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := fun z hz ↦ (hHp_an z hz).add analyticAt_const
  have hfl : ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, f (d.chart.symm z) = lam / z + g z :=
    fun z ⟨h1, h0⟩ ↦ by
      have hc := hψ_c (Complex.log z) (by
        simpa [log_re] using Real.log_neg (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp h1))
      rw [Complex.exp_log h0] at hc; linear_combination hc
  let F : S → OnePoint ℂ := fun x ↦ if x = p then OnePoint.infty else (f x : OnePoint ℂ)
  refine ⟨F, fun x ↦ ?_, by simp [F], fun x h ↦ by simp [F, h],
    fun x h ↦ by simp [F, h, hf_re x h], g, hg_an, fun z ⟨h1, h0⟩ ↦ by
      simp [F, if_neg (symm_ne_center d h1 h0), hfl z ⟨h1, h0⟩]⟩
  by_cases hxp : x = p
  · subst x
    have hd0 : DifferentiableAt ℂ (fun z ↦ lam + z * g z) 0 := (differentiableAt_const lam).add
      (differentiableAt_id.mul (hg_an 0 (mem_ball_self one_pos)).differentiableAt)
    refine MDifferentiableAt.congr_of_eventuallyEq
      (((SphereCoordinates.contMDiff_chart_symm true _).mdifferentiableAt (by simp)).comp p
        (mdiffAt_comp_chart d (g := fun z ↦ z / (lam + z * g z)) (d.center_mem_disc one_pos) <| by
          rw [d.map_center]; exact differentiableAt_id.div hd0 (by simpa using hlam))) ?_
    filter_upwards [(d.isOpen_disc (by norm_num)).mem_nhds (d.center_mem_disc one_pos),
      (d.chart.continuousAt d.mem_source).eventually
        (by rw [d.map_center]; exact hd0.continuousAt.eventually_ne (by simpa using hlam))]
      with w hwD hwden
    by_cases hwp : w = p
    · subst w; simp [F, d.map_center, SphereCoordinates.chart]
    · have hzw := chart_ne_zero d hwD hwp
      rw [comp_apply, comp_apply]
      change F w = SphereCoordinates.invChart.symm (d.chart w / (lam + d.chart w * g (d.chart w)))
      rw [SphereCoordinates.invChart_symm_of_ne_zero (div_ne_zero hzw hwden)]
      simp only [F, if_neg hwp, show f w = lam / d.chart w + g (d.chart w) by
        simpa [symm_chart d hwD] using hfl _ ⟨chart_mem_ball1 d hwD, hzw⟩, inv_div]
      congr 1; field_simp [hzw]
  · refine (SphereCoordinates.mdifferentiableAt_coe_comp_iff.mpr
      (hf_mdiff x hxp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hxp] with w hwp; simp [F, hwp]

end Complex.Uniformization

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/GreenFunction.lean
/-- Every bounded globally subharmonic function on `S` is constant. -/
def ParabolicLiouville (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ u : S → ℝ, SurfaceSubharmonicOn u univ → (∃ B : ℝ, ∀ x : S, u x ≤ B) →
    ∀ x y : S, u x = u y

@[simp]
lemma parabolicLiouville_iff (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] :
    ParabolicLiouville S ↔
      ∀ u : S → ℝ, SurfaceSubharmonicOn u univ → (∃ B : ℝ, ∀ x : S, u x ≤ B) →
        ∀ x y : S, u x = u y :=
  Iff.rfl

/-- Exterior maximum principle for bounded subharmonic functions outside any coordinate disc. -/
def ParabolicMaxPrinciple (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] : Prop :=
  ∀ (q : S) (d : CoordDisc S q) (r : ℝ), 0 < r → r < 2 →
    ∀ (u : S → ℝ), SurfaceSubharmonicOn u (d.closedDisc r)ᶜ →
      ContinuousOn u (d.disc r)ᶜ →
      (∃ B : ℝ, ∀ x ∈ (d.disc r)ᶜ, u x ≤ B) →
      ∀ M : ℝ, (∀ x ∈ d.circle r, u x ≤ M) →
      ∀ x ∈ (d.disc r)ᶜ, u x ≤ M

section GreenFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

/-- Perron family for the Green's function with pole at `p` in coordinate disc `d`. -/
def greenFamily {p : S} (d : CoordDisc S p) : Set (S → ℝ) :=
  {v : S → ℝ | SurfaceSubharmonicOn v ({p}ᶜ : Set S) ∧
    (∃ K : Set S, IsCompact K ∧ ∀ x ∉ K, v x ≤ 0) ∧
    (∃ C : ℝ, ∀ x ∈ d.disc 1 \ {p}, v x + Real.log ‖d.chart x‖ ≤ C)}

@[simp]
lemma mem_greenFamily {p : S} (d : CoordDisc S p) {v : S → ℝ} :
    v ∈ greenFamily d ↔ SurfaceSubharmonicOn v ({p}ᶜ : Set S) ∧
      (∃ K : Set S, IsCompact K ∧ ∀ x ∉ K, v x ≤ 0) ∧
      (∃ C : ℝ, ∀ x ∈ d.disc 1 \ {p}, v x + Real.log ‖d.chart x‖ ≤ C) :=
  Iff.rfl

@[simp]
lemma parabolicMaxPrinciple_iff :
    ParabolicMaxPrinciple S ↔
      ∀ (q : S) (d : CoordDisc S q) (r : ℝ), 0 < r → r < 2 →
        ∀ (u : S → ℝ), SurfaceSubharmonicOn u (d.closedDisc r)ᶜ →
          ContinuousOn u (d.disc r)ᶜ →
          (∃ B : ℝ, ∀ x ∈ (d.disc r)ᶜ, u x ≤ B) →
          ∀ M : ℝ, (∀ x ∈ d.circle r, u x ≤ M) →
          ∀ x ∈ (d.disc r)ᶜ, u x ≤ M :=
  Iff.rfl

private lemma green_symm_ne_center {p : S} (d : CoordDisc S p) {z : ℂ} (hz2 : ‖z‖ ≤ 2) (hz0 : z ≠ 0) :
    d.chart.symm z ≠ p := fun h ↦
  hz0 (by
    simpa [d.chart.right_inv (d.closedBall_subset_target le_rfl (mem_closedBall_zero_iff.mpr hz2)),
      d.map_center] using congrArg d.chart h)

private lemma closedDisc_sdiff_disc [T2Space S] {p : S} (d : CoordDisc S p) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 2) {x : S} (hcl : x ∈ d.closedDisc r) (hnd : x ∉ d.disc r) :
    x ∈ d.circle r := by
  rw [← d.frontier_disc hr0 hr, (d.isOpen_disc hr).frontier_eq, d.closure_disc hr0 hr]
  exact ⟨hcl, hnd⟩

private lemma circle_nonempty {p : S} (d : CoordDisc S p) {r : ℝ} (hr : 0 ≤ r) :
    (d.circle r).Nonempty :=
  ⟨d.chart.symm (r : ℂ), (r : ℂ), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr], rfl⟩

private lemma isOpen_compl_closedDisc [T2Space S] {p : S} (d : CoordDisc S p) {r : ℝ}
    (hr : r ≤ 2) : IsOpen (d.closedDisc r)ᶜ :=
  (d.isCompact_closedDisc hr).isClosed.isOpen_compl

private lemma pos_of_harmonic_nonneg {U : Set S} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {u : S → ℝ} (hu : SurfaceHarmonicOn u U) (h0 : ∀ x ∈ U, 0 ≤ u x)
    {y₀ : S} (hy₀ : y₀ ∈ U) (hne : u y₀ ≠ 0) : ∀ x ∈ U, 0 < u x := fun x hx ↦
  (h0 x hx).lt_or_eq.resolve_right fun hzero ↦ hne
    ((hu.eqOn_const_of_isMinOn hUo hUc hx (fun y hy ↦ by rw [← hzero]; exact h0 y hy)
      y₀ hy₀).trans hzero.symm)

omit [IsManifold 𝓘(ℂ) 1 S] in
private lemma surfaceSubharmonicOn_add {u v : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hu : SurfaceSubharmonicOn u U) (hv : SurfaceSubharmonicOn v U) :
    SurfaceSubharmonicOn (u + v) U :=
  ⟨hu.1.add hv.1, fun e he ↦
    subharmonicOn_of_forall_le_harmonic_ball ((hu.2 e he).continuousOn.add (hv.2 e he).continuousOn)
      fun x hx ↦ by
        obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp
          ((inter_comm _ _ ▸ e.continuousOn_symm.isOpen_inter_preimage e.open_target hU).mem_nhds
            hx)
        refine ⟨R, hR, hRU, fun s hs H hH hHc hHeq ↦ ?_⟩
        have hsU := (closedBall_subset_closedBall hs.2.le).trans hRU
        have huc := (hu.2 e he).continuousOn.mono hsU
        have hvc := (hv.2 e he).continuousOn.mono hsU
        obtain ⟨H₁, hH₁, hH₁c, hH₁e⟩ :=
          TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hs.1
            (huc.mono sphere_subset_closedBall)
        obtain ⟨H₂, hH₂, hH₂c, hH₂e⟩ :=
          TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hs.1
            (hvc.mono sphere_subset_closedBall)
        have hxs : x ∈ closedBall x s := mem_closedBall_self hs.1.le
        have h1 := ((hu.2 e he).mono (ball_subset_closedBall.trans hsU)).le_of_le_sphere
          huc hH₁ hH₁c (fun _ hw ↦ (hH₁e hw).ge) x hxs
        have h2 := ((hv.2 e he).mono (ball_subset_closedBall.trans hsU)).le_of_le_sphere
          hvc hH₂ hH₂c (fun _ hw ↦ (hH₂e hw).ge) x hxs
        have h3 := (hH₁.add hH₂).subharmonicOn.le_of_le_sphere (hH₁c.add hH₂c) hH hHc
          (fun w hw ↦ by rw [Pi.add_apply, hH₁e hw, hH₂e hw, hHeq hw]; rfl) x hxs
        simp only [Function.comp_apply, Pi.add_apply] at h1 h2 h3 ⊢; linarith⟩

private lemma exists_mem_inter_compl {z : S} {Z U : Set S}
    (hZ : ∃ W₀ ∈ 𝓝 z, W₀ ∩ Z = {z}) (hU : U ∈ 𝓝 z) : ∃ y ∈ U, y ∉ Z := by
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := hZ
  obtain ⟨d, hd⟩ := exists_coordDisc z (Filter.inter_mem hW₀ hU)
  have hmem := hd ⟨(1 / 2 : ℂ), by norm_num [mem_closedBall_zero_iff], rfl⟩
  exact ⟨_, hmem.2, fun hyZ ↦ green_symm_ne_center d (z := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
    (mem_singleton_iff.mp (hW₀_eq ▸ (⟨hmem.1, hyZ⟩ : _ ∈ W₀ ∩ Z)))⟩

private def greenBase {p : S} (d : CoordDisc S p) (x : S) : ℝ :=
  @ite _ (x ∈ d.disc 1 \ {p}) (Classical.propDecidable _) (-Real.log ‖d.chart x‖) 0

private lemma zero_mem_greenFamily {p : S} (d : CoordDisc S p) :
    (0 : S → ℝ) ∈ greenFamily d :=
  ⟨(surfaceHarmonicOn_const 0 _).subharmonicOn, ⟨∅, isCompact_empty, fun _ _ ↦ le_rfl⟩,
    ⟨0, fun x hx ↦ by
      simpa using Real.log_nonpos (norm_nonneg _)
        ((d.mem_disc_iff (by norm_num)).mp hx.1).2.le⟩⟩

private lemma greenBase_mem_greenFamily [T2Space S] {p : S} (d : CoordDisc S p) :
    greenBase d ∈ greenFamily d := by
  have hlog : SurfaceHarmonicOn (fun x ↦ -Real.log ‖d.chart x‖) (d.disc 2 \ {p}) :=
    surfaceHarmonicOn_of_locally fun x hx ↦ by
      have hs := d.disc_subset_source le_rfl hx.1
      refine ⟨d.chart, d.mem_atlas, hs, (harmonicAt_congr_nhds ?_).2
        (analyticAt_id.harmonicAt_log_norm fun h0 ↦ hx.2 ((d.chart_eq_zero_iff hs).mp h0)).neg⟩
      filter_upwards [d.chart.open_target.mem_nhds (d.chart.map_source hs)] with z hz
      simp [Function.comp_apply, d.chart.right_inv hz]
  refine ⟨surfaceSubharmonicOn_of_open_cover fun x hx ↦ ?_,
    ⟨d.closedDisc 1, d.isCompact_closedDisc (by norm_num), fun x hx ↦ by
      simp [greenBase, show x ∉ d.disc 1 \ {p} from fun h ↦ hx (d.disc_subset_closedDisc 1 h.1)]⟩,
    ⟨0, fun x hx ↦ by simp only [greenBase, if_pos hx, neg_add_cancel, le_rfl]⟩⟩
  by_cases hx1 : x ∈ d.closedDisc 1
  · have hU : IsOpen (d.disc 2 \ {p}) := (d.isOpen_disc le_rfl).sdiff isClosed_singleton
    obtain ⟨z, hz, rfl⟩ := hx1
    refine ⟨d.disc 2 \ {p}, hU, ⟨⟨z, closedBall_subset_ball (by norm_num) hz, rfl⟩, hx⟩,
      fun _ hy ↦ hy.2, (hlog.subharmonicOn.sup hU
        (surfaceHarmonicOn_const 0 _).subharmonicOn).congr hU fun y hy ↦ ?_⟩
    by_cases hy1 : y ∈ d.disc 1
    · have hneg := Real.log_nonpos (norm_nonneg _) ((d.mem_disc_iff (by norm_num)).mp hy1).2.le
      simp only [greenBase, Pi.sup_apply, if_pos (show y ∈ d.disc 1 \ {p} from ⟨hy1, hy.2⟩)]
      exact (max_eq_left (by linarith)).symm
    · have hpos := Real.log_nonneg (not_lt.mp fun h ↦
        hy1 ((d.mem_disc_iff (by norm_num)).mpr ⟨d.disc_subset_source le_rfl hy.1, h⟩))
      simp only [greenBase, Pi.sup_apply,
        if_neg (show y ∉ d.disc 1 \ {p} from fun h ↦ hy1 h.1)]
      exact (max_eq_right (by linarith)).symm
  · have hU := isOpen_compl_closedDisc d (r := 1) (by norm_num)
    refine ⟨(d.closedDisc 1)ᶜ, hU, hx1, fun y hy hp ↦
      hy ((mem_singleton_iff.mp hp).symm ▸
        d.disc_subset_closedDisc 1 (d.center_mem_disc one_pos)),
      (surfaceHarmonicOn_const 0 _).subharmonicOn.congr hU fun y hy ↦ by
        simp [greenBase, show y ∉ d.disc 1 \ {p} from fun h ↦ hy (d.disc_subset_closedDisc 1 h.1)]⟩

private lemma greenFamily_sup [T2Space S] {p : S} (d : CoordDisc S p) {v w : S → ℝ}
    (hv : v ∈ greenFamily d) (hw : w ∈ greenFamily d) : v ⊔ w ∈ greenFamily d := by
  obtain ⟨hvs, ⟨Kv, hKv, hv0⟩, Cv, hvC⟩ := hv
  obtain ⟨hws, ⟨Kw, hKw, hw0⟩, Cw, hwC⟩ := hw
  refine ⟨hvs.sup isOpen_ne hws,
    ⟨Kv ∪ Kw, hKv.union hKw, fun x hx ↦ max_le (hv0 x (hx ∘ Or.inl)) (hw0 x (hx ∘ Or.inr))⟩,
    ⟨max Cv Cw, fun x hx ↦ ?_⟩⟩
  rcases max_choice (v x) (w x) with h | h <;> simp only [Pi.sup_apply, h]
  · exact (hvC x hx).trans (le_max_left _ _)
  · exact (hwC x hx).trans (le_max_right _ _)

private lemma greenFamily_discLift [T2Space S] {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : v ∈ greenFamily d) {q : S} (dq : CoordDisc S q)
    (hdq : dq.closedDisc 1 ⊆ ({p}ᶜ : Set S)) : discLift dq v ∈ greenFamily d := by
  obtain ⟨hvs, ⟨K, hK, hv0⟩, C, hvC⟩ := hv
  obtain ⟨M', hM'⟩ := (dq.isCompact_closedDisc (by norm_num)).exists_bound_of_continuousOn
    ((continuousOn_discLift dq hvs.1 hdq).mono hdq)
  refine ⟨surfaceSubharmonicOn_discLift dq isOpen_ne hvs hdq,
    ⟨K ∪ dq.closedDisc 1, hK.union (dq.isCompact_closedDisc (by norm_num)), fun x hx ↦ by
      rw [discLift_eq_of_notMem dq v fun h ↦ hx (Or.inr (dq.disc_subset_closedDisc 1 h))]
      exact hv0 x (hx ∘ Or.inl)⟩, ⟨max M' C, fun x hx ↦ ?_⟩⟩
  by_cases hxD : x ∈ dq.disc 1
  · have h1 := (le_abs_self _).trans (hM' x (dq.disc_subset_closedDisc 1 hxD))
    have hlog := Real.log_nonpos (norm_nonneg _) ((d.mem_disc_iff (by norm_num)).mp hx.1).2.le
    linarith [le_max_left M' C]
  · rw [discLift_eq_of_notMem dq v hxD]; exact (hvC x hx).trans (le_max_right M' C)

private lemma isPreconnected_compl_singleton [T2Space S] [ConnectedSpace S] (p : S) :
    IsPreconnected ({p}ᶜ : Set S) :=
  isPreconnected_compl_closedDiscrete isClosed_singleton fun z hz ↦
    ⟨univ, univ_mem, by simp [mem_singleton_iff.mp hz]⟩

private lemma greenFamily_dichotomy [T2Space S] [ConnectedSpace S] {p : S} (d : CoordDisc S p) :
    ((∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d)) ∧
      SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) ∨
    ∀ x ∈ ({p}ᶜ : Set S), ¬ BddAbove ((fun v ↦ v x) '' greenFamily d) :=
  perron_dichotomy isOpen_ne (isPreconnected_compl_singleton p) ⟨0, zero_mem_greenFamily d⟩
    (fun _ hv ↦ hv.1) (fun _ hv _ hw ↦ greenFamily_sup d hv hw)
    (fun _ hv _ dq hdq ↦ greenFamily_discLift d hv dq hdq)

private lemma green_add_log_le_on_unitBall {p : S} (d : CoordDisc S p) {v : S → ℝ}
    (hv : v ∈ greenFamily d) {M : ℝ} (hM : ∀ x ∈ d.circle 1, v x ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, v (d.chart.symm z) + Real.log ‖z‖ ≤ M := by
  obtain ⟨hvs, -, C, hvC⟩ := hv
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {(0 : ℂ)}, d.chart.symm z ≠ p := fun z hz ↦
    green_symm_ne_center d ((mem_closedBall_zero_iff.mp hz.1).trans (by norm_num)) hz.2
  let f : ℂ → ℝ := fun z ↦ v (d.chart.symm z) + Real.log ‖z‖
  have hv1 : TauCeti.SubharmonicOn (v ∘ d.chart.symm) (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hvs.2 d.chart d.mem_atlas).mono fun z hz ↦
      ⟨hne z ⟨ball_subset_closedBall hz.1, hz.2⟩, d.ball_subset_target (by norm_num) hz.1⟩
  have hsub : TauCeti.SubharmonicOn f (ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hv1.sub_harmonicOnNhd (fun z hz ↦ (analyticAt_id.harmonicAt_log_norm hz.2).neg)
      (isOpen_ball.sdiff isClosed_singleton)).congr (isOpen_ball.sdiff isClosed_singleton)
      fun z _ ↦ by simp [f, sub_eq_add_neg]
  have hcont : ContinuousOn f (closedBall (0 : ℂ) 1 \ {(0 : ℂ)}) :=
    (hvs.1.comp (d.chart.continuousOn_symm.mono
      (sdiff_subset.trans (d.closedBall_subset_target (by norm_num)))) fun z hz ↦ hne z hz).add
      (continuousOn_id.norm.log fun z hz ↦ norm_ne_zero_iff.mpr hz.2)
  have hbdd : ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, f z ≤ B := ⟨C, fun z ⟨hz1, hz0⟩ ↦ by
    simpa [f, d.chart.right_inv (d.ball_subset_target (by norm_num) hz1)] using
      hvC _ ⟨⟨z, hz1, rfl⟩, hne z ⟨ball_subset_closedBall hz1, hz0⟩⟩⟩
  exact subharmonicOn_le_of_le_sphere_punctured one_pos hsub hcont hbdd fun z hz ↦ by
    simpa [f, mem_sphere_zero_iff_norm.mp hz] using hM _ ⟨z, hz, rfl⟩

end GreenFamily

section Hyperbolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

private lemma green_pos_and_removable [ConnectedSpace S] {p : S} (d : CoordDisc S p)
    (hbdd : ∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d))
    (hg_harm : SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) :
    (∀ x : S, x ≠ p → 0 < perronSup (greenFamily d) x) ∧
    (∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0},
        h z = perronSup (greenFamily d) (d.chart.symm z) + Real.log ‖z‖) := by
  let g := perronSup (greenFamily d)
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {(0 : ℂ)}, d.chart.symm z ≠ p := fun z hz ↦
    green_symm_ne_center d ((mem_closedBall_zero_iff.mp hz.1).trans (by norm_num)) hz.2
  have hge_log : ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, -Real.log ‖z‖ ≤ g (d.chart.symm z) :=
    fun z ⟨hz1, hz0⟩ ↦ by
      have hpt := hne z ⟨ball_subset_closedBall hz1, hz0⟩
      have h : greenBase d (d.chart.symm z) ≤ g (d.chart.symm z) :=
        le_csSup (hbdd _ hpt) ⟨greenBase d, greenBase_mem_greenFamily d, rfl⟩
      simpa only [greenBase, if_pos (show d.chart.symm z ∈ d.disc 1 \ {p} from
        ⟨⟨z, hz1, rfl⟩, hpt⟩), d.chart.right_inv (d.ball_subset_target (by norm_num) hz1)] using h
  have h12_pos : 0 < g (d.chart.symm (1 / 2 : ℂ)) := by
    have h := hge_log (1 / 2 : ℂ) ⟨by norm_num [mem_ball_zero_iff], by norm_num⟩
    have hlt : Real.log ‖(1 / 2 : ℂ)‖ < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  refine ⟨pos_of_harmonic_nonneg isOpen_ne (isPreconnected_compl_singleton p) hg_harm
    (fun x hx ↦ le_csSup (hbdd x hx) ⟨0, zero_mem_greenFamily d, rfl⟩)
    (green_symm_ne_center d (by norm_num) (by norm_num)) h12_pos.ne', ?_⟩
  let u₀ : ℂ → ℝ := fun z ↦ g (d.chart.symm z) + Real.log ‖z‖
  have hu₀_harm : HarmonicOnNhd u₀ (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := fun z ⟨hz1, hz0⟩ ↦
    (hg_harm d.chart d.mem_atlas z ⟨hne z ⟨ball_subset_closedBall hz1, hz0⟩,
      d.ball_subset_target (by norm_num) hz1⟩).add (analyticAt_id.harmonicAt_log_norm hz0)
  have hcirc_sub : d.circle 1 ⊆ ({p}ᶜ : Set S) := fun _ ⟨z, hz, h⟩ ↦
    h ▸ green_symm_ne_center d (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
      (by rintro rfl; simp at hz)
  obtain ⟨M, hM⟩ := (d.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_bound_of_continuousOn
    (hg_harm.continuousOn.mono hcirc_sub)
  obtain ⟨h, hh_harm, hh_eq⟩ := harmonicOnNhd_removable_singularity one_pos hu₀_harm
    ⟨|M|, fun z hz ↦ by
      have hle : g (d.chart.symm z) ≤ M - Real.log ‖z‖ :=
        csSup_le ⟨0, 0, zero_mem_greenFamily d, rfl⟩ <| by
          rintro _ ⟨v, hv, rfl⟩
          linarith [green_add_log_le_on_unitBall d hv (fun x hx ↦
            (le_csSup (hbdd x (hcirc_sub hx)) ⟨v, hv, rfl⟩).trans
              ((le_abs_self _).trans (hM x hx))) z hz]
      rw [abs_of_nonneg (by dsimp only [u₀]; linarith [hge_log z hz])]
      exact (by dsimp only [u₀]; linarith : u₀ z ≤ M).trans (le_abs_self _)⟩
  exact ⟨h, hh_harm, fun z hz ↦ hh_eq hz⟩

private lemma exists_green_map [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p)
    (hbdd : ∀ x ∈ ({p}ᶜ : Set S), BddAbove ((fun v ↦ v x) '' greenFamily d))
    (hg_harm : SurfaceHarmonicOn (perronSup (greenFamily d)) ({p}ᶜ : Set S)) :
    ∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ f p = 0 ∧
      (∀ x ≠ p, ‖f x‖ = Real.exp (-perronSup (greenFamily d) x)) ∧ ∀ x, ‖f x‖ < 1 := by
  have ⟨hg_pos, hg_rem⟩ := green_pos_and_removable d hbdd hg_harm
  obtain ⟨f, hf_md, hfp, hf_norm⟩ := exists_mdifferentiable_norm_eq_exp_neg d hg_harm hg_rem
  refine ⟨f, hf_md, hfp, hf_norm, fun x ↦ ?_⟩
  by_cases hxp : x = p
  · simp [hxp, hfp]
  · rw [hf_norm x hxp, Real.exp_lt_one_iff]; linarith [hg_pos x hxp]

end Hyperbolic

section Parabolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

private lemma parabolicLiouville_of_unbounded [ConnectedSpace S]
    {p : S} (d₀ : CoordDisc S p)
    (hunb : ∀ x ∈ ({p}ᶜ : Set S), ¬ BddAbove ((fun v ↦ v x) '' greenFamily d₀)) :
    ParabolicLiouville S := fun u hu ⟨B, hB⟩ x y ↦ by
  classical
  let W : Set S := (d₀.closedDisc (1 / 2 : ℝ))ᶜ
  let E : Set S := (d₀.disc (1 / 2 : ℝ))ᶜ
  have hWo : IsOpen W := isOpen_compl_closedDisc d₀ (by norm_num)
  have hW_conn : IsPreconnected W := isPreconnected_compl_closedDisc d₀ (by norm_num) (by norm_num)
  have hW_sub_E : W ⊆ E := fun z hz hD ↦ hz (d₀.disc_subset_closedDisc _ hD)
  have hE_or : ∀ {z}, z ∈ E → z ∈ W ∨ z ∈ d₀.circle (1 / 2 : ℝ) := fun hzE ↦
    (em _).symm.imp_right fun h ↦ closedDisc_sdiff_disc d₀ (by norm_num) (by norm_num) h hzE
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (d₀.isCompact_circle (by norm_num : (1 / 2 : ℝ) ≤ 2)).exists_isMaxOn
      (circle_nonempty d₀ (by norm_num)) (hu.1.mono (subset_univ _))
  have hle_in : ∀ z ∈ d₀.closedDisc (1 / 2 : ℝ), u z ≤ u x₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact ((hu.2 d₀.chart d₀.mem_atlas).mono fun ζ hζ ↦
        ⟨trivial, d₀.ball_subset_target (by norm_num) hζ⟩).le_of_le_sphere
      ((hu.1.mono (subset_univ _)).comp
        (d₀.chart.continuousOn_symm.mono (d₀.closedBall_subset_target (by norm_num)))
        fun _ _ ↦ mem_univ _)
      (harmonicOnNhd_const (u x₀)) continuousOn_const (fun ζ hζ ↦ hx₀_max ⟨ζ, hζ, rfl⟩) w hw
  have hle_out : ∀ z ∈ W, u z ≤ u x₀ := by
    by_contra! ⟨y₀, hy₀W, hy₀_gt⟩
    let ℱ : Set (S → ℝ) :=
      {w : S → ℝ | SurfaceSubharmonicOn w W ∧ ContinuousOn w E ∧
        (∀ z ∈ d₀.circle (1 / 2 : ℝ), w z ≤ 0) ∧ ∀ z, w z ≤ 1}
    have h0_mem : (0 : S → ℝ) ∈ ℱ :=
      ⟨(surfaceHarmonicOn_const 0 W).subharmonicOn, continuousOn_const,
        fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
    have hℱ_sup : ∀ a ∈ ℱ, ∀ b ∈ ℱ, a ⊔ b ∈ ℱ := fun a ha b hb ↦
      ⟨ha.1.sup hWo hb.1, ha.2.1.sup hb.2.1,
        fun z hz ↦ max_le (ha.2.2.1 z hz) (hb.2.2.1 z hz),
        fun z ↦ max_le (ha.2.2.2 z) (hb.2.2.2 z)⟩
    have hℱ_lift : ∀ a ∈ ℱ, ∀ (q : S) (dq : CoordDisc S q),
        dq.closedDisc 1 ⊆ W → discLift dq a ∈ ℱ := fun a ha q dq hdq ↦ by
      refine ⟨surfaceSubharmonicOn_discLift dq hWo ha.1 hdq, fun z hzE ↦ ?_, fun z hz ↦ ?_,
        fun z ↦ (discLift_mono dq (ha.2.1.mono ((dq.circle_subset_closedDisc 1).trans
          (hdq.trans hW_sub_E))) continuousOn_const ha.2.2.2 z).trans_eq <| by
            by_cases hzD : z ∈ dq.disc 1
            · rw [discLift_eq_of_mem dq _ hzD]
              exact TauCeti.planarPoissonIntegral_const (a := 1) (by
                rw [abs_one, mem_ball_zero_iff]; exact ((dq.mem_disc_iff (by norm_num)).mp hzD).2)
            · exact discLift_eq_of_notMem dq _ hzD⟩
      · by_cases hzW : z ∈ W
        · exact ((continuousOn_discLift dq ha.1.1 hdq).continuousAt
            (hWo.mem_nhds hzW)).continuousWithinAt
        · have hz_out : z ∈ (dq.closedDisc 1)ᶜ := fun h ↦ hzW (hdq h)
          refine (ha.2.1 z hzE).congr_of_eventuallyEq ?_
            (discLift_eq_of_notMem dq a fun h ↦ hz_out (dq.disc_subset_closedDisc 1 h))
          filter_upwards [nhdsWithin_le_nhds
            ((isOpen_compl_closedDisc dq (by norm_num)).mem_nhds hz_out)] with w hw
          exact discLift_eq_of_notMem dq a fun h ↦ hw (dq.disc_subset_closedDisc 1 h)
      · rw [discLift_eq_of_notMem dq a fun h ↦
          (hdq (dq.disc_subset_closedDisc 1 h)) (d₀.circle_subset_closedDisc _ hz)]
        exact ha.2.2.1 z hz
    have hbdd_ℱ : ∀ z ∈ W, BddAbove ((fun a ↦ a z) '' ℱ) := fun z _ ↦
      ⟨1, by rintro _ ⟨a, ha, rfl⟩; exact ha.2.2.2 z⟩
    have hc1_sub_W : d₀.circle 1 ⊆ W := fun _ ⟨z, hz, h⟩ hcl ↦ by
      have hle := ((d₀.mem_closedDisc_iff (by norm_num)).mp (h ▸ hcl)).2
      rw [d₀.chart.right_inv (d₀.closedBall_subset_target (by norm_num)
        (sphere_subset_closedBall hz)), mem_sphere_zero_iff_norm.mp hz] at hle
      norm_num at hle
    have h1_mem : d₀.chart.symm (1 : ℂ) ∈ W := hc1_sub_W ⟨1, by simp, rfl⟩
    have hω_harm : SurfaceHarmonicOn (perronSup ℱ) W :=
      ((perron_dichotomy hWo hW_conn ⟨0, h0_mem⟩ (fun _ ha ↦ ha.1) hℱ_sup hℱ_lift).resolve_right
        fun hunb' ↦ hunb' _ h1_mem (hbdd_ℱ _ h1_mem)).2
    let ω : S → ℝ := perronSup ℱ
    have hB_pos : 0 < B - u x₀ := by linarith [hB y₀]
    let u₁ : S → ℝ := fun z ↦ (B - u x₀)⁻¹ * (u z - u x₀)
    have hu₁_mem : u₁ ∈ ℱ :=
      ⟨(((hu.mono (subset_univ _)).sub_harmonicOn hWo
          (surfaceHarmonicOn_const (u x₀) W)).const_smul (inv_nonneg.mpr hB_pos.le)).congr hWo
          fun _ _ ↦ rfl,
        continuousOn_const.mul ((hu.1.mono (subset_univ _)).sub continuousOn_const),
        fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hB_pos.le)
          (sub_nonpos.mpr (hx₀_max hz)),
        fun z ↦ by dsimp only [u₁]; rw [inv_mul_le_iff₀ hB_pos]; linarith [hB z]⟩
    have hω_pos := pos_of_harmonic_nonneg hWo hW_conn hω_harm
      (fun z hz ↦ le_csSup (hbdd_ℱ z hz) ⟨0, h0_mem, rfl⟩) hy₀W
      ((mul_pos (inv_pos.mpr hB_pos) (sub_pos.mpr hy₀_gt)).trans_le
        (le_csSup (hbdd_ℱ y₀ hy₀W) ⟨u₁, hu₁_mem, rfl⟩)).ne'
    obtain ⟨xα, hxα_mem, hxα_min⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_isMinOn
        (circle_nonempty d₀ zero_le_one) (hω_harm.continuousOn.mono hc1_sub_W)
    let α : ℝ := ω xα
    have hα_pos : 0 < α := hω_pos xα (hc1_sub_W hxα_mem)
    refine hunb _ (green_symm_ne_center d₀ (by norm_num) one_ne_zero) ⟨Real.log 2 / α, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let vp : S → ℝ := v ⊔ 0
    have hvp : vp ∈ greenFamily d₀ := greenFamily_sup d₀ hv (zero_mem_greenFamily d₀)
    have ⟨hvp_sub, ⟨K, hK, hvp0⟩, _⟩ := hvp
    have hE_sub_p : E ⊆ ({p}ᶜ : Set S) := fun z hz hp ↦
      hz ((mem_singleton_iff.mp hp).symm ▸ d₀.center_mem_disc (by norm_num))
    obtain ⟨xM, hxM_mem, hxM_max⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 : ℝ) ≤ 2)).exists_isMaxOn
        (circle_nonempty d₀ zero_le_one)
        (hvp_sub.1.mono (hc1_sub_W.trans (hW_sub_E.trans hE_sub_p)))
    obtain ⟨xm, hxm_mem, hxm_max⟩ :=
      (d₀.isCompact_circle (by norm_num : (1 / 2 : ℝ) ≤ 2)).exists_isMaxOn
        (circle_nonempty d₀ (by norm_num))
        (hvp_sub.1.mono fun z hz ↦ hE_sub_p fun hD ↦ by
          linarith [((d₀.mem_circle_iff (by norm_num)).mp hz).2,
            ((d₀.mem_disc_iff (by norm_num)).mp hD).2])
    let M : ℝ := vp xM
    let m : ℝ := vp xm
    have hm_nonneg : 0 ≤ m := le_max_right (v xm) 0
    have hm_le : m ≤ M + Real.log 2 := by
      obtain ⟨zm, hzm_sph, hzm_eq⟩ := hxm_mem
      have hzmn := mem_sphere_zero_iff_norm.mp hzm_sph
      have hle := green_add_log_le_on_unitBall d₀ hvp (fun _ hz ↦ hxM_max hz) zm
        ⟨by rw [mem_ball_zero_iff, hzmn]; norm_num, fun h0 ↦ by
          rw [mem_singleton_iff.mp h0, norm_zero] at hzmn; norm_num at hzmn⟩
      rw [hzm_eq, hzmn, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hle
      linarith
    have hvp_le_a : ∀ a ∈ ℱ, ∀ z ∈ W, vp z + m * a z ≤ m := fun a ha ↦ by
      by_contra! ⟨z, hzW, hgt⟩
      let φ : S → ℝ := fun w ↦ vp w + m * a w
      have hφ_sub : SurfaceSubharmonicOn φ W :=
        (surfaceSubharmonicOn_add hWo (hvp_sub.mono (hW_sub_E.trans hE_sub_p))
          (ha.1.const_smul hm_nonneg)).congr hWo fun _ _ ↦ rfl
      have hφ_cont : ContinuousOn φ E :=
        (hvp_sub.1.mono hE_sub_p).add (continuousOn_const.mul ha.2.1)
      have hφ_circ : ∀ w ∈ d₀.circle (1 / 2 : ℝ), φ w ≤ m := fun w hw ↦ by
        have : vp w ≤ m := hxm_max hw; dsimp only [φ]; nlinarith [ha.2.2.1 w hw]
      have hφ_out : ∀ w, w ∉ K → φ w ≤ m := fun w hw ↦ by
        dsimp only [φ]; nlinarith [hvp0 w hw, ha.2.2.2 w]
      have hzK : z ∈ K := by_contra fun h ↦ by linarith [hφ_out z h]
      have hE_closed : IsClosed E := (d₀.isOpen_disc (by norm_num)).isClosed_compl
      obtain ⟨z₀, hz₀, hz₀_max⟩ := (hK.inter_right hE_closed).exists_isMaxOn
        ⟨z, hzK, hW_sub_E hzW⟩ (hφ_cont.mono inter_subset_right)
      have hφ_gt : m < φ z₀ := hgt.trans_le (hz₀_max ⟨hzK, hW_sub_E hzW⟩)
      have hz₀W : z₀ ∈ W := (hE_or hz₀.2).resolve_right fun hC ↦ by linarith [hφ_circ z₀ hC]
      have hconst := hφ_sub.eqOn_const_of_isMaxOn hWo hW_conn hz₀W fun w hwW ↦
        if hwK : w ∈ K then hz₀_max ⟨hwK, hW_sub_E hwW⟩ else (hφ_out w hwK).trans hφ_gt.le
      obtain ⟨ξ, hξcl, hξW⟩ := Set.not_subset.mp fun h ↦
        ((isClopen_iff.mp ⟨closure_subset_iff_isClosed.mp h, hWo⟩).resolve_left
          (Set.Nonempty.ne_empty ⟨_, h1_mem⟩) ▸ mem_univ p : p ∈ W)
          (d₀.disc_subset_closedDisc _ (d₀.center_mem_disc (by norm_num)))
      have hclE : closure W ⊆ E := closure_minimal hW_sub_E hE_closed
      have hφξ := Set.EqOn.of_subset_closure (show EqOn φ (fun _ ↦ φ z₀) W from hconst)
        (hφ_cont.mono hclE) continuousOn_const subset_closure Subset.rfl hξcl
      linarith [hφ_circ ξ ((hE_or (hclE hξcl)).resolve_left hξW)]
    have hMm : M + m * ω xM ≤ m := by
      rcases hm_nonneg.lt_or_eq with hm0 | hm0
      · have hle : ω xM ≤ (m - M) / m := csSup_le ⟨0, 0, h0_mem, rfl⟩ <| by
          rintro _ ⟨a, ha, rfl⟩
          rw [le_div_iff₀ hm0]; linarith [hvp_le_a a ha xM (hc1_sub_W hxM_mem)]
        rw [le_div_iff₀ hm0] at hle; linarith
      · have := hvp_le_a 0 h0_mem xM (hc1_sub_W hxM_mem); simp only [← hm0] at this ⊢; linarith
    have hα_le : α ≤ ω xM := hxα_min hxM_mem
    have hM_bound : M ≤ Real.log 2 / α := by
      have : M + m * α ≤ m := by nlinarith
      rw [le_div_iff₀ hα_pos]; nlinarith [show M ≤ m by nlinarith]
    exact ((le_max_left (v _) 0).trans (hxM_max ⟨1, by simp, rfl⟩)).trans hM_bound
  have hconst := hu.eqOn_const_of_isMaxOn isOpen_univ isPreconnected_univ (mem_univ x₀) fun z _ ↦
    if hz : z ∈ d₀.closedDisc (1 / 2 : ℝ) then hle_in z hz else hle_out z hz
  exact (hconst x (mem_univ x)).trans (hconst y (mem_univ y)).symm

theorem parabolicMaxPrinciple_of_liouville (hL : ParabolicLiouville S) :
    ParabolicMaxPrinciple S := by
  intro q d r hr0 hr2 u hu_sub hu_cont ⟨B, hB⟩ M hM
  classical
  let v : S → ℝ := fun x ↦ if x ∈ d.disc r then M else max (u x) M
  have hv_on_closed : ∀ x ∈ d.closedDisc r, v x = M := fun x hx ↦ by
    by_cases hxD : x ∈ d.disc r
    · simp [v, hxD]
    · simp [v, hxD, hM x (closedDisc_sdiff_disc d hr0 hr2.le hx hxD)]
  have hv_cont : ContinuousOn v univ := by
    rw [show (univ : Set S) = (d.disc r)ᶜ ∪ d.closedDisc r by
      ext y; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
      exact (em (y ∈ d.disc r)).symm.imp_right fun h ↦ d.disc_subset_closedDisc r h]
    exact (continuousOn_union_iff_of_isClosed (d.isOpen_disc hr2.le).isClosed_compl
      (d.isCompact_closedDisc hr2.le).isClosed).mpr
      ⟨(hu_cont.sup (continuousOn_const (c := M))).congr fun y hy ↦ by
          simp [v, show y ∉ d.disc r from hy],
        continuousOn_const.congr fun y hy ↦ hv_on_closed y hy⟩
  have hv_sub : SurfaceSubharmonicOn v univ := ⟨hv_cont, fun e he ↦ by
    have hcont_e : ContinuousOn (v ∘ e.symm) (e.symm ⁻¹' (univ : Set S) ∩ e.target) :=
      hv_cont.comp (e.continuousOn_symm.mono inter_subset_right) fun _ _ ↦ trivial
    refine ⟨hcont_e, fun z hz ↦ ?_⟩
    by_cases hzcl : e.symm z ∈ d.closedDisc r
    · exact ((harmonicOnNhd_const M).subharmonicOn).frequently_le_circleAverage_of_le
        (by simpa using e.open_target) hcont_e
        (fun w _ ↦ by by_cases hw : e.symm w ∈ d.disc r <;> simp [v, hw]) hz (hv_on_closed _ hzcl)
    · have hWo := isOpen_compl_closedDisc d hr2.le
      exact (((hu_sub.sup hWo (surfaceHarmonicOn_const M _).subharmonicOn).congr hWo fun y hy ↦ by
        simp [v, show y ∉ d.disc r from fun hD ↦ hy (d.disc_subset_closedDisc r hD)]).2
        e he).frequently_le_circleAverage z ⟨hzcl, hz.2⟩⟩
  intro x hxE
  have hconst := hL v hv_sub ⟨max B M, fun y ↦ by
    by_cases hy : y ∈ d.disc r
    · simp [v, hy]
    · simp only [v, if_neg hy]; exact max_le_max (hB y hy) le_rfl⟩ x q
  rw [hv_on_closed q (d.disc_subset_closedDisc r (d.center_mem_disc hr0))] at hconst
  simp only [v, if_neg (show x ∉ d.disc r from hxE)] at hconst
  exact (le_max_left (u x) M).trans_eq hconst

end Parabolic

section MainDichotomy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]

theorem bounded_holomorphic_or_parabolic [SimplyConnectedSpace S] :
    (∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      ∃ x y, f x ≠ f y) ∨ (ParabolicLiouville S ∧ ParabolicMaxPrinciple S) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨d, _⟩ := exists_coordDisc p univ_mem
  rcases greenFamily_dichotomy d with ⟨hbdd, hg_harm⟩ | hunb
  · obtain ⟨f, hf, hp, hnorm, hb⟩ := exists_green_map d hbdd hg_harm
    let q := d.chart.symm 1
    have hq : q ≠ p := by
      have h := d.chart.right_inv (d.ball_subset_target le_rfl
        (show 1 ∈ ball (0 : ℂ) 2 by simp))
      change d.chart q = 1 at h
      intro he
      rw [he, d.map_center] at h
      exact zero_ne_one h
    refine Or.inl ⟨f, hf, fun x ↦ (hb x).le, q, p, ?_⟩
    intro he
    have hn := hnorm q hq
    rw [he, hp, norm_zero] at hn
    exact (Real.exp_pos _).ne' hn.symm
  · have hL := parabolicLiouville_of_unbounded d hunb
    exact Or.inr ⟨hL, parabolicMaxPrinciple_of_liouville hL⟩

end MainDichotomy

end Complex.Uniformization

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/SchwarzAlternating.lean
section SchwarzAlternating

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

private lemma cont_comp_symm {p : S} (d : CoordDisc S p) {h : S → ℝ} {r : ℝ} (hr : r ≤ 2)
    (hh : ContinuousOn h (d.circle r)) : ContinuousOn (h ∘ d.chart.symm) (sphere (0 : ℂ) r) :=
  hh.comp (d.chart.continuousOn_symm.mono
    (sphere_subset_closedBall.trans (d.closedBall_subset_target hr))) fun z hz ↦ ⟨z, hz, rfl⟩

private lemma circleInt_symm {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) : CircleIntegrable (h ∘ d.chart.symm) 0 1 :=
  (abs_one (α := ℝ) ▸ cont_comp_symm d (by norm_num) hh).circleIntegrable'

private lemma exists_min_max_circle {p : S} (d : CoordDisc S p) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    {f : S → ℝ} (hf : ContinuousOn f (d.circle r)) :
    ∃ x₁ ∈ d.circle r, ∃ x₂ ∈ d.circle r, ∀ x ∈ d.circle r, f x₁ ≤ f x ∧ f x ≤ f x₂ := by
  have hne : (d.circle r).Nonempty := ⟨d.chart.symm r, r, by simp [hr0], rfl⟩
  obtain ⟨x₁, hx₁, hmin⟩ := (d.isCompact_circle hr2).exists_isMinOn hne hf
  obtain ⟨x₂, hx₂, hmax⟩ := (d.isCompact_circle hr2).exists_isMaxOn hne hf
  exact ⟨x₁, hx₁, x₂, hx₂, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma closedDisc_eq_union {p : S} (d : CoordDisc S p) {r : ℝ} (hr : r ≤ 2) :
    d.closedDisc r = d.disc r ∪ d.circle r := by
  ext x
  simp [d.mem_closedDisc_iff hr, d.mem_disc_iff hr, d.mem_circle_iff hr, le_iff_lt_or_eq,
    and_or_left]

private lemma compl_disc_eq {p : S} (d : CoordDisc S p) {r : ℝ} (hr : r ≤ 2) :
    (d.disc r)ᶜ = (d.closedDisc r)ᶜ ∪ d.circle r := by
  ext x
  by_cases hx : x ∈ d.chart.source <;>
    simp [d.mem_disc_iff hr, d.mem_closedDisc_iff hr, d.mem_circle_iff hr, hx, not_lt,
      le_iff_lt_or_eq, eq_comm]
  tauto

private lemma chart_mem_ball_one {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart x ∈ ball (0 : ℂ) |(1 : ℝ)| := by
  simpa using ((d.mem_disc_iff (by norm_num)).mp hx).2

lemma continuousOn_discLift_closedDisc {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) :
    ContinuousOn (discLift d h) (d.closedDisc 1) := by
  have hde := closedDisc_eq_union d (r := 1) (by norm_num)
  intro x hx
  by_cases hxD : x ∈ d.disc 1
  · exact ((discLift_harmonicOn d hh).continuousOn.continuousAt
      ((d.isOpen_disc (by norm_num)).mem_nhds hxD)).continuousWithinAt
  · have hxC : x ∈ d.circle 1 := (hde ▸ hx).resolve_left hxD
    obtain ⟨hxs, hxn⟩ := (d.mem_circle_iff (by norm_num)).mp hxC
    rw [hde]
    simp_rw [continuousWithinAt_union, ContinuousWithinAt, discLift_eq_of_notMem d h hxD]
    refine ⟨?_, (hh x hxC).congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦
      (discLift_eq_of_notMem d h fun hD ↦ by
        linarith [((d.mem_disc_iff (by norm_num)).mp hD).2,
          ((d.mem_circle_iff (by norm_num)).mp hy).2]).symm)⟩
    have hlim := TauCeti.tendsto_planarPoissonIntegral
      (abs_one (α := ℝ) ▸ cont_comp_symm d (by norm_num) hh) (by simpa using hxn)
    have hct : Tendsto d.chart (𝓝[d.disc 1] x) (𝓝[ball (0 : ℂ) |(1 : ℝ)|] (d.chart x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((d.chart.continuousAt hxs).mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ chart_mem_ball_one d hy)
    simpa [d.chart.left_inv hxs] using (hlim.comp hct).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (discLift_eq_of_mem d h hy).symm)

private lemma discLift_add {p : S} (d : CoordDisc S p) {h₁ h₂ : S → ℝ}
    (hh₁ : ContinuousOn h₁ (d.circle 1)) (hh₂ : ContinuousOn h₂ (d.circle 1)) (x : S) :
    discLift d (h₁ + h₂) x = discLift d h₁ x + discLift d h₂ x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx]
    exact TauCeti.planarPoissonIntegral_add (circleInt_symm d hh₁) (circleInt_symm d hh₂)
      (by simpa using ((d.mem_disc_iff (by norm_num)).mp hx).2.ne)
  · simp [discLift_eq_of_notMem d _ hx]

private lemma discLift_smul {p : S} (d : CoordDisc S p) (a : ℝ) (h : S → ℝ) (x : S) :
    discLift d (a • h) x = a * discLift d h x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx]
    exact TauCeti.planarPoissonIntegral_smul a (h ∘ d.chart.symm) 0 1 (d.chart x)
  · simp [discLift_eq_of_notMem d _ hx]

private lemma discLift_le_of_circle {p : S} (d : CoordDisc S p) {h : S → ℝ} {M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, h x ≤ M)
    {x : S} (hx : x ∈ d.disc 1) : discLift d h x ≤ M := by
  rw [discLift_eq_of_mem d h hx, ← TauCeti.planarPoissonIntegral_const (chart_mem_ball_one d hx) M]
  exact TauCeti.planarPoissonIntegral_mono (circleInt_symm d hh) (circleIntegrable_const M 0 1)
    (chart_mem_ball_one d hx) fun z hz ↦ hb _ ⟨z, by rwa [abs_one] at hz, rfl⟩

private lemma discLift_bounds {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M)
    {x : S} (hx : x ∈ d.closedDisc 1) :
    m ≤ discLift d h x ∧ discLift d h x ≤ M := by
  by_cases hxD : x ∈ d.disc 1
  · have hlo := discLift_le_of_circle d (hh.const_smul (-1 : ℝ)) (M := -m)
      (fun y hy ↦ by simpa using (hb y hy).1) hxD
    rw [discLift_smul] at hlo
    exact ⟨by linarith, discLift_le_of_circle d hh (fun y hy ↦ (hb y hy).2) hxD⟩
  · rw [discLift_eq_of_notMem d h hxD]
    exact hb x ((closedDisc_eq_union d (r := 1) (by norm_num) ▸ hx).resolve_left hxD)

private lemma le_of_limsup_le_circle (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hu_sub : SurfaceSubharmonicOn u (d.closedDisc (1 / 2))ᶜ)
    (hu_bdd : ∃ B : ℝ, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, u x ≤ B)
    {M : ℝ} (hlim : ∀ ξ ∈ d.circle (1 / 2), ∀ ε > 0,
      ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, u x ≤ M + ε) :
    ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, u x ≤ M := by
  intro x hxW
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let U : Set S := {y : S | ∀ᶠ z in 𝓝 y, z ∈ (d.closedDisc (1 / 2))ᶜ → u z ≤ M + ε}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h ↦ h.eventually_nhds
  let O : Set ℂ := ball (0 : ℂ) 1 ∩ d.chart.symm ⁻¹' U
  have hOo : IsOpen O := (d.chart.continuousOn_symm.mono
    (d.ball_subset_target (by norm_num))).isOpen_inter_preimage isOpen_ball hUo
  have hsphO : sphere (0 : ℂ) (1 / 2) ⊆ O := fun z hz ↦
    ⟨by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; norm_num,
      eventually_nhdsWithin_iff.mp (hlim _ ⟨z, hz, rfl⟩ ε hε)⟩
  obtain ⟨w, ⟨⟨hw1, hw2⟩, hwO⟩, hmin⟩ :=
    (((isCompact_closedBall (0 : ℂ) 1).diff (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))).diff
      hOo).exists_isMinOn
      ⟨(1 : ℂ), ⟨by simp, by simp; norm_num⟩, fun h ↦ by simpa using h.1⟩
      continuous_norm.continuousOn
  have hw_gt : 1 / 2 < ‖w‖ := lt_of_le_of_ne (not_lt.mp (by simpa using hw2)) fun h ↦
    hwO (hsphO (mem_sphere_zero_iff_norm.mpr h.symm))
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw1
  let r := (1 / 2 + ‖w‖) / 2
  have hr : 1 / 2 < r ∧ r < 1 := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hA : ∀ y ∈ d.closedDisc r, y ∈ (d.closedDisc (1 / 2))ᶜ → u y ≤ M + ε := fun y hy hyW ↦ by
    obtain ⟨hys, hle⟩ := (d.mem_closedDisc_iff (by linarith)).mp hy
    have hgt : 1 / 2 < ‖d.chart y‖ := not_le.mp fun h ↦
      hyW ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hys, h⟩)
    have hzO : d.chart y ∈ O := by_contra fun hzO ↦ by
      have : ‖w‖ ≤ ‖d.chart y‖ := hmin ⟨⟨mem_closedBall_zero_iff.mpr (by linarith),
        by simp; linarith⟩, hzO⟩
      dsimp only [r] at hle; linarith
    exact (by simpa [d.chart.left_inv hys] using hzO.2 : y ∈ U).self_of_nhds hyW
  by_cases hxDr : x ∈ d.disc r
  · exact hA x (d.disc_subset_closedDisc r hxDr) hxW
  · have hr_sub : (d.disc r)ᶜ ⊆ (d.closedDisc (1 / 2))ᶜ :=
      compl_subset_compl.mpr (image_mono (closedBall_subset_ball hr.1))
    exact hMP p d r (by linarith) (by linarith) u
      (hu_sub.mono ((compl_subset_compl.mpr (d.disc_subset_closedDisc r)).trans hr_sub))
      (hu_sub.1.mono hr_sub) (hu_bdd.imp fun B hB y hy ↦ hB y (hr_sub hy)) (M + ε)
      (fun y hy ↦ hA y (d.circle_subset_closedDisc r hy) fun hcl ↦ by
        linarith [((d.mem_circle_iff (by linarith)).mp hy).2,
          ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2]) x hxDr

private lemma exists_ext_barrier [T2Space S] {p : S} (d : CoordDisc S p) {g : S → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) (hmM : ∀ η ∈ d.circle (1 / 2), m ≤ g η ∧ g η ≤ M)
    {ξ : S} (hξ : ξ ∈ d.circle (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : S → ℝ,
      (∀ v, SurfaceSubharmonicOn v (d.closedDisc (1 / 2))ᶜ →
        SurfaceSubharmonicOn (v + b) (d.closedDisc (1 / 2))ᶜ) ∧
      (∃ B, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, b x ≤ B) ∧
      (∀ η ∈ d.circle (1 / 2), ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] η, b x ≤ g η) ∧
      (∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, g ξ - ε < b x) := by
  obtain ⟨hξ_src, hξ_norm⟩ := (d.mem_circle_iff (by norm_num)).mp hξ
  let w₀ := d.chart ξ
  have hw0 : w₀ ≠ 0 := fun h ↦ by simp [w₀, h] at hξ_norm
  let β : ℂ → ℝ := fun z ↦ (1 - w₀ / z).re
  have hβ_eq : ∀ z : ℂ, z ≠ 0 → β z * (2 * ‖z‖ ^ 2) = ‖z‖ ^ 2 - 1 / 4 + ‖z - w₀‖ ^ 2 :=
    fun z hz ↦ by
      have h1 : Complex.normSq w₀ = 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq, show ‖w₀‖ = 1 / 2 from hξ_norm]; norm_num
      simp only [β, Complex.sub_re, Complex.one_re, Complex.div_re, ← Complex.normSq_eq_norm_sq]
      field_simp [(Complex.normSq_pos.mpr hz).ne']
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h1 ⊢
      ring_nf at h1 ⊢; linarith
  have hβ_nn : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → 0 ≤ β z := fun z hz ↦ by
    have := hβ_eq z (norm_ne_zero_iff.mp (by linarith))
    nlinarith [sq_nonneg (‖z‖ - 1 / 2), sq_nonneg ‖z - w₀‖]
  obtain ⟨δ₀, hδ₀, hδ₀_g⟩ := Metric.continuousWithinAt_iff.mp
    (cont_comp_symm d (by norm_num) hg w₀ (mem_sphere_zero_iff_norm.mpr hξ_norm))
    (ε / 2) (half_pos hε)
  let δ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  let A := 2 * (M - m + 1) / δ ^ 2
  have hA_pos : 0 < A := div_pos (by linarith [hmM ξ hξ]) (sq_pos_of_pos hδ_pos)
  let φ : ℂ → ℝ := fun z ↦ g ξ - ε / 2 - A * β z
  have hφ_harm : HarmonicOnNhd φ ({0}ᶜ : Set ℂ) :=
    (harmonicOnNhd_const _).sub (HarmonicOnNhd.const_smul (c := A) fun _ hz ↦
      (analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).harmonicAt_re)
  have hφ_far : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → δ ≤ ‖z - w₀‖ → φ z < m := fun z hz1 hz2 hzw ↦ by
    have := hβ_eq z (norm_ne_zero_iff.mp (by linarith))
    have h3 : δ ^ 2 / 2 ≤ β z := by
      nlinarith [sq_nonneg (‖z‖ - 1 / 2), sq_nonneg (‖z - w₀‖ - δ),
        mul_le_mul_of_nonneg_left (show ‖z‖ ^ 2 ≤ 1 by nlinarith) (hβ_nn z hz1)]
    have h4 := mul_le_mul_of_nonneg_left h3 hA_pos.le
    rw [show A * (δ ^ 2 / 2) = M - m + 1 by dsimp only [A]; field_simp] at h4
    dsimp only [φ]; linarith [(hmM ξ hξ).2]
  have hφ_c : ∀ {y}, y ∈ d.chart.source → d.chart y ≠ 0 → ContinuousAt (fun x ↦ φ (d.chart x)) y :=
    fun hys h0 ↦ (hφ_harm _ h0).1.continuousAt.comp (d.chart.continuousAt hys)
  let b : S → ℝ :=
    fun x ↦ @ite _ (x ∈ d.disc 1) (Classical.propDecidable _) (max (φ (d.chart x)) m) m
  have hb_max : ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, b x ≤ max (g ξ - ε / 2) m := fun x hxW ↦ by
    by_cases hxD : x ∈ d.disc 1
    · simp only [b, if_pos hxD]
      have := hβ_nn (d.chart x) (not_le.mp fun h ↦ hxW ((d.mem_closedDisc_iff (by norm_num)).mpr
        ⟨d.disc_subset_source (by norm_num) hxD, h⟩)).le
      exact max_le_max (by dsimp only [φ]; nlinarith) le_rfl
    · simp [b, if_neg hxD]
  refine ⟨b, fun v hv ↦ ?_, ⟨_, hb_max⟩, fun η hη ↦ ?_, ?_⟩
  · have hW₂_cl : IsClosed (d.closedDisc (1 / 2)) := (d.isCompact_closedDisc (by norm_num)).isClosed
    have hne0 : ∀ {y}, y ∈ d.chart.source → y ∈ (d.closedDisc (1 / 2))ᶜ → d.chart y ≠ 0 :=
      fun hys hyW h0 ↦ hyW ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hys, by simp [h0]⟩)
    have hadd : ∀ {V}, IsOpen V → V ⊆ (d.closedDisc (1 / 2))ᶜ →
        (∀ y ∈ V, b y = m) → SurfaceSubharmonicOn (v + b) V := fun hVo hsub heq ↦
      ((hv.mono hsub).sub_harmonicOn hVo (surfaceHarmonicOn_const (-m) _)).congr hVo
        fun y hy ↦ by simp [heq y hy]
    refine surfaceSubharmonicOn_of_open_cover fun x hxW ↦ ?_
    by_cases hxD : x ∈ d.disc 1
    · let U₁ := d.disc 1 \ d.closedDisc (1 / 2)
      have hU₁o : IsOpen U₁ := (d.isOpen_disc (by norm_num)).sdiff hW₂_cl
      have hφs : SurfaceHarmonicOn (fun y ↦ φ (d.chart y)) U₁ :=
        surfaceHarmonicOn_of_locally fun y ⟨hyD, hyW⟩ ↦
          have hys := d.disc_subset_source (by norm_num) hyD
          ⟨d.chart, d.mem_atlas, hys,
            (harmonicAt_congr_nhds <| Eventually.mono (d.chart.open_target.mem_nhds
              (d.chart.map_source hys)) fun z hz ↦ congrArg φ (d.chart.right_inv hz)).2
            (hφ_harm _ (hne0 hys hyW))⟩
      have hv₁ : SurfaceSubharmonicOn v U₁ := hv.mono fun _ h ↦ h.2
      refine ⟨U₁, hU₁o, ⟨hxD, hxW⟩, fun _ h ↦ h.2,
        ((hv₁.sub_harmonicOn hU₁o hφs.neg).sup hU₁o
          (hv₁.sub_harmonicOn hU₁o (surfaceHarmonicOn_const (-m) U₁))).congr hU₁o fun y hy ↦ ?_⟩
      simp only [b, Pi.add_apply, if_pos hy.1, Pi.sup_apply, Pi.sub_apply, sub_neg_eq_add]
      exact (max_add_add_left (v y) (φ (d.chart y)) m).symm
    · by_cases hxcl : x ∈ d.closedDisc 1
      · let A₀ := d.chart.source \ d.closedDisc (1 / 2)
        have hAo : IsOpen A₀ := d.chart.open_source.sdiff hW₂_cl
        let V := {y ∈ A₀ | φ (d.chart y) < m}
        have hVo : IsOpen V := ContinuousOn.isOpen_inter_preimage (s := A₀)
          (fun y hy ↦ (hφ_c hy.1 (hne0 hy.1 hy.2)).continuousWithinAt) hAo isOpen_Iio
        obtain ⟨hxs, hxn⟩ := (d.mem_circle_iff (by norm_num)).mp
          ((closedDisc_eq_union d (r := 1) (by norm_num) ▸ hxcl).resolve_left hxD)
        refine ⟨V, hVo, ⟨⟨hxs, hxW⟩, hφ_far _ (by linarith) hxn.le
          (by linarith [norm_sub_norm_le (d.chart x) w₀])⟩, fun _ h ↦ h.1.2,
          hadd hVo (fun _ h ↦ h.1.2) fun y hy ↦ by
            by_cases hyD : y ∈ d.disc 1 <;> simp [b, hyD, max_eq_right hy.2.le]⟩
      · have hVo : IsOpen (d.closedDisc 1)ᶜ :=
          (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
        have hsub : (d.closedDisc 1)ᶜ ⊆ (d.closedDisc (1 / 2))ᶜ :=
          compl_subset_compl.mpr (image_mono (closedBall_subset_closedBall (by norm_num)))
        exact ⟨(d.closedDisc 1)ᶜ, hVo, hxcl, hsub, hadd hVo hsub fun y hy ↦
          if_neg fun hD ↦ hy (d.disc_subset_closedDisc 1 hD)⟩
  · obtain ⟨hη_src, hη_norm⟩ := (d.mem_circle_iff (by norm_num)).mp hη
    by_cases hnear : ‖d.chart η - w₀‖ < δ
    · have h1 := hδ₀_g (mem_sphere_zero_iff_norm.mpr hη_norm)
        (by rw [dist_eq_norm]; exact hnear.trans_le (min_le_left _ _))
      simp only [comp_apply, w₀, d.chart.left_inv hη_src, d.chart.left_inv hξ_src,
        Real.dist_eq, abs_lt] at h1
      exact eventually_of_mem self_mem_nhdsWithin fun x hxW ↦
        (hb_max x hxW).trans (max_le (by linarith) (hmM η hη).1)
    · filter_upwards [nhdsWithin_le_nhds <|
        (hφ_c hη_src fun h ↦ by simp [h] at hη_norm).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (hφ_far _ hη_norm.ge (by linarith) (not_lt.mp hnear)))] with x hx
      change φ (d.chart x) < m at hx
      by_cases hxD : x ∈ d.disc 1 <;> simp [b, hxD, max_eq_right hx.le, (hmM η hη).1]
  · filter_upwards [nhdsWithin_le_nhds <| (hφ_c hξ_src hw0).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by change g ξ - ε < φ w₀; simp [φ, β, div_self hw0]; linarith)),
      nhdsWithin_le_nhds <| (d.isOpen_disc (r := 1) (by norm_num)).mem_nhds
        ((d.mem_disc_iff (by norm_num)).mpr ⟨hξ_src, by linarith⟩)] with x hxφ hxD
    simp only [b, if_pos hxD]
    exact hxφ.trans_le (le_max_left _ _)

private def extDirichletFamily {p : S} (d : CoordDisc S p) (g : S → ℝ) : Set (S → ℝ) :=
  {v : S → ℝ | SurfaceSubharmonicOn v (d.closedDisc (1 / 2))ᶜ ∧
    (∃ B : ℝ, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, v x ≤ B) ∧
    ∀ ξ ∈ d.circle (1 / 2), ∀ ε > 0,
      ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, v x ≤ g ξ + ε}

/-- Exterior Dirichlet solution on `(d.disc (1 / 2))ᶜ` with boundary data `g`. -/
def extDirichlet {p : S} (d : CoordDisc S p) (g : S → ℝ) (x : S) : ℝ :=
  @ite _ (x ∈ (d.closedDisc (1 / 2))ᶜ) (Classical.propDecidable _)
    (perronSup (extDirichletFamily d g) x) (g x)

lemma extDirichlet_eq_of_mem_circle {p : S} (d : CoordDisc S p) (g : S → ℝ) {x : S}
    (hx : x ∈ d.circle (1 / 2)) :
    extDirichlet d g x = g x :=
  if_neg fun hxW ↦ hxW (d.circle_subset_closedDisc _ hx)

lemma extDirichlet_spec [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g : S → ℝ} (hg : ContinuousOn g (d.circle (1 / 2))) :
    SurfaceHarmonicOn (extDirichlet d g) (d.closedDisc (1 / 2))ᶜ ∧
    ContinuousOn (extDirichlet d g) (d.disc (1 / 2))ᶜ ∧
    (∀ x ∈ d.circle (1 / 2), extDirichlet d g x = g x) ∧
    (∃ B : ℝ, ∀ x ∈ (d.disc (1 / 2))ᶜ, |extDirichlet d g x| ≤ B) := by
  let W₂ := (d.closedDisc (1 / 2))ᶜ
  let C₂ := d.circle (1 / 2)
  let ℱ := extDirichletFamily d g
  have hW₂o : IsOpen W₂ := (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
  obtain ⟨x_min, -, x_max, -, hmM⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hg
  let m_g := g x_min
  let M_g := g x_max
  have hconst_mem : (fun _ : S ↦ m_g) ∈ ℱ :=
    ⟨(surfaceHarmonicOn_const m_g W₂).subharmonicOn, ⟨m_g, fun _ _ ↦ le_rfl⟩,
      fun ξ hξ ε hε ↦ Eventually.of_forall fun _ ↦ by linarith [(hmM ξ hξ).1]⟩
  have hle_Mg : ∀ v ∈ ℱ, ∀ x ∈ W₂, v x ≤ M_g := fun v hv ↦
    le_of_limsup_le_circle hMP d hv.1 hv.2.1 fun ξ hξ ε hε ↦
      (hv.2.2 ξ hξ ε hε).mono fun _ h ↦ h.trans (by linarith [(hmM ξ hξ).2])
  have hsup : ∀ v ∈ ℱ, ∀ w ∈ ℱ, v ⊔ w ∈ ℱ := fun v hv w hw ↦
    ⟨hv.1.sup hW₂o hw.1,
      let ⟨B₁, hB₁⟩ := hv.2.1; let ⟨B₂, hB₂⟩ := hw.2.1
      ⟨max B₁ B₂, fun x hx ↦ max_le_max (hB₁ x hx) (hB₂ x hx)⟩,
      fun ξ hξ ε hε ↦
        ((hv.2.2 ξ hξ ε hε).and (hw.2.2 ξ hξ ε hε)).mono fun _ h ↦ max_le h.1 h.2⟩
  have hlift : ∀ v ∈ ℱ, ∀ (q : S) (dq : CoordDisc S q), dq.closedDisc 1 ⊆ W₂ →
      discLift dq v ∈ ℱ := fun v hv q dq hdq ↦
    ⟨surfaceSubharmonicOn_discLift dq hW₂o hv.1 hdq,
      hv.2.1.imp fun B hB x hxW ↦ by
        by_cases hxD : x ∈ dq.disc 1
        · exact discLift_le_of_circle dq (hv.1.1.mono ((dq.circle_subset_closedDisc 1).trans hdq))
            (fun y hy ↦ hB y (hdq (dq.circle_subset_closedDisc 1 hy))) hxD
        · rw [discLift_eq_of_notMem dq v hxD]; exact hB x hxW,
      fun ξ hξ ε hε ↦ by
        filter_upwards [hv.2.2 ξ hξ ε hε, nhdsWithin_le_nhds <|
          (dq.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl.mem_nhds
            fun hcl ↦ hdq hcl (d.circle_subset_closedDisc _ hξ)] with x hx hxo
        rwa [discLift_eq_of_notMem dq v fun hD ↦ hxo (dq.disc_subset_closedDisc 1 hD)]⟩
  have hbdd_all : ∀ x ∈ W₂, BddAbove ((fun v ↦ v x) '' ℱ) := fun x hx ↦
    ⟨M_g, by rintro _ ⟨v, hv, rfl⟩; exact hle_Mg v hv x hx⟩
  have hharm_sup : SurfaceHarmonicOn (perronSup ℱ) W₂ := by
    rcases perron_dichotomy hW₂o (isPreconnected_compl_closedDisc d (by norm_num) (by norm_num))
      ⟨_, hconst_mem⟩ (fun v hv ↦ hv.1) hsup hlift with ⟨-, hharm⟩ | hunb
    · exact hharm
    · have hpt : d.chart.symm (1 : ℂ) ∈ W₂ := fun hcl ↦ by
        have h1 := ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2
        rw [d.chart.right_inv (d.closedBall_subset_target (r := 1) (by norm_num) (by simp))] at h1
        norm_num at h1
      exact (hunb _ hpt (hbdd_all _ hpt)).elim
  have hharm : SurfaceHarmonicOn (extDirichlet d g) W₂ :=
    hharm_sup.congr hW₂o fun x hx ↦ by dsimp only [extDirichlet]; exact if_pos hx
  have hC₂_eq : ∀ x ∈ C₂, extDirichlet d g x = g x :=
    fun x hx ↦ extDirichlet_eq_of_mem_circle d g hx
  have htend_W₂ : ∀ ξ ∈ C₂, Tendsto (perronSup ℱ) (𝓝[W₂] ξ) (𝓝 (g ξ)) := fun ξ hξ ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b₁, hb₁_sub, hb₁_bdd, hb₁_le, hb₁_near⟩ := exists_ext_barrier d hg hmM hξ hε
    obtain ⟨b₂, hb₂_sub, ⟨B₂, hB₂⟩, hb₂_le, hb₂_near⟩ :=
      exists_ext_barrier d hg.neg (fun η hη ↦ ⟨neg_le_neg (hmM η hη).2, neg_le_neg (hmM η hη).1⟩)
        hξ hε
    have hb₁_mem : b₁ ∈ ℱ :=
      ⟨zero_add b₁ ▸ hb₁_sub 0 (surfaceHarmonicOn_const 0 W₂).subharmonicOn,
        hb₁_bdd, fun η hη ε' hε' ↦ (hb₁_le η hη).mono fun _ h ↦ by linarith⟩
    filter_upwards [hb₁_near, hb₂_near, self_mem_nhdsWithin] with x h1 h2 hxW
    have hlo : b₁ x ≤ perronSup ℱ x := le_csSup (hbdd_all x hxW) ⟨b₁, hb₁_mem, rfl⟩
    have hhi : perronSup ℱ x ≤ -b₂ x := csSup_le ⟨m_g, _, hconst_mem, rfl⟩ <| by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨B₁, hB₁⟩ := hv.2.1
      have hle : v x + b₂ x ≤ 0 := le_of_limsup_le_circle hMP d (hb₂_sub v hv.1)
        ⟨B₁ + B₂, fun y hy ↦ add_le_add (hB₁ y hy) (hB₂ y hy)⟩
        (fun η hη ε' hε' ↦ ((hv.2.2 η hη ε' hε').and (hb₂_le η hη)).mono fun _ ⟨h1, h2⟩ ↦
          by simp only [Pi.neg_apply] at h2; change v _ + b₂ _ ≤ _; linarith) x hxW
      linarith
    simp only [Pi.neg_apply] at h2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hE₂_eq : (d.disc (1 / 2))ᶜ = W₂ ∪ C₂ := compl_disc_eq d (by norm_num)
  refine ⟨hharm, fun x hxE ↦ ?_, hC₂_eq, max |m_g| |M_g|, fun x hxE ↦ ?_⟩
  · rcases hE₂_eq ▸ hxE with hxW | hxC
    · exact (hharm.continuousOn.continuousAt (hW₂o.mem_nhds hxW)).continuousWithinAt
    · rw [hE₂_eq]
      simp_rw [continuousWithinAt_union, ContinuousWithinAt, hC₂_eq x hxC]
      exact ⟨(htend_W₂ x hxC).congr'
          (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (if_pos hy).symm),
        (hg x hxC).congr'
          (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (hC₂_eq _ hy).symm)⟩
  · have hb : m_g ≤ extDirichlet d g x ∧ extDirichlet d g x ≤ M_g := by
      rcases hE₂_eq ▸ hxE with hxW | hxC
      · dsimp only [extDirichlet]; rw [if_pos hxW]
        exact ⟨le_csSup (hbdd_all x hxW) ⟨fun _ ↦ m_g, hconst_mem, rfl⟩,
          csSup_le ⟨m_g, _, hconst_mem, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hle_Mg v hv x hxW)⟩
      · rw [hC₂_eq x hxC]; exact hmM x hxC
    exact abs_le.mpr ⟨by linarith [neg_abs_le m_g, le_max_left |m_g| |M_g|],
      by linarith [le_abs_self M_g, le_max_right |m_g| |M_g|]⟩

private lemma hMP_half (hMP : ParabolicMaxPrinciple S) {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hh : SurfaceHarmonicOn u (d.closedDisc (1 / 2))ᶜ) (hc : ContinuousOn u (d.disc (1 / 2))ᶜ)
    (hb : ∃ B, ∀ x ∈ (d.disc (1 / 2))ᶜ, |u x| ≤ B) {m M : ℝ}
    (hmM : ∀ x ∈ d.circle (1 / 2), m ≤ u x ∧ u x ≤ M) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, m ≤ u x ∧ u x ≤ M := by
  obtain ⟨B, hB⟩ := hb
  have hup := hMP p d (1 / 2) (by norm_num) (by norm_num) u hh.subharmonicOn hc
    ⟨B, fun x hx ↦ (abs_le.mp (hB x hx)).2⟩ M fun x hx ↦ (hmM x hx).2
  have hlo := hMP p d (1 / 2) (by norm_num) (by norm_num) (-u) hh.neg.subharmonicOn hc.neg
    ⟨B, fun x hx ↦ neg_le.mp (abs_le.mp (hB x hx)).1⟩ (-m) fun x hx ↦ neg_le_neg (hmM x hx).1
  exact fun x hx ↦ ⟨neg_le_neg_iff.mp (hlo x hx), hup x hx⟩

private lemma extDirichlet_unique [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g u : S → ℝ} (hg : ContinuousOn g (d.circle (1 / 2)))
    (hu_h : SurfaceHarmonicOn u (d.closedDisc (1 / 2))ᶜ) (hu_c : ContinuousOn u (d.disc (1 / 2))ᶜ)
    (hu_b : ∃ B, ∀ x ∈ (d.disc (1 / 2))ᶜ, |u x| ≤ B) (hu_e : ∀ x ∈ d.circle (1 / 2), u x = g x) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, u x = extDirichlet d g x := by
  obtain ⟨he_h, he_c, he_e, B₂, hB₂⟩ := extDirichlet_spec hMP d hg
  obtain ⟨B₁, hB₁⟩ := hu_b
  have h := hMP_half hMP d (hu_h.sub he_h) (hu_c.sub he_c)
    ⟨B₁ + B₂, fun x hx ↦ (abs_sub _ _).trans (add_le_add (hB₁ x hx) (hB₂ x hx))⟩
    (m := 0) (M := 0) fun x hx ↦ by simp [hu_e x hx, he_e x hx]
  exact fun x hx ↦ sub_eq_zero.mp (le_antisymm (h x hx).2 (h x hx).1)

private lemma extDirichlet_congr [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g₁ g₂ : S → ℝ}
    (hg₁ : ContinuousOn g₁ (d.circle (1 / 2))) (hg₂ : ContinuousOn g₂ (d.circle (1 / 2)))
    (heq : ∀ x ∈ d.circle (1 / 2), g₁ x = g₂ x) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, extDirichlet d g₁ x = extDirichlet d g₂ x := by
  obtain ⟨h1, h2, h3, h4⟩ := extDirichlet_spec hMP d hg₁
  exact extDirichlet_unique hMP d hg₂ h1 h2 h4 fun x hx ↦ (h3 x hx).trans (heq x hx)

lemma extDirichlet_add [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g₁ g₂ : S → ℝ}
    (hg₁ : ContinuousOn g₁ (d.circle (1 / 2))) (hg₂ : ContinuousOn g₂ (d.circle (1 / 2))) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ,
      extDirichlet d (g₁ + g₂) x = extDirichlet d g₁ x + extDirichlet d g₂ x := by
  obtain ⟨h1a, h1b, h1c, B₁, hB₁⟩ := extDirichlet_spec hMP d hg₁
  obtain ⟨h2a, h2b, h2c, B₂, hB₂⟩ := extDirichlet_spec hMP d hg₂
  exact fun x hx ↦ (extDirichlet_unique hMP d (hg₁.add hg₂) (h1a.add h2a) (h1b.add h2b)
    ⟨B₁ + B₂, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hB₁ y hy) (hB₂ y hy))⟩
    (fun y hy ↦ by simp [h1c y hy, h2c y hy]) x hx).symm

lemma extDirichlet_smul [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) (a : ℝ) {g : S → ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, extDirichlet d (a • g) x = a * extDirichlet d g x := by
  obtain ⟨h1a, h1b, h1c, B, hB⟩ := extDirichlet_spec hMP d hg
  exact fun x hx ↦ (extDirichlet_unique hMP d (hg.const_smul a) (h1a.const_smul a)
    (h1b.const_smul a) ⟨|a| * B, fun y hy ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg a)⟩
    (fun y hy ↦ by simp [h1c y hy]) x hx).symm

private lemma extDirichlet_bounds [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g : S → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) (hb : ∀ x ∈ d.circle (1 / 2), m ≤ g x ∧ g x ≤ M) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, m ≤ extDirichlet d g x ∧ extDirichlet d g x ≤ M := by
  obtain ⟨hh, hc, heq, hB⟩ := extDirichlet_spec hMP d hg
  exact hMP_half hMP d hh hc hB fun x hx ↦ heq x hx ▸ hb x hx

/-- Schwarz alternating operator `extDirichlet d (discLift d h)`. -/
def schwarzOp {p : S} (d : CoordDisc S p) (h : S → ℝ) : S → ℝ :=
  extDirichlet d (discLift d h)

@[simp]
lemma schwarzOp_apply {p : S} (d : CoordDisc S p) (h : S → ℝ) (x : S) :
    schwarzOp d h x = extDirichlet d (discLift d h) x :=
  rfl

lemma circle1_subset_ext {p : S} (d : CoordDisc S p) :
    d.circle 1 ⊆ (d.disc (1 / 2))ᶜ := fun x hx hD ↦ by
  linarith [((d.mem_circle_iff (by norm_num)).mp hx).2,
    ((d.mem_disc_iff (by norm_num)).mp hD).2]

lemma circleHalf_subset_closedDisc1 {p : S} (d : CoordDisc S p) :
    d.circle (1 / 2) ⊆ d.closedDisc 1 :=
  image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))

private lemma cont_discLift_half {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) : ContinuousOn (discLift d h) (d.circle (1 / 2)) :=
  (continuousOn_discLift_closedDisc d hh).mono (circleHalf_subset_closedDisc1 d)

lemma schwarzOp_add [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h₁ h₂ : S → ℝ}
    (hh₁ : ContinuousOn h₁ (d.circle 1)) (hh₂ : ContinuousOn h₂ (d.circle 1)) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, schwarzOp d (h₁ + h₂) x = schwarzOp d h₁ x + schwarzOp d h₂ x :=
  fun x hx ↦
    (extDirichlet_congr hMP d (cont_discLift_half d (hh₁.add hh₂))
      ((cont_discLift_half d hh₁).add (cont_discLift_half d hh₂))
      (fun y _ ↦ discLift_add d hh₁ hh₂ y) x hx).trans
    (extDirichlet_add hMP d (cont_discLift_half d hh₁) (cont_discLift_half d hh₂) x hx)

lemma schwarzOp_smul [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) (a : ℝ) {h : S → ℝ} (hh : ContinuousOn h (d.circle 1)) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, schwarzOp d (a • h) x = a * schwarzOp d h x := fun x hx ↦
  (extDirichlet_congr hMP d (cont_discLift_half d (hh.const_smul a))
    ((cont_discLift_half d hh).const_smul a) (fun y _ ↦ discLift_smul d a h y) x hx).trans
  (extDirichlet_smul hMP d a (cont_discLift_half d hh) x hx)

private lemma schwarzOp_bounds [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ} (hh : ContinuousOn h (d.circle 1))
    (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M) {x : S} (hx : x ∈ (d.disc (1 / 2))ᶜ) :
    m ≤ schwarzOp d h x ∧ schwarzOp d h x ≤ M :=
  extDirichlet_bounds hMP d (cont_discLift_half d hh)
    (fun _ hy ↦ discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hy)) x hx

private lemma schwarzOp_osc_le [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M) :
    ∃ q : ℝ × ℝ, m ≤ q.1 ∧ q.2 ≤ M ∧ q.2 - q.1 ≤ (2 / 3 : ℝ) * (M - m) ∧
      ∀ x ∈ d.circle 1, q.1 ≤ schwarzOp d h x ∧ schwarzOp d h x ≤ q.2 := by
  have hcont := cont_discLift_half d hh
  obtain ⟨x₁, hx₁, x₂, hx₂, hmM⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hcont
  have hD : d.circle (1 / 2) ⊆ d.disc 1 :=
    image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  refine ⟨(discLift d h x₁, discLift d h x₂),
    (discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hx₁)).1,
    (discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hx₂)).2, ?_,
    fun x hx ↦ extDirichlet_bounds hMP d hcont hmM x (circle1_subset_ext d hx)⟩
  rw [discLift_eq_of_mem d h (hD hx₂), discLift_eq_of_mem d h (hD hx₁)]
  exact planarPoissonIntegral_osc_le (cont_comp_symm d (by norm_num) hh)
    (fun ζ hζ ↦ hb _ ⟨ζ, hζ, rfl⟩)
    (mem_sphere_zero_iff_norm.mpr ((d.mem_circle_iff (by norm_num)).mp hx₂).2)
    (mem_sphere_zero_iff_norm.mpr ((d.mem_circle_iff (by norm_num)).mp hx₁).2)

theorem exists_schwarz_solution [T2Space S] [ConnectedSpace S]
    (hMP : ParabolicMaxPrinciple S) {p : S} (d : CoordDisc S p) {b : S → ℝ}
    (hb : ContinuousOn b (d.circle 1)) :
    ∃ (h : S → ℝ) (c : ℝ), ContinuousOn h (d.circle 1) ∧
      ∀ x ∈ d.circle 1, schwarzOp d h x + b x = h x + c := by
  let iter : ℕ → S → ℝ := fun k ↦ (schwarzOp d)^[k] b
  have hiter_cont : ∀ k, ContinuousOn (iter k) (d.circle 1) :=
    Nat.rec hb fun k ih ↦ by
      rw [show iter (k + 1) = schwarzOp d (iter k) from iterate_succ_apply' _ k b]
      exact (extDirichlet_spec hMP d (cont_discLift_half d ih)).2.1.mono (circle1_subset_ext d)
  obtain ⟨x₁, hx₁, x₂, -, hb_mm⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hb
  let B : (k : ℕ) → {q : ℝ × ℝ // ∀ x ∈ d.circle 1, q.1 ≤ iter k x ∧ iter k x ≤ q.2} :=
    Nat.rec ⟨(b x₁, b x₂), hb_mm⟩ fun k q ↦
      let h := schwarzOp_osc_le hMP d (hiter_cont k) q.2
      ⟨h.choose, by simpa only [iter, iterate_succ_apply'] using h.choose_spec.2.2.2⟩
  let m : ℕ → ℝ := fun k ↦ (B k).1.1
  let M : ℕ → ℝ := fun k ↦ (B k).1.2
  have hstep : ∀ k, m k ≤ m (k + 1) ∧ M (k + 1) ≤ M k ∧
      M (k + 1) - m (k + 1) ≤ (2 / 3 : ℝ) * (M k - m k) := fun k ↦
    let h := (schwarzOp_osc_le hMP d (hiter_cont k) (B k).2).choose_spec
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hosc : ∀ k, M k - m k ≤ (2 / 3 : ℝ) ^ k * (M 0 - m 0) :=
    Nat.rec (by simp) fun k ih ↦ by have := (hstep k).2.2; rw [pow_succ]; nlinarith
  have hmk_le : ∀ j k, m j ≤ M k := fun j k ↦
    (monotone_nat_of_le_succ (fun i ↦ (hstep i).1) (le_max_left j k)).trans
      ((((B _).2 x₁ hx₁).1.trans ((B _).2 x₁ hx₁).2).trans
        (antitone_nat_of_succ_le (fun i ↦ (hstep i).2.1) (le_max_right j k)))
  let c : ℝ := sSup (range m)
  have hmc : ∀ k, m k ≤ c ∧ c ≤ M k := fun k ↦
    ⟨le_csSup ⟨M 0, by rintro _ ⟨j, rfl⟩; exact hmk_le j 0⟩ ⟨k, rfl⟩,
      csSup_le ⟨m 0, 0, rfl⟩ (by rintro _ ⟨j, rfl⟩; exact hmk_le j k)⟩
  let u : ℕ → ℝ := fun k ↦ (2 / 3 : ℝ) ^ k * (M 0 - m 0)
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hbound : ∀ k, ∀ x ∈ d.circle 1, ‖iter k x - c‖ ≤ u k := fun k x hx ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have h1 := (B k).2 x hx; have h2 := hmc k; have h3 := hosc k
    constructor <;> linarith
  let h : S → ℝ := fun x ↦ ∑' k, (iter k x - c)
  have hh_cont : ContinuousOn h (d.circle 1) :=
    continuousOn_tsum (fun k ↦ (hiter_cont k).sub continuousOn_const) hu_sum hbound
  refine ⟨h, c, hh_cont, fun x hx ↦ ?_⟩
  have hx' := circle1_subset_ext d hx
  have hsub : ∀ {f₁ f₂}, ContinuousOn f₁ (d.circle 1) → ContinuousOn f₂ (d.circle 1) →
      schwarzOp d (f₁ - f₂) x = schwarzOp d f₁ x - schwarzOp d f₂ x := fun hf₁ hf₂ ↦ by
    have := schwarzOp_add hMP d hf₂ (hf₁.sub hf₂) x hx'; rw [add_sub_cancel] at this; linarith
  have hconst : ∀ a : ℝ, schwarzOp d (fun _ ↦ a) x = a := fun a ↦
    have ha := schwarzOp_bounds hMP d continuousOn_const (m := a) (M := a)
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hx'
    le_antisymm ha.2 ha.1
  let S_N : ℕ → S → ℝ := fun N y ↦ ∑ k ∈ Finset.range N, (iter k y - c)
  have hSN_cont : ∀ N, ContinuousOn (S_N N) (d.circle 1) := fun N ↦
    continuousOn_finsetSum _ fun k _ ↦ (hiter_cont k).sub continuousOn_const
  have htele : ∀ N, schwarzOp d (S_N N) x + b x = S_N N x + iter N x := by
    intro N; induction N with
    | zero => simpa [S_N, iter] using hconst 0
    | succ N ih =>
      have h1 : S_N (N + 1) = S_N N + (iter N - fun _ ↦ c) := by
        ext z; simp only [S_N, Pi.add_apply, Pi.sub_apply, Finset.sum_range_succ]
      have h2 := schwarzOp_add hMP d (hSN_cont N)
        ((hiter_cont N).sub (continuousOn_const (c := c))) x hx'
      rw [← h1, hsub (hiter_cont N) continuousOn_const, hconst c] at h2
      have h3 := congrFun h1 x
      have h4 := congrFun (iterate_succ_apply' (schwarzOp d) N b) x
      simp only [Pi.add_apply, Pi.sub_apply] at h3; change iter (N + 1) x = _ at h4; linarith
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N, hN₁, hN₂⟩ :=
    ((tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hu_sum hbound) (ε / 3)
      (by positivity)).and (Metric.tendsto_nhds.mp hu_sum.tendsto_atTop_zero (ε / 3)
      (by positivity))).exists
  have hSN : ∀ y ∈ d.circle 1, |h y - S_N N y| ≤ ε / 3 := fun y hy ↦
    (Real.dist_eq _ _ ▸ hN₁ y hy).le
  have hop := schwarzOp_bounds hMP d (hh_cont.sub (hSN_cont N))
    (fun z hz ↦ abs_le.mp (hSN z hz)) hx'
  rw [hsub hh_cont (hSN_cont N)] at hop
  have hiter := abs_le.mp <| (Real.norm_eq_abs _ ▸ hbound N x hx).trans <| (le_abs_self _).trans <|
    by simpa [Real.dist_eq] using hN₂.le
  have hx0 := abs_le.mp (hSN x hx); have ht := htele N
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

end SchwarzAlternating

end Complex.Uniformization

end

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric OnePoint Real Set TauCeti Topology
open OMA.S_mo_116040
open scoped Manifold ContDiff ComplexConjugate

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := by
  let := SphereCoordinates.isManifold
  exact IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω from by simp)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization/ParabolicDipole.lean
section ParabolicDipole

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

omit [IsManifold 𝓘(ℂ) 1 S] in
private lemma chartSymm_mdiffAt {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) {z : ℂ} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
  ((contMDiffOn_symm_of_mem_maximalAtlas he z hz).mdifferentiableWithinAt
    one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds hz)

private lemma exists_parabolic_dipole [T2Space S] [SimplyConnectedSpace S]
    (hMP : ParabolicMaxPrinciple S) (p : S) :
    ∃ (F : S → OnePoint ℂ) (K : Set S) (B : ℝ),
      IsCompact K ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F p = infty ∧
      (∀ x : S, x ≠ p → F x ≠ infty) ∧
      (∀ x ∉ K, x ≠ p ∧ ‖SphereCoordinates.affineChart (F x)‖ ≤ B) ∧
      ∀ (F' : S → OnePoint ℂ) (a : ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F' → F' p ≠ infty →
        ∃ v : ℂ, ∀ f : S → ℂ, f p = v →
          (∀ᶠ x in 𝓝 p, x ≠ p →
            f x = (SphereCoordinates.affineChart (F x) - a) * (SphereCoordinates.affineChart (F' x) - SphereCoordinates.affineChart (F' p))) →
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p := by
  classical
  obtain ⟨d, _⟩ := exists_coordDisc p univ_mem
  let s₀ : ℂ → ℂ → ℝ := fun c z ↦ (c / z - conj c * z).re
  have hdc : ContinuousOn d.chart (d.circle (1 / 2)) :=
    d.chart.continuousOn.mono ((d.circle_subset_closedDisc _).trans
      (d.closedDisc_subset_source (by norm_num)))
  have hd0 : ∀ x ∈ d.circle (1 / 2), d.chart x ≠ 0 := fun x hx h0 ↦ by
    have h := ((d.mem_circle_iff (by norm_num)).mp hx).2; rw [h0, norm_zero] at h; norm_num at h
  have hs_c : ∀ c, ContinuousOn (s₀ c ∘ d.chart) (d.circle (1 / 2)) := fun c ↦
    continuous_re.comp_continuousOn
      ((continuousOn_const.div hdc hd0).sub (continuousOn_const.mul hdc))
  obtain ⟨h₁, c₁, hh₁_c, hh₁_eq⟩ := exists_schwarz_solution hMP d
    ((extDirichlet_spec hMP d (hs_c 1)).2.1.mono (circle1_subset_ext d))
  obtain ⟨h₂, c₂, hh₂_c, hh₂_eq⟩ := exists_schwarz_solution hMP d
    ((extDirichlet_spec hMP d (hs_c (-I))).2.1.mono (circle1_subset_ext d))
  obtain ⟨a, b, hab, hab_c⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * c₁ + b * c₂ = 0 :=
    if hc₁ : c₁ = 0 then ⟨1, 0, .inl one_ne_zero, by simp [hc₁]⟩
    else ⟨-c₂, c₁, .inr hc₁, by ring⟩
  let lam : ℂ := a - b * I
  have hlam : lam ≠ 0 := fun h0 ↦ hab.elim
    (fun ha ↦ ha <| by simpa [lam] using congrArg Complex.re h0)
    (fun hb ↦ hb <| by simpa [lam] using congrArg Complex.im h0)
  have hs_lin : s₀ lam ∘ d.chart = a • (s₀ 1 ∘ d.chart) + b • (s₀ (-I) ∘ d.chart) := by
    ext x; dsimp only [s₀, comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
    set z := d.chart x
    rw [show (a - b * I) / z - conj ((a : ℂ) - b * I) * z =
        (a : ℂ) * (1 / z - conj (1 : ℂ) * z) + (b : ℂ) * (-I / z - conj (-I) * z) by simp; ring,
      add_re, re_ofReal_mul, re_ofReal_mul]
  have hs_harm : HarmonicOnNhd (s₀ lam) ({(0 : ℂ)}ᶜ) := fun _ hz ↦
    ((analyticAt_const.div analyticAt_id hz).sub (analyticAt_const.mul analyticAt_id)).harmonicAt_re
  let h : S → ℝ := a • h₁ + b • h₂
  have hh_c : ContinuousOn h (d.circle 1) := (hh₁_c.const_smul a).add (hh₂_c.const_smul b)
  have hspec_dl := extDirichlet_spec hMP d
    ((continuousOn_discLift_closedDisc d hh_c).mono (circleHalf_subset_closedDisc1 d))
  have hspec_s := extDirichlet_spec hMP d (hs_c lam)
  have hdl_ball : HarmonicOnNhd (discLift d h ∘ d.chart.symm) (ball 0 1) :=
    ((discLift_harmonicOn d hh_c) d.chart d.mem_atlas).mono fun z hz ↦
      ⟨⟨z, hz, rfl⟩, d.ball_subset_target (r := 1) (by norm_num) hz⟩
  let u₁ : S → ℝ := fun x ↦ discLift d h x + s₀ lam (d.chart x)
  let u₂ : S → ℝ := fun x ↦ extDirichlet d (discLift d h) x + extDirichlet d (s₀ lam ∘ d.chart) x
  have hu_agree : ∀ x ∈ d.disc 1 \ d.closedDisc (1 / 2), u₂ x = u₁ x := by
    let K : Set ℂ := closedBall 0 1 \ ball 0 (1 / 2)
    let A : Set ℂ := ball 0 1 \ closedBall 0 (1 / 2)
    let w : ℂ → ℝ := fun z ↦ u₂ (d.chart.symm z) - discLift d h (d.chart.symm z) - s₀ lam z
    have hK : IsCompact K := (isCompact_closedBall 0 1).diff isOpen_ball
    have hint : interior K = A := by
      rw [show K = closedBall 0 1 ∩ (ball 0 (1 / 2))ᶜ from rfl, interior_inter,
        interior_closedBall _ one_ne_zero, interior_compl, closure_ball _ (by norm_num)]; rfl
    have hsub_t : K ⊆ d.chart.target :=
      sdiff_subset.trans (d.closedBall_subset_target (by norm_num))
    have hne0 : K ⊆ ({(0 : ℂ)}ᶜ : Set ℂ) := fun z hz h0 ↦
      hz.2 (by rw [mem_singleton_iff.mp h0]; exact mem_ball_self (by norm_num))
    have hu₂_h : HarmonicOnNhd (u₂ ∘ d.chart.symm) A :=
      ((hspec_dl.1.add hspec_s.1) d.chart d.mem_atlas).mono fun z ⟨hz1, hz2⟩ ↦
        have hzt := d.ball_subset_target (r := 1) (by norm_num) hz1
        ⟨fun hcl ↦ hz2 (mem_closedBall_zero_iff.mpr
          (d.chart.right_inv hzt ▸ ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2)), hzt⟩
    have hw_h : HarmonicOnNhd w A := (hu₂_h.sub (hdl_ball.mono sdiff_subset)).sub
      (hs_harm.mono fun z hz ↦ hne0 ⟨ball_subset_closedBall hz.1,
        fun h ↦ hz.2 (ball_subset_closedBall h)⟩)
    have hw_c : ContinuousOn w K :=
      (((hspec_dl.2.1.add hspec_s.2.1).comp (d.chart.continuousOn_symm.mono hsub_t) fun z hz hD ↦
        hz.2 (mem_ball_zero_iff.mpr (d.chart.right_inv (hsub_t hz) ▸
          ((d.mem_disc_iff (by norm_num)).mp hD).2))).sub
        ((continuousOn_discLift_closedDisc d hh_c).comp (d.chart.continuousOn_symm.mono hsub_t)
          fun z hz ↦ ⟨z, hz.1, rfl⟩)).sub (hs_harm.continuousOn.mono hne0)
    have hfr : ∀ z ∈ frontier K, w z = 0 := fun z hz ↦ by
      rw [hK.isClosed.frontier_eq, hint] at hz
      simp only [K, A, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_and, not_lt,
        not_le] at hz
      by_cases h1 : ‖z‖ < 1
      · have hzs : z ∈ sphere (0 : ℂ) (1 / 2) :=
          mem_sphere_zero_iff_norm.mpr (le_antisymm (hz.2 h1) hz.1.2)
        dsimp only [w, u₂]
        rw [hspec_dl.2.2.1 _ ⟨z, hzs, rfl⟩, hspec_s.2.2.1 _ ⟨z, hzs, rfl⟩, comp_apply,
          d.chart.right_inv (d.closedBall_subset_target (r := 1 / 2) (by norm_num)
            (sphere_subset_closedBall hzs))]; ring
      · have hzs : z ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_zero_iff_norm.mpr (le_antisymm hz.1.1 (not_lt.mp h1))
        set x := d.chart.symm z
        have hzt := d.closedBall_subset_target (r := 1) (by norm_num) (sphere_subset_closedBall hzs)
        have hxE := circle1_subset_ext d ⟨z, hzs, rfl⟩
        have heq1 := hh₁_eq x ⟨z, hzs, rfl⟩; have heq2 := hh₂_eq x ⟨z, hzs, rfl⟩
        have hsch : schwarzOp d h x = a * schwarzOp d h₁ x + b * schwarzOp d h₂ x := by
          rw [schwarzOp_add hMP d (hh₁_c.const_smul a) (hh₂_c.const_smul b) x hxE,
            schwarzOp_smul hMP d a hh₁_c x hxE, schwarzOp_smul hMP d b hh₂_c x hxE]
        simp only [schwarzOp_apply] at hsch heq1 heq2
        have hs0 : s₀ lam z = 0 := by
          dsimp only [s₀]
          rw [div_eq_mul_inv, inv_eq_conj (mem_sphere_zero_iff_norm.mp hzs),
            show conj lam * z = conj (lam * conj z) by simp [mul_comm], sub_re, conj_re, sub_self]
        dsimp only [w, u₂]
        rw [discLift_eq_of_notMem d h fun hD ↦ by
            have h' := ((d.mem_disc_iff (by norm_num)).mp hD).2
            rw [d.chart.right_inv hzt, mem_sphere_zero_iff_norm.mp hzs] at h'; exact lt_irrefl _ h',
          hs0, hsch, hs_lin, extDirichlet_add hMP d ((hs_c 1).const_smul a)
            ((hs_c (-I)).const_smul b) x hxE, extDirichlet_smul hMP d a (hs_c 1) x hxE,
          extDirichlet_smul hMP d b (hs_c (-I)) x hxE]
        dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a * heq1 + b * heq2 + hab_c
    intro x ⟨hxD, hxcl⟩
    have hxs := d.disc_subset_source (by norm_num) hxD
    have hzm : d.chart x ∈ K := interior_subset (hint.symm ▸
      ⟨mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hxD).2, fun hle ↦
        hxcl ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hxs, mem_closedBall_zero_iff.mp hle⟩)⟩)
    have hClosure : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
    have hFrontier : frontier (interior K) ⊆ frontier K := by
      rw [isOpen_interior.frontier_eq, frontier]
      exact sdiff_subset_sdiff_left (closure_mono interior_subset)
    have hHarm : HarmonicOnNhd w (interior K) := fun y hy ↦ hw_h y (hint ▸ hy)
    have hUpper := hHarm.subharmonicOn.le_of_le_frontier isOpen_interior
      (hK.isBounded.subset interior_subset) (hw_c.mono hClosure)
      (harmonicOnNhd_const 0) continuousOn_const (fun _ hy ↦ (hfr _ (hFrontier hy)).le)
    have hLower := hHarm.neg.subharmonicOn.le_of_le_frontier isOpen_interior
      (hK.isBounded.subset interior_subset) (hw_c.neg.mono hClosure)
      (harmonicOnNhd_const 0) continuousOn_const (fun y hy ↦ by
        change -w y ≤ 0
        rw [hfr y (hFrontier hy), neg_zero])
    have hxInterior : d.chart x ∈ interior K := hint.symm ▸
      ⟨mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hxD).2, fun hle ↦
        hxcl ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hxs, mem_closedBall_zero_iff.mp hle⟩)⟩
    have h0 : w (d.chart x) = 0 := (hUpper _ (subset_closure hxInterior)).antisymm
      (neg_nonpos.mp (hLower _ (subset_closure hxInterior)))
    dsimp only [w] at h0; rw [d.chart.left_inv hxs] at h0; dsimp only [u₁]; linarith
  have hcd_sub : d.closedDisc (1 / 2) ⊆ d.disc 1 := fun x hx ↦
    (d.mem_disc_iff (by norm_num)).mpr ⟨d.closedDisc_subset_source (by norm_num) hx,
      by linarith [((d.mem_closedDisc_iff (by norm_num)).mp hx).2]⟩
  let U : S → ℝ := fun x ↦ if x ∈ d.disc 1 then u₁ x else u₂ x
  have hU_eq_u₂ : ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, U x = u₂ x := fun x hxW ↦ by
    dsimp only [U]; split_ifs with hxD
    · exact (hu_agree x ⟨hxD, hxW⟩).symm
    · rfl
  have hU_harm : SurfaceHarmonicOn U {p}ᶜ := by
    have hWo : IsOpen (d.closedDisc (1 / 2))ᶜ :=
      (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
    have hDo : IsOpen (d.disc 1 \ {p}) := (d.isOpen_disc (by norm_num)).sdiff isClosed_singleton
    refine surfaceHarmonicOn_of_open_cover fun x hxp ↦ ?_
    by_cases hxD : x ∈ d.disc 1
    · refine ⟨_, hDo, ⟨hxD, hxp⟩, fun _ hy ↦ hy.2,
        (((discLift_harmonicOn d hh_c).mono sdiff_subset).add
          (surfaceHarmonicOn_of_locally fun y ⟨hyD, hyp⟩ ↦ ?_)).congr hDo fun _ hy ↦
            if_pos hy.1⟩
      have hys := d.disc_subset_source (by norm_num) hyD
      refine ⟨d.chart, d.mem_atlas, hys, (harmonicAt_congr_nhds ?_).2
        (hs_harm _ fun h0 ↦ hyp ((d.chart_eq_zero_iff hys).mp h0))⟩
      filter_upwards [d.chart.open_target.mem_nhds (d.chart.map_source hys)] with z hz
      simp [d.chart.right_inv hz]
    · exact ⟨_, hWo, fun h ↦ hxD (hcd_sub h), fun y hy hyeq ↦ hy ((mem_singleton_iff.mp hyeq).symm ▸
        d.disc_subset_closedDisc _ (d.center_mem_disc (r := 1 / 2) (by norm_num))),
        (hspec_dl.1.add hspec_s.1).congr hWo hU_eq_u₂⟩
  have hp_harm : ∃ hp : ℂ → ℝ, HarmonicOnNhd hp (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, hp z = U (d.chart.symm z) - (lam / z).re :=
    ⟨fun z ↦ discLift d h (d.chart.symm z) - (conj lam * z).re,
      hdl_ball.sub fun _ _ ↦ (analyticAt_const.mul analyticAt_id).harmonicAt_re,
      fun z ⟨hz1, _⟩ ↦ by
        have hxD : d.chart.symm z ∈ d.disc 1 := ⟨z, hz1, rfl⟩
        dsimp only [U, u₁, s₀]
        rw [if_pos hxD, d.chart.right_inv (d.ball_subset_target (r := 1) (by norm_num) hz1),
          sub_re]; ring⟩
  obtain ⟨F, hF_md, hFp, hF_ne, hF_re, g, hg_an, hF_laur⟩ :=
    exists_mdifferentiable_onePoint_re_eq d hlam hU_harm hp_harm
  let f : S → ℂ := SphereCoordinates.affineChart ∘ F
  obtain ⟨B₁, hB₁⟩ := hspec_dl.2.2.2
  obtain ⟨B₂, hB₂⟩ := hspec_s.2.2.2
  let M : ℝ := max 0 (B₁ + B₂)
  have hM : 0 ≤ M := le_max_left _ _
  have hre_bdd : ∀ x ∈ (d.disc 1)ᶜ, |(f x).re| ≤ M := fun x hx ↦ by
    have hxW : x ∈ (d.closedDisc (1 / 2))ᶜ := fun h ↦ hx (hcd_sub h)
    have hxE : x ∈ (d.disc (1 / 2))ᶜ := fun h ↦ hxW (d.disc_subset_closedDisc _ h)
    dsimp only [f, comp_apply]
    rw [hF_re x fun h0 ↦ hx (h0 ▸ d.center_mem_disc one_pos), hU_eq_u₂ x hxW]
    exact ((abs_add_le _ _).trans (add_le_add (hB₁ x hxE) (hB₂ x hxE))).trans (le_max_right _ _)
  have hc1_compl : d.circle 1 ⊆ (d.disc 1)ᶜ := fun x hx hD ↦ by
    linarith [((d.mem_circle_iff (by norm_num)).mp hx).2, ((d.mem_disc_iff (by norm_num)).mp hD).2]
  let c : ℝ := π / (2 * (M + 1))
  have hc_pos : 0 < c := by positivity
  have him_bound : ∀ σ : ℝ, |σ| = 1 → ∃ C : ℝ, ∀ x ∈ (d.disc 1)ᶜ, σ * (f x).im ≤ C :=
      fun σ hσ ↦ by
    let α : ℝ := σ * c
    let ψ : S → ℂ := fun x ↦ 1 / (Complex.exp (I * α * f x) + 1)
    have hden : ∀ x ∈ (d.disc 1)ᶜ, 1 < ‖Complex.exp (I * α * f x) + 1‖ := fun x hx ↦ by
      have hle := re_le_norm (Complex.exp (I * α * f x) + 1)
      rw [add_re, one_re, exp_re, show (I * α * f x).re = -α * (f x).im by simp,
        show (I * α * f x).im = α * (f x).re by simp] at hle
      have hcM : |α| * M < π / 2 := by
        rw [abs_mul, hσ, one_mul, abs_of_pos hc_pos, div_mul_eq_mul_div,
          div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
      linarith [mul_pos (Real.exp_pos (-α * (f x).im)) (cos_pos_of_mem_Ioo (abs_lt.mp <| by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hre_bdd x hx) (abs_nonneg α)).trans_lt hcM))]
    have hψ_lt1 : ∀ x ∈ (d.disc 1)ᶜ, ‖ψ x‖ < 1 := fun x hx ↦ by
      dsimp only [ψ]; rw [norm_div, norm_one, div_lt_one (by linarith [hden x hx])]; exact hden x hx
    have hψ_md : ∀ x ∈ (d.disc 1)ᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ x := fun x hx ↦
      MDifferentiableAt.comp (g := fun ζ : ℂ ↦ 1 / (Complex.exp (I * α * ζ) + 1)) x
        (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_const 1).div
          (((differentiableAt_const _).mul differentiableAt_id).cexp.add (differentiableAt_const 1))
          (norm_pos_iff.mp (by linarith [hden x hx]))))
        (((SphereCoordinates.mdifferentiableAt_iff_of_ne_infty
          (hF_ne x fun h0 ↦ hx (h0 ▸ d.center_mem_disc one_pos))).mp (hF_md x)).2)
    have hψ_c : ContinuousOn (fun x ↦ ‖ψ x‖) (d.disc 1)ᶜ := fun x hx ↦
      (hψ_md x hx).continuousAt.norm.continuousWithinAt
    obtain ⟨x₀, hx₀, hx₀_max⟩ := (d.isCompact_circle (by norm_num)).exists_isMaxOn
      ⟨d.chart.symm 1, 1, by simp, rfl⟩ (hψ_c.mono hc1_compl)
    let r : ℝ := ‖ψ x₀‖
    have hr_pos : 0 < r := by
      dsimp only [r, ψ]; rw [norm_div, norm_one]
      exact div_pos one_pos (by linarith [hden x₀ (hc1_compl hx₀)])
    have hle_r : ∀ x ∈ (d.disc 1)ᶜ, ‖ψ x‖ ≤ r :=
      hMP p d 1 one_pos (by norm_num) (fun x ↦ ‖ψ x‖)
        (surfaceSubharmonicOn_norm_of_mdifferentiableOn
          (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl fun x hx ↦
            (hψ_md x fun hD ↦ hx (d.disc_subset_closedDisc 1 hD)).mdifferentiableWithinAt)
        hψ_c ⟨1, fun x hx ↦ (hψ_lt1 x hx).le⟩ r fun _ hx ↦ hx₀_max hx
    refine ⟨-Real.log ((1 - r) / r) / c, fun x hx ↦ (le_div_iff₀ hc_pos).mpr ?_⟩
    set w := Complex.exp (I * α * f x)
    have hle := hle_r x hx
    dsimp only [ψ] at hle; rw [norm_div, norm_one, div_le_iff₀ (by linarith [hden x hx])] at hle
    have h2 : (1 - r) / r ≤ Real.exp (-α * (f x).im) := by
      rw [← show ‖w‖ = Real.exp (-α * (f x).im) by rw [norm_exp]; simp, div_le_iff₀ hr_pos]
      nlinarith [(norm_add_le w 1).trans (by simp : ‖w‖ + ‖(1 : ℂ)‖ ≤ ‖w‖ + 1)]
    have hlog := log_le_log (div_pos (by linarith [hψ_lt1 x₀ (hc1_compl hx₀)]) hr_pos) h2
    rw [Real.log_exp] at hlog; dsimp only [α] at hlog; linarith
  obtain ⟨C₁, hC₁⟩ := him_bound 1 abs_one
  obtain ⟨C₂, hC₂⟩ := him_bound (-1) (by simp)
  refine ⟨F, d.closedDisc 1, M + max C₁ C₂, d.isCompact_closedDisc (by norm_num), hF_md, hFp, hF_ne,
    fun x hx ↦ have hxD : x ∈ (d.disc 1)ᶜ := fun hD ↦ hx (d.disc_subset_closedDisc 1 hD)
      ⟨fun h0 ↦ hxD (h0 ▸ d.center_mem_disc one_pos),
        (norm_le_abs_re_add_abs_im (f x)).trans (add_le_add (hre_bdd x hxD) (abs_le.mpr
          ⟨by linarith [hC₂ x hxD, le_max_right C₁ C₂],
            by linarith [hC₁ x hxD, le_max_left C₁ C₂]⟩))⟩, fun F' a hF'_md hF'p ↦ ?_⟩
  let q : ℂ → ℂ := fun z ↦ SphereCoordinates.affineChart (F' (d.chart.symm z)) - SphereCoordinates.affineChart (F' p)
  let s : Set ℂ := ball 0 1 ∩ d.chart.symm ⁻¹' {x | F' x ≠ infty}
  have hs : s ∈ 𝓝 (0 : ℂ) := inter_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    ((d.chart.continuousAt_symm (d.map_center ▸ d.chart.map_source d.mem_source)).preimage_mem_nhds
      ((isOpen_ne.preimage hF'_md.continuous).mem_nhds (by rwa [d.symm_zero])))
  have hds : DifferentiableOn ℂ (dslope q 0) s :=
    (Complex.differentiableOn_dslope hs).mpr fun z ⟨hz1, hzne⟩ ↦
      ((mdifferentiableAt_iff_differentiableAt.mp
        (((SphereCoordinates.mdifferentiableAt_iff_of_ne_infty hzne).mp (hF'_md _)).2.comp z
          (chartSymm_mdiffAt d.mem_atlas (d.ball_subset_target (r := 1) (by norm_num) hz1)))).sub
        (differentiableAt_const _)).differentiableWithinAt
  let loc : ℂ → ℂ := fun z ↦ (lam + z * (g z - a)) * dslope q 0 z
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (loc ∘ d.chart) p :=
    (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) loc (d.chart p) by
      rw [d.map_center]
      exact mdifferentiableAt_iff_differentiableAt.mpr
        (((differentiableAt_const lam).add (differentiableAt_id.mul
          ((hg_an 0 (mem_ball_self one_pos)).differentiableAt.sub (differentiableAt_const a)))).mul
          (hds.differentiableAt hs))).comp p
      (((contMDiffOn_of_mem_maximalAtlas d.mem_atlas p
        d.mem_source).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (d.chart.open_source.mem_nhds d.mem_source))
  refine ⟨lam * dslope q 0 0, fun K hKp hKev ↦ hmd.congr_of_eventuallyEq ?_⟩
  filter_upwards [(d.isOpen_disc (by norm_num)).mem_nhds (d.center_mem_disc one_pos), hKev]
    with w hw hKw
  by_cases hwp : w = p
  · subst w; simp [loc, d.map_center, hKp]
  · have hws := d.disc_subset_source (by norm_num) hw
    have hz0 : d.chart w ≠ 0 := fun h0 ↦ hwp ((d.chart_eq_zero_iff hws).mp h0)
    have h1 : SphereCoordinates.affineChart (F w) = lam / d.chart w + g (d.chart w) := by
      simpa [d.chart.left_inv hws] using hF_laur (d.chart w)
        ⟨mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hw).2, hz0⟩
    have h2 : SphereCoordinates.affineChart (F' w) - SphereCoordinates.affineChart (F' p) = d.chart w * dslope q 0 (d.chart w) := by
      simpa [q, d.symm_zero, d.chart.left_inv hws] using (sub_smul_dslope q 0 (d.chart w)).symm
    rw [hKw hwp, comp_apply, h1, h2]; dsimp only [loc]; field_simp [hz0]; ring

theorem exists_injective_mdifferentiable_onePoint_of_parabolic [T2Space S]
    [SimplyConnectedSpace S] (hL : ParabolicLiouville S) (hMP : ParabolicMaxPrinciple S) :
    ∃ F : S → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ Function.Injective F := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty S)
  obtain ⟨F, K, B, hK, hF_md, hFp, hF_ne, hF_bdd, hF_pole⟩ := exists_parabolic_dipole hMP p
  refine ⟨F, hF_md, fun x₁ x₂ hFx ↦ ?_⟩
  by_contra hne
  have hx₁p : x₁ ≠ p := fun h0 ↦ by subst h0; exact hF_ne x₂ (Ne.symm hne) (hFx.symm.trans hFp)
  have hx₂p : x₂ ≠ p := fun h0 ↦ by subst h0; exact hF_ne x₁ hne (hFx.trans hFp)
  obtain ⟨F', K', B', hK', hF'_md, hF'p', hF'_ne, hF'_bdd, hF'_pole⟩ :=
    exists_parabolic_dipole hMP x₁
  let f : S → ℂ := SphereCoordinates.affineChart ∘ F
  let f' : S → ℂ := SphereCoordinates.affineChart ∘ F'
  let a : ℂ := f x₁
  let b : ℂ := f' p
  obtain ⟨v₁, hv₁⟩ := hF_pole F' a hF'_md (hF'_ne p hx₁p.symm)
  obtain ⟨v₂, hv₂⟩ := hF'_pole F b hF_md (hF_ne x₁ hx₁p)
  let H : S → ℂ := fun x ↦ if x = p then v₁ else if x = x₁ then v₂ else (f x - a) * (f' x - b)
  have hH_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := fun x ↦ by
    by_cases hxp : x = p
    · subst x
      exact hv₁ H (if_pos rfl) (eventually_of_mem (isOpen_ne.mem_nhds hx₁p.symm)
        fun w (hwp' : w ≠ x₁) hwp ↦ by simp [H, f, f', a, b, hwp, hwp'])
    · by_cases hxp' : x = x₁
      · subst x
        exact hv₂ H (by simp [H, hx₁p]) (eventually_of_mem (isOpen_ne.mem_nhds hx₁p)
          fun w (hwp : w ≠ p) hwp' ↦ by simp [H, f, f', a, b, hwp, hwp', mul_comm])
      · refine ((((SphereCoordinates.mdifferentiableAt_iff_of_ne_infty (hF_ne x hxp)).mp (hF_md x)).2.sub
          (mdifferentiableAt_const (c := a))).mul (((SphereCoordinates.mdifferentiableAt_iff_of_ne_infty
          (hF'_ne x hxp')).mp (hF'_md x)).2.sub
          (mdifferentiableAt_const (c := b)))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hxp, isOpen_ne.mem_nhds hxp'] with w hwp hwp'
        simp [H, f, f', hwp, hwp']
  obtain ⟨M₁, hM₁⟩ := (hK.union hK').exists_bound_of_continuousOn hH_md.continuous.continuousOn
  let M_H : ℝ := max M₁ ((B + ‖a‖) * (B' + ‖b‖))
  have hMH : ∀ x : S, ‖H x‖ ≤ M_H := fun x ↦ by
    by_cases hxK : x ∈ K ∪ K'
    · exact (hM₁ x hxK).trans (le_max_left _ _)
    · rw [mem_union, not_or] at hxK
      have h1 : ‖f x - a‖ ≤ B + ‖a‖ :=
        (norm_sub_le _ _).trans (add_le_add (hF_bdd x hxK.1).2 le_rfl)
      simp only [H, if_neg (hF_bdd x hxK.1).1, if_neg (hF'_bdd x hxK.2).1, norm_mul]
      exact (mul_le_mul h1 ((norm_sub_le _ _).trans (add_le_add (hF'_bdd x hxK.2).2 le_rfl))
        (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (le_max_right _ _)
  have hre_const : ∀ {G : S → ℂ}, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G → (∀ x, ‖G x‖ ≤ M_H) →
      ∀ x, (G x).re = (G x₂).re := fun {G} hG hM x ↦
    hL _ (surfaceHarmonicOn_of_locally (u := fun z ↦ (G z).re) fun z _ ↦
      let e := chartAt ℂ z
      ⟨e, IsManifold.chart_mem_maximalAtlas z, mem_chart_source ℂ z,
        (DifferentiableOn.analyticAt (fun w hw ↦ (mdifferentiableAt_iff_differentiableAt.mp
          ((hG _).comp w (chartSymm_mdiffAt (IsManifold.chart_mem_maximalAtlas z)
            hw))).differentiableWithinAt)
          (e.open_target.mem_nhds
            (e.map_source (mem_chart_source ℂ z)))).harmonicAt_re⟩).subharmonicOn
      ⟨M_H, fun z ↦ (re_le_norm _).trans (hM z)⟩ x x₂
  have hH_zero : ∀ x : S, H x = 0 := fun x ↦ (Complex.ext (hre_const hH_md hMH x) (by
    simpa using hre_const (fun y ↦ (mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_const (-I)).mul differentiableAt_id)).comp y (hH_md y))
      (fun y ↦ by simpa using hMH y) x) : H x = H x₂).trans
    (by simp [H, hx₂p, Ne.symm hne, a, f, hFx])
  have hcoe : ∀ {y : OnePoint ℂ} {c : ℂ}, y ≠ infty →
      SphereCoordinates.affineChart y = c → y = (c : OnePoint ℂ) := fun hne' heq ↦ by
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.mp hne'; rw [SphereCoordinates.affineChart_coe] at heq; rw [heq]
  let U : Set S := {x | x ≠ p ∧ x ≠ x₁}
  have hUo : IsOpen U := isOpen_ne.inter isOpen_ne
  by_cases hex : ∃ y ∈ U, F y ≠ (a : OnePoint ℂ)
  · obtain ⟨y, hyU, hyne⟩ := hex
    exact RiemannSurface.not_eventuallyConst_of_ne hF'_md
      (show F' x₁ ≠ F' x₂ by rw [hF'p']; exact (hF'_ne x₂ (Ne.symm hne)).symm) y
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨b, mem_of_superset
        ((hUo.inter (isOpen_ne.preimage hF_md.continuous)).mem_nhds ⟨hyU, hyne⟩)
        fun w ⟨⟨h1, h2⟩, hwne⟩ ↦ by
          have h0 := hH_zero w
          simp only [H, if_neg h1, if_neg h2, mul_eq_zero, sub_eq_zero] at h0
          exact (h0.imp (hcoe (hF_ne w h1)) (hcoe (hF'_ne w h2))).resolve_left hwne⟩)
  · exact RiemannSurface.not_eventuallyConst_of_ne hF_md
      (show F p ≠ F x₂ by rw [hFp]; exact (hF_ne x₂ hx₂p).symm) x₂
      (eventuallyConst_iff_exists_eventuallyEq.mpr ⟨a, mem_of_superset
        (hUo.mem_nhds ⟨hx₂p, Ne.symm hne⟩) fun w hw ↦ by_contra fun h ↦ hex ⟨w, hw, h⟩⟩)

end ParabolicDipole

end Complex.Uniformization

end

noncomputable section

namespace TauCeti

open Complex Filter Function Metric Set Topology
open scoped Manifold ContDiff

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Complex/Conformal/Inverse/Function.lean#L48
/--
The inverse of a holomorphic injection on an open set is holomorphic on its image.

The inverse is `Function.invFunOn f U`, which chooses the unique preimage lying in `U`. No global
injectivity of `f` outside `U` is required.
-/
theorem _root_.DifferentiableOn.invFunOn {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) (hinj : InjOn f U) :
    DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have hfz : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  have hderiv : deriv f z ≠ 0 := deriv_ne_zero_of_injOn hf hU hinj hz
  let L := hfz.hasStrictDerivAt.localInverse _ _ _ hderiv
  have hL : AnalyticAt ℂ L (f z) := hfz.analyticAt_localInverse hderiv
  have hEq : (Function.invFunOn f U) =ᶠ[𝓝 (f z)] L := by
    have hleft : (L ∘ f) =ᶠ[𝓝 z] id := hfz.hasStrictDerivAt.eventually_left_inverse hderiv
    have hz' : L (f z) = z := hleft.eq_of_nhds
    filter_upwards [hL.continuousAt.tendsto.eventually (show U ∈ 𝓝 (L (f z)) by
      rw [hz']; exact hU.mem_nhds hz), hfz.hasStrictDerivAt.eventually_right_inverse hderiv]
      with y hy hy'
    change f (L y) = y at hy'
    exact (congrArg (Function.invFunOn f U) hy'.symm).trans (hinj.leftInvOn_invFunOn hy)
  exact (hL.congr hEq.symm).differentiableAt.differentiableWithinAt

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Complex/Conformal/ImageSimplyConnected.lean#L53
/-- **The image of an open set under an injective holomorphic map is open.** No connectivity
hypothesis on `Ω` is needed. -/
theorem isOpen_image_of_differentiableOn_of_injOn {Ω : Set ℂ} {g : ℂ → ℂ} (hΩo : IsOpen Ω)
    (hgd : DifferentiableOn ℂ g Ω) (hgi : InjOn g Ω) : IsOpen (g '' Ω) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hΩz : Ω ∈ 𝓝 z := hΩo.mem_nhds hz
  rcases (hgd.analyticAt hΩz).eventually_constant_or_nhds_le_map_nhds with hconst | hle
  · -- `g` cannot be constant near `z`: injectivity would make `z` an isolated point of `ℂ`.
    obtain ⟨w, ⟨hgw, hw⟩, hwz⟩ := ((hconst.and hΩz).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {z}ᶜ)) |>.exists
    exact absurd (hgi hw hz hgw) hwz
  · exact hle (image_mem_map hΩz)

/-- A holomorphic map between complex curves is analytic. -/
theorem _root_.MDifferentiable.contMDiff {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  refine contMDiffAt_iff.mpr ⟨(hf x).continuousAt, ?_⟩
  have h := TauCeti.analyticAt_chart_comp_comp_symm
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (f x))
    (mem_chart_source ℂ x) (mem_chart_source ℂ (f x)) (.of_forall hf)
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_comp, comp_id, range_id, id_eq, Function.comp_def] using
      (h.contDiffAt.contDiffWithinAt : ContDiffWithinAt ℂ ω _ univ _)

theorem isOpenMap_of_injective_holomorphic_to_plane {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {f : X → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Injective f) : IsOpenMap f := by
  intro W hW
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  let c := chartAt ℂ x
  let V := c.target ∩ c.symm ⁻¹' W
  have hV : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target hW
  have hxsrc : x ∈ c.source := mem_chart_source ℂ x
  have hx' : c x ∈ V := ⟨c.map_source hxsrc, by simpa [c.left_inv hxsrc] using hx⟩
  have hD : DifferentiableOn ℂ (f ∘ c.symm) V := fun z hz ↦
    (mdifferentiableAt_iff_differentiableAt.mp ((hf (c.symm z)).comp z
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1))).differentiableWithinAt
  have hop := isOpen_image_of_differentiableOn_of_injOn hV hD
    (fun z hz w hw he ↦ c.symm.injOn hz.1 hw.1 (hinj he))
  have hmem : f x ∈ (f ∘ c.symm) '' V := ⟨c x, hx', by simp [c.left_inv hxsrc]⟩
  exact mem_of_superset (hop.mem_nhds hmem) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨c.symm z, hz.2, rfl⟩)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CoronaCauchyBeltrami/RiemannUniformization.lean#L949
def biholomorph_of_bijective_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Function.Bijective f) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω where
  toEquiv := Equiv.ofBijective f hbij
  contMDiff_toFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    exact hf.contMDiff
  contMDiff_invFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    let e := Equiv.ofBijective f hbij
    have hinv_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
      intro y
      let x := e.symm y
      have hfx : f x = y := e.apply_symm_apply y
      let c := chartAt ℂ x
      let c' := chartAt ℂ y
      let U : Set ℂ := c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source)
      have hUo : IsOpen U :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          (c'.open_source.preimage hf.continuous)
      have hzxU : c x ∈ U := ⟨c.map_source (mem_chart_source ℂ x), by
        rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source ℂ x), hfx]
        exact mem_chart_source ℂ y⟩
      let g : ℂ → ℂ := c' ∘ f ∘ c.symm
      have hg_diff : DifferentiableOn ℂ g U := by
        intro z hz
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm z :=
          mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (c.symm z) := hf (c.symm z)
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' (f (c.symm z)) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hz.2
        have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := h3.comp z (h2.comp z h1)
        exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
      have hg_inj : InjOn g U := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h1 : f (c.symm z₁) = f (c.symm z₂) := c'.injOn hz₁.2 hz₂.2 heq
        have h2 : c.symm z₁ = c.symm z₂ := hbij.1 h1
        exact c.symm.injOn hz₁.1 hz₂.1 h2
      have hV_open : IsOpen (g '' U) :=
        TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo hg_diff hg_inj
      have hcy_mem : c' y ∈ g '' U := ⟨c x, hzxU, by
        simp only [g, Function.comp_apply, c.left_inv (mem_chart_source ℂ x), hfx]⟩
      have hinv_diff : DifferentiableAt ℂ (Function.invFunOn g U) (c' y) :=
        (hg_diff.invFunOn hUo hg_inj).differentiableAt (hV_open.mem_nhds hcy_mem)
      have hlocal_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (c.symm ∘ Function.invFunOn g U ∘ c') y := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' y :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (mem_chart_source ℂ y)
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn g U) (c' y) :=
          mdifferentiableAt_iff_differentiableAt.mpr hinv_diff
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (Function.invFunOn g U (c' y)) := by
          have hinv_cy : Function.invFunOn g U (c' y) = c x := by
            have hgx : g (c x) = c' y := by
              simp only [g, Function.comp_apply, c.left_inv (mem_chart_source ℂ x), hfx]
            rw [← hgx]
            exact hg_inj.leftInvOn_invFunOn hzxU
          rw [hinv_cy]
          exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hzxU.1
        exact h3.comp y (h2.comp y h1)
      refine hlocal_mdiff.congr_of_eventuallyEq ?_
      have hW_open : IsOpen (c'.source ∩ c' ⁻¹' (g '' U)) :=
        c'.continuousOn.isOpen_inter_preimage c'.open_source hV_open
      have hyW : y ∈ c'.source ∩ c' ⁻¹' (g '' U) := ⟨mem_chart_source ℂ y, hcy_mem⟩
      filter_upwards [hW_open.mem_nhds hyW] with w ⟨hw_src, z, hzU, hgz⟩
      have hfw : f (c.symm z) = w := c'.injOn hzU.2 hw_src hgz
      have hsymm_w : e.symm w = c.symm z :=
        hbij.1 ((e.apply_symm_apply w).trans hfw.symm)
      simp only [Function.comp_apply, ← hgz, hg_inj.leftInvOn_invFunOn hzU, hsymm_w]
    exact hinv_mdiff.contMDiff

end TauCeti

end

noncomputable section

open Function Filter Metric Set
open scoped Pointwise Topology

namespace Complex

-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/RiemannMapping.lean#L36
/-- The square-root embedding of a proper simply connected planar domain omits an open disk. -/
theorem exists_bounded_planar_embedding_short {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧ DifferentiableOn ℂ f U := by
  rw [ne_univ_iff_exists_notMem] at hU
  obtain ⟨a, ha⟩ := hU
  let s (z : ℂ) := z - a
  have hs (z : ℂ) (hz : z ∈ U) : s z ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha)
  obtain ⟨g, hgc, hg⟩ := exists_continuousOn_pow_eq hUc hUo
    ((continuous_id.sub continuous_const).continuousOn : ContinuousOn s U)
    (fun ⟨z, hz, he⟩ ↦ hs z hz he) two_ne_zero
  have hInv : LeftInverse (fun w : ℂ ↦ w ^ 2 + a) g := fun z ↦ by
    change g z ^ 2 + a = z
    rw [hg z]
    exact sub_add_cancel z a
  have hg₀ (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := fun h ↦ hs z hz (by simpa [h] using (hg z).symm)
  have hgD (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ g z := by
    have H : HasStrictDerivAt g (2 * g z)⁻¹ z := by
      apply HasStrictDerivAt.of_local_left_inverse (f := fun w : ℂ ↦ w ^ 2 + a)
      · exact hgc.continuousAt (hUo.mem_nhds hz)
      · simpa using (hasStrictDerivAt_pow 2 (g z)).add_const a
      · simp [hg₀ z hz]
      · exact .of_forall hInv
    exact H.hasDerivAt.differentiableAt
  have hGo : IsOpen (g '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo
    (fun z hz ↦ (hgD z hz).differentiableWithinAt) hInv.injective.injOn
  have hNegOpen : IsOpen ((fun w : ℂ ↦ -w) '' (g '' U)) := (Homeomorph.neg ℂ).isOpenMap _ hGo
  obtain ⟨x, hx⟩ := hUc.nonempty
  obtain ⟨r, hr, hrSub⟩ := Metric.isOpen_iff.mp hNegOpen (-g x) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hAvoid (z : ℂ) (hz : z ∈ U) : r ≤ ‖g z - (-g x)‖ := by
    by_contra! h
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hrSub (mem_ball.mpr (by rwa [dist_eq_norm]))
    have hzw : w = z := by
      change -g w = g z at he
      have hsq : g w ^ 2 = g z ^ 2 := by rw [← he, neg_sq]
      exact (hInv w).symm.trans ((congrArg (· + a) hsq).trans (hInv z))
    exact hg₀ z hz (by rw [hzw] at he; linear_combination -he / 2)
  let f (z : ℂ) := (↑(r / 2) : ℂ) / (g z - (-g x))
  have hden (z : ℂ) (hz : z ∈ U) : g z - (-g x) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hAvoid z hz))
  refine ⟨f, ?_, ?_, fun z hz ↦
    ((differentiableAt_const _).div ((hgD z hz).sub_const _) (hden z hz)).differentiableWithinAt⟩
  · intro z hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (half_pos hr).le,
      div_lt_one₀ (hr.trans_le (hAvoid z hz))]
    linarith [hAvoid z hz]
  · intro y hy z hz he
    apply hInv.injective
    simpa [f, div_eq_mul_inv, hr.ne'] using he

end Complex

end

noncomputable section

namespace OMA.S_mo_116040

open Function Set Filter Topology Metric Polynomial
open scoped Manifold ContDiff

local instance : ChartedSpace ℂ (OnePoint ℂ) := SphereCoordinates.chartedSpace
local instance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := SphereCoordinates.isManifold



theorem complexCurveUniformization : ComplexCurveUniformization := by
  intro E _ _ _ _ _
  let : IsManifold 𝓘(ℂ) 1 E := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω from by simp)
  rcases Complex.Uniformization.bounded_holomorphic_or_parabolic (S := E) with h | ⟨hL, hMP⟩
  · exact Or.inr (Or.inr h)
  obtain ⟨F, hF, hFi⟩ := Complex.Uniformization.exists_injective_mdifferentiable_onePoint_of_parabolic hL hMP
  by_cases hFs : Surjective F
  · exact Or.inl ⟨TauCeti.biholomorph_of_bijective_mdifferentiable hF ⟨hFi,hFs⟩⟩
  · obtain ⟨a, ha⟩ := not_forall.mp hFs
    obtain ⟨b, hb⟩ := (finite_singleton a).exists_notMem
    obtain ⟨e, _, hea⟩ := exists_sphereEquiv_zero_to_infty (show b ≠ a from hb)
    let H := e.symm ∘ F
    have hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H :=
      (e.symm.contMDiff.mdifferentiable (by simp)).comp hF
    have hFinite (x : E) : H x ≠ OnePoint.infty := fun h ↦ ha ⟨x, by
      rw [← hea, ← h, show H x = e.symm (F x) from rfl, e.apply_symm_apply]⟩
    let G : E → ℂ := SphereCoordinates.affineChart ∘ H
    have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := fun x ↦
      ((SphereCoordinates.mdifferentiableAt_iff_of_ne_infty (hFinite x)).mp (hH x)).2
    have hGi : Injective G := fun x y he ↦ hFi (e.symm.injective
      ((SphereCoordinates.coe_affineChart_of_ne_infty (hFinite x)).symm.trans
        ((congrArg OnePoint.some he).trans (SphereCoordinates.coe_affineChart_of_ne_infty (hFinite y)))))
    by_cases hGs : Surjective G
    · exact Or.inr (Or.inl ⟨TauCeti.biholomorph_of_bijective_mdifferentiable hG ⟨hGi,hGs⟩⟩)
    let Ω := range G
    have hGo := TauCeti.isOpenMap_of_injective_holomorphic_to_plane hG hGi
    have hΩo : IsOpen Ω := hGo.isOpen_range
    have hGemb : IsOpenEmbedding G := .of_continuous_injective_isOpenMap hG.continuous hGi hGo
    have hΩsc : IsSimplyConnected Ω :=
      hGemb.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨k, hkMap, hkInj, hkDiff⟩ := Complex.exists_bounded_planar_embedding_short
      hΩo hΩsc (fun h ↦ hGs (range_eq_univ.mp h))
    let D := k ∘ G
    have hD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) D := fun x ↦
      (mdifferentiableAt_iff_differentiableAt.mpr
        ((hkDiff _ (mem_range_self x)).differentiableAt (hΩo.mem_nhds (mem_range_self x)))).comp x (hG x)
    have hDi : Injective D := fun x y h ↦ hGi (hkInj (mem_range_self x) (mem_range_self y) h)
    have hΩi : Ω.Infinite := infinite_of_mem_nhds _ (hΩo.mem_nhds (mem_range_self (Classical.arbitrary E)))
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hΩi.exists_notMem_finite (finite_singleton (G (Classical.arbitrary E)))
    refine Or.inr (Or.inr ⟨D, hD, fun y ↦ ?_, x, Classical.arbitrary E, ?_⟩)
    · exact (mem_ball_zero_iff.mp (hkMap (mem_range_self y))).le
    · exact hDi.ne (fun he ↦ hx (mem_singleton_iff.mpr (congrArg G he)))

end OMA.S_mo_116040

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116040.main) :=
  OMA.S_mo_116040.disproof_of_uniformization OMA.S_mo_116040.complexCurveUniformization
