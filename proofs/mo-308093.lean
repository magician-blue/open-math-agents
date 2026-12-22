import OMAStatements.S_mo_308093

-- Problem: Universal cover of ladderly puntured complex plane
-- Upstream: formal-conjectures statements/mo-308093.lean:0 (declaration OMA.S_mo_308093.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)

/-
Uniformization of `ℂ` minus the two ladders, without the modular function.
1. For a bounded domain, consider all holomorphic maps `P : U → Om`, `U ⊆ 𝔻` open, `P 0 = 1/2`, through which
   discs of `Om` lift. A missing point `β²` of `U` allows a square-root step which multiplies `|P'(0)|` by
   `2|β|/(1+|β|²) < 1`; since `|P'(0)|` is bounded below, `U` can contain any smaller concentric disc (Koebe).
2. Apply this to `Om ∩ ball 0 (n+2)`. The maps omit `0` and `1`, so by Schottky and Montel a subsequence converges.
   By Hurwitz the limit maps `𝔻` to `Om`, and the lifts of discs converge as well (Montel).
3. A locally injective map through which discs lift is a covering map; compose with the Cayley transform.
-/

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/Bloch.lean#L44
noncomputable section
namespace MathlibExt.Analysis.Complex.BlochWanted


theorem bloch
    : ∃ B : ℝ, 0 < B ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) → deriv f 0 = 1 →
        ∃ V : Set ℂ, ∃ w : ℂ,
          IsOpen V ∧ V ⊆ Metric.ball (0 : ℂ) 1 ∧ IsConnected V ∧
            Set.InjOn f V ∧ f '' V = Metric.ball w B := by
  refine ⟨1 / 128, by norm_num, fun f hf hf0 => ?_⟩
  -- Setup: f' is differentiable (hence continuous) on the unit disc.
  have hUopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hfd : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ f z :=
    fun z hz => hf.differentiableAt (hUopen.mem_nhds hz)
  have hf' : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) := hf.deriv hUopen
  have hf'cont : ContinuousOn (deriv f) (Metric.ball (0 : ℂ) 1) := hf'.continuousOn
  have hfd' : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (deriv f) z :=
    fun z hz => hf'.differentiableAt (hUopen.mem_nhds hz)
  -- Step 1: maximise phi(z) = (1/2 - |z|) * |f'(z)| on the closed disc of radius 1/2.
  have hKsub : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have h0K : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_self]; norm_num
  have hKne : (Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)).Nonempty := ⟨0, h0K⟩
  have hKcompact : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)) :=
    isCompact_closedBall _ _
  have hφcont : ContinuousOn (fun z : ℂ => ((1 / 2 : ℝ) - ‖z‖) * ‖deriv f z‖)
      (Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.sub continuous_norm.continuousOn
    · exact (hf'cont.mono hKsub).norm
  obtain ⟨a, haK, haMax⟩ := hKcompact.exists_isMaxOn hKne hφcont
  have hφ0 : ((1 / 2 : ℝ) - ‖(0 : ℂ)‖) * ‖deriv f 0‖ = 1 / 2 := by
    rw [hf0]; simp
  have hmax : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) - ‖a‖) * ‖deriv f a‖ := by
    have h := (isMaxOn_iff.mp haMax) _ h0K
    rwa [hφ0] at h
  have ha_norm : ‖a‖ ≤ 1 / 2 := by
    have h := haK
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h
    exact h
  set t : ℝ := ((1 / 2 : ℝ) - ‖a‖) / 2 with htdef
  set M : ℝ := ‖deriv f a‖ with hMdef
  have hδnn : (0 : ℝ) ≤ (1 / 2 : ℝ) - ‖a‖ := by linarith
  have hMnn0 : (0 : ℝ) ≤ M := by
    rw [hMdef]
    exact norm_nonneg _
  have hδpos : (0 : ℝ) < (1 / 2 : ℝ) - ‖a‖ := by
    by_contra hcon
    have hcon' : (1 / 2 : ℝ) - ‖a‖ ≤ 0 := le_of_not_gt hcon
    have h0 : (1 / 2 : ℝ) - ‖a‖ = 0 := le_antisymm hcon' hδnn
    rw [h0, zero_mul] at hmax
    norm_num at hmax
  have hMpos : 0 < M := by
    by_contra hcon
    have hcon' : M ≤ 0 := le_of_not_gt hcon
    have h0 : M = 0 := le_antisymm hcon' hMnn0
    rw [h0, mul_zero] at hmax
    norm_num at hmax
  have htpos : 0 < t := by
    rw [htdef]
    linarith
  have hMnn : 0 ≤ M := le_of_lt hMpos
  have htne : t ≠ 0 := ne_of_gt htpos
  have htM : (1 / 4 : ℝ) ≤ t * M := by
    have heq : ((1 / 2 : ℝ) - ‖a‖) * M = 2 * (t * M) := by
      rw [htdef]; ring
    linarith
  have halt : ‖a‖ < 1 / 2 := by
    have h := htpos
    rw [htdef] at h
    linarith
  have hane : deriv f a ≠ 0 := by
    intro hcon
    have hM0 : M = 0 := by
      simp only [hMdef, hcon, norm_zero]
    linarith
  -- Step 2: derivative bound |f'(z)| <= 2M on closedBall a t.
  have hKt : ∀ z : ℂ, ‖z - a‖ ≤ t → z ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have htri : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := by
      have h := norm_sub_norm_le z a
      linarith
    linarith
  have hbound : ∀ z ∈ Metric.closedBall a t, ‖deriv f z‖ ≤ 2 * M := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzK : z ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) := hKt z hz
    have hle := (isMaxOn_iff.mp haMax) _ hzK
    rw [← hMdef] at hle
    have hAle : t ≤ (1 / 2 : ℝ) - ‖z‖ := by
      have htri : ‖z‖ ≤ ‖a‖ + ‖z - a‖ := by
        have h := norm_sub_norm_le z a
        linarith
      linarith
    have hx : ((1 / 2 : ℝ) - ‖z‖) * ‖deriv f z‖ ≤ t * (2 * M) := by
      have hpa : ((1 / 2 : ℝ) - ‖a‖) * M = t * (2 * M) := by
        rw [htdef]; ring
      linarith
    have e1 : t * ‖deriv f z‖ ≤ ((1 / 2 : ℝ) - ‖z‖) * ‖deriv f z‖ :=
      mul_le_mul_of_nonneg_right hAle (norm_nonneg _)
    exact le_of_mul_le_mul_left (le_trans e1 hx) htpos
  -- Step 3: Cauchy estimate |f''(z)| <= 4M/t on ball a (t/2).
  have ht2pos : (0 : ℝ) < t / 2 := by linarith
  have ht2ne : t / 2 ≠ 0 := ne_of_gt ht2pos
  have hsub1 : ∀ z ∈ Metric.ball a (t / 2),
      Metric.closedBall z (t / 2) ⊆ Metric.closedBall a t := by
    intro z hz w hw
    rw [Metric.mem_closedBall] at hw ⊢
    have hza : dist z a < t / 2 := Metric.mem_ball.mp hz
    calc dist w a ≤ dist w z + dist z a := dist_triangle _ _ _
      _ ≤ t / 2 + t / 2 := add_le_add hw (le_of_lt hza)
      _ = t := by ring
  have hCauchy : ∀ z ∈ Metric.ball a (t / 2), ‖deriv (deriv f) z‖ ≤ 4 * M / t := by
    intro z hz
    have hdiff : DiffContOnCl ℂ (deriv f) (Metric.ball z (t / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z ht2ne]
      refine hf'.mono (fun w hw => ?_)
      have hw' : ‖w - a‖ ≤ t := by
        have h1 : w ∈ Metric.closedBall a t := hsub1 z hz hw
        rwa [Metric.mem_closedBall, dist_eq_norm] at h1
      exact hKsub (hKt w hw')
    have hsph : ∀ w ∈ Metric.sphere z (t / 2), ‖deriv f w‖ ≤ 2 * M := by
      intro w hw
      exact hbound w (hsub1 z hz (Metric.sphere_subset_closedBall hw))
    have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht2pos hdiff hsph
    have hEq : (2 : ℝ) * M / (t / 2) = 4 * M / t := by
      field_simp
      ring
    rwa [hEq] at hle
  -- Step 4: f' is nearly constant on S = ball a rho, rho = t/8.
  set ρ : ℝ := t / 8 with hρdef
  set S : Set ℂ := Metric.ball a ρ with hSdef
  have hρpos : 0 < ρ := by
    rw [hρdef]; linarith
  have hSsub : S ⊆ Metric.ball a (t / 2) := by
    rw [hSdef]
    exact Metric.ball_subset_ball (by rw [hρdef]; linarith)
  have hSconv : Convex ℝ S := by
    rw [hSdef]; exact convex_ball _ _
  have hSopen : IsOpen S := by
    rw [hSdef]; exact Metric.isOpen_ball
  have haS : a ∈ S := by
    rw [hSdef, Metric.mem_ball, dist_self]
    exact hρpos
  have hSU : S ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have hza : ‖z - a‖ < ρ := by
      have h := hz
      rw [hSdef, Metric.mem_ball, dist_eq_norm] at h
      exact h
    have hzat : ‖z - a‖ ≤ t := by
      have hle : ρ ≤ t := by rw [hρdef]; linarith
      exact le_trans (le_of_lt hza) hle
    exact hKsub (hKt z hzat)
  have h4 : ∀ z ∈ S, ‖deriv f z - deriv f a‖ ≤ M / 2 := by
    intro z hz
    have hdiffS : ∀ x ∈ S, DifferentiableAt ℂ (deriv f) x :=
      fun x hx => hfd' x (hSU hx)
    have hbndS : ∀ x ∈ S, ‖deriv (deriv f) x‖ ≤ 4 * M / t :=
      fun x hx => hCauchy x (hSsub hx)
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le hdiffS hbndS hSconv haS hz
    have hza : ‖z - a‖ ≤ ρ := le_of_lt (by
      have h := hz
      rw [hSdef, Metric.mem_ball, dist_eq_norm] at h
      exact h)
    have e1 : (4 * M / t) * ‖z - a‖ ≤ (4 * M / t) * ρ :=
      mul_le_mul_of_nonneg_left hza (div_nonneg (by linarith) htpos.le)
    have e2 : (4 * M / t) * ρ = M / 2 := by
      rw [hρdef]; field_simp; ring
    exact (le_trans hle e1).trans (le_of_eq e2)
  -- Step 5: f approximates the linear map L(z) = z * f'(a) on S.
  set u : ℂˣ := Units.mk0 (deriv f a) hane with hudef
  set L : ℂ ≃L[ℂ] ℂ := (ContinuousLinearEquiv.unitsEquivAut ℂ) u with hLdef
  have huval : (↑u : ℂ) = deriv f a := Units.val_mk0 hane
  have hLapply : ∀ x : ℂ, L x = x * deriv f a := by
    intro x
    simp only [hLdef, ContinuousLinearEquiv.unitsEquivAut_apply, huval]
  have hLsymm : ∀ y : ℂ, L.symm y = y * (↑u⁻¹ : ℂ) := by
    intro y
    have h : L.symm y * deriv f a = y := by
      have h2 : L (L.symm y) = y := by simp
      rwa [hLapply] at h2
    have hurel : (↑u : ℂ) * (↑u⁻¹ : ℂ) = 1 := Units.mul_inv u
    calc L.symm y = (L.symm y * deriv f a) * (↑u⁻¹ : ℂ) := by
            rw [mul_assoc, ← huval, hurel, mul_one]
      _ = y * (↑u⁻¹ : ℂ) := by rw [h]
  have hMinv : ‖(↑u⁻¹ : ℂ)‖ = M⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, norm_inv, huval, hMdef]
  have hM0le : (0 : ℝ) ≤ M⁻¹ := inv_nonneg.mpr hMnn
  have hop : ‖(↑L.symm : ℂ →L[ℂ] ℂ)‖ ≤ M⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0le ?_
    intro y
    rw [ContinuousLinearEquiv.coe_coe, hLsymm y, norm_mul, hMinv, mul_comm]
  set n : NNReal := ‖(↑L.symm : ℂ →L[ℂ] ℂ)‖₊ with hndef
  have hleR0 : (n : ℝ) ≤ M⁻¹ := by
    rw [hndef, coe_nnnorm]
    exact hop
  have hnne : n ≠ 0 := by
    rw [hndef, ne_eq, nnnorm_eq_zero]
    intro hcon
    have h1 : L.symm (L (1 : ℂ)) = (1 : ℂ) := by simp
    have h2 : L.symm (L (1 : ℂ)) = 0 := by
      have hcc := congrArg (fun g : ℂ →L[ℂ] ℂ => g (L (1 : ℂ))) hcon
      simp only [ContinuousLinearEquiv.coe_coe, zero_apply] at hcc
      exact hcc
    rw [h1] at h2
    exact one_ne_zero h2
  set c : NNReal := NNReal.mk (M / 2) (by linarith) with hcdef
  have hinvR : M ≤ (n : ℝ)⁻¹ := by
    have hnR : (0 : ℝ) < (n : ℝ) :=
      NNReal.coe_lt_coe.mpr (lt_of_le_of_ne zero_le (Ne.symm hnne))
    have h := (inv_le_inv₀ (inv_pos.mpr hMpos) hnR).mpr hleR0
    rwa [inv_inv] at h
  have hcside : c < n⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv]
    simp only [hcdef, NNReal.coe_mk]
    linarith
  have hderiv_h : ∀ x ∈ S, HasDerivAt (f - ⇑L) (deriv f x - deriv f a) x := by
    intro x hx
    have h1 : HasDerivAt f (deriv f x) x := (hfd x (hSU hx)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z * deriv f a) (1 * deriv f a) x :=
      (hasDerivAt_id x).mul_const _
    rw [one_mul] at h2
    have hfun : (fun z : ℂ => z * deriv f a) = ⇑L := by
      funext z
      exact (hLapply z).symm
    rw [hfun] at h2
    exact h1.sub h2
  have hderiv_eq : ∀ x ∈ S, deriv (f - ⇑L) x = deriv f x - deriv f a :=
    fun x hx => (hderiv_h x hx).deriv
  have hdiffh : ∀ x ∈ S, DifferentiableAt ℂ (f - ⇑L) x :=
    fun x hx => (hderiv_h x hx).differentiableAt
  have hcR : (c : ℝ) = M / 2 := by
    simp only [hcdef, NNReal.coe_mk]
  have hbndh : ∀ x ∈ S, ‖deriv (f - ⇑L) x‖₊ ≤ c := by
    intro x hx
    rw [hderiv_eq x hx, ← NNReal.coe_le_coe, coe_nnnorm, hcR]
    exact h4 x hx
  have hlip : LipschitzOnWith c (f - ⇑L) S :=
    hSconv.lipschitzOnWith_of_nnnorm_deriv_le hdiffh hbndh
  have happrox : ApproximatesLinearOn f (↑L : ℂ →L[ℂ] ℂ) S c := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith,
      ContinuousLinearEquiv.coe_coe]
    exact hlip
  -- Step 6: injectivity, image disc of radius >= 1/128, partial homeomorphism.
  have hside : Subsingleton ℂ ∨ c < ‖(↑L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := by
    rw [← hndef]
    exact Or.inr hcside
  have hinj : Set.InjOn f S := happrox.injOn hside
  set ε : ℝ := ρ / 2 with hεdef
  have hεnn : (0 : ℝ) ≤ ε := by
    rw [hεdef]; linarith
  have hball_sub : Metric.closedBall a ε ⊆ S := by
    have hερ : ε < ρ := by
      rw [hεdef]; linarith
    rw [hSdef]
    exact Metric.closedBall_subset_ball hερ
  have hrad : (1 / 128 : ℝ) ≤ (((n : ℝ)⁻¹ - (c : ℝ)) * ε) := by
    rw [hcR]
    calc (1 / 128 : ℝ) ≤ (M - M / 2) * ε := by
          rw [hεdef, hρdef]; linarith
      _ ≤ ((n : ℝ)⁻¹ - M / 2) * ε := mul_le_mul_of_nonneg_right (by linarith) hεnn
  set e : OpenPartialHomeomorph ℂ ℂ :=
    ApproximatesLinearOn.toOpenPartialHomeomorph f S happrox hside hSopen with hedef
  have he_coe : ⇑e = f :=
    ApproximatesLinearOn.toOpenPartialHomeomorph_coe f S happrox hside hSopen
  have he_src : e.source = S :=
    ApproximatesLinearOn.toOpenPartialHomeomorph_source f S happrox hside hSopen
  -- Step 7: V is the preimage of the disc under the partial homeomorphism.
  have hBpos : (0 : ℝ) < 1 / 128 := by norm_num
  have hbt : Metric.ball (f a) (1 / 128) ⊆ e.target :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hrad).trans
      (happrox.closedBall_subset_target (f' := L) hside hSopen hεnn hball_sub))
  have hVeq : e.symm '' Metric.ball (f a) (1 / 128)
      = e.source ∩ f ⁻¹' Metric.ball (f a) (1 / 128) := by
    rw [e.symm_image_eq_source_inter_preimage hbt, he_coe]
  have hVS : e.symm '' Metric.ball (f a) (1 / 128) ⊆ S := by
    rw [hVeq, he_src]
    exact Set.inter_subset_left
  have hVopen : IsOpen (e.symm '' Metric.ball (f a) (1 / 128)) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt
  have hconn : IsConnected (e.symm '' Metric.ball (f a) (1 / 128)) :=
    (Metric.isConnected_ball hBpos).image _ (e.continuousOn_symm.mono hbt)
  have hinjV : Set.InjOn f (e.symm '' Metric.ball (f a) (1 / 128)) :=
    Set.InjOn.mono hVS hinj
  have himgV : f '' (e.symm '' Metric.ball (f a) (1 / 128))
      = Metric.ball (f a) (1 / 128) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨x, hxV, hfx⟩ := hy
      have hx2 : x ∈ e.source ∩ f ⁻¹' Metric.ball (f a) (1 / 128) := by
        rw [← hVeq]
        exact hxV
      have hxpre : f x ∈ Metric.ball (f a) (1 / 128) := hx2.2
      rw [← hfx]
      exact hxpre
    · intro z hz
      refine ⟨e.symm z, ⟨z, hz, rfl⟩, ?_⟩
      have h1 : ⇑e (⇑e.symm z) = z := e.right_inv (hbt hz)
      have h2 : f (⇑e.symm z) = z := by
        rw [← he_coe]
        exact h1
      exact h2
  exact ⟨e.symm '' Metric.ball (f a) (1 / 128), f a, hVopen,
    (fun z hz => hSU (hVS hz)), hconn, hinjV, himgV⟩



end MathlibExt.Analysis.Complex.BlochWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L265
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_bloch_deriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ H : ℂ → ℂ, ∀ z : ℂ, ∀ R δ : ℝ, 0 < R →
      DifferentiableOn ℂ H (Metric.ball z R) →
      (∀ p : ℂ, ¬ (Metric.ball p δ ⊆ H '' Metric.ball z R)) →
      ‖deriv H z‖ ≤ δ / (B * R) := by
  obtain ⟨B, hB, hbloch⟩ := MathlibExt.Analysis.Complex.BlochWanted.bloch
  refine ⟨B, hB, fun H z R δ hR hH hδ => ?_⟩
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hδpos : 0 < δ := by
    by_contra hcon
    have hle : δ ≤ 0 := le_of_not_gt hcon
    have hempty : Metric.ball (H z) δ = ∅ := Metric.ball_eq_empty.mpr hle
    apply hδ (H z)
    rw [hempty]
    exact Set.empty_subset _
  by_cases hd : deriv H z = 0
  · rw [hd, norm_zero]
    exact div_nonneg hδpos.le (mul_nonneg hB.le hR.le)
  · have hRd : (R : ℂ) * deriv H z ≠ 0 := mul_ne_zero hRne hd
    have hmaps : Set.MapsTo (fun w : ℂ => z + (R : ℂ) * w)
        (Metric.ball (0 : ℂ) 1) (Metric.ball z R) := by
      intro w hw
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hw ⊢
      have e : z + (R : ℂ) * w - z = (R : ℂ) * w := by ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      calc R * ‖w‖ < R * 1 := mul_lt_mul_of_pos_left hw hR
        _ = R := mul_one _
    have hinner : DifferentiableOn ℂ (fun w : ℂ => z + (R : ℂ) * w)
        (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
    have hk : DifferentiableOn ℂ
        (fun w : ℂ => (H (z + (R : ℂ) * w) - H z) / ((R : ℂ) * deriv H z))
        (Metric.ball (0 : ℂ) 1) :=
      ((hH.comp hinner hmaps).sub_const _).div_const _
    have hH_at : HasDerivAt H (deriv H z) z :=
      (hH.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasDerivAt
    have hinner0 : HasDerivAt (fun w : ℂ => z + (R : ℂ) * w) (R : ℂ) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => (R : ℂ) * w) ((R : ℂ) * 1) 0 :=
        (hasDerivAt_id (0 : ℂ)).const_mul _
      rw [mul_one] at h1
      exact h1.const_add _
    have hkas : HasDerivAt
        (fun w : ℂ => (H (z + (R : ℂ) * w) - H z) / ((R : ℂ) * deriv H z)) 1 0 := by
      have h1 : HasDerivAt H (deriv H z) ((fun w : ℂ => z + (R : ℂ) * w) 0) := by
        have h0 : (fun w : ℂ => z + (R : ℂ) * w) 0 = z := by simp
        rw [h0]
        exact hH_at
      have h1 := (h1.comp (0 : ℂ) hinner0).sub_const (H z)
      have h2 := h1.div_const ((R : ℂ) * deriv H z)
      have hder : (deriv H z * (R : ℂ)) / ((R : ℂ) * deriv H z) = 1 := by
        rw [mul_comm (deriv H z) _]
        exact div_self hRd
      rw [hder] at h2
      exact h2
    have hk0 : deriv
        (fun w : ℂ => (H (z + (R : ℂ) * w) - H z) / ((R : ℂ) * deriv H z)) 0
        = 1 := hkas.deriv
    obtain ⟨V, w₀, -, hVsub, -, -, himg⟩ := hbloch _ hk hk0
    have hRd_norm : ‖(R : ℂ) * deriv H z‖ = R * ‖deriv H z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hsub : Metric.ball (H z + (R : ℂ) * deriv H z * w₀) (R * ‖deriv H z‖ * B)
        ⊆ H '' Metric.ball z R := by
      intro p' hp'
      rw [Metric.mem_ball, dist_eq_norm] at hp'
      have huw : ‖(p' - H z) / ((R : ℂ) * deriv H z) - w₀‖ < B := by
        have e : (p' - H z) / ((R : ℂ) * deriv H z) - w₀
            = (p' - (H z + (R : ℂ) * deriv H z * w₀)) / ((R : ℂ) * deriv H z) := by
          field_simp
          ring
        have hpos : 0 < R * ‖deriv H z‖ :=
          mul_pos hR (norm_pos_iff.mpr hd)
        have e2 : B * (R * ‖deriv H z‖) = R * ‖deriv H z‖ * B := by ring
        rw [e, norm_div, hRd_norm, div_lt_iff₀ hpos, e2]
        exact hp'
      have huV : (p' - H z) / ((R : ℂ) * deriv H z)
          ∈ (fun w : ℂ => (H (z + (R : ℂ) * w) - H z)
            / ((R : ℂ) * deriv H z)) '' V := by
        rw [himg]
        rw [Metric.mem_ball, dist_eq_norm]
        exact huw
      obtain ⟨v, hvV, hkv⟩ := huV
      have hmem : z + (R : ℂ) * v ∈ Metric.ball z R := hmaps (hVsub hvV)
      have hHv : H (z + (R : ℂ) * v) = p' := by
        have hkv2 : (H (z + (R : ℂ) * v) - H z) / ((R : ℂ) * deriv H z)
            = (p' - H z) / ((R : ℂ) * deriv H z) := hkv
        have hcan : H (z + (R : ℂ) * v) - H z = p' - H z := by
          have hmul := (div_eq_div_iff hRd hRd).mp hkv2
          have hcan2 := mul_right_cancel₀ hRd hmul
          linear_combination hcan2
        linear_combination hcan
      exact ⟨_, hmem, hHv⟩
    by_contra hcon
    have hlt : δ / (B * R) < ‖deriv H z‖ := not_le.mp hcon
    have hBR : 0 < B * R := mul_pos hB hR
    have h := (div_lt_iff₀ hBR).mp hlt
    have e : ‖deriv H z‖ * (B * R) = R * ‖deriv H z‖ * B := by ring
    have hδR : δ < R * ‖deriv H z‖ * B := by linarith
    exact hδ _ ((Metric.ball_subset_ball hδR.le).trans hsub)

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L51
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_exists_log
    (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, g z ≠ 0)
    (a : ℂ) (ha : Complex.exp a = g c)
    (hmem : c ∈ Metric.ball c R) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧ L c = a ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (L z) = g z := by
  have hopen : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hR : 0 < R := by
    rw [Metric.mem_ball, dist_self] at hmem
    exact hmem
  have hg' : DifferentiableOn ℂ (deriv g) (Metric.ball c R) :=
    hg.deriv hopen
  have hlog : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball c R) :=
    hg'.div hg hne
  have hexact : Complex.IsExactOn (fun z => deriv g z / g z) (Metric.ball c R) :=
    hlog.isExactOn_ball
  obtain ⟨L, hLc, hL⟩ := hexact.with_val_at c a
  refine ⟨L, ?_, hLc, ?_⟩
  · exact (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt)
  · have hE : ∀ z ∈ Metric.ball c R, Complex.exp (-L z) * g z = 1 := by
      have hEderiv : ∀ z ∈ Metric.ball c R,
          HasDerivAt (fun w => Complex.exp (-L w) * g w) 0 z := by
        intro z hz
        have h1 : HasDerivAt L (deriv g z / g z) z := hL z hz
        have hexp : HasDerivAt (fun w => Complex.exp (-L w))
            (-Complex.exp (-L z) * (deriv g z / g z)) z := by
          have hneg : HasDerivAt (fun w => -L w) (-(deriv g z / g z)) z :=
            h1.neg
          have := hneg.cexp
          simpa [mul_comm] using this
        have hg1 : HasDerivAt g (deriv g z) z :=
          hg.hasDerivAt (hopen.mem_nhds hz)
        have hmul := hexp.mul hg1
        have hgz : g z ≠ 0 := hne z hz
        have hzero : -Complex.exp (-L z) * (deriv g z / g z) * g z +
            Complex.exp (-L z) * deriv g z = 0 := by
          field_simp
          ring
        have hfun : ((fun w => Complex.exp (-L w)) * g) = (fun w => Complex.exp (-L w) * g w) := rfl
        rw [hfun] at hmul
        rw [hzero] at hmul
        exact hmul
      have hEdiff : DifferentiableOn ℂ (fun w => Complex.exp (-L w) * g w) (Metric.ball c R) :=
        fun z hz => (hEderiv z hz).differentiableAt.differentiableWithinAt
      have hEqOn : Set.EqOn (deriv (fun w => Complex.exp (-L w) * g w)) 0 (Metric.ball c R) := by
        intro w hw
        have h := (hEderiv w hw).deriv
        simpa using h
      have hconst : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R,
          (fun w => Complex.exp (-L w) * g w) x = (fun w => Complex.exp (-L w) * g w) y := by
        intro x hx y hy
        exact hopen.is_const_of_deriv_eq_zero
          (convex_ball c R |>.isPreconnected) hEdiff hEqOn hx hy
      have hEc : Complex.exp (-L c) * g c = 1 := by
        rw [← ha]
        rw [← Complex.exp_add]
        simp [hLc]
      intro z hz
      have hcc := hconst z hz c hmem
      simpa [hEc] using hcc
    intro z hz
    have h1 := hE z hz
    have hexp0 : Complex.exp (-L z) ≠ 0 := Complex.exp_ne_zero _
    have h2 : Complex.exp (-L z) * g z = Complex.exp (-L z) * Complex.exp (L z) := by
      rw [h1]
      rw [← Complex.exp_add]
      simp
    have h3 : g z = Complex.exp (L z) := (mul_left_cancel₀ hexp0 h2)
    exact h3.symm

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L367
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_norm_log_le (w : ℂ) (hw : w ≠ 0) (A : ℝ) (hA : ‖w‖ ≤ A)
    (hA' : ‖w‖⁻¹ ≤ A) : ‖Complex.log w‖ ≤ A - 1 + Real.pi := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hlog : |Real.log ‖w‖| ≤ A - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hle := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at hle
  linarith [Complex.abs_arg_le_pi w]

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L378
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_schottky_aux (g : ℂ → ℂ) (ζ₀ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.ball ζ₀ ρ))
    (h0 : ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 0)
    (h1 : ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 1)
    (hlo : 1 / 2 ≤ ‖g ζ₀‖) (hhi : ‖g ζ₀‖ ≤ 3 / 2) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball ζ₀ ρ) ∧ ‖H ζ₀‖ ≤ 6 ∧
      (∀ ζ ∈ Metric.ball ζ₀ ρ, ∀ n : ℕ, Complex.cosh (H ζ) ^ 2 ≠ (n : ℂ)) ∧
      ∀ ζ ∈ Metric.ball ζ₀ ρ,
        ‖g ζ‖ ≤ Real.exp (2 * Real.pi * Real.exp (2 * ‖H ζ‖)) := by
  have hmem : ζ₀ ∈ Metric.ball ζ₀ ρ := Metric.mem_ball_self hρ
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pir : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) hpi
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hpi))) Complex.I_ne_zero
  have h2pi_norm : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_mul, h2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi, Complex.norm_I, mul_one]
  obtain ⟨L₁, hL₁diff, hL₁0, hL₁exp⟩ := gp_exists_log ζ₀ ρ g hg h0
    (Complex.log (g ζ₀)) (Complex.exp_log (h0 ζ₀ hmem)) hmem
  have hFdiff : DifferentiableOn ℂ (fun ζ => L₁ ζ / (2 * Real.pi * Complex.I))
      (Metric.ball ζ₀ ρ) := hL₁diff.div_const _
  have hFg : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      Complex.exp ((L₁ ζ / (2 * Real.pi * Complex.I)) * (2 * Real.pi * Complex.I))
        = g ζ := by
    intro ζ hζ
    rw [div_mul_cancel₀ _ h2pi]
    exact hL₁exp ζ hζ
  have hFint : ∀ ζ ∈ Metric.ball ζ₀ ρ, ∀ k : ℤ,
      L₁ ζ / (2 * Real.pi * Complex.I) ≠ (k : ℂ) := by
    intro ζ hζ k hk
    apply h1 ζ hζ
    have hFV := hFg ζ hζ
    rw [hk, Complex.exp_int_mul_two_pi_mul_I] at hFV
    exact hFV.symm
  have hFne : ∀ ζ ∈ Metric.ball ζ₀ ρ, L₁ ζ / (2 * Real.pi * Complex.I) ≠ 0 := by
    intro ζ hζ hcon
    have hFV := hFint ζ hζ 0
    rw [Int.cast_zero] at hFV
    exact hFV hcon
  have hFm1 : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      L₁ ζ / (2 * Real.pi * Complex.I) - 1 ≠ 0 := by
    intro ζ hζ hcon
    have h_eq : L₁ ζ / (2 * Real.pi * Complex.I) = 1 := by
      linear_combination hcon
    have hFV := hFint ζ hζ 1
    rw [Int.cast_one] at hFV
    exact hFV h_eq
  obtain ⟨L₂, hL₂diff, hL₂0, hL₂exp⟩ := gp_exists_log ζ₀ ρ
    (fun ζ => L₁ ζ / (2 * Real.pi * Complex.I)) hFdiff hFne
    (Complex.log (L₁ ζ₀ / (2 * Real.pi * Complex.I)))
    (Complex.exp_log (hFne ζ₀ hmem)) hmem
  have hFm1diff : DifferentiableOn ℂ
      (fun ζ => L₁ ζ / (2 * Real.pi * Complex.I) - 1) (Metric.ball ζ₀ ρ) :=
    hFdiff.sub_const _
  obtain ⟨L₃, hL₃diff, hL₃0, hL₃exp⟩ := gp_exists_log ζ₀ ρ
    (fun ζ => L₁ ζ / (2 * Real.pi * Complex.I) - 1) hFm1diff hFm1
    (Complex.log (L₁ ζ₀ / (2 * Real.pi * Complex.I) - 1))
    (Complex.exp_log (hFm1 ζ₀ hmem)) hmem
  have hS2 : ∀ ζ ∈ Metric.ball ζ₀ ρ, Complex.exp (L₂ ζ / 2) ^ 2
      = L₁ ζ / (2 * Real.pi * Complex.I) := by
    intro ζ hζ
    have h1sq : Complex.exp (L₂ ζ / 2) ^ 2 = Complex.exp (L₂ ζ) := by
      have e : L₂ ζ / 2 + L₂ ζ / 2 = L₂ ζ := by ring
      calc Complex.exp (L₂ ζ / 2) ^ 2
          = Complex.exp (L₂ ζ / 2) * Complex.exp (L₂ ζ / 2) := pow_two _
        _ = Complex.exp (L₂ ζ / 2 + L₂ ζ / 2) := (Complex.exp_add _ _).symm
        _ = Complex.exp (L₂ ζ) := by rw [e]
    rw [h1sq]
    exact hL₂exp ζ hζ
  have hT2 : ∀ ζ ∈ Metric.ball ζ₀ ρ, Complex.exp (L₃ ζ / 2) ^ 2
      = L₁ ζ / (2 * Real.pi * Complex.I) - 1 := by
    intro ζ hζ
    have h1sq : Complex.exp (L₃ ζ / 2) ^ 2 = Complex.exp (L₃ ζ) := by
      have e : L₃ ζ / 2 + L₃ ζ / 2 = L₃ ζ := by ring
      calc Complex.exp (L₃ ζ / 2) ^ 2
          = Complex.exp (L₃ ζ / 2) * Complex.exp (L₃ ζ / 2) := pow_two _
        _ = Complex.exp (L₃ ζ / 2 + L₃ ζ / 2) := (Complex.exp_add _ _).symm
        _ = Complex.exp (L₃ ζ) := by rw [e]
    rw [h1sq]
    exact hL₃exp ζ hζ
  have hST : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      (Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2))
        * (Complex.exp (L₂ ζ / 2) + Complex.exp (L₃ ζ / 2)) = 1 := by
    intro ζ hζ
    have e : (Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2))
        * (Complex.exp (L₂ ζ / 2) + Complex.exp (L₃ ζ / 2))
        = Complex.exp (L₂ ζ / 2) ^ 2 - Complex.exp (L₃ ζ / 2) ^ 2 := by ring
    rw [e, hS2 ζ hζ, hT2 ζ hζ]
    ring
  have hGne : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2) ≠ 0 := by
    intro ζ hζ hcon
    have h1 := hST ζ hζ
    rw [hcon, zero_mul] at h1
    exact one_ne_zero h1.symm
  have hGdiff : DifferentiableOn ℂ
      (fun ζ => Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2))
      (Metric.ball ζ₀ ρ) :=
    ((hL₂diff.div_const 2).cexp).sub ((hL₃diff.div_const 2).cexp)
  have hGinv_all : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      (Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2))⁻¹
        = Complex.exp (L₂ ζ / 2) + Complex.exp (L₃ ζ / 2) := by
    intro ζ hζ
    apply mul_left_cancel₀ (hGne ζ hζ)
    rw [mul_inv_cancel₀ (hGne ζ hζ)]
    exact (hST ζ hζ).symm
  obtain ⟨H, hHdiff, hH0, hHexp⟩ := gp_exists_log ζ₀ ρ
    (fun ζ => Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2)) hGdiff hGne
    (Complex.log (Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)))
    (Complex.exp_log (hGne ζ₀ hmem)) hmem
  have hcoshF : ∀ ζ ∈ Metric.ball ζ₀ ρ, Complex.cosh (H ζ) ^ 2
      = L₁ ζ / (2 * Real.pi * Complex.I) := by
    intro ζ hζ
    have hexpH : Complex.exp (H ζ)
        = Complex.exp (L₂ ζ / 2) - Complex.exp (L₃ ζ / 2) := hHexp ζ hζ
    have hexpneg : Complex.exp (-H ζ)
        = Complex.exp (L₂ ζ / 2) + Complex.exp (L₃ ζ / 2) := by
      have e1 : Complex.exp (-H ζ) = (Complex.exp (H ζ))⁻¹ := Complex.exp_neg _
      rw [e1, hexpH]
      exact hGinv_all ζ hζ
    have h2cosh : 2 * Complex.cosh (H ζ) = 2 * Complex.exp (L₂ ζ / 2) := by
      have htc := Complex.two_cosh (H ζ)
      rw [hexpH, hexpneg] at htc
      linear_combination htc
    have hcoshS : Complex.cosh (H ζ) = Complex.exp (L₂ ζ / 2) := by
      linear_combination h2cosh / 2
    rw [hcoshS]
    exact hS2 ζ hζ
  have hL1c : ‖L₁ ζ₀‖ ≤ 1 + Real.pi := by
    have hg0pos : 0 < ‖g ζ₀‖ := lt_of_lt_of_le (by norm_num) hlo
    have hginv : ‖g ζ₀‖⁻¹ ≤ 2 := (inv_le_comm₀ hg0pos (by norm_num)).mpr (by linarith)
    have hlog := gp_norm_log_le (g ζ₀) (h0 ζ₀ hmem) 2 (by linarith) hginv
    rw [hL₁0]
    linarith
  have hF0 : ‖L₁ ζ₀ / (2 * Real.pi * Complex.I)‖ ≤ 1 := by
    rw [norm_div, h2pi_norm, div_le_one h2pir]
    linarith [hL1c, Real.pi_gt_three]
  have hSn : ‖Complex.exp (L₂ ζ₀ / 2)‖ ^ 2 ≤ 1 := by
    have e : ‖Complex.exp (L₂ ζ₀ / 2)‖ ^ 2
        = ‖L₁ ζ₀ / (2 * Real.pi * Complex.I)‖ := by
      rw [← norm_pow, hS2 ζ₀ hmem]
    rw [e]
    exact hF0
  have hS0 : ‖Complex.exp (L₂ ζ₀ / 2)‖ ≤ 1 := by
    have hSq : ‖Complex.exp (L₂ ζ₀ / 2)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [one_pow]
      exact hSn
    have h := abs_le_of_sq_le_sq hSq zero_le_one
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hTn : ‖Complex.exp (L₃ ζ₀ / 2)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have e : ‖Complex.exp (L₃ ζ₀ / 2)‖ ^ 2
        = ‖L₁ ζ₀ / (2 * Real.pi * Complex.I) - 1‖ := by
      rw [← norm_pow, hT2 ζ₀ hmem]
    have hle : ‖L₁ ζ₀ / (2 * Real.pi * Complex.I) - 1‖ ≤ 2 := by
      have hsub : ∀ x : ℂ, ‖x - 1‖ ≤ ‖x‖ + 1 := fun x => by
        simpa using norm_sub_le x 1
      calc ‖L₁ ζ₀ / (2 * ↑Real.pi * Complex.I) - 1‖ ≤ ‖L₁ ζ₀ / (2 * ↑Real.pi * Complex.I)‖ + 1 :=
            hsub _
        _ ≤ 1 + 1 := by linarith [hF0]
        _ = 2 := by norm_num
    rw [e]
    calc ‖L₁ ζ₀ / (2 * ↑Real.pi * Complex.I) - 1‖ ≤ 2 := hle
      _ ≤ 2 ^ 2 := by norm_num
  have hT0 : ‖Complex.exp (L₃ ζ₀ / 2)‖ ≤ 2 := by
    have h := abs_le_of_sq_le_sq hTn (by norm_num)
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hG0 : ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ ≤ 3 := by
    calc ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖
        ≤ ‖Complex.exp (L₂ ζ₀ / 2)‖ + ‖Complex.exp (L₃ ζ₀ / 2)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 2 := by linarith [hS0, hT0]
      _ = 3 := by norm_num
  have hGi0 : ‖(Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2))⁻¹‖ ≤ 3 := by
    rw [hGinv_all ζ₀ hmem]
    calc ‖Complex.exp (L₂ ζ₀ / 2) + Complex.exp (L₃ ζ₀ / 2)‖
        ≤ ‖Complex.exp (L₂ ζ₀ / 2)‖ + ‖Complex.exp (L₃ ζ₀ / 2)‖ :=
          norm_add_le _ _
      _ ≤ 1 + 2 := by linarith [hS0, hT0]
      _ = 3 := by norm_num
  have hGpos : 0 < ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ :=
    norm_pos_iff.mpr (hGne ζ₀ hmem)
  have hGinv_le : (‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖)⁻¹ ≤ 3 := by
    rw [← norm_inv]
    exact hGi0
  have hGlb : 1 / 3 ≤ ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ := by
    have h1 : (1 : ℝ) ≤ ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ * 3 := by
      have h2 : (‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖)⁻¹
          * ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ = 1 :=
        inv_mul_cancel₀ (ne_of_gt hGpos)
      calc (1 : ℝ) = (‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖)⁻¹
            * ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ := h2.symm
        _ ≤ 3 * ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ :=
            mul_le_mul_of_nonneg_right hGinv_le hGpos.le
        _ = ‖Complex.exp (L₂ ζ₀ / 2) - Complex.exp (L₃ ζ₀ / 2)‖ * 3 := by ring
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact h1
  have hHc : ‖H ζ₀‖ ≤ 6 := by
    have hlog := gp_norm_log_le _ (hGne ζ₀ hmem) 3 hG0 hGinv_le
    rw [hH0]
    linarith [Real.pi_lt_d2]
  have hcoshle : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      ‖Complex.cosh (H ζ)‖ ≤ Real.exp ‖H ζ‖ := by
    intro ζ hζ
    have htc := Complex.two_cosh (H ζ)
    have e1 : ‖Complex.exp (H ζ)‖ ≤ Real.exp ‖H ζ‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm _)
    have e2 : ‖Complex.exp (-H ζ)‖ ≤ Real.exp ‖H ζ‖ := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (-H ζ).re = -((H ζ).re) := Complex.neg_re _
        _ ≤ ‖H ζ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : (2 : ℝ) * ‖Complex.cosh (H ζ)‖ ≤ 2 * Real.exp ‖H ζ‖ := by
      have tri := norm_add_le (Complex.exp (H ζ)) (Complex.exp (-H ζ))
      have htc2 : ‖(2 : ℂ) * Complex.cosh (H ζ)‖
          = 2 * ‖Complex.cosh (H ζ)‖ := by
        have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [norm_mul, h2n]
      rw [htc] at htc2
      linarith [tri, e1, e2, htc2]
    linarith
  have hcsq : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      ‖Complex.cosh (H ζ)‖ ^ 2 ≤ Real.exp (2 * ‖H ζ‖) := by
    intro ζ hζ
    have h1 : ‖Complex.cosh (H ζ)‖ ^ 2 ≤ (Real.exp ‖H ζ‖) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact hcoshle ζ hζ
    have h2 : (Real.exp ‖H ζ‖) ^ 2 = Real.exp (2 * ‖H ζ‖) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [h2] at h1
    exact h1
  have hnormF : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      ‖L₁ ζ / (2 * Real.pi * Complex.I)‖ = ‖Complex.cosh (H ζ)‖ ^ 2 := by
    intro ζ hζ
    rw [← hcoshF ζ hζ, norm_pow]
  have hL1norm : ∀ ζ ∈ Metric.ball ζ₀ ρ,
      ‖L₁ ζ‖ ≤ 2 * Real.pi * Real.exp (2 * ‖H ζ‖) := by
    intro ζ hζ
    have eF : L₁ ζ
        = 2 * Real.pi * Complex.I * (L₁ ζ / (2 * Real.pi * Complex.I)) := by
      rw [mul_div_cancel₀ _ h2pi]
    rw [eF, norm_mul, h2pi_norm, hnormF ζ hζ]
    exact mul_le_mul_of_nonneg_left (hcsq ζ hζ) h2pir.le
  refine ⟨H, hHdiff, hHc, ?_, ?_⟩
  · intro ζ hζ n hn
    rw [hcoshF ζ hζ] at hn
    have hFn := hFint ζ hζ (n : ℤ)
    rw [Int.cast_natCast] at hFn
    exact hFn hn
  · intro ζ hζ
    have hg1 : ‖g ζ‖ = Real.exp (L₁ ζ).re := by
      have h := hL₁exp ζ hζ
      rw [← h, Complex.norm_exp]
    calc ‖g ζ‖ = Real.exp (L₁ ζ).re := hg1
      _ ≤ Real.exp ‖L₁ ζ‖ := Real.exp_le_exp.mpr (Complex.re_le_norm _)
      _ ≤ Real.exp (2 * Real.pi * Real.exp (2 * ‖H ζ‖)) :=
          Real.exp_le_exp.mpr (hL1norm ζ hζ)

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L124
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_real_cosh_sq_near (x : ℝ) :
    ∃ a : ℝ, ∃ n : ℕ, |x - a| < 2 ∧ Real.cosh a ^ 2 = n := by
  have hcosh_nn : 0 ≤ Real.cosh x ^ 2 := sq_nonneg _
  have hle : (⌊Real.cosh x ^ 2⌋₊ : ℝ) ≤ Real.cosh x ^ 2 := Nat.floor_le hcosh_nn
  have hlt : Real.cosh x ^ 2 < (⌊Real.cosh x ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcosh1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hn1 : 1 ≤ ⌊Real.cosh x ^ 2⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hcosh1)
  have hnR : (1 : ℝ) ≤ (⌊Real.cosh x ^ 2⌋₊ : ℝ) := by exact_mod_cast hn1
  set n : ℕ := ⌊Real.cosh x ^ 2⌋₊ with hn
  set s : ℝ := Real.sqrt (n : ℝ) with hs
  set t : ℝ := Real.sqrt ((n : ℝ) - 1) with ht
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hnR
  have hspos : 0 < s := by linarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  set y : ℝ := s + t with hy
  have hy1 : 1 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  have hyne : y ≠ 0 := ne_of_gt hypos
  have hdiff : y * (s - t) = 1 := by linear_combination hs2 - ht2
  have hyinv : y⁻¹ = s - t := by
    calc y⁻¹ = y⁻¹ * (y * (s - t)) := by rw [hdiff, mul_one]
    _ = s - t := by rw [← mul_assoc, inv_mul_cancel₀ hyne, one_mul]
  have ha0nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hcosh_a0 : Real.cosh (Real.log y) = s := by
    rw [Real.cosh_log hypos, hyinv, hy]
    ring
  have hsq : Real.cosh (Real.log y) ^ 2 = (n : ℝ) := by rw [hcosh_a0, hs2]
  have hcosh_le : Real.cosh (Real.log y) ≤ Real.cosh x := by
    have h1 : Real.cosh (Real.log y) ^ 2 ≤ Real.cosh x ^ 2 := by rw [hsq]; exact hle
    have h2 : |Real.cosh (Real.log y)| ≤ |Real.cosh x| := sq_le_sq.mp h1
    rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)] at h2
    exact h2
  have ha0_le : Real.log y ≤ |x| := by
    have h := (Real.cosh_le_cosh.mp hcosh_le)
    rwa [abs_of_nonneg ha0nn] at h
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsqe : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul h1 (le_of_lt h1) (by norm_num) (Real.exp_pos 1).le
    have h4 : (4 : ℝ) < 2.7182818283 * 2.7182818283 := by norm_num
    have hexp2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      have he : (2 : ℝ) = 1 + 1 := by norm_num
      rw [he, Real.exp_add]
    linarith
  have hexp_bound : Real.exp (|x| - Real.log y) < Real.exp 2 := by
    have hexp_sub : Real.exp (|x| - Real.log y) = Real.exp |x| / y := by
      rw [Real.exp_sub, Real.exp_log hypos]
    rw [hexp_sub]
    have h1 : Real.exp |x| ≤ 2 * Real.cosh x := by
      have e1 : Real.cosh x = Real.cosh |x| := (Real.cosh_abs x).symm
      have e2 : Real.cosh |x| = (Real.exp |x| + Real.exp (-|x|)) / 2 :=
        Real.cosh_eq _
      have hpos : 0 < Real.exp (-|x|) := Real.exp_pos _
      linarith
    have h2 : Real.cosh x < 2 * s := by
      have hn1' : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h3 : Real.cosh x ^ 2 < (2 * s) ^ 2 := by
        have e : (2 * s) ^ 2 = 4 * (n : ℝ) := by
          have : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          rw [this, hs2]
        nlinarith [hlt, hn1']
      have h4 : |Real.cosh x| < |2 * s| := sq_lt_sq.mp h3
      rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (by linarith : (0 : ℝ) < 2 * s)] at h4
      exact h4
    have h3 : s ≤ y := by linarith
    have h6 : (2 * Real.cosh x) / y < 4 := by
      rw [div_lt_iff₀ hypos]
      nlinarith [h2, h3, Real.cosh_pos x, hspos, hypos]
    have h5 : Real.exp |x| / y ≤ (2 * Real.cosh x) / y :=
      div_le_div_of_nonneg_right h1 hypos.le
    linarith
  have hlt2 : |x| - Real.log y < 2 := Real.exp_lt_exp.mp hexp_bound
  by_cases h : 0 ≤ x
  · refine ⟨Real.log y, n, ?_, hsq⟩
    have e : |x - Real.log y| = |(|x| - Real.log y)| := by rw [abs_of_nonneg h]
    rw [e, abs_of_nonneg (by linarith : (0 : ℝ) ≤ |x| - Real.log y)]
    exact hlt2
  · have hxneg : x < 0 := lt_of_not_ge h
    have ecosh : Real.cosh (-Real.log y) ^ 2 = (n : ℝ) := by
      rw [Real.cosh_neg]; exact hsq
    refine ⟨-Real.log y, n, ?_, ecosh⟩
    have hx : |x| = -x := abs_of_neg hxneg
    have hnp : x + Real.log y ≤ 0 := by linarith [ha0_le, hx]
    have e : |x - -Real.log y| = |x| - Real.log y := by
      have e1 : x - -Real.log y = x + Real.log y := sub_neg_eq_add _ _
      rw [e1, abs_of_nonpos hnp, hx]
      ring
    rw [e]
    exact hlt2

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L218
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_cosh_sq_net (q : ℂ) :
    ∃ ω : ℂ, ∃ n : ℕ, ‖q - ω‖ < 6 ∧ Complex.cosh ω ^ 2 = (n : ℂ) := by
  obtain ⟨a, n, ha2, hcosh⟩ := gp_real_cosh_sq_near q.re
  set m : ℤ := round (q.im / (2 * Real.pi)) with hm
  have hround : |q.im / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pine : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hpi)
  have h2pinn : (0 : ℝ) ≤ 2 * Real.pi := (mul_pos (by norm_num) hpi).le
  have him : |q.im - 2 * Real.pi * (m : ℝ)| ≤ Real.pi := by
    have e : q.im - 2 * Real.pi * (m : ℝ)
        = 2 * Real.pi * (q.im / (2 * Real.pi) - (m : ℝ)) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg h2pinn]
    calc 2 * Real.pi * |q.im / (2 * Real.pi) - ↑m|
        ≤ 2 * Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hround h2pinn
      _ = Real.pi := by ring
  set ω : ℂ := (a : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) with hω
  have hωre : ω.re = a := by simp [hω]
  have hωim : ω.im = (m : ℝ) * (2 * Real.pi) := by simp [hω]
  have hqre : (q - ω).re = q.re - a := by simp [Complex.sub_re, hωre]
  have hqim : (q - ω).im = q.im - 2 * Real.pi * (m : ℝ) := by
    simp [Complex.sub_im, hωim]; ring
  refine ⟨ω, n, ?_, ?_⟩
  · calc ‖q - ω‖ ≤ |(q - ω).re| + |(q - ω).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |q.re - a| + |q.im - 2 * Real.pi * (m : ℝ)| := by rw [hqre, hqim]
      _ < 2 + Real.pi := by linarith [ha2, him]
      _ < 6 := by linarith [Real.pi_lt_d2]
  · have hexp : Complex.exp ω = Complex.exp (a : ℂ) := by
      rw [hω, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hexp_neg : Complex.exp (-ω) = Complex.exp (-(a : ℂ)) := by
      have e1 : (-ω) = (-(a : ℂ)) + (((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [hω]; push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hcosh_eq : Complex.cosh ω = Complex.cosh (a : ℂ) := by
      have h1 : 2 * Complex.cosh ω = Complex.exp ω + Complex.exp (-ω) :=
        Complex.two_cosh ω
      have h2 : 2 * Complex.cosh (a : ℂ)
          = Complex.exp (a : ℂ) + Complex.exp (-(a : ℂ)) :=
        Complex.two_cosh (a : ℂ)
      rw [hexp, hexp_neg] at h1
      linear_combination (h1 - h2) / 2
    rw [hcosh_eq, ← Complex.ofReal_cosh]
    exact_mod_cast hcosh

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L642
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_schottky_core :
    ∃ M₀ : ℝ, ∀ g : ℂ → ℂ, ∀ ζ₀ : ℂ, ∀ ρ : ℝ, 0 < ρ →
      DifferentiableOn ℂ g (Metric.ball ζ₀ ρ) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 0) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 1) →
      1 / 2 ≤ ‖g ζ₀‖ → ‖g ζ₀‖ ≤ 3 / 2 →
      ∀ ζ ∈ Metric.closedBall ζ₀ (ρ / 2), ‖g ζ‖ ≤ M₀ := by
  obtain ⟨B, hB, hN4⟩ := gp_bloch_deriv_bound
  refine ⟨Real.exp (2 * Real.pi * Real.exp (2 * (6 + 6 / B))), ?_⟩
  intro g ζ₀ ρ hρ hg h0 h1 hlo hhi ζ hζ
  obtain ⟨H, hHdiff, hHb, hHc, hHd⟩ :=
    gp_schottky_aux g ζ₀ ρ hρ hg h0 h1 hlo hhi
  have hBne : B ≠ 0 := ne_of_gt hB
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hno6 : ∀ p : ℂ, ¬ (Metric.ball p 6 ⊆ H '' Metric.ball ζ₀ ρ) := by
    intro p hsub
    obtain ⟨ω, n, hω6, hcosh⟩ := gp_cosh_sq_net p
    have hmemω : ω ∈ Metric.ball p 6 := by
      rw [Metric.mem_ball, dist_eq_norm]
      rwa [norm_sub_rev]
    obtain ⟨ζ', hζ'mem, hHζ'⟩ := hsub hmemω
    have hcon := hHc ζ' hζ'mem n
    rw [hHζ'] at hcon
    exact hcon hcosh
  have hderiv : ∀ z ∈ Metric.closedBall ζ₀ (ρ / 2),
      ‖deriv H z‖ ≤ 6 / (B * (ρ / 2)) := by
    intro z hzmem
    have hballsub : Metric.ball z (ρ / 2) ⊆ Metric.ball ζ₀ ρ := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hz : ‖z - ζ₀‖ ≤ ρ / 2 := by
        have h := Metric.mem_closedBall.mp hzmem
        rwa [dist_eq_norm] at h
      calc ‖w - ζ₀‖ ≤ ‖w - z‖ + ‖z - ζ₀‖ := by
            have htri := norm_add_le (w - z) (z - ζ₀)
            rwa [sub_add_sub_cancel] at htri
        _ < ρ / 2 + ρ / 2 := by linarith [hw, hz]
        _ = ρ := by ring
    have hno : ∀ p : ℂ, ¬ (Metric.ball p 6 ⊆ H '' Metric.ball z (ρ / 2)) := by
      intro p hsub
      apply hno6 p
      exact hsub.trans (Set.image_mono hballsub)
    exact hN4 H z (ρ / 2) 6 (by linarith [hρ]) (hHdiff.mono hballsub) hno
  have hconv : Convex ℝ (Metric.closedBall ζ₀ (ρ / 2)) := convex_closedBall _ _
  have hclosedsub : Metric.closedBall ζ₀ (ρ / 2) ⊆ Metric.ball ζ₀ ρ :=
    Metric.closedBall_subset_ball (by linarith [hρ] : ρ / 2 < ρ)
  have hdiff_at : ∀ x ∈ Metric.closedBall ζ₀ (ρ / 2), DifferentiableAt ℂ H x := by
    intro x hx
    exact hHdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hclosedsub hx))
  have hζ₀mem : ζ₀ ∈ Metric.closedBall ζ₀ (ρ / 2) :=
    Metric.mem_closedBall_self (by linarith [hρ] : (0 : ℝ) ≤ ρ / 2)
  have hCeq : (6 / (B * (ρ / 2))) * (ρ / 2) = 6 / B := by
    have hρ2ne : (ρ / 2 : ℝ) ≠ 0 := div_ne_zero hρne (by norm_num)
    field_simp
  have hmv : ∀ w ∈ Metric.closedBall ζ₀ (ρ / 2), ‖H w - H ζ₀‖ ≤ 6 / B := by
    intro w hw
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hderiv hconv
      hζ₀mem hw
    have hnorm : ‖w - ζ₀‖ ≤ ρ / 2 := by
      have h := Metric.mem_closedBall.mp hw
      rwa [dist_eq_norm] at h
    have hCnn : (0 : ℝ) ≤ 6 / (B * (ρ / 2)) :=
      div_nonneg (by norm_num) (mul_nonneg hB.le (by linarith [hρ]))
    calc ‖H w - H ζ₀‖ ≤ (6 / (B * (ρ / 2))) * ‖w - ζ₀‖ := hle
      _ ≤ (6 / (B * (ρ / 2))) * (ρ / 2) :=
          mul_le_mul_of_nonneg_left hnorm hCnn
      _ = 6 / B := hCeq
  have hHζ : ‖H ζ‖ ≤ 6 + 6 / B := by
    have h1 : ‖H ζ‖ - ‖H ζ₀‖ ≤ ‖H ζ - H ζ₀‖ := norm_sub_norm_le _ _
    linarith [h1, hmv ζ hζ, hHb]
  have h2pir : (0 : ℝ) ≤ 2 * Real.pi :=
    (mul_pos (by norm_num) Real.pi_pos).le
  have hgd : ‖g ζ‖ ≤ Real.exp (2 * Real.pi * Real.exp (2 * ‖H ζ‖)) :=
    hHd ζ (hclosedsub hζ)
  calc ‖g ζ‖ ≤ Real.exp (2 * Real.pi * Real.exp (2 * ‖H ζ‖)) := hgd
    _ ≤ Real.exp (2 * Real.pi * Real.exp (2 * (6 + 6 / B))) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ h2pir
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left hHζ (by norm_num)

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/GreatPicard.lean#L724
noncomputable section
namespace MathlibExt.Analysis.Complex.GreatPicardWanted
open Set Filter Topology Metric Bornology

theorem gp_schottky :
    ∃ M : ℝ, ∀ g : ℂ → ℂ, ∀ ζ₀ : ℂ, ∀ ρ : ℝ, 0 < ρ →
      DifferentiableOn ℂ g (Metric.ball ζ₀ ρ) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 0) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 1) →
      ‖g ζ₀‖ ≤ 1 →
      ∀ ζ ∈ Metric.closedBall ζ₀ (ρ / 2), ‖g ζ‖ ≤ M := by
  obtain ⟨M₀, hN6⟩ := gp_schottky_core
  refine ⟨1 + M₀, ?_⟩
  intro g ζ₀ ρ hρ hg h0 h1 hcen ζ hζ
  by_cases hcase : 1 / 2 ≤ ‖g ζ₀‖
  · have h := hN6 g ζ₀ ρ hρ hg h0 h1 hcase (by linarith [hcen]) ζ hζ
    linarith
  · have hlt : ‖g ζ₀‖ < 1 / 2 := lt_of_not_ge hcase
    have h1g : DifferentiableOn ℂ (fun ζ => 1 - g ζ) (Metric.ball ζ₀ ρ) :=
      hg.const_sub 1
    have h1g0 : ∀ ζ ∈ Metric.ball ζ₀ ρ, (1 : ℂ) - g ζ ≠ 0 := by
      intro ζ hζ hg1
      apply h1 ζ hζ
      linear_combination -hg1
    have h1g1 : ∀ ζ ∈ Metric.ball ζ₀ ρ, (1 : ℂ) - g ζ ≠ 1 := by
      intro ζ hζ hg1
      apply h0 ζ hζ
      linear_combination -hg1
    have hlo : 1 / 2 ≤ ‖(1 : ℂ) - g ζ₀‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (g ζ₀)
      rw [norm_one] at htri
      linarith [hlt, htri]
    have hhi : ‖(1 : ℂ) - g ζ₀‖ ≤ 3 / 2 := by
      have htri := norm_sub_le (1 : ℂ) (g ζ₀)
      rw [norm_one] at htri
      have hnn : 0 ≤ ‖g ζ₀‖ := norm_nonneg _
      linarith [hlt, htri, hnn]
    have hle : ‖(1 : ℂ) - g ζ‖ ≤ M₀ :=
      hN6 _ _ _ hρ h1g h1g0 h1g1 hlo hhi ζ hζ
    calc ‖g ζ‖ = ‖(1 : ℂ) - (1 - g ζ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - g ζ‖ := norm_sub_le _ _
      _ ≤ 1 + M₀ := by rw [norm_one]; linarith [hle]

end MathlibExt.Analysis.Complex.GreatPicardWanted
end

namespace Mo308093
open Filter Metric Set Topology Complex MeasureTheory
open scoped Classical
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-235589.lean#L4120
/-- Montel's theorem for uniformly bounded holomorphic functions `W → ball 0 1`. -/
theorem montel_unit_ball {W : Set ℂ} (hWo : IsOpen W) (hWne : W.Nonempty)
    {fn : ℕ → ℂ → ℂ} (hfn : ∀ n, DifferentiableOn ℂ (fn n) W)
    (hbdd : ∀ n, ∀ z ∈ W, ‖fn n z‖ < 1) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ f W ∧
      TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W ∧
      (∀ z ∈ W, ‖f z‖ ≤ 1) ∧
      (∀ z ∈ W, Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z))) := by
  -- 1. Countable dense subset d : ℕ → ℂ of W via ℚ × ℚ
  let qPt : ℚ × ℚ → ℂ := fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I
  let S : Set ℂ := (range qPt) ∩ W
  have hS_cnt : S.Countable := (Set.countable_range qPt).mono inter_subset_left
  obtain ⟨w₀, hw₀⟩ := hWne
  have hS_dense : ∀ z ∈ W, ∀ ε > (0 : ℝ), ∃ u ∈ S, dist u z < ε := by
    intro z hz ε hε
    obtain ⟨δ, hδ, Hδ⟩ := Metric.isOpen_iff.mp hWo z hz
    let η := min ε δ / 2
    have hη : 0 < η := half_pos (lt_min hε hδ)
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show z.re - η < z.re + η by linarith)
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show z.im - η < z.im + η by linarith)
    have hd : dist (qPt (q₁, q₂)) z < min ε δ := by
      rw [dist_eq_norm]
      calc ‖qPt (q₁, q₂) - z‖
          ≤ |(qPt (q₁, q₂) - z).re| + |(qPt (q₁, q₂) - z).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(q₁ : ℝ) - z.re| + |(q₂ : ℝ) - z.im| := by simp [qPt]
        _ < η + η := add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
            (abs_lt.mpr ⟨by linarith, by linarith⟩)
        _ = min ε δ := add_halves _
    exact ⟨qPt (q₁, q₂), ⟨⟨(q₁, q₂), rfl⟩, Hδ (lt_of_lt_of_le hd (min_le_right _ _))⟩,
      lt_of_lt_of_le hd (min_le_left _ _)⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu, _⟩ := hS_dense w₀ hw₀ 1 one_pos; exact ⟨u, hu⟩
  obtain ⟨d, hd_range⟩ := hS_cnt.exists_eq_range hS_ne
  have hdW : ∀ k, d k ∈ W := fun k => by
    have : d k ∈ S := hd_range ▸ mem_range_self k; exact this.2
  -- 2. Diagonal subsequence converging at every d k in compact closedBall 0 1
  have hstep : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ k : ℕ,
      ∃ (χ : ℕ → ℕ), StrictMono χ ∧ ∃ L ∈ Metric.closedBall (0 : ℂ) 1,
        Tendsto (fun n => fn (ψ (χ n)) (d k)) atTop (𝓝 L) := by
    intro ψ _ k
    obtain ⟨L, hL, χ, hχ, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      (fun n => mem_closedBall_zero_iff.mpr (hbdd (ψ n) (d k) (hdW k)).le)
    exact ⟨χ, hχ, L, hL, ht⟩
  let stepFn : {ψ : ℕ → ℕ // StrictMono ψ} → ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    fun ⟨ψ, hψ⟩ k =>
      let χ := (hstep ψ hψ k).choose
      ⟨ψ ∘ χ, hψ.comp (hstep ψ hψ k).choose_spec.1⟩
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun k s => stepFn s k)
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hseq_sub : ∀ k m, k ≤ m → ∃ α : ℕ → ℕ, StrictMono α ∧ (seq m).1 = (seq k).1 ∘ α := by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨α, hα, heq⟩ := ih
      let χ := (hstep (seq m).1 (seq m).2 m).choose
      have hχ : StrictMono χ := (hstep (seq m).1 (seq m).2 m).choose_spec.1
      exact ⟨α ∘ χ, hα.comp hχ, by change (seq m).1 ∘ χ = _; rw [heq]; rfl⟩
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let χ := (hstep (seq n).1 (seq n).2 n).choose
    have hχ : StrictMono χ := (hstep (seq n).1 (seq n).2 n).choose_spec.1
    change (seq n).1 n < (seq n).1 (χ (n + 1))
    exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hχ.id_le (n + 1)))
  have hφ_conv_d : ∀ k, ∃ L, Tendsto (fun n => fn (φ n) (d k)) atTop (𝓝 L) := by
    intro k
    obtain ⟨L, _, hL⟩ := (hstep (seq k).1 (seq k).2 k).choose_spec.2
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max N (k + 1), fun n hn => ?_⟩
    obtain ⟨α, hα, heq⟩ := hseq_sub (k + 1) n (le_of_max_le_right hn)
    have hval : φ n = (seq (k + 1)).1 (α n) := congrFun heq n
    rw [hval]
    exact hN (α n) (le_trans (le_of_max_le_left hn) (hα.id_le n))
  -- 3. Local equicontinuity + uniform Cauchy on ball z δ whenever closedBall z (2δ) ⊆ W!
  have hlip : ∀ {z : ℂ} {δ : ℝ}, 0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      ∀ n, ∀ u ∈ Metric.ball z δ, ∀ v ∈ Metric.ball z δ,
        ‖fn n u - fn n v‖ ≤ (1 / δ) * ‖u - v‖ := by
    intro z δ hδ hcb n u hu v hv
    have hd_le : ∀ w ∈ Metric.ball z δ, ‖deriv (fn n) w‖ ≤ 1 / δ := fun w hw => by
      have hw_cb : Metric.closedBall w δ ⊆ W := fun ξ hξ => hcb (mem_closedBall.mpr (by
        calc dist ξ z ≤ dist ξ w + dist w z := dist_triangle ξ w z
          _ ≤ δ + δ := by linarith [mem_closedBall.mp hξ, mem_ball.mp hw]
          _ = 2 * δ := by ring))
      have hdc : DiffContOnCl ℂ (fn n) (Metric.ball w δ) :=
        ⟨(hfn n).mono (Metric.ball_subset_closedBall.trans hw_cb),
          by rw [closure_ball w hδ.ne']; exact (hfn n).continuousOn.mono hw_cb⟩
      simpa [one_div] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C := 1)
        (fun ξ hξ => (hbdd n ξ (hw_cb (Metric.sphere_subset_closedBall hξ))).le)
    exact (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hfn n).differentiableAt (hWo.mem_nhds (hcb (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hw)))))
      hd_le hv hu
  have huc : ∀ {z : ℂ} {δ : ℝ}, 0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      UniformCauchySeqOn (fn ∘ φ) atTop (Metric.ball z (δ / 2)) := by
    intro z δ hδ hcb
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η := min (δ / 2) (ε * δ / 6)
    have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
    obtain ⟨t, ht⟩ := (isCompact_closedBall z (δ / 2)).elim_finite_subcover
      (fun k : ℕ => Metric.ball (d k) η) (fun _ => Metric.isOpen_ball)
      (fun w hw => by
        have hwW : w ∈ W := hcb (Metric.closedBall_subset_closedBall (by linarith) hw)
        obtain ⟨u, huS, hud⟩ := hS_dense w hwW η hη
        rw [hd_range] at huS
        obtain ⟨k, rfl⟩ := huS
        exact mem_iUnion.mpr ⟨k, by rwa [dist_comm] at hud⟩)
    have hc_k : ∀ k : ℕ, ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N,
        ‖fn (φ a) (d k) - fn (φ b) (d k)‖ < ε / 3 := fun k => by
      obtain ⟨L, hL⟩ := hφ_conv_d k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by positivity)
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [← dist_eq_norm]
      calc dist (fn (φ a) (d k)) (fn (φ b) (d k))
          ≤ dist (fn (φ a) (d k)) L + dist (fn (φ b) (d k)) L := dist_triangle_right _ _ _
        _ < ε / 6 + ε / 6 := add_lt_add (hN a ha) (hN b hb)
        _ = ε / 3 := by ring
    choose Nf hNf using hc_k
    refine ⟨t.sup Nf, fun a ha b hb w hw => ?_⟩
    obtain ⟨k, hkt, hwk⟩ := mem_iUnion₂.mp (ht (Metric.ball_subset_closedBall hw))
    have hdk_b : d k ∈ Metric.ball z δ := mem_ball.mpr (by
      calc dist (d k) z ≤ dist w (d k) + dist w z := by
            rw [dist_comm w (d k)]; exact dist_triangle _ _ _
        _ < η + δ / 2 := add_lt_add (mem_ball.mp hwk) (mem_ball.mp hw)
        _ ≤ δ / 2 + δ / 2 := by linarith [min_le_left (δ / 2) (ε * δ / 6)]
        _ = δ := add_halves δ)
    have hwb : w ∈ Metric.ball z δ := Metric.ball_subset_ball (by linarith) hw
    have hl1 := hlip hδ hcb (φ a) w hwb (d k) hdk_b
    have hl2 := hlip hδ hcb (φ b) w hwb (d k) hdk_b
    have hstep_bd : (1 / δ) * ‖w - d k‖ ≤ ε / 6 := by
      have h1 : ‖w - d k‖ ≤ ε * δ / 6 :=
        (mem_ball_iff_norm.mp hwk).le.trans (min_le_right _ _)
      calc (1 / δ) * ‖w - d k‖ ≤ (1 / δ) * (ε * δ / 6) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 6 := by field_simp [hδ.ne']
    have hmid := hNf k a (le_trans (Finset.le_sup hkt) ha) b (le_trans (Finset.le_sup hkt) hb)
    rw [dist_eq_norm]
    change ‖fn (φ a) w - fn (φ b) w‖ < ε
    calc ‖fn (φ a) w - fn (φ b) w‖
        = ‖(fn (φ a) w - fn (φ a) (d k)) + (fn (φ a) (d k) - fn (φ b) (d k)) -
            (fn (φ b) w - fn (φ b) (d k))‖ := by ring_nf
      _ ≤ ‖fn (φ a) w - fn (φ a) (d k)‖ + ‖fn (φ a) (d k) - fn (φ b) (d k)‖ +
            ‖fn (φ b) w - fn (φ b) (d k)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 6 + ε / 3 + ε / 6 := by linarith
      _ < ε := by linarith
  -- 4. Extract pointwise limit f and prove TendstoLocallyUniformlyOn + DifferentiableOn + deriv!
  have hpt : ∀ z ∈ W, ∃ L, Tendsto (fun n => fn (φ n) z) atTop (𝓝 L) := fun z hz => by
    obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z hz
    have hcb : Metric.closedBall z (2 * (r / 3)) ⊆ W :=
      (Metric.closedBall_subset_ball (by linarith)).trans Hr
    exact cauchySeq_tendsto_of_complete
      ((huc (by positivity) hcb).cauchySeq (Metric.mem_ball_self (by positivity)))
  let f : ℂ → ℂ := fun z => if hz : z ∈ W then (hpt z hz).choose else 0
  have hf_pt : ∀ z ∈ W, Tendsto (fun n => fn (φ n) z) atTop (𝓝 (f z)) := fun z hz => by
    simp only [f, dif_pos hz]; exact (hpt z hz).choose_spec
  have htlu : TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hWo]
    intro K hKW hKcp
    exact (UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (by
      -- Obtain UniformCauchySeqOn on K from finite open cover by balls B(z, δ/2)
      have hcov : ∀ z ∈ K, ∃ δ > (0 : ℝ), Metric.closedBall z (2 * δ) ⊆ W := fun z hz => by
        obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z (hKW hz)
        exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans Hr⟩
      choose δf hδf hδW using hcov
      obtain ⟨t, htK⟩ := hKcp.elim_finite_subcover
        (fun z : K => Metric.ball z.1 (δf z.1 z.2 / 2)) (fun _ => Metric.isOpen_ball)
        (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hδf z hz))⟩)
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hN : ∀ x : K, ∃ N, ∀ a ≥ N, ∀ b ≥ N,
          ∀ w ∈ Metric.ball x.1 (δf x.1 x.2 / 2), dist ((fn ∘ φ) a w) ((fn ∘ φ) b w) < ε :=
        fun x => Metric.uniformCauchySeqOn_iff.mp (huc (hδf x.1 x.2) (hδW x.1 x.2)) ε hε
      choose Ng hNg using hN
      exact ⟨t.sup Ng, fun a ha b hb w hw => by
        obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.mp (htK hw)
        exact hNg x a (le_trans (Finset.le_sup hxt) ha) b (le_trans (Finset.le_sup hxt) hb) w hwx⟩)
      (fun z hz => hf_pt z (hKW hz)))
  -- Wait: rewrite htlu without tendstoUniformlyOn_iff_tendstoLocallyUniformlyOn_of_isCompact:
  have hf_diff : DifferentiableOn ℂ f W :=
    htlu.differentiableOn (Eventually.of_forall fun n => hfn (φ n)) hWo
  have hf_le : ∀ z ∈ W, ‖f z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hf_pt z hz).norm (Eventually.of_forall fun n => (hbdd (φ n) z hz).le)
  have hf_deriv : ∀ z ∈ W, Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z)) := by
    intro z hz
    obtain ⟨r, hr, Hr⟩ := Metric.isOpen_iff.mp hWo z hz
    let δ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hcb : Metric.closedBall z δ ⊆ W :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans Hr
    have hunif : TendstoUniformlyOn (fn ∘ φ) f atTop (Metric.closedBall z δ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp htlu _ hcb
        (isCompact_closedBall z δ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε * δ / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← deriv_sub ((hfn (φ n)).differentiableAt (hWo.mem_nhds hz))
      (hf_diff.differentiableAt (hWo.mem_nhds hz))]
    have hdc : DiffContOnCl ℂ (fun w => fn (φ n) w - f w) (Metric.ball z δ) :=
      ⟨((hfn (φ n)).sub hf_diff).mono (Metric.ball_subset_closedBall.trans hcb),
        by rw [closure_ball z hδ.ne']; exact ((hfn (φ n)).sub hf_diff).continuousOn.mono hcb⟩
    have hce := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C := ε * δ / 2)
      (fun w hw => by
        have := hN n hn w (Metric.sphere_subset_closedBall hw)
        rw [dist_eq_norm, norm_sub_rev] at this
        exact this.le)
    calc ‖deriv (fun w => fn (φ n) w - f w) z‖ ≤ (ε * δ / 2) / δ := hce
      _ = ε / 2 := by field_simp [hδ.ne']
      _ < ε := half_lt_self hε
  exact ⟨φ, f, hφ_mono, hf_diff, htlu, hf_le, hf_deriv⟩

/-- Disk automorphism `φ_α(z) = (z - α) / (1 - conj α * z)` properties for `‖α‖ < 1`. -/
theorem mobius_props {α : ℂ} (hα : ‖α‖ < 1) :
    let φ : ℂ → ℂ := fun z => (z - α) / (1 - starRingEnd ℂ α * z)
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ α * z ≠ 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1) ∧
    InjOn φ (Metric.ball (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z) := by
  intro φ
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ α * z ≠ 0 := fun z hz he => by
    have h1 : ‖starRingEnd ℂ α * z‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map]
      calc ‖α‖ * ‖z‖ ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg α)
        _ < 1 := by linarith
    have h2 : (1 : ℂ) = starRingEnd ℂ α * z := sub_eq_zero.mp he
    rw [← h2, norm_one] at h1; exact lt_irrefl _ h1
  have hmap : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff]
    dsimp only [φ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden z hz))]
    have hdiff : Complex.normSq (1 - starRingEnd ℂ α * z) - Complex.normSq (z - α) =
        (1 - Complex.normSq α) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have ha2 : Complex.normSq α < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg α]
    have hz2 : Complex.normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    have hlt : ‖z - α‖ ^ 2 < ‖1 - starRingEnd ℂ α * z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]; nlinarith [mul_pos (sub_pos.mpr ha2) (sub_pos.mpr hz2)]
    nlinarith [norm_nonneg (z - α), norm_nonneg (1 - starRingEnd ℂ α * z)]
  have hinj : InjOn φ (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq => by
    have hd1 := hden z₁ hz₁; have hd2 := hden z₂ hz₂
    dsimp only [φ] at heq
    rw [div_eq_div_iff hd1 hd2] at heq
    have hfac : (z₁ - z₂) * (1 - (starRingEnd ℂ α) * α) = 0 := by linear_combination heq
    have h1a : 1 - (starRingEnd ℂ α) * α ≠ 0 := by
      rw [mul_comm, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_ne_zero, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg α]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1a)
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z := fun z hz => by
    have h1 : HasDerivAt (fun u : ℂ => u - α) 1 z := (hasDerivAt_id z).sub_const α
    have h2 : HasDerivAt (fun u : ℂ => 1 - starRingEnd ℂ α * u) (-starRingEnd ℂ α) z := by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ α)).const_sub 1
    have h3 := h1.div h2 (hden z hz)
    have hnum : (1 : ℂ) * (1 - starRingEnd ℂ α * z) - (z - α) * (-starRingEnd ℂ α) =
        1 - (‖α‖ : ℂ) ^ 2 := by
      have hca : α * starRingEnd ℂ α = (‖α‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      linear_combination -hca
    rwa [hnum] at h3
  exact ⟨hden, hmap, hinj, hder⟩


end
end Mo308093

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/NormalFamilies.lean#L33
noncomputable section
namespace MathlibExt.Analysis.Complex.NormalFamilies
open Set Filter Topology

def IsLocallyUniformlyBoundedOn (U : Set ℂ) (F : ℕ → ℂ → ℂ) : Prop :=
  ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ V, ‖F n y‖ ≤ C

end MathlibExt.Analysis.Complex.NormalFamilies
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/NormalFamilies.lean#L49
noncomputable section
namespace MathlibExt.Analysis.Complex.NormalFamilies
open Set Filter Topology

theorem IsLocallyUniformlyBoundedOn.exists_bound_of_isCompact {U : Set ℂ} {F : ℕ → ℂ → ℂ}
    (hB : IsLocallyUniformlyBoundedOn U F)
    {K : Set ℂ} (hKU : K ⊆ U) (hKc : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ K, ‖F n y‖ ≤ C := by
  have h1 : ∀ x : K, ∃ V : Set ℂ, IsOpen V ∧ (x : ℂ) ∈ V ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ V, ‖F n y‖ ≤ C := by
    intro x
    obtain ⟨V, hVo, hxV, -, C, hC0, hC⟩ := hB (x : ℂ) (hKU x.property)
    exact ⟨V, hVo, hxV, C, hC0, hC⟩
  choose V hV using h1
  choose C hC using (fun x => (hV x).2.2)
  have hcover : K ⊆ ⋃ i, V i := by
    intro x hx
    rw [Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun i : K => V i) (fun i => (hV i).1) hcover
  by_cases hKne : K.Nonempty
  · have htne : t.Nonempty := by
      obtain ⟨x0, hx0⟩ := hKne
      have hx0' := ht hx0
      rw [Set.mem_iUnion] at hx0'
      obtain ⟨i, hi⟩ := hx0'
      rw [Set.mem_iUnion] at hi
      obtain ⟨himem, -⟩ := hi
      exact ⟨i, himem⟩
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image t C htne
    refine ⟨C i0, (hC i0).1, fun n y hy => ?_⟩
    have hy' := ht hy
    rw [Set.mem_iUnion] at hy'
    obtain ⟨i, hi⟩ := hy'
    rw [Set.mem_iUnion] at hi
    obtain ⟨himem, hyi⟩ := hi
    exact le_trans ((hC i).2 n y hyi) (hmax i himem)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun n y hy => by simp [hKne] at hy⟩

end MathlibExt.Analysis.Complex.NormalFamilies
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/NormalFamilies.lean#L87
noncomputable section
namespace MathlibExt.Analysis.Complex.NormalFamilies
open Set Filter Topology

private lemma mem_disc {U : Set ℂ} (hU : IsOpen U) {D : Set ℂ} (hDdense : Dense D)
    {x : ℂ} (hxU : x ∈ U) :
    ∃ q : ℂ, ∃ k : ℕ, q ∈ D ∧ 1 ≤ k ∧ Metric.closedBall q ((((k : ℝ)))⁻¹) ⊆ U ∧
      x ∈ Metric.ball q ((((k : ℝ))⁻¹) / 4) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 2)
  set k : ℕ := n + 1 with hk_def
  have hk1 : 1 ≤ k := Nat.le_add_left 1 n
  have hkn : ((k : ℝ)) = (n : ℝ) + 1 := by rw [hk_def, Nat.cast_add, Nat.cast_one]
  set s : ℝ := (((k : ℝ)))⁻¹ with hs_def
  have hks : (0 : ℝ) < (k : ℝ) := by
    rw [hkn]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hspos : (0 : ℝ) < s := inv_pos.mpr hks
  have hsε : s < ε / 2 := by
    rw [hs_def, hkn, inv_eq_one_div]
    exact hn
  set δ : ℝ := min (ε / 2) (s / 8) with hδ_def
  have hδ : (0 : ℝ) < δ := lt_min (by linarith) (by linarith)
  obtain ⟨q, hqx, hqD⟩ :=
    Dense.inter_open_nonempty hDdense (Metric.ball x δ) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hδ⟩
  have hdist : dist q x < δ := Metric.mem_ball.mp hqx
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ s / 8 := min_le_right _ _
  refine ⟨q, k, hqD, hk1, ?_, ?_⟩
  · intro w hw
    rw [Metric.mem_closedBall] at hw
    apply hball
    rw [Metric.mem_ball]
    have htri := dist_triangle w q x
    linarith [hw, hdist, hδ1, hδ2, hsε]
  · rw [Metric.mem_ball, dist_comm]
    linarith [hdist, hδ2]

end MathlibExt.Analysis.Complex.NormalFamilies
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/NormalFamilies.lean#L124
noncomputable section
namespace MathlibExt.Analysis.Complex.NormalFamilies
open Set Filter Topology

private lemma disc_subseq {U : Set ℂ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    {c : ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall c ρ ⊆ U)
    (hC0 : 0 ≤ C) (hC : ∀ n, ∀ y ∈ Metric.closedBall c ρ, ‖F n y‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℂ → ℂ,
      TendstoUniformlyOn (fun m => F (σ m)) g atTop (Metric.closedBall c (ρ / 4)) := by
  classical
  set D : Set ℂ := Metric.ball c (ρ / 2) with hD_def
  set L : ℝ := C / (ρ / 2) with hL_def
  have hρ2 : (0 : ℝ) < ρ / 2 := by linarith
  have hL0 : (0 : ℝ) ≤ L := div_nonneg hC0 (le_of_lt hρ2)
  have hDU : D ⊆ U :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith : ρ / 2 ≤ ρ))).trans hsub
  have hdiff : ∀ n, DifferentiableOn ℂ (F n) D := fun n => (hF n).mono hDU
  have hderiv : ∀ n, ∀ z ∈ D, ‖deriv (F n) z‖ ≤ L := by
    intro n z hz
    rw [hD_def, Metric.mem_ball] at hz
    have hsph : ∀ w ∈ Metric.sphere z (ρ / 2), ‖F n w‖ ≤ C := by
      intro w hw
      rw [Metric.mem_sphere] at hw
      apply hC n w
      rw [Metric.mem_closedBall]
      have htri := dist_triangle w z c
      linarith [hw, hz]
    have hcb : Metric.closedBall z (ρ / 2) ⊆ U := by
      intro w hw
      rw [Metric.mem_closedBall] at hw
      apply hsub
      rw [Metric.mem_closedBall]
      have htri := dist_triangle w z c
      linarith [hw, hz]
    have hdc : DiffContOnCl ℂ (F n) (Metric.ball z (ρ / 2)) :=
      (hF n).diffContOnCl_ball hcb
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ2 hdc hsph
    rwa [hL_def]
  have hlip : ∀ n, LipschitzOnWith (NNReal.mk L hL0) (F n) D := by
    intro n
    apply (convex_ball c (ρ / 2)).lipschitzOnWith_of_nnnorm_derivWithin_le (hdiff n)
    intro z hz
    have hmem : D ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hle := hderiv n z hz
    rw [derivWithin_of_mem_nhds hmem]
    exact_mod_cast hle
  set K' : Set ℂ := Metric.closedBall c (ρ / 4) with hK'_def
  have hKR : K' ⊆ Metric.closedBall c ρ :=
    Metric.closedBall_subset_closedBall (by linarith : ρ / 4 ≤ ρ)
  have hK'U : K' ⊆ U := hKR.trans hsub
  have hK'D : K' ⊆ D := by
    intro y hy
    have hy' : y ∈ Metric.closedBall c (ρ / 4) := hy
    rw [Metric.mem_closedBall] at hy'
    rw [hD_def, Metric.mem_ball]
    linarith [hy']
  have hcompact : CompactSpace K' :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall c (ρ / 4))
  have hcont : ∀ n, Continuous (K'.domRestrict (F n)) := by
    intro n
    rw [← continuousOn_iff_continuous_domRestrict]
    exact ((hF n).continuousOn.mono hK'U)
  have hmem : ∀ n, ∀ x : K', ‖F n (x : ℂ)‖ ≤ C := fun n x => hC n _ (hKR x.property)
  have hbd : ∀ n, ∀ x y : K', dist (F n (x : ℂ)) (F n (y : ℂ)) ≤ 2 * C := by
    intro n x y
    calc dist (F n (x : ℂ)) (F n (y : ℂ))
        ≤ ‖F n (x : ℂ)‖ + ‖F n (y : ℂ)‖ := dist_le_norm_add_norm _ _
      _ ≤ C + C := add_le_add (hmem n x) (hmem n y)
      _ = 2 * C := by ring
  set G : ℕ → BoundedContinuousFunction K' ℂ := fun n =>
    BoundedContinuousFunction.mkOfBound ⟨K'.domRestrict (F n), hcont n⟩ (2 * C)
      (hbd n) with hG_def
  set A : Set (BoundedContinuousFunction K' ℂ) := Set.range G with hA_def
  set S : Set ℂ := Metric.closedBall 0 C with hS_def
  have hS : IsCompact S := isCompact_closedBall 0 C
  have hAS : ∀ f : BoundedContinuousFunction K' ℂ, ∀ x : K', f ∈ A → f x ∈ S := by
    intro f x hf
    obtain ⟨n, rfl⟩ := hf
    rw [hS_def, Metric.mem_closedBall, dist_zero_right]
    exact hmem n x
  have hE : Equicontinuous
      (fun (x : A) => ⇑(x : BoundedContinuousFunction K' ℂ)) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => L * t) ?_ _ ?_
    · have hLc : Continuous (fun t : ℝ => L * t) := continuous_const.mul continuous_id'
      have h0 := hLc.tendsto (0 : ℝ)
      simpa using h0
    · intro y₁ y₂ f
      obtain ⟨n, hn⟩ := f.property
      rw [← hn]
      have hy₁ : ((y₁ : K') : ℂ) ∈ D := hK'D y₁.property
      have hy₂ : ((y₂ : K') : ℂ) ∈ D := hK'D y₂.property
      have hed := (hlip n) hy₁ hy₂
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk,
        ← ENNReal.ofReal_mul hL0] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL0 dist_nonneg)).mp hed
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli S hS A hAS hE
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, (fun x => if h : x ∈ K' then a ⟨x, h⟩ else 0), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  filter_upwards [eventually_atTop.mpr ⟨N, hN⟩] with m hm x hx
  rw [dif_pos hx]
  have hle :=
    BoundedContinuousFunction.dist_coe_le_dist (f := G (φ m)) (g := a)
      (⟨x, hx⟩ : K')
  have hm' : dist (G (φ m)) a < ε := hm
  calc dist (a ⟨x, hx⟩) (F (φ m) x)
      = dist (a ⟨x, hx⟩) ((G (φ m)) ⟨x, hx⟩) := rfl
    _ = dist ((G (φ m)) ⟨x, hx⟩) (a ⟨x, hx⟩) := dist_comm _ _
    _ ≤ dist (G (φ m)) a := hle
    _ < ε := hm'

end MathlibExt.Analysis.Complex.NormalFamilies
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/NormalFamilies.lean#L251
noncomputable section
namespace MathlibExt.Analysis.Complex.NormalFamilies
open Set Filter Topology

theorem montel
    {U : Set ℂ} (hU : IsOpen U)
    (F : ℕ → ℂ → ℂ) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hB : IsLocallyUniformlyBoundedOn U F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop U := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℂ
  set S : Set (ℂ × ℕ) :=
    {p | p.1 ∈ D ∧ 1 ≤ p.2 ∧ Metric.closedBall p.1 ((((p.2 : ℝ)))⁻¹) ⊆ U} with hS_def
  have hScount : S.Countable :=
    Set.Countable.mono (s₁ := S)
      (fun (p : ℂ × ℕ) (hp : p ∈ S) => Set.mk_mem_prod hp.1 (Set.mem_univ _))
      (hDcount.prod Set.countable_univ)
  have hJcount : Countable ↥S := hScount.to_subtype
  have hdisc : ∀ x ∈ U, ∃ p ∈ S, x ∈ Metric.ball p.1 ((p.2 : ℝ)⁻¹ / 4) := fun x hxU => by
    obtain ⟨q, k, hqD, hk1, hsub, hxb⟩ := mem_disc hU hDdense hxU
    exact ⟨(q, k), ⟨hqD, hk1, hsub⟩, hxb⟩
  by_cases hJne : Nonempty ↥S
  · have := hJcount
    have := hJne
    obtain ⟨e, he⟩ := exists_surjective_nat ↥S
    set Kj : ℕ → Set ℂ := fun j =>
      Metric.closedBall (e j).val.1 (((((e j).val.2 : ℝ)))⁻¹ / 4) with hKj_def
    have hstep : ∀ j (τ : ℕ → ℕ), ∃ p : (ℕ → ℕ) × (ℂ → ℂ),
        (StrictMono τ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ p.1 = τ ∘ σ) ∧
        (StrictMono τ → StrictMono p.1) ∧
        (StrictMono τ →
          TendstoUniformlyOn (fun m => F (p.1 m)) p.2 atTop (Kj j)) := by
      intro j τ
      obtain ⟨-, hk1, hsub⟩ := (e j).property
      have hkpos : (0 : ℝ) < (((e j).val.2 : ℝ)) :=
        Nat.cast_pos.mpr (by omega)
      have hρ : (0 : ℝ) < ((((e j).val.2 : ℝ)))⁻¹ := inv_pos.mpr hkpos
      obtain ⟨C, hC0, hCb⟩ := hB.exists_bound_of_isCompact hsub (isCompact_closedBall _ _)
      have hF' : ∀ m, DifferentiableOn ℂ (F (τ m)) U := fun m => hF (τ m)
      obtain ⟨σ, hσ, g, hg⟩ := disc_subseq hF' hρ hsub hC0
        (fun n y hy => hCb (τ n) y hy)
      exact ⟨(τ ∘ σ, g), (fun _ => ⟨σ, hσ, rfl⟩), (fun hτ => hτ.comp hσ),
        (fun _ => hg)⟩
    choose ext hext using hstep
    have hτdef : ∃ τ : ℕ → (ℕ → ℕ),
        τ 0 = (ext 0 id).1 ∧ ∀ j, τ (j + 1) = (ext (j + 1) (τ j)).1 := by
      refine ⟨fun j => Nat.rec (motive := fun _ => ℕ → ℕ) (ext 0 id).1
        (fun j τprev => (ext (j + 1) τprev).1) j, rfl, fun j => rfl⟩
    obtain ⟨τ, hτ0, hτS⟩ := hτdef
    have hmono : ∀ j, StrictMono (τ j) := by
      intro j
      induction j with
      | zero => rw [hτ0]; exact ((hext 0 id).2.1) strictMono_id
      | succ j ih => rw [hτS j]; exact ((hext (j + 1) (τ j)).2.1) ih
    have hnest : ∀ j, ∃ σ : ℕ → ℕ, StrictMono σ ∧ τ (j + 1) = τ j ∘ σ := by
      intro j
      rw [hτS j]
      exact ((hext (j + 1) (τ j)).1) (hmono j)
    have hconv : ∀ j, ∃ g : ℂ → ℂ,
        TendstoUniformlyOn (fun m => F (τ j m)) g atTop (Kj j) := by
      intro j
      rcases j with _ | j
      · rw [hτ0]
        exact ⟨(ext 0 id).2, ((hext 0 id).2.2) strictMono_id⟩
      · rw [hτS j]
        exact ⟨(ext (j + 1) (τ j)).2, ((hext (j + 1) (τ j)).2.2) (hmono j)⟩
    choose g hg using hconv
    set ψ : ℕ → ℕ := fun m => τ m m with hψ_def
    have hcomp : ∀ a b, a ≤ b → ∃ T : ℕ → ℕ, StrictMono T ∧ τ b = τ a ∘ T := by
      intro a b h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction k with
      | zero => exact ⟨id, strictMono_id, by simp⟩
      | succ k ih =>
        obtain ⟨T, hT, hTeq⟩ := ih
        obtain ⟨σ, hσ, hσeq⟩ := hnest (a + k)
        refine ⟨T ∘ σ, hT.comp hσ, ?_⟩
        have hab : a + (k + 1) = (a + k) + 1 := by ring
        rw [hab, hσeq, hTeq, Function.comp_assoc]
    have hψ : StrictMono ψ := by
      intro a b hab
      obtain ⟨T, hT, hTeq⟩ := hcomp a b (le_of_lt hab)
      have hlt : a < T b := lt_of_lt_of_le hab (hT.le_apply)
      change τ a a < τ b b
      rw [hTeq]
      change τ a a < τ a (T b)
      exact (hmono a) hlt
    have hUj : ∀ j, TendstoUniformlyOn (fun m => F (ψ m)) (g j) atTop (Kj j) := by
      intro j
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hgj := (Metric.tendstoUniformlyOn_iff.mp (hg j)) ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp hgj
      refine eventually_atTop.mpr ⟨max N j, fun m hm x hx => ?_⟩
      have hmN : N ≤ m := le_trans (le_max_left N j) hm
      have hmj : j ≤ m := le_trans (le_max_right N j) hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmj
      obtain ⟨T, hT, hTeq⟩ := hcomp j (j + k) (Nat.le_add_right j k)
      have htN : N ≤ T (j + k) := le_trans hmN (hT.le_apply)
      have eψ : ψ (j + k) = τ j (T (j + k)) := by
        rw [hψ_def]
        change τ (j + k) (j + k) = τ j (T (j + k))
        rw [hTeq, Function.comp_apply]
      rw [eψ]
      exact hN _ htN x hx
    have hcons : ∀ i k x, x ∈ Kj i → x ∈ Kj k → g i x = g k x := by
      intro i k x hxi hxk
      have h1 := (hUj i).tendsto_at hxi
      have h2 := (hUj k).tendsto_at hxk
      exact tendsto_nhds_unique h1 h2
    have hcover : ∀ x ∈ U, ∃ j,
        x ∈ Metric.ball (e j).val.1 (((((e j).val.2 : ℝ)))⁻¹ / 4) := by
      intro x hxU
      obtain ⟨p, hp, hxb⟩ := hdisc x hxU
      obtain ⟨j, hjj⟩ := he ⟨p, hp⟩
      refine ⟨j, ?_⟩
      rw [hjj]
      exact hxb
    set f : ℂ → ℂ := fun x =>
      if h : ∃ j, x ∈ Kj j then g (Classical.choose h) x else 0 with hf_def
    have hfK : ∀ j, TendstoUniformlyOn (fun m => F (ψ m)) f atTop (Kj j) := by
      intro j
      apply (hUj j).congr_right
      intro x hx
      show g j x = f x
      have hex : (∃ j, x ∈ Kj j) := ⟨j, hx⟩
      simp only [hf_def]
      rw [dif_pos hex]
      have hxc : x ∈ Kj (Classical.choose hex) := Classical.choose_spec hex
      exact hcons j _ x hx hxc
    have hTLU : TendstoLocallyUniformlyOn (fun m => F (ψ m)) f atTop U := by
      apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
      intro x hxU
      obtain ⟨j, hjx⟩ := hcover x hxU
      exact ⟨Metric.ball (e j).val.1 (((((e j).val.2 : ℝ)))⁻¹ / 4),
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hjx),
        (hfK j).mono Metric.ball_subset_closedBall⟩
    have hdiff : DifferentiableOn ℂ f U :=
      hTLU.differentiableOn (Filter.Eventually.of_forall fun m => hF (ψ m)) hU
    exact ⟨ψ, hψ, f, hdiff, hTLU⟩
  · have hUempty : U = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hxU
      obtain ⟨p, hp, -⟩ := hdisc x hxU
      exact hJne ⟨⟨p, hp⟩⟩
    subst hUempty
    refine ⟨id, strictMono_id, fun _ => 0, differentiableOn_empty, ?_⟩
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    exact absurd hx (Set.notMem_empty x)

end MathlibExt.Analysis.Complex.NormalFamilies
end

namespace Mo308093
open Filter Metric Set Topology Complex

/-- `P : U → Om` is holomorphic on the open set `U ⊆ 𝔻` and discs in `Om` lift through every point. -/
structure DLP (U : Set ℂ) (P : ℂ → ℂ) (Om : Set ℂ) : Prop where
  opn : IsOpen U
  sub : U ⊆ ball 0 1
  diff : DifferentiableOn ℂ P U
  maps : MapsTo P U Om
  lift : ∀ b ρ, closedBall b ρ ⊆ Om → ∀ z ∈ U, P z ∈ ball b ρ →
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball b ρ) ∧ MapsTo s (ball b ρ) U ∧
      (∀ w ∈ ball b ρ, P (s w) = w) ∧ s (P z) = z

/-- The involutive disc automorphism exchanging `0` and `c`. -/
noncomputable def mb (c z : ℂ) : ℂ := (c - z) / (1 - starRingEnd ℂ c * z)

theorem mb_eq (c z : ℂ) : mb c z = -((z - c) / (1 - starRingEnd ℂ c * z)) := by
  unfold mb; rw [← neg_div, neg_sub]

theorem mb_den {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - starRingEnd ℂ c * z ≠ 0 := (mobius_props hc).1 z hz

theorem mb_mem {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) : mb c z ∈ ball (0 : ℂ) 1 := by
  have := (mobius_props hc).2.1 z hz
  rw [mb_eq, mem_ball_zero_iff, norm_neg]
  exact mem_ball_zero_iff.mp this

theorem mb_deriv {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (mb c) (-((1 - (‖c‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ c * z) ^ 2)) z := by
  have h := ((mobius_props hc).2.2.2 z hz).neg
  have e : mb c = -(fun z => (z - c) / (1 - starRingEnd ℂ c * z)) := by
    funext w; exact mb_eq c w
  rw [e]; exact h

theorem mb_zero (c : ℂ) : mb c 0 = c := by simp [mb]

theorem mb_self (c : ℂ) : mb c c = 0 := by simp [mb]

theorem conj_mul_self' (c : ℂ) : starRingEnd ℂ c * c = (‖c‖ : ℂ) ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem one_sub_sq_ne {c : ℂ} (hc : ‖c‖ < 1) : (1 : ℂ) - (‖c‖ : ℂ) ^ 2 ≠ 0 := by
  have : (0 : ℝ) < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  exact_mod_cast this.ne'

theorem mb_mb {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) : mb c (mb c z) = z := by
  have h1 := mb_den hc hz
  have h2 := mb_den hc (mb_mem hc hz)
  have h3 := one_sub_sq_ne hc
  have h4 := conj_mul_self' c
  have key : (1 - starRingEnd ℂ c * mb c z) * (1 - starRingEnd ℂ c * z) = 1 - (‖c‖ : ℂ) ^ 2 := by
    have : mb c z * (1 - starRingEnd ℂ c * z) = c - z := div_mul_cancel₀ _ h1
    linear_combination (-starRingEnd ℂ c) * this - h4
  have hm : mb c z * (1 - starRingEnd ℂ c * z) = c - z := div_mul_cancel₀ _ h1
  rw [mb, div_eq_iff h2]
  refine mul_right_cancel₀ h1 ?_
  linear_combination -hm - z * key - z * h4

theorem mb_ne_zero {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) (h : z ≠ c) : mb c z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.symm) (mb_den hc hz)

theorem mb_diff {c : ℂ} (hc : ‖c‖ < 1) : DifferentiableOn ℂ (mb c) (ball 0 1) :=
  fun _ hz => (mb_deriv hc hz).differentiableAt.differentiableWithinAt

theorem sq_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at *
  rw [norm_pow]; nlinarith [norm_nonneg z]

/-- Koebe's step: a missing point `c = β²` lets us pass to a cover with smaller derivative. -/
theorem step {U Om : Set ℂ} {P : ℂ → ℂ} (h : DLP U P Om) (h0 : (0 : ℂ) ∈ U) {β : ℂ}
    (hβ : ‖β‖ < 1) (hU : β ^ 2 ∉ U) :
    ∃ U' P', DLP U' P' Om ∧ (0 : ℂ) ∈ U' ∧ P' 0 = P 0 ∧
      ‖deriv P' 0‖ = ‖deriv P 0‖ * (2 * ‖β‖ / (1 + ‖β‖ ^ 2)) := by
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc : ‖β ^ 2‖ < 1 := mem_ball_zero_iff.mp (sq_mem (mem_ball_zero_iff.mpr hβ))
  set c := β ^ 2 with hcdef
  let s : ℂ → ℂ := fun z => mb c ((mb β z) ^ 2)
  have hsm : MapsTo s (ball 0 1) (ball 0 1) := fun z hz => mb_mem hc (sq_mem (mb_mem hβ hz))
  have hsd : DifferentiableOn ℂ s (ball 0 1) :=
    (mb_diff hc).comp ((mb_diff hβ).pow 2) (fun z hz => sq_mem (mb_mem hβ hz))
  have hs0 : s 0 = 0 := by simp only [s, mb_zero]; exact mb_self c
  have hs0' : HasDerivAt s (-((1 - (‖c‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ c * c) ^ 2) *
      (2 * β * -(1 - (‖β‖ : ℂ) ^ 2))) 0 := by
    have h1 : HasDerivAt (mb β) (-(1 - (‖β‖ : ℂ) ^ 2)) 0 := by
      simpa using mb_deriv hβ hb0
    have h2 : HasDerivAt (fun z => (mb β z) ^ 2) (2 * β * -(1 - (‖β‖ : ℂ) ^ 2)) 0 := by
      have e : (fun z => (mb β z) ^ 2) = mb β ^ 2 := rfl
      rw [e]; simpa [mb_zero] using h1.pow 2
    have h3 := mb_deriv (z := (mb β 0) ^ 2) hc (by rw [mb_zero]; exact mem_ball_zero_iff.mpr hc)
    have h4 := HasDerivAt.comp (0 : ℂ) h3 h2
    rw [mb_zero] at h4
    exact h4
  refine ⟨ball 0 1 ∩ s ⁻¹' U, P ∘ s, ⟨?_, inter_subset_left, ?_, ?_, ?_⟩, ⟨hb0, ?_⟩, ?_, ?_⟩
  · exact hsd.continuousOn.isOpen_inter_preimage isOpen_ball h.opn
  · exact h.diff.comp (hsd.mono inter_subset_left) (fun z hz => hz.2)
  · exact fun z hz => h.maps hz.2
  · intro b ρ hbρ z hz hPz
    obtain ⟨σ, hσd, hσm, hσs, hσz⟩ := h.lift b ρ hbρ (s z) hz.2 hPz
    replace hPz : P (s z) ∈ ball b ρ := hPz
    have hρ : 0 < ρ := dist_nonneg.trans_lt hPz
    have hσ1 : ∀ w ∈ ball b ρ, σ w ∈ ball (0 : ℂ) 1 := fun w hw => h.sub (hσm hw)
    have hne : ∀ w ∈ ball b ρ, mb c (σ w) ≠ 0 := fun w hw =>
      mb_ne_zero hc (hσ1 w hw) (fun he => hU (he ▸ hσm hw))
    have hbb := mem_ball_self (x := b) hρ
    obtain ⟨L, hLd, -, hLe⟩ := MathlibExt.Analysis.Complex.GreatPicardWanted.gp_exists_log b ρ
      (fun w => mb c (σ w)) ((mb_diff hc).comp hσd hσ1) hne _ (Complex.exp_log (hne b hbb)) hbb
    have hsq : ∀ w ∈ ball b ρ, Complex.exp (L w / 2) ^ 2 = mb c (σ w) := fun w hw => by
      rw [← hLe w hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hroot : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ε * Complex.exp (L (P (s z)) / 2) = mb β z := by
      have e : Complex.exp (L (P (s z)) / 2) ^ 2 = (mb β z) ^ 2 := by
        rw [hsq _ hPz, hσz]; exact mb_mb hc (sq_mem (mb_mem hβ hz.1))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
      · exact ⟨1, by norm_num, by rw [one_mul, e]⟩
      · exact ⟨-1, by norm_num, by rw [e]; ring⟩
    obtain ⟨ε, hε, hεz⟩ := hroot
    let g : ℂ → ℂ := fun w => ε * Complex.exp (L w / 2)
    have hg2 : ∀ w ∈ ball b ρ, g w ^ 2 = mb c (σ w) := fun w hw => by
      simp only [g, mul_pow, hε, one_mul]; exact hsq w hw
    have hg1 : ∀ w ∈ ball b ρ, g w ∈ ball (0 : ℂ) 1 := fun w hw => by
      have h1 := mem_ball_zero_iff.mp (mb_mem hc (hσ1 w hw))
      rw [← hg2 w hw, norm_pow] at h1
      rw [mem_ball_zero_iff]
      by_contra hcon
      nlinarith [not_lt.mp hcon]
    have hsτ : ∀ w ∈ ball b ρ, s (mb β (g w)) = σ w := fun w hw => by
      simp only [s]; rw [mb_mb hβ (hg1 w hw), hg2 w hw, mb_mb hc (hσ1 w hw)]
    refine ⟨fun w => mb β (g w), ?_, ?_, ?_, ?_⟩
    · exact (mb_diff hβ).comp (((hLd.div_const 2).cexp).const_mul ε) hg1
    · intro w hw
      refine ⟨mb_mem hβ (hg1 w hw), ?_⟩
      change s (mb β (g w)) ∈ U
      rw [hsτ w hw]; exact hσm hw
    · intro w hw
      change P (s (mb β (g w))) = w
      rw [hsτ w hw]; exact hσs w hw
    · change mb β (g (P (s z))) = z
      rw [show g (P (s z)) = mb β z from hεz]; exact mb_mb hβ hz.1
  · change s 0 ∈ U
    rw [hs0]; exact h0
  · simp [hs0]
  · have hP : HasDerivAt P (deriv P 0) (s 0) := by
      rw [hs0]; exact (h.diff.differentiableAt (h.opn.mem_nhds h0)).hasDerivAt
    rw [(hP.comp 0 hs0').deriv, norm_mul]
    congr 1
    rw [conj_mul_self']
    have hcn : ‖c‖ = ‖β‖ ^ 2 := by rw [hcdef, norm_pow]
    have h1 : (0 : ℝ) < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
    have h2 : (0 : ℝ) < 1 + ‖β‖ ^ 2 := by positivity
    have e : (-((1 - (‖c‖ : ℂ) ^ 2) / (1 - (‖c‖ : ℂ) ^ 2) ^ 2) * (2 * β * -(1 - (‖β‖ : ℂ) ^ 2)))
        = ((2 / (1 + ‖β‖ ^ 2) : ℝ) : ℂ) * β := by
      rw [hcn]
      have h1' : (1 : ℂ) - (‖β‖ : ℂ) ^ 2 ≠ 0 := one_sub_sq_ne hβ
      have h2' : (1 : ℂ) + (‖β‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h2.ne'
      have h3 : (1 : ℂ) - ((‖β‖ ^ 2 : ℝ) : ℂ) ^ 2 = (1 - (‖β‖ : ℂ) ^ 2) * (1 + (‖β‖ : ℂ) ^ 2) := by
        push_cast; ring
      rw [h3]; push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring

/-- Lower bound for the derivative: a disc in `Om` lifts into the unit disc. -/
theorem deriv_lower {U Om : Set ℂ} {P : ℂ → ℂ} (h : DLP U P Om) (h0 : (0 : ℂ) ∈ U) {ρ : ℝ}
    (hρ : 0 < ρ) (hB : closedBall (P 0) ρ ⊆ Om) : ρ ≤ ‖deriv P 0‖ := by
  have hm := mem_ball_self (x := P 0) hρ
  obtain ⟨σ, hσd, hσm, hσs, hσz⟩ := h.lift _ ρ hB 0 h0 hm
  have hd : ‖deriv σ (P 0)‖ ≤ 1 / ρ := by
    refine Complex.norm_deriv_le_div_of_mapsTo_ball hσd ?_ hρ
    rw [hσz]; exact fun w hw => ball_subset_closedBall (h.sub (hσm hw))
  have h1 : HasDerivAt σ (deriv σ (P 0)) (P 0) :=
    (hσd.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
  have h2 : HasDerivAt P (deriv P 0) (σ (P 0)) := by
    rw [hσz]; exact (h.diff.differentiableAt (h.opn.mem_nhds h0)).hasDerivAt
  have h3 : deriv P 0 * deriv σ (P 0) = 1 := by
    have h4 : HasDerivAt (fun w => w) (deriv P 0 * deriv σ (P 0)) (P 0) :=
      (h2.comp (P 0) h1).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hm] with w hw using (hσs w hw).symm)
    exact h4.unique (hasDerivAt_id _)
  have h5 : ‖deriv P 0‖ * ‖deriv σ (P 0)‖ = 1 := by rw [← norm_mul, h3, norm_one]
  have h6 : 1 ≤ ‖deriv P 0‖ * (1 / ρ) := by
    exact h5.symm.le.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rwa [mul_one_div, le_div_iff₀ hρ, one_mul] at h6

/-- Bounded domains: there are lifting maps whose source contains almost the whole disc. -/
theorem stage1 {Om : Set ℂ} (hO : IsOpen Om) {R : ℝ} (hR : Om ⊆ ball 0 R) {a : ℂ} (ha : a ∈ Om)
    {r : ℝ} (hr : r < 1) :
    ∃ U P, DLP U P Om ∧ (0 : ℂ) ∈ U ∧ P 0 = a ∧ ball 0 r ⊆ U := by
  let F : Set ℝ := {x | ∃ U P, DLP U P Om ∧ (0 : ℂ) ∈ U ∧ P 0 = a ∧ x = ‖deriv P 0‖}
  obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds ha)
  have hRp : 0 < R := (norm_nonneg a).trans_lt (mem_ball_zero_iff.mp (hR ha))
  have hne : F.Nonempty := by
    have hK : (0 : ℝ) < 2 * R := by positivity
    have hK' : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
    let A : ℂ → ℂ := fun z => a + ((2 * R : ℝ) : ℂ) * z
    let B : ℂ → ℂ := fun w => (w - a) / ((2 * R : ℝ) : ℂ)
    have hAB : ∀ w, A (B w) = w := fun w => by simp only [A, B]; field_simp; ring
    have hBA : ∀ w, B (A w) = w := fun w => by simp only [A, B]; field_simp; ring
    have hAd : Differentiable ℂ A := by fun_prop
    have hBd : Differentiable ℂ B := by fun_prop
    refine ⟨_, A ⁻¹' Om, A, ⟨hO.preimage hAd.continuous, ?_, hAd.differentiableOn, fun z hz => hz,
      ?_⟩, by simpa [A] using ha, by simp [A], rfl⟩
    · intro z hz
      have h1 := mem_ball_zero_iff.mp (hR hz)
      have h2 := mem_ball_zero_iff.mp (hR ha)
      have h3 : ‖B (A z)‖ < 1 := by
        simp only [B]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, div_lt_one hK]
        linarith [norm_sub_le (A z) a]
      rw [hBA] at h3; exact mem_ball_zero_iff.mpr h3
    · intro b ρ hb z hz hPz
      exact ⟨B, hBd.differentiableOn, fun w hw => by
        change A (B w) ∈ Om; rw [hAB]; exact hb (ball_subset_closedBall hw), fun w _ => hAB w, hBA z⟩
  have hbd : ∀ x ∈ F, ρ ≤ x := by
    rintro x ⟨U, P, h, h0, hPa, rfl⟩
    exact deriv_lower h h0 hρ (by rw [hPa]; exact hB)
  have hm : ρ ≤ sInf F := le_csInf hne hbd
  have hmp : 0 < sInf F := hρ.trans_le hm
  -- contraction constant for a missing point of modulus `< r`
  by_cases hr0 : r ≤ 0
  · obtain ⟨x, U, P, h, h0, hPa, -⟩ := hne
    exact ⟨U, P, h, h0, hPa, by rw [ball_eq_empty.mpr hr0]; exact empty_subset _⟩
  push Not at hr0
  set t := Real.sqrt r with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hr0
  have ht2 : t ^ 2 = r := Real.sq_sqrt hr0.le
  have ht1 : t < 1 := by nlinarith
  set κ := 2 * t / (1 + t ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)]
  obtain ⟨x, ⟨U, P, h, h0, hPa, rfl⟩, hx⟩ :=
    exists_lt_of_csInf_lt hne (show sInf F < sInf F / κ by rw [lt_div_iff₀ hκ0]; nlinarith)
  refine ⟨U, P, h, h0, hPa, fun c hc => ?_⟩
  by_contra hcU
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hcr : ‖β‖ ^ 2 < t ^ 2 := by
    rw [← norm_pow, hβ, ht2]; exact mem_ball_zero_iff.mp hc
  have hβt : ‖β‖ < t := lt_of_pow_lt_pow_left₀ 2 ht0.le hcr
  obtain ⟨U', P', h', h0', hPa', hd'⟩ := step h h0 (hβt.trans ht1) (by rw [hβ]; exact hcU)
  have h1 : sInf F ≤ ‖deriv P' 0‖ :=
    csInf_le ⟨ρ, hbd⟩ ⟨U', P', h', h0', by rw [hPa', hPa], rfl⟩
  have h2 : 2 * ‖β‖ / (1 + ‖β‖ ^ 2) ≤ κ := by
    rw [hκ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt.le)
      (show (0 : ℝ) ≤ 1 - ‖β‖ * t by nlinarith [norm_nonneg β])]
  rw [hd'] at h1
  have h3 : ‖deriv P 0‖ * (2 * ‖β‖ / (1 + ‖β‖ ^ 2)) ≤ ‖deriv P 0‖ * κ :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  rw [lt_div_iff₀ hκ0] at hx
  linarith

end Mo308093

namespace Mo308093
open Filter Metric Set Topology Complex
open MathlibExt.Analysis.Complex.GreatPicardWanted

/-- Schottky with an arbitrary bound at the centre (take an `N`-th root). -/
theorem schottkyK (K : ℝ) : ∃ M : ℝ, ∀ (g : ℂ → ℂ) (ζ₀ : ℂ) (ρ : ℝ), 0 < ρ →
    DifferentiableOn ℂ g (ball ζ₀ ρ) → (∀ ζ ∈ ball ζ₀ ρ, g ζ ≠ 0) → (∀ ζ ∈ ball ζ₀ ρ, g ζ ≠ 1) →
    ‖g ζ₀‖ ≤ K → ∀ ζ ∈ closedBall ζ₀ (ρ / 2), ‖g ζ‖ ≤ M := by
  obtain ⟨M₀, h₀⟩ := gp_schottky_core
  obtain ⟨M₁, h₁⟩ := gp_schottky
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (show (1 : ℝ) < 3 / 2 by norm_num)
  set N := n + 1
  have hN : K ≤ (3 / 2 : ℝ) ^ N :=
    hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  refine ⟨max M₁ (M₀ ^ N), fun g ζ₀ ρ hρ hg h0 h1 hK ζ hζ => ?_⟩
  by_cases hc : ‖g ζ₀‖ ≤ 1
  · exact (h₁ g ζ₀ ρ hρ hg h0 h1 hc ζ hζ).trans (le_max_left _ _)
  push Not at hc
  have hm := mem_ball_self (x := ζ₀) hρ
  obtain ⟨L, hLd, -, hLe⟩ := gp_exists_log ζ₀ ρ g hg h0 _ (Complex.exp_log (h0 ζ₀ hm)) hm
  let h : ℂ → ℂ := fun z => Complex.exp (L z / N)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : ∀ z ∈ ball ζ₀ ρ, h z ^ N = g z := fun z hz => by
    simp only [h]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc, hLe z hz]
  have hnp : ‖h ζ₀‖ ^ N = ‖g ζ₀‖ := by rw [← norm_pow, hpow _ hm]
  have hb := h₀ h ζ₀ ρ hρ ((hLd.div_const _).cexp) (fun z _ => Complex.exp_ne_zero _)
    (fun z hz he => h1 z hz (by rw [← hpow z hz, he, one_pow]))
    (by
      by_contra hcon
      push Not at hcon
      have : ‖h ζ₀‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      linarith)
    (by
      refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (by norm_num) ?_
      rw [show ‖h ζ₀‖ ^ (n + 1) = ‖g ζ₀‖ from hnp]; exact hK.trans hN) ζ hζ
  have hζ' : ζ ∈ ball ζ₀ ρ := closedBall_subset_ball (by linarith) hζ
  rw [← hpow ζ hζ', norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb N).trans (le_max_right _ _)

/-- Uniform bounds on compact discs for maps `𝔻 → ℂ \ {0,1}` with `g 0 = 1/2`. -/
theorem unif_bound {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) : ∃ M : ℝ, ∀ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 1) → (∀ ζ ∈ ball (0 : ℂ) 1, g ζ ≠ 0) →
    (∀ ζ ∈ ball (0 : ℂ) 1, g ζ ≠ 1) → g 0 = 1 / 2 → ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖g ζ‖ ≤ M := by
  set δ := (1 - r) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have key : ∀ k : ℕ, ∃ M : ℝ, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      (∀ ζ ∈ ball (0 : ℂ) 1, g ζ ≠ 0) → (∀ ζ ∈ ball (0 : ℂ) 1, g ζ ≠ 1) → g 0 = 1 / 2 →
      ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖ζ‖ ≤ k * δ → ‖g ζ‖ ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, fun g _ _ _ h ζ _ hζ => ?_⟩
      have : ζ = 0 := by simpa using hζ
      rw [this, h]; norm_num
    | succ k ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨M, hM⟩ := schottkyK K
      refine ⟨M, fun g hg h0 h1 h ζ hζr hζ => ?_⟩
      have hk : (0 : ℝ) < k + 1 := by positivity
      set ζ' : ℂ := ((k / (k + 1) : ℝ) : ℂ) * ζ with hζ'
      have hn : ‖ζ'‖ = k / (k + 1) * ‖ζ‖ := by
        rw [hζ', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hq : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one hk]; linarith
      have hr' : ‖ζ'‖ ≤ r := by
        rw [hn]; exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hζr
      have hk' : ‖ζ'‖ ≤ k * δ := by
        rw [hn, div_mul_eq_mul_div, div_le_iff₀ hk]
        push_cast at hζ
        nlinarith [mul_le_mul_of_nonneg_left hζ (Nat.cast_nonneg (α := ℝ) k)]
      have hsub : ball ζ' (1 - r) ⊆ ball 0 1 := by
        refine ball_subset_ball' ?_
        rw [dist_zero_right]; linarith
      refine hM g ζ' (1 - r) (by linarith) (hg.mono hsub) (fun z hz => h0 z (hsub hz))
        (fun z hz => h1 z (hsub hz)) (hK g hg h0 h1 h ζ' hr' hk') ζ ?_
      rw [mem_closedBall, dist_eq_norm]
      have e : ζ - ζ' = ((1 / (k + 1) : ℝ) : ℂ) * ζ := by
        have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk.ne'
        rw [hζ']; push_cast; field_simp; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        one_div, inv_mul_le_iff₀ hk]
      push_cast at hζ; exact hζ
  obtain ⟨k, hk⟩ := exists_nat_ge (r / δ)
  obtain ⟨M, hM⟩ := key k
  exact ⟨M, fun g hg h0 h1 h ζ hζ => hM g hg h0 h1 h ζ hζ
    (hζ.trans ((div_le_iff₀ hδ0).mp hk))⟩

/-- Hurwitz: a nonconstant locally uniform limit omits what the sequence omits. -/
theorem hurwitz_omit {Q : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hQ : ∀ n, DifferentiableOn ℂ (Q n) (ball 0 1)) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn Q f atTop (ball 0 1))
    (hc : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, Q n z ≠ c) (hd : deriv f 0 ≠ 0) :
    ∀ z ∈ ball (0 : ℂ) 1, f z ≠ c := by
  intro z₀ hz₀ he
  have hfa : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  rcases (hfa z₀ hz₀).eventually_eq_or_eventually_ne analyticAt_const (g := fun _ => c) with h | h
  · have h1 : EqOn f (fun _ => c) (ball 0 1) :=
      hfa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀ h
    apply hd
    have h2 : f =ᶠ[𝓝 0] fun _ => c :=
      h1.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [h2.deriv_eq]; simp
  · rw [eventually_nhdsWithin_iff] at h
    obtain ⟨ε, hε, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (h.and (isOpen_ball.mem_nhds hz₀))
    have hB1 : closedBall z₀ ε ⊆ ball 0 1 := fun z hz => (hB hz).2
    have hS : sphere z₀ ε ⊆ ball 0 1 := sphere_subset_closedBall.trans hB1
    have hSn : (sphere z₀ ε).Nonempty := NormedSpace.sphere_nonempty.mpr hε.le
    obtain ⟨x, hx, hmin⟩ := (isCompact_sphere z₀ ε).exists_isMinOn hSn
      ((hf.continuousOn.mono hS).sub continuousOn_const (f := f) (g := fun _ => c)).norm
    set m := ‖f x - c‖ with hm
    have hm0 : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr
      ((hB (sphere_subset_closedBall hx)).1 (ne_of_mem_sphere hx hε.ne')))
    have hu : TendstoUniformlyOn Q f atTop (sphere z₀ ε) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _ hS
        (isCompact_sphere _ _)
    have hev := (Metric.tendstoUniformlyOn_iff.mp hu (m / 2) (by positivity))
    have hlow : ∀ᶠ n in atTop, m / 2 ≤ ‖Q n z₀ - c‖ := by
      filter_upwards [hev] with n hn
      have hne : ∀ z ∈ closedBall z₀ ε, Q n z - c ≠ 0 := fun z hz =>
        sub_ne_zero.mpr (hc n z (hB1 hz))
      have hdc : DiffContOnCl ℂ (fun z => (Q n z - c)⁻¹) (ball z₀ ε) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball z₀ hε.ne']
        exact (((hQ n).mono hB1).sub_const c).inv hne
      have hbd : ∀ z ∈ frontier (ball z₀ ε), ‖(Q n z - c)⁻¹‖ ≤ (m / 2)⁻¹ := by
        rw [frontier_ball z₀ hε.ne']
        intro z hz
        rw [norm_inv]
        refine inv_anti₀ (by positivity) ?_
        have h1 := hn z hz
        have h2 : m ≤ ‖f z - c‖ := hmin hz
        rw [dist_eq_norm] at h1
        have h3 : ‖f z - c‖ ≤ ‖f z - Q n z‖ + ‖Q n z - c‖ := by
          have := norm_add_le (f z - Q n z) (Q n z - c)
          rwa [sub_add_sub_cancel] at this
        linarith
      have h4 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hbd
        (subset_closure (mem_ball_self hε))
      rw [norm_inv] at h4
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hε.le)))
        (by positivity)).mp h4
    have hlim : Tendsto (fun n => ‖Q n z₀ - c‖) atTop (𝓝 ‖f z₀ - c‖) :=
      ((hconv.tendsto_at hz₀).sub_const c).norm
    have := ge_of_tendsto hlim hlow
    rw [he, sub_self, norm_zero] at this
    linarith

theorem tlu_sub {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {s : Set ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop s) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => F (τ k)) f atTop s := fun u hu x hx =>
  let ⟨t, ht, h⟩ := h u hu x hx
  ⟨t, ht, hτ.eventually h⟩

/-- The limit of the Koebe maps for `Om ∩ ball 0 (n+2)` lifts discs of `Om`. -/
theorem limit_map {Om : Set ℂ} (hO : IsOpen Om) (h0 : (0 : ℂ) ∉ Om) (h1 : (1 : ℂ) ∉ Om)
    (ha : (1 / 2 : ℂ) ∈ Om) : ∃ f : ℂ → ℂ, DLP (ball 0 1) f Om := by
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let O : ℕ → Set ℂ := fun n => Om ∩ ball 0 (n + 2)
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr1 : ∀ n, r n < 1 := fun n => by simp only [r]; linarith [show (0:ℝ) < 1 / ((n:ℝ)+2) by positivity]
  have hrh : ∀ n, 1 / 2 ≤ r n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [r]; linarith
  have hr0 : ∀ n, 0 < r n := fun n => by linarith [hrh n]
  have hrl : Tendsto r atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp]; push_cast; ring_nf
    simpa [r] using h.const_sub 1
  have ha' : ∀ n, (1 / 2 : ℂ) ∈ O n := fun n => ⟨ha, by
    rw [mem_ball_zero_iff]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  choose U P hD hU0 hP0 hUr using fun n =>
    stage1 (hO.inter isOpen_ball) (inter_subset_right (s := Om)) (ha' n) (hr1 n)
  let Q : ℕ → ℂ → ℂ := fun n z => P n ((r n : ℂ) * z)
  have hrz : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (r n : ℂ) * z ∈ U n := fun n z hz => hUr n (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 n)]
    exact mul_lt_of_lt_one_right (hr0 n) (mem_ball_zero_iff.mp hz))
  have hQd : ∀ n, DifferentiableOn ℂ (Q n) (ball 0 1) := fun n =>
    (hD n).diff.comp ((differentiable_id.const_mul _).differentiableOn) (hrz n)
  have hQm : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, Q n z ∈ Om := fun n z hz => ((hD n).maps (hrz n z hz)).1
  have hQ0 : ∀ n, Q n 0 = 1 / 2 := fun n => by simp only [Q, mul_zero, hP0]
  obtain ⟨φ, hφ, f, hfd, hconv⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel isOpen_ball Q
    hQd (fun x hx => by
      have hx1 := mem_ball_zero_iff.mp hx
      obtain ⟨M, hM⟩ := unif_bound (r := (1 + ‖x‖) / 2) (by linarith) (by positivity)
      refine ⟨ball 0 ((1 + ‖x‖) / 2), isOpen_ball, mem_ball_zero_iff.mpr (by linarith),
        ball_subset_ball (by linarith), max M 0, le_max_right _ _, fun n y hy => ?_⟩
      exact (hM (Q n) (hQd n) (fun z hz he => h0 (he ▸ hQm n z hz))
        (fun z hz he => h1 (he ▸ hQm n z hz)) (hQ0 n) y (mem_ball_zero_iff.mp hy).le).trans
        (le_max_left _ _))
  -- the derivative at `0` survives
  have hfd0 : deriv f 0 ≠ 0 := by
    obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((hO.inter isOpen_ball).mem_nhds (ha' 0))
    have hlow : ∀ n, ρ / 2 ≤ ‖deriv (Q n) 0‖ := fun n => by
      have h2 : closedBall (P n 0) ρ ⊆ O n := by
        rw [hP0]
        refine hB.trans (inter_subset_inter_right _ (ball_subset_ball ?_))
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 := deriv_lower (hD n) (hU0 n) hρ h2
      have h4 : HasDerivAt (P n) (deriv (P n) 0) ((r n : ℂ) * 0) := by
        rw [mul_zero]
        exact ((hD n).diff.differentiableAt ((hD n).opn.mem_nhds (hU0 n))).hasDerivAt
      have h5 : HasDerivAt (Q n) (deriv (P n) 0 * (r n : ℂ)) 0 := by
        have h6 : HasDerivAt (fun z : ℂ => (r n : ℂ) * z) (r n : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r n : ℂ)
        exact h4.comp 0 h6
      rw [h5.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 n)]
      nlinarith [hrh n]
    have hlim := ((hconv.deriv (Eventually.of_forall fun n => hQd (φ n)) isOpen_ball).tendsto_at
      hb0).norm
    have := ge_of_tendsto hlim (Eventually.of_forall fun n => hlow (φ n))
    intro he
    rw [he, norm_zero] at this; linarith
  have hfm : MapsTo f (ball 0 1) Om := fun z hz => by
    by_contra hcon
    exact hurwitz_omit (c := f z) (fun n => hQd (φ n)) hfd hconv
      (fun n w hw he => hcon (he ▸ hQm (φ n) w hw)) hfd0 z hz rfl
  refine ⟨f, isOpen_ball, Subset.rfl, hfd, hfm, fun b ρ hbρ z hz hfz => ?_⟩
  -- lifting of discs
  have hρ : 0 < ρ := dist_nonneg.trans_lt hfz
  obtain ⟨N, hN⟩ := exists_nat_ge (‖b‖ + ρ)
  have hev : ∀ᶠ n in atTop, closedBall b ρ ⊆ O (φ n) ∧ Q (φ n) z ∈ ball b ρ := by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N,
      (hconv.tendsto_at hz).eventually (isOpen_ball.mem_nhds hfz)] with n hn hn2
    refine ⟨subset_inter hbρ (closedBall_subset_ball' ?_), hn2⟩
    rw [dist_zero_right]
    have : (N : ℝ) ≤ φ n := by exact_mod_cast hn
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  choose σ hσd hσm hσs hσz using fun k : ℕ =>
    (hD (φ (N1 + k))).lift b ρ (hN1 _ (Nat.le_add_right _ _)).1 _ (hrz (φ (N1 + k)) z hz)
      (hN1 _ (Nat.le_add_right _ _)).2
  obtain ⟨χ, s, hχ, hsd, hsconv, hsle, -⟩ := montel_unit_ball isOpen_ball ⟨b, mem_ball_self hρ⟩
    hσd (fun n w hw => mem_ball_zero_iff.mp ((hD _).sub (hσm n hw)))
  have hτ : Tendsto (fun k => N1 + χ k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left _ _) hχ.tendsto_atTop
  have hQc := tlu_sub hconv hτ
  have hrl' : Tendsto (fun k => (r (φ (N1 + χ k)) : ℂ)) atTop (𝓝 1) := by
    have := (hrl.comp (hφ.tendsto_atTop.comp hτ))
    exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp this
  have hsz : s (f z) = z := by
    have e1 : Tendsto (fun k => (σ ∘ χ) k (Q (φ (N1 + χ k)) z)) atTop (𝓝 (s (f z))) :=
      hsconv.tendsto_comp (hsd.continuousOn _ hfz) hfz
        (tendsto_nhdsWithin_iff.mpr ⟨hQc.tendsto_at hz,
          Eventually.of_forall fun k => (hN1 _ (Nat.le_add_right _ _)).2⟩)
    have e2 : Tendsto (fun k => (r (φ (N1 + χ k)) : ℂ) * z) atTop (𝓝 (1 * z)) :=
      hrl'.mul_const z
    rw [one_mul] at e2
    exact tendsto_nhds_unique (e1.congr fun k => hσz (χ k)) e2
  have hsm : MapsTo s (ball b ρ) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hsle w hw) fun he => ?_
    have h2 := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball b ρ).isPreconnected isOpen_ball hsd hw
      (fun v hv => by simpa [he] using hsle v hv) hfz
    simp only [Function.comp, Function.const, hsz, he] at h2
    exact absurd h2 (mem_ball_zero_iff.mp hz).ne
  refine ⟨s, hsd, hsm, fun w hw => ?_, hsz⟩
  have hx : Tendsto (fun k => σ (χ k) w / (r (φ (N1 + χ k)) : ℂ)) atTop (𝓝 (s w)) := by
    have h := (hsconv.tendsto_at hw).div hrl' one_ne_zero
    rw [div_one] at h; exact h
  have e1 := hQc.tendsto_comp (hfd.continuousOn _ (hsm hw)) (hsm hw)
    (by rw [isOpen_ball.nhdsWithin_eq (hsm hw)]; exact hx)
  refine tendsto_nhds_unique e1 (tendsto_const_nhds.congr fun k => ?_)
  have hrne : (r (φ (N1 + χ k)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr0 _).ne'
  simp only [Q]
  rw [mul_div_cancel₀ _ hrne]
  exact (hσs (χ k) w hw).symm

end Mo308093

namespace Mo308093
open Filter Metric Set Topology Complex
open scoped Manifold

/-- A locally injective map with sections through every point over a connected open `V` is evenly
covered over `V`. -/
theorem evenly_of_sections {X : Type*} [TopologicalSpace X] [T2Space X] {p : X → ℂ}
    (hp : Continuous p) (hinj : IsLocallyInjective p) {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsPreconnected V)
    (hσ : ∀ x : p ⁻¹' V, ∃ s : ℂ → X, ContinuousOn s V ∧ (∀ v ∈ V, p (s v) = v) ∧ s (p x) = x)
    {y : ℂ} (hy : y ∈ V) : IsEvenlyCovered p y (p ⁻¹' {y}) := by
  have hN := isLocallyInjective_iff_nhds.mp hinj
  have hdisc : DiscreteTopology (p ⁻¹' {y}) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun e => isOpen_iff_mem_nhds.mpr ?_
    rintro e' rfl
    obtain ⟨N, hN1, hN2⟩ := hN e'.1
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hN1] with a ha
    exact Subtype.ext (hN2 ha (mem_of_mem_nhds hN1) ((show p a.1 = y from a.2).trans
      (show p e'.1 = y from e'.2).symm))
  choose s hsc hsp hsx using hσ
  have uniq : ∀ g₁ g₂ : ℂ → X, ContinuousOn g₁ V → ContinuousOn g₂ V → (∀ v ∈ V, p (g₁ v) = v) →
      (∀ v ∈ V, p (g₂ v) = v) → ∀ v₀ ∈ V, g₁ v₀ = g₂ v₀ → ∀ v ∈ V, g₁ v = g₂ v := by
    intro g₁ g₂ h₁ h₂ e₁ e₂ v₀ hv₀ he v hv
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVc
    have c₁ : Continuous fun v : V => g₁ v := continuousOn_iff_continuous_domRestrict.mp h₁
    have c₂ : Continuous fun v : V => g₂ v := continuousOn_iff_continuous_domRestrict.mp h₂
    have ho : IsOpen {v : V | g₁ v = g₂ v} := hinj.isOpen_eqLocus c₁ c₂
      (funext fun v => (e₁ v v.2).trans (e₂ v v.2).symm)
    have hu := IsClopen.eq_univ ⟨isClosed_eq c₁ c₂, ho⟩ ⟨⟨v₀, hv₀⟩, he⟩
    have : (⟨v, hv⟩ : V) ∈ {v : V | g₁ v = g₂ v} := hu ▸ mem_univ _
    exact this
  refine ⟨hdisc, V, hy, hVo, hVo.preimage hp, ?_⟩
  have hsV : ∀ (x : p ⁻¹' V) (v : ℂ), v ∈ V → s x v ∈ p ⁻¹' V := fun x v hv => by
    change p (s x v) ∈ V; rw [hsp x v hv]; exact hv
  have hFV : ∀ e : p ⁻¹' {y}, e.1 ∈ p ⁻¹' V := fun e => by
    change p e.1 ∈ V; rw [show p e.1 = y from e.2]; exact hy
  let H : p ⁻¹' V ≃ V × p ⁻¹' {y} :=
    { toFun := fun x => (⟨p x, x.2⟩, ⟨s x y, hsp x y hy⟩)
      invFun := fun q => ⟨s ⟨q.2.1, hFV q.2⟩ q.1, hsV _ _ q.1.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change s ⟨s x y, _⟩ (p x) = x
        have h1 := hsx ⟨s x y, hsV x y hy⟩
        rw [show p (s x y) = y from hsp x y hy] at h1
        rw [uniq _ (s x) (hsc _) (hsc _) (hsp _) (hsp _) y hy h1 (p x) x.2]
        exact hsx x
      right_inv := fun q => by
        obtain ⟨⟨v, hv⟩, e⟩ := q
        have hpv : p (s ⟨e.1, hFV e⟩ v) = v := hsp _ v hv
        refine Prod.ext (Subtype.ext hpv) (Subtype.ext ?_)
        change s ⟨s ⟨e.1, hFV e⟩ v, _⟩ y = e.1
        have h1 := hsx ⟨s ⟨e.1, hFV e⟩ v, hsV _ v hv⟩
        rw [hpv] at h1
        rw [uniq _ (s ⟨e.1, hFV e⟩) (hsc _) (hsc _) (hsp _) (hsp _) v hv h1 y hy]
        have h2 := hsx ⟨e.1, hFV e⟩
        rwa [show p e.1 = y from e.2] at h2 }
  have hH : Continuous H := by
    refine Continuous.prodMk ((hp.comp continuous_subtype_val).subtype_mk _)
      (Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x => ?_) _)
    obtain ⟨N, hN1, hN2⟩ := hN x.1
    have hc : ContinuousAt (fun x' : p ⁻¹' V => s x (p x')) x :=
      ContinuousAt.comp (f := fun x' : p ⁻¹' V => p x') (g := s x)
        ((hsc x).continuousAt (hVo.mem_nhds x.2)) (hp.comp continuous_subtype_val).continuousAt
    have h1 : ∀ᶠ x' : p ⁻¹' V in 𝓝 x, s x (p x') ∈ N :=
      hc.preimage_mem_nhds (by change N ∈ 𝓝 (s x (p x)); rw [hsx x]; exact hN1)
    have h2 : ∀ᶠ x' : p ⁻¹' V in 𝓝 x, x'.1 ∈ N := continuous_subtype_val.continuousAt.eventually hN1
    refine (continuousAt_const (y := s x y)).congr ?_
    filter_upwards [h1, h2] with x' a b
    have h3 : s x (p x') = x' := hN2 a b (hsp x _ x'.2)
    exact uniq (s x) (s x') (hsc _) (hsc _) (hsp _) (hsp _) (p x') x'.2 (h3.trans (hsx x').symm) y hy
  have hH' : Continuous H.symm := by
    refine continuous_prod_of_discrete_right.mpr fun e => Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp (hsc ⟨e.1, hFV e⟩)
  exact ⟨⟨H, hH, hH'⟩, fun x => rfl⟩

theorem locInj {Om : Set ℂ} (hO : IsOpen Om) {f : ℂ → ℂ} (h : DLP (ball 0 1) f Om) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ∃ N ∈ 𝓝 z, InjOn f N := by
  obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds (h.maps hz))
  have hm := mem_ball_self (x := f z) hρ
  obtain ⟨σ, hσd, hσm, hσs, hσz⟩ := h.lift _ ρ hB z hz hm
  have h1 : HasDerivAt σ (deriv σ (f z)) (f z) :=
    (hσd.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
  have h2 : HasDerivAt f (deriv f z) (σ (f z)) := by
    rw [hσz]; exact (h.diff.differentiableAt (h.opn.mem_nhds hz)).hasDerivAt
  have h3 : deriv f z * deriv σ (f z) = 1 := by
    have h4 : HasDerivAt (fun w => w) (deriv f z * deriv σ (f z)) (f z) :=
      (h2.comp (f z) h1).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hm] with w hw using (hσs w hw).symm)
    exact h4.unique (hasDerivAt_id _)
  have hs : HasStrictDerivAt f (deriv f z) z :=
    (h.diff.analyticAt (h.opn.mem_nhds hz)).hasStrictDerivAt
  exact ⟨_, hs.eventually_left_inverse (left_ne_zero_of_mul_eq_one h3), fun a ha b hb hab =>
    (show _ = a from ha).symm.trans ((congrArg _ hab).trans hb)⟩

theorem surj {Om : Set ℂ} (hO : IsOpen Om) (hOc : IsPreconnected Om) {f : ℂ → ℂ}
    (h : DLP (ball 0 1) f Om) : Om ⊆ f '' ball 0 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ y ∈ Om, ∃ ρ > 0, ∀ z ∈ ball (0 : ℂ) 1, f z ∈ ball y ρ →
      ball y ρ ⊆ f '' ball 0 1 := fun y hy => by
    obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hy)
    refine ⟨ρ, hρ, fun z hz hfz w hw => ?_⟩
    obtain ⟨σ, -, hσm, hσs, -⟩ := h.lift _ ρ hB z hz hfz
    exact ⟨σ w, hσm hw, hσs w hw⟩
  refine hOc.subset_of_closure_inter_subset ?_ ⟨f 0, h.maps h0, 0, h0, rfl⟩ ?_
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ρ, hρ, hk⟩ := key _ (h.maps hz)
    exact mem_of_superset (ball_mem_nhds _ hρ) (hk z hz (mem_ball_self hρ))
  · rintro y ⟨hy, hyO⟩
    obtain ⟨ρ, hρ, hk⟩ := key y hyO
    obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hy ρ hρ
    exact hk z hz (by rw [mem_ball, dist_comm]; exact hd) (mem_ball_self hρ)

theorem cay_mem {z : ℂ} (hz : 0 < z.im) : (z - I) / (z + I) ∈ ball (0 : ℂ) 1 := by
  have hne : z + I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith

theorem cayinv_im {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < (I * ((1 + w) / (1 - w))).im := by
  have h1 := mem_ball_zero_iff.mp hw
  have hne : 1 - w ≠ 0 := fun h => by
    rw [← sub_eq_zero.mp h, norm_one] at h1; exact lt_irrefl _ h1
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hne
  have h3 : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg w]
  rw [Complex.I_mul_im, Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  simp; nlinarith

theorem uhp {Om : Set ℂ} (hO : IsOpen Om) (hOc : IsPreconnected Om) {f : ℂ → ℂ}
    (h : DLP (ball 0 1) f Om) :
    ∃ p : UpperHalfPlane → ℂ, MDifferentiable (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) p ∧
      IsCoveringMapOn p Om ∧ Set.range p = Om := by
  let ca : UpperHalfPlane → ℂ := fun z => ((z : ℂ) - I) / ((z : ℂ) + I)
  let ci : ℂ → UpperHalfPlane := fun w => UpperHalfPlane.ofComplex (I * ((1 + w) / (1 - w)))
  have hne : ∀ z : ℂ, 0 < z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne' : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw h => by
    have h1 := mem_ball_zero_iff.mp hw
    rw [← sub_eq_zero.mp h, norm_one] at h1; exact lt_irrefl _ h1
  have hcam : ∀ z, ca z ∈ ball (0 : ℂ) 1 := fun z => cay_mem z.im_pos
  have hcac : Continuous ca := by
    have hc := UpperHalfPlane.continuous_coe
    exact (hc.sub continuous_const).div (hc.add continuous_const) fun z => hne z z.im_pos
  have hcoe : ∀ w ∈ ball (0 : ℂ) 1, ((ci w : UpperHalfPlane) : ℂ) = I * ((1 + w) / (1 - w)) :=
    fun w hw => by simp only [ci]; rw [UpperHalfPlane.ofComplex_apply_of_im_pos (cayinv_im hw)]
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hcaci : ∀ w ∈ ball (0 : ℂ) 1, ca (ci w) = w := fun w hw => by
    have h1 := hne' w hw
    have h2 := hne _ (cayinv_im hw)
    simp only [ca]
    rw [hcoe w hw, div_eq_iff h2]
    field_simp
    ring
  have hcainj : Function.Injective ca := fun a b hab => by
    apply UpperHalfPlane.ext
    have ha := hne a a.im_pos
    have hb := hne b b.im_pos
    simp only [ca] at hab
    rw [div_eq_div_iff ha hb] at hab
    refine mul_left_cancel₀ h2I ?_
    linear_combination hab
  have hcica : ∀ z, ci (ca z) = z := fun z => hcainj (hcaci _ (hcam z))
  have hcic : ContinuousOn ci (ball 0 1) := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun w => I * ((1 + w) / (1 - w))) ?_ hcoe
    exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) hne')
  have hpc : Continuous (f ∘ ca) := h.diff.continuousOn.comp_continuous hcac hcam
  refine ⟨f ∘ ca, ?_, fun y hy => ?_, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 : DifferentiableOn ℂ (fun z : ℂ => f ((z - I) / (z + I))) {z | 0 < z.im} :=
      h.diff.comp ((differentiableOn_id.sub_const I).div (differentiableOn_id.add_const I)
        fun z hz => hne z hz) fun z hz => cay_mem hz
    refine h1.congr fun z hz => ?_
    simp only [Function.comp, ca]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  · obtain ⟨ρ, hρ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hy)
    refine evenly_of_sections hpc (isLocallyInjective_iff_nhds.mpr fun x => ?_) isOpen_ball
      (convex_ball y ρ).isPreconnected (fun x => ?_) (mem_ball_self hρ)
    · obtain ⟨N, hN, hi⟩ := locInj hO h (hcam x)
      exact ⟨ca ⁻¹' N, hcac.continuousAt.preimage_mem_nhds hN, fun a ha b hb hab =>
        hcainj (hi ha hb hab)⟩
    · obtain ⟨σ, hσd, hσm, hσs, hσz⟩ := h.lift _ ρ hB (ca x.1) (hcam _) x.2
      refine ⟨ci ∘ σ, hcic.comp hσd.continuousOn hσm, fun v hv => ?_, ?_⟩
      · change f (ca (ci (σ v))) = v
        rw [hcaci _ (hσm hv), hσs v hv]
      · change ci (σ (f (ca x.1))) = x.1
        rw [hσz, hcica]
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, rfl⟩; exact h.maps (hcam z)
    · obtain ⟨w, hw, rfl⟩ := surj hO hOc h hy
      exact ⟨ci w, by simp only [Function.comp, hcaci w hw]⟩

theorem ladder {S : Set ℂ}
    (hS : S = {z | ∃ n : ℕ, z = (n : ℂ) * Complex.I ∨ z = 1 + (n : ℂ) * Complex.I}) :
    ∃ p : UpperHalfPlane → ℂ, MDifferentiable (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) p ∧
      IsCoveringMapOn p Sᶜ ∧ Set.range p = Sᶜ := by
  have hS' : S = range (fun n : ℕ => (n : ℂ) * I) ∪ range (fun n : ℕ => 1 + (n : ℂ) * I) := by
    rw [hS]; ext z
    simp only [mem_ofPred_eq, mem_union, mem_range, exists_or, eq_comm (a := z)]
  have hcl : ∀ c : ℂ, IsClosed (range fun n : ℕ => c + (n : ℂ) * I) := fun c => by
    refine Metric.isClosed_of_pairwise_le_dist one_pos ?_
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hnm
    have hnm' : (n : ℤ) - m ≠ 0 := fun h => hnm (by
      have : n = m := by omega
      rw [this])
    have e : c + (n : ℂ) * I - (c + (m : ℂ) * I) = (((n : ℤ) - m : ℤ) : ℂ) * I := by
      push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hnm'
  have hScl : IsClosed S := by
    rw [hS']; exact (by simpa using hcl 0 : IsClosed _).union (hcl 1)
  have hSc : S.Countable := by
    rw [hS']; exact (countable_range _).union (countable_range _)
  have hconn : IsPathConnected Sᶜ :=
    hSc.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∉ Sᶜ := fun h => h (by rw [hS]; exact ⟨0, Or.inl (by simp)⟩)
  have h1 : (1 : ℂ) ∉ Sᶜ := fun h => h (by rw [hS]; exact ⟨0, Or.inr (by simp)⟩)
  have h2 : (1 / 2 : ℂ) ∈ Sᶜ := by
    rw [hS]; rintro ⟨n, h | h⟩ <;> have := congrArg Complex.re h <;> norm_num at this
  obtain ⟨f, hf⟩ := limit_map hScl.isOpen_compl h0 h1 h2
  exact uhp hScl.isOpen_compl hconn.isConnected.isPreconnected hf

end Mo308093

theorem OMA.solution : type_of% @OMA.S_mo_308093.main :=
  Mo308093.ladder rfl
