import OMAReductions.R_mo_455308_R2
-- Step R2.H2 of mo-455308: regularity up to the lateral boundary from short-time solvability
-- Credit: @magician-blue
-- Sources of ported code: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/{Analysis/PDE/Parabolic/SpaceTime/Basic,Topology/MetricSpace/Holder,Analysis/Calculus/IteratedFDeriv/Basic,Analysis/Holder/Interpolation,Analysis/Holder/Basic,Analysis/Holder/Normed,Analysis/PDE/Parabolic/SpaceTime/Holder,Analysis/Calculus/ContDiff/ClosedInterval,Analysis/Calculus/UniformLimitsDeriv,Analysis/PDE/Parabolic/SpaceTime/Calculus,Analysis/PDE/Parabolic/Holder/Two,Analysis/PDE/Parabolic/SpaceTime/Interpolation,Analysis/PDE/Parabolic/Holder/Interpolation,Analysis/Holder/Iterated,Analysis/PDE/Parabolic/Holder/Trace,Analysis/Normed/Operator/Holder,Analysis/Holder/Bilinear,Analysis/PDE/Parabolic/Holder/CompSpatial,Analysis/PDE/Parabolic/Holder/Operator}.lean https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/{NonlinearParabolicRegularity/SmoothDomain,NonlinearParabolicRegularity/ParabolicContinuationProof/SlabExtension,PDE/ParabolicParametrix/DomainLinearPieces}.lean
open _root_ renaming Nat → O
open _root_ renaming Real → o
open OMA.S_mo_455308 renaming Point → U2,ScalarField → U3,Coefficients → U4,SmoothBoundary → U5,UniformlyParabolic → U6
noncomputable section
namespace OMA.Av
end OMA.Av
section Pm
open Set Filter
open scoped ContDiff Topology Matrix Pointwise
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ}
abbrev B9 (U : Set (U2 n)) (a b : ℝ) := closure U ×ˢ Icc a b
lemma Sl {U : Set (U2 n)} {a b : ℝ} (hab : a < b) :
    closure (U ×ˢ Ioo a b) = B9 U a b := by
  rw [closure_prod_eq, closure_Ioo hab.ne]
lemma Lh {U : Set (U2 n)}
    (hU : IsOpen U) (hB : U5 U) : UniqueDiffOn ℝ (closure U) := by
  intro x hx
  by_cases hxu : x ∈ U
  · exact ((hU.uniqueDiffOn (𝕜 := ℝ)) x hxu).closure
  have hxf : x ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨hx, hxu⟩
  obtain ⟨V, ρ, hV, hxV, hρ, hρx, hL, hside⟩ := hB x hxf
  let L := fderiv ℝ ρ x
  have hin (v : U2 n) (hv : L v < 0) : v ∈ tangentConeAt ℝ U x := by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hρ' : HasFDerivAt ρ L x :=
      (((hρ x hxV).contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    have hline0 : x + (0 : ℝ) • v = x := by simp
    have hd : HasDerivAt (fun t : ℝ => ρ (x + t • v)) (L v) 0 :=
      (hline0.symm ▸ hρ').comp_hasDerivAt 0 hline
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (ρ (x + t • v) - ρ x) / t < 0 := by
      have hs := (hd.hasDerivWithinAt (s := Ioi 0)).limsup_slope_le hv
      simpa [slope_def_field, hρx] using hs
    have hstay : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ V := by
      exact (show Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) by
        simpa only [ContinuousWithinAt, hline0] using
          (hline.continuousAt.continuousWithinAt (s := Ioi 0))).eventually (hV.mem_nhds hxV)
    apply mem_tangentConeAt_of_add_smul_mem (c := id) (l := 𝓝[>] (0 : ℝ))
    · exact tendsto_id'.mpr (nhdsGT_le_nhdsNE _)
    · filter_upwards [hneg, hstay, self_mem_nhdsWithin] with t ht hn hp
      have h := (div_neg_iff.mp ht).resolve_left
        (fun h => not_lt_of_ge (le_of_lt (show 0 < t from hp)) h.2)
      exact (hside _ hn).2 (by simpa [hρx] using h.1)
  have hw : ∃ w, L w < 0 := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra! h
      apply hL
      ext w
      exact h w
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨w, h⟩
    · exact ⟨-w, by simpa using neg_neg_of_pos h⟩
  obtain ⟨w, hw⟩ := hw
  apply UniqueDiffWithinAt.closure
  rw [uniqueDiffWithinAt_iff]
  refine ⟨?_, hx⟩
  suffices hspan : Submodule.span ℝ (tangentConeAt ℝ U x) = ⊤ by
    simp [hspan]
  apply top_unique
  intro v _
  by_cases hv : L v < 0
  · exact Submodule.subset_span (hin _ hv)
  by_cases hv' : 0 < L v
  · simpa using (Submodule.span ℝ (tangentConeAt ℝ U x)).neg_mem
      (Submodule.subset_span (hin (-v) (by simpa using neg_neg_of_pos hv')))
  have hzero : L v = 0 := le_antisymm (le_of_not_gt hv') (le_of_not_gt hv)
  simpa using (Submodule.span ℝ (tangentConeAt ℝ U x)).sub_mem
    (Submodule.subset_span (hin (v + w) (by simpa [hzero])))
    (Submodule.subset_span (hin w hw))
lemma Tw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (d e : E) :
    fderiv ℝ (fun y => fderiv ℝ w y d) x e = fderiv ℝ (fderiv ℝ w) x e d := by
  have h := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply h (differentiableAt_const d)]
  simp
lemma Rk {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousAt g t) (hmax : IsLocalMax g t) : deriv (deriv g) t ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hg
  have heq : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [hmax, hmin] with s hs hs' using le_antisymm hs hs'
  simp [heq.deriv.deriv_eq] at h
lemma H3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F} {x : E}
    (hw : ContDiffAt ℝ 2 w x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
  (hw.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
lemma P1 {w : U2 n → ℝ} {x : U2 n}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (d : U2 n) :
    fderiv ℝ (fderiv ℝ w) x d d ≤ 0 := by
  let line : ℝ → U2 n := fun s => x + s • d
  have hline (s : ℝ) : HasDerivAt line d s := by
    simpa [line] using (((hasDerivAt_id s).smul_const d).const_add x)
  have h0 : line 0 = x := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 x) := h0 ▸ (hline 0).continuousAt
  have heq : deriv (w ∘ line) =ᶠ[𝓝 0] fun s => fderiv ℝ w (line s) d := by
    filter_upwards [ht.eventually (H3 hw)] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hmax' : IsLocalMax (w ∘ line) 0 :=
    (show IsLocalMax w (line 0) by simpa only [h0]).comp_continuous (hline 0).continuousAt
  have hc : ContinuousAt (w ∘ line) 0 := hw.continuousAt.comp_of_eq (hline 0).continuousAt h0
  have hsecond := Rk hc hmax'
  rw [heq.deriv_eq] at hsecond
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y d) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hd' : HasDerivAt (fun s => fderiv ℝ w (line s) d)
      (fderiv ℝ (fun y => fderiv ℝ w y d) (line 0) d) 0 :=
    (show DifferentiableAt ℝ (fun y => fderiv ℝ w y d) (line 0) by
      simpa only [h0]).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  rw [hd'.deriv, h0, Tw hw] at hsecond
  exact hsecond
lemma P9 {w : U2 n → ℝ} {x : U2 n}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (a : Fin n → Fin n → ℝ)
    (ha : ∀ v : U2 n, 0 ≤ ∑ i, ∑ j, a i j * v i * v j) :
    (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) ≤ 0 := by
  classical
  let H := fderiv ℝ (fderiv ℝ w) x
  let e : Fin n → U2 n := fun i => Pi.single i 1
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => -H (e j) (e i)
  have hM : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      simpa [M] using hw.isSymmSndFDerivAt (by simp) (e i) (e j)
    have sum_repr (p : U2 n) : ∑ i, p i • e i = p := by
      simpa only [e, Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr p
    have hcoord (p q : U2 n) : H p q = ∑ i, ∑ j, p i * q j * H (e i) (e j) := by
      conv_lhs => rw [← sum_repr p, ← sum_repr q]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring)
    have hform : star v ⬝ᵥ (M *ᵥ v) = -H v v := by
      rw [hcoord]
      simp only [M, Matrix.of_apply, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hw.isSymmSndFDerivAt (by simp) (e j) (e i)]
        dsimp [H]
        ring
    rw [hform]
    exact neg_nonneg.mpr (P1 hw hmax v)
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hentry (i j : Fin n) : H (e j) (e i) = -∑ k, v k i * v k j := by
    have h := congrFun (congrFun hv i) j
    simp only [M, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial] at h
    linarith
  change ∑ i, ∑ j, a i j * H (e j) (e i) ≤ 0
  simp only [hentry, ← Finset.sum_neg_distrib, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, a i j * -(v k i * v k j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = -∑ k, ∑ i, ∑ j, a i j * v k i * v k j := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 0 := neg_nonpos.mpr (Finset.sum_nonneg fun k _ => ha (v k))
def Ao (A : U4 n) (t : ℝ)
    (w : U2 n → ℝ) (x : U2 n) : ℝ :=
  -(∑ i, ∑ j, A.a i j (x, t) * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) +
  (∑ i, A.b i (x, t) * dx i w x) + A.c (x, t) * w x
lemma Jq {A : U4 n} {t : ℝ} {x : U2 n}
    {u v : U2 n → ℝ} (h : u =ᶠ[𝓝 x] v) :
    Ao A t u x = Ao A t v x := by
  simp only [Ao, dx, h.eq_of_nhds, h.fderiv_eq,
    h.fderiv.fderiv_eq]
lemma Se {g : ℝ → ℝ} {a d t : ℝ}
    (ht : a < t) (hd : HasDerivAt g d t)
    (hmax : ∀ s ∈ Icc a t, g s ≤ g t) : 0 ≤ d := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t from lt_irrefl t)).mp
    (hd.hasDerivWithinAt (s := Iio t))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ht)]
    with s hs hs0
  simp only [slope, smul_eq_mul, vsub_eq_sub]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hs.le))
    (sub_nonpos.mpr (hmax s ⟨hs0.le, hs.le⟩))
lemma Kv {U : Set (U2 n)} {a b : ℝ} {A : U4 n}
    {w : U3 n} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b))
    (hw : ContinuousOn w (B9 U a b))
    (hwx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hwt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => w (x, r)) t)
    (hPDE : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => w (x, s)) t + Ao A t (fun y => w (y, t)) x ≤ 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, w (x, t) ≤ 0)
    (hinit : ∀ x ∈ closure U, w (x, a) ≤ 0) :
    ∀ x ∈ U, ∀ t ∈ Ioo a b, w (x, t) ≤ 0 := by
  intro x hx t ht
  by_contra! hpos
  let S := B9 U a b
  have hp : (x, t) ∈ S := ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨z, hz, hzmin⟩ := (hK.prod isCompact_Icc : IsCompact S).exists_isMinOn ⟨(x, t), hp⟩ hc
  let C := 1 - A.c z
  let W : U3 n := fun p => Real.exp (-(C * p.2)) * w p
  have hW : ContinuousOn W S :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_snd).neg).mul hw
  have hWt : ContinuousOn W (B9 U a t) :=
    hW.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht.2.le))
  obtain ⟨⟨y, s⟩, hys, hmax⟩ := (hK.prod isCompact_Icc : IsCompact (B9 U a t)).exists_isMaxOn
    ⟨(x, t), subset_closure hx, ht.1.le, le_rfl⟩ hWt
  have hys' : (y, s) ∈ S := ⟨hys.1, hys.2.1, hys.2.2.trans ht.2.le⟩
  have hWy : 0 < W (y, s) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hmax (show (x, t) ∈ B9 U a t from
      ⟨subset_closure hx, ht.1.le, le_rfl⟩))
  have hwy : 0 < w (y, s) := pos_of_mul_pos_right hWy (Real.exp_pos _).le
  have hs : s ∈ Ioo a b := by
    refine ⟨?_, hys.2.2.trans_lt ht.2⟩
    exact lt_of_le_of_ne hys.2.1 (fun h => (not_lt_of_ge (h.symm ▸ hinit y hys.1) hwy))
  have hy : y ∈ U := by
    by_contra hy
    have hf : y ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hys.1, hy⟩
    exact not_lt_of_ge (hlat y hf s hys'.2) hwy
  have hmx : IsLocalMax (fun p => w (p, s)) y := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact le_of_mul_le_mul_left (hmax (show (y', s) ∈ B9 U a t from
      ⟨subset_closure hy', hys.2⟩)) (Real.exp_pos _)
  have hmt (r : ℝ) (hr : r ∈ Icc a s) : W (y, r) ≤ W (y, s) :=
    hmax (show (y, r) ∈ B9 U a t from ⟨hys.1, hr.1, hr.2.trans hys.2.2⟩)
  have hExp : HasDerivAt (fun r => Real.exp (-(C * r)))
      (-C * Real.exp (-(C * s))) s := by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul C).neg.exp)
  have htime := Se hs.1
    (hExp.mul (hwt y hy s hs).hasDerivAt) hmt
  have hcd := hwx y hy s hs
  have hgrad (i : Fin n) : dx i (fun p => w (p, s)) y = 0 := by simp [dx, hmx.fderiv_eq_zero]
  obtain ⟨θ, hθ, hell⟩ := hpar
  have hhess := P9 hcd hmx (fun i j => A.a i j (y, s))
    (fun v => (mul_nonneg hθ.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans
      (hell (y, s) hys' v))
  have hpde := hPDE y hy s hs
  rw [Ao] at hpde
  simp only [hgrad, mul_zero, Finset.sum_const_zero, add_zero] at hpde
  have hcmin : A.c z ≤ A.c (y, s) := hzmin hys'
  have hγ : 0 < C + A.c (y, s) := by dsimp [C]; linarith only [hcmin]
  have hdt : 0 ≤ deriv (fun r => w (y, r)) s - C * w (y, s) := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (-(C * s)))
    change 0 ≤ (-C * Real.exp (-(C * s))) * w (y, s) +
      Real.exp (-(C * s)) * deriv (fun r => w (y, r)) s at htime
    linarith only [htime]
  nlinarith only [hpde, hhess, hdt, mul_pos hγ hwy]
lemma Eh {U : Set (U2 n)} {a b C M : ℝ} {A : U4 n}
    {w : U3 n} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hab : a < b)
    (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b))
    (hC : 0 ≤ C) (hcLower : ∀ z ∈ B9 U a b, -C ≤ A.c z) (hM : 0 ≤ M)
    (hw : ContinuousOn w (B9 U a b))
    (hwx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hwt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => w (x, r)) t)
    (hP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => w (x, s)) t + Ao A t (fun y => w (y, t)) x ≤ M)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, w (x, t) ≤ 0)
    (hinit : ∀ x ∈ closure U, w (x, a) ≤ 0) :
    ∀ x ∈ closure U, ∀ t ∈ Icc a b, w (x, t) ≤ Real.exp (C * (t - a)) * ((t - a) * M) := by
  let φ : ℝ → ℝ := fun t => Real.exp (C * (t - a)) * ((t - a) * M)
  let v : U3 n := fun z => w z - φ z.2
  have hφ (t : ℝ) :
      HasDerivAt φ (C * φ t + Real.exp (C * (t - a)) * M) t := by
    refine ((((hasDerivAt_id t).sub_const a).const_mul C).exp.mul
      (((hasDerivAt_id t).sub_const a).mul_const M)).congr_deriv ?_
    dsimp [φ]
    ring
  have hv : ContinuousOn v (B9 U a b) :=
    hw.sub ((show Continuous φ from by dsimp [φ]; fun_prop).comp continuous_snd).continuousOn
  have hφ₀ : ∀ t ≥ a, 0 ≤ φ t :=
    fun t ht => mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr ht) hM)
  have hvP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => v (x, s)) t + Ao A t (fun y => v (y, t)) x ≤ 0 := by
    intro x hx t ht
    change deriv (fun s => w (x, s) - φ s) t +
      Ao A t (fun y => w (y, t) - φ t) x ≤ 0
    rw [deriv_fun_sub (hwt x hx t ht) (hφ t).differentiableAt, (hφ t).deriv]
    have heq : Ao A t (fun y => w (y, t) - φ t) x =
        Ao A t (fun y => w (y, t)) x - A.c (x, t) * φ t := by
      have hderiv : fderiv ℝ (fun y => w (y, t) - φ t) = fderiv ℝ (fun y => w (y, t)) :=
        funext fun y => fderiv_sub_const (φ t)
      simp only [Ao, dx, hderiv, mul_sub]
      ring
    rw [heq]
    have hpos : 0 ≤ (C + A.c (x, t)) * φ t :=
      mul_nonneg (by linarith only [hcLower (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩])
        (hφ₀ t ht.1.le)
    have hE := mul_le_mul_of_nonneg_right
      (Real.one_le_exp (mul_nonneg hC (sub_nonneg.mpr ht.1.le))) hM
    nlinarith only [hpos, hE, hP x hx t ht]
  have hle : ∀ z ∈ U ×ˢ Ioo a b, v z ≤ 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact Kv hU hUb hpar hc hv
      (fun y hy r hr => (hwx y hy r hr).sub (contDiffAt_const (c := φ r)))
      (fun y hy r hr => (hwt y hy r hr).sub (hφ r).differentiableAt) hvP
      (fun y hy r hr => sub_nonpos.mpr ((hlat y hy r hr).trans (hφ₀ r hr.1)))
      (fun y hy => by simpa [v, φ] using hinit y hy) x hx t ht
  intro x hx t ht
  have hp : (x, t) ∈ B9 U a b := ⟨hx, ht⟩
  have hcl : (x, t) ∈ closure (U ×ˢ Ioo a b) := (Sl hab).symm ▸ hp
  have : NeBot (𝓝[U ×ˢ Ioo a b] (x, t)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hsub : U ×ˢ Ioo a b ⊆ B9 U a b := Set.prod_mono subset_closure Ioo_subset_Icc_self
  exact sub_nonpos.mp (le_of_tendsto ((hv (x, t) hp).mono hsub)
    (eventually_of_mem self_mem_nhdsWithin hle))
lemma K9 {U : Set (U2 n)} {a b C M : ℝ}
    {A : U4 n} {w : U3 n} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hab : a < b) (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b))
    (hC : 0 ≤ C) (hcLower : ∀ z ∈ B9 U a b, -C ≤ A.c z) (hM : 0 ≤ M)
    (hw : ContinuousOn w (B9 U a b))
    (hwx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hwt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => w (x, r)) t)
    (hP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      |deriv (fun r => w (x, r)) t + Ao A t (fun y => w (y, t)) x| ≤ M)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, w (x, t) = 0)
    (hinit : ∀ x ∈ closure U, w (x, a) = 0) :
    ∀ x ∈ closure U, ∀ t ∈ Icc a b, |w (x, t)| ≤ Real.exp (C * (t - a)) * ((t - a) * M) := by
  have hneg (x : U2 n) (t : ℝ) (v : U2 n → ℝ) :
      Ao A t (fun y => -v y) x = -Ao A t v x := by
    have hD : fderiv ℝ (fun y => -v y) = fun y => -fderiv ℝ v y :=
      funext fun y => fderiv_fun_neg
    simp only [Ao, dx, hD, fderiv_fun_neg, neg_apply,
      mul_neg, Finset.sum_neg_distrib]
    ring
  have hu := Eh hU hUb hab hpar hc hC hcLower hM
    hw hwx hwt
    (fun x hx t ht => (abs_le.mp (hP x hx t ht)).2)
    (fun x hx t ht => (hlat x hx t ht).le) (fun x hx => (hinit x hx).le)
  have hl := Eh (w := fun z => -w z)
    hU hUb hab hpar hc hC hcLower hM hw.neg
    (fun x hx t ht => (hwx x hx t ht).neg) (fun x hx t ht => (hwt x hx t ht).neg)
    (fun x hx t ht => by
      have hderiv : deriv (fun r => -w (x, r)) t = -deriv (fun r => w (x, r)) t :=
        (hwt x hx t ht).hasDerivAt.neg.deriv
      rw [hneg, hderiv, ← neg_add]
      exact neg_le.mpr (abs_le.mp (hP x hx t ht)).1)
    (fun x hx t ht => neg_nonpos.mpr (hlat x hx t ht).ge)
    (fun x hx => neg_nonpos.mpr (hinit x hx).ge)
  exact fun x hx t ht => abs_le.mpr ⟨neg_le.mp (hl x hx t ht), hu x hx t ht⟩
lemma Hj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : U2 n → E} {s : Set (U2 n)} {x : U2 n}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ g : U2 n → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let bump : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : tsupport bump ⊆ s := by
    rw [bump.tsupport_eq]
    intro y hy
    exact hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))
  refine ⟨fun y => bump y • f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport bump
    · exact bump.contDiffAt.smul ((hf y (hsupp hy)).contDiffAt (hs.mem_nhds (hsupp hy)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · filter_upwards [bump.eventuallyEq_one] with y hy
    exact congrArg (· • f y) hy |>.trans (one_smul ℝ (f y))
lemma Op {S : Set (U2 n × ℝ)} {A : U4 n}
    (hK : IsCompact S) (hpar : U6 A S)
    (hsym : ∀ i j, A.a i j = A.a j i) (hA : ∀ i j, ContinuousOn (A.a i j) S) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ z ∈ S,
      (Matrix.of fun i j => A.a i j z).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A.a i j z * ξ i * ξ j ∧
        ∑ i, ∑ j, A.a i j z * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := by
  obtain ⟨θ, hθ, hθA⟩ := hpar
  choose M hM using fun i j => hK.exists_bound_of_continuousOn (hA i j)
  let C := ∑ i, ∑ j, |M i j|
  have hC (z : U2 n × ℝ) (hz : z ∈ S) (i j : Fin n) : |A.a i j z| ≤ C := by
    have h := (hM i j z hz).trans (le_abs_self (M i j))
    rw [Real.norm_eq_abs] at h
    exact h.trans ((Finset.single_le_sum (fun j' _ => abs_nonneg (M i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (M i' j'))
        (Finset.mem_univ i)))
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (M i j)
  refine ⟨θ, max θ ((n : ℝ) ^ 2 * C), hθ, le_max_left _ _, ?_⟩
  intro z hz
  refine ⟨Matrix.IsSymm.ext_iff.mpr (fun i j => congrFun (hsym j i) z), fun ξ => ⟨?_, ?_⟩⟩
  · rw [EuclideanSpace.real_norm_sq_eq]
    exact hθA z hz (EuclideanSpace.equiv (Fin n) ℝ ξ)
  · have hnorm (i : Fin n) : |ξ i| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C * ‖ξ‖ * ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hC z hz i j) (hnorm i) (abs_nonneg _) hC₀)
          (hnorm j) (abs_nonneg _) (mul_nonneg hC₀ (norm_nonneg _))
      _ = ((n : ℝ) ^ 2 * C) * ‖ξ‖ ^ 2 := by simp [Finset.sum_const]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
lemma G8
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {I : Set ℝ} (hI : Convex ℝ I) {u : E × ℝ → G}
    {D : E × ℝ → G} {z : E × ℝ} (hz : z ∈ S ×ˢ I) {L : E →L[ℝ] G}
    (hx : HasFDerivWithinAt (fun y => u (y, z.2)) L S z.1)
    (ht : ∀ q ∈ S ×ˢ I, HasDerivWithinAt (fun r => u (q.1, r)) (D q) I q.2)
    (hD : ContinuousWithinAt D (S ×ˢ I) z) :
    HasFDerivWithinAt u
      (L.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (D z))
      (S ×ˢ I) z := by
  rcases z with ⟨x, t⟩
  rcases hz with ⟨hxS, htI⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hx ⊢
  intro ε hε
  obtain ⟨δx, hδx, hX⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp (hx (half_pos hε))
  obtain ⟨δt, hδt, hT⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    ((Metric.tendsto_nhds.mp hD.tendsto) (ε / 2) (half_pos hε))
  let δ := min δx δt
  refine Metric.nhdsWithin_basis_ball.eventually_iff.mpr ⟨δ, lt_min hδx hδt, ?_⟩
  rintro ⟨y, s⟩ ⟨hyz, hyS, hsI⟩
  have hyn : ‖y - x‖ ≤ ‖((y, s) : E × ℝ) - (x, t)‖ := norm_fst_le (((y, s) : E × ℝ) - (x, t))
  have hsn : ‖s - t‖ ≤ ‖((y, s) : E × ℝ) - (x, t)‖ := norm_snd_le (((y, s) : E × ℝ) - (x, t))
  have hysδ : ‖((y, s) : E × ℝ) - (x, t)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hyz
  have hY := hX (x := y) ⟨by simpa [Metric.mem_ball, dist_eq_norm] using
    ((hyn.trans_lt hysδ).trans_le (min_le_left δx δt)), hyS⟩
  have htJ : t ∈ I ∩ Metric.ball t δt := ⟨htI, Metric.mem_ball_self hδt⟩
  have hsJ : s ∈ I ∩ Metric.ball t δt := ⟨hsI, by simpa [Metric.mem_ball, dist_eq_norm] using
    ((hsn.trans_lt hysδ).trans_le (min_le_right δx δt))⟩
  have htime := (hI.inter (convex_ball t δt)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ε / 2)
    (f := fun r => u (y, r) - (r - t) • D (x, t)) (f' := fun r => D (y, r) - D (x, t))
    (fun r hr => by
      change HasDerivWithinAt ((fun v => u (y, v)) - (fun v => (v - t) • D (x, t)))
        (D (y, r) - D (x, t)) (I ∩ Metric.ball t δt) r
      simpa only [id_eq, one_smul] using ((ht (y, r) ⟨hyS, hr.1⟩).sub
        (((hasDerivAt_id r).sub_const t).smul_const (D (x, t))).hasDerivWithinAt).mono
        (inter_subset_left : I ∩ Metric.ball t δt ⊆ I))
    (fun r hr => by
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hT (x := (y, r)) ⟨?_, hyS, hr.1⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_eq_norm] using
        ((hyn.trans_lt hysδ).trans_le (min_le_right δx δt)), hr.2⟩)
    htJ hsJ
  simp only [sub_self, zero_smul, sub_zero] at htime
  change ‖u (y, s) - u (x, t) - (L (y - x) + (s - t) • D (x, t))‖ ≤
    ε * ‖((y, s) : E × ℝ) - (x, t)‖
  have hsplit : u (y, s) - u (x, t) - (L (y - x) + (s - t) • D (x, t)) =
      (u (y, t) - u (x, t) - L (y - x)) +
      (u (y, s) - (s - t) • D (x, t) - u (y, t)) := by abel
  rw [hsplit]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖y - x‖ + (ε / 2) * ‖s - t‖ := add_le_add hY htime
    _ ≤ (ε / 2) * ‖((y, s) : E × ℝ) - (x, t)‖ +
        (ε / 2) * ‖((y, s) : E × ℝ) - (x, t)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hyn (half_pos hε).le)
        (mul_le_mul_of_nonneg_left hsn (half_pos hε).le)
    _ = _ := by ring
lemma K7
    {n m : ℕ} {S : Set (U2 n)} {I : Set ℝ} (hI : Convex ℝ I)
    (hQ : UniqueDiffOn ℝ (S ×ˢ I))
    {W : List (Fin n) → ℕ → U3 n}
    (hcont : ∀ l j, l.length + j ≤ m → ContinuousOn (W l j) (S ×ˢ I))
    (hspace : ∀ l j, l.length + j < m → ∀ z ∈ S ×ˢ I,
      HasFDerivWithinAt (fun y => W l j (y, z.2))
        (∑ i : Fin n, W (i :: l) j z • ContinuousLinearMap.proj (R := ℝ) i) S z.1)
    (htime : ∀ l j, l.length + j < m → ∀ z ∈ S ×ˢ I,
      HasDerivWithinAt (fun r => W l j (z.1, r)) (W l (j + 1) z) I z.2) :
    ContDiffOn ℝ (m : ℕ∞ω) (W [] 0) (S ×ˢ I) := by
  have aux : ∀ (k : ℕ) (l : List (Fin n)) (j : ℕ), l.length + j + k ≤ m →
      ContDiffOn ℝ (k : ℕ∞ω) (W l j) (S ×ˢ I) := by
    intro k
    induction k with
    | zero =>
      intro l j h
      exact contDiffOn_zero.mpr (hcont l j (by omega))
    | succ k ih =>
      intro l j h
      have hl : l.length + j < m := by omega
      let πx := ContinuousLinearMap.fst ℝ (U2 n) ℝ
      let πt := ContinuousLinearMap.snd ℝ (U2 n) ℝ
      let P (i : Fin n) : U2 n →L[ℝ] ℝ := ContinuousLinearMap.proj i
      let D (z : U2 n × ℝ) : U2 n × ℝ →L[ℝ] ℝ :=
        (∑ i : Fin n, W (i :: l) j z • (P i).comp πx) + W l (j + 1) z • πt
      have hD : ContDiffOn ℝ (k : ℕ∞ω) D (S ×ˢ I) := by
        apply ContDiffOn.add
        · exact ContDiffOn.sum fun i _ => (ih (i :: l) j (by simp; omega)).smul contDiffOn_const
        · exact (ih l (j + 1) (by omega)).smul contDiffOn_const
      have hderiv : ∀ z ∈ S ×ˢ I, HasFDerivWithinAt (W l j) (D z) (S ×ˢ I) z := by
        intro z hz
        have H := G8 hI hz (hspace l j hl z hz) (htime l j hl)
          (hcont l (j + 1) (by omega) z hz)
        refine H.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro v
        simp [D, P, πx, πt, mul_comm]
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hQ]
      refine ⟨fun z hz => (hderiv z hz).differentiableWithinAt, by simp, hD.congr ?_⟩
      exact fun z hz => (hderiv z hz).fderivWithin (hQ z hz)
  exact aux m [] 0 (by simp)
lemma M0 {A : U4 n} {t r : ℝ}
    {u v : U2 n → ℝ} {x : U2 n}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Ao A t (fun y => r * (u y - v y)) x =
      r * (Ao A t u x - Ao A t v x) := by
  have heq : fderiv ℝ (fun y => r * (u y - v y)) =ᶠ[𝓝 x]
      fun y => r • (fderiv ℝ u y - fderiv ℝ v y) := by
    filter_upwards [H3 hu, H3 hv] with y hy hy'
    change fderiv ℝ (fun z => r • (u z - v z)) y = _
    exact (fderiv_fun_const_smul (hy.sub hy') r).trans (congrArg (r • ·) (fderiv_fun_sub hy hy'))
  have hud := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hvd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hgrad (i : Fin n) : dx i (fun y => r * (u y - v y)) x = r * (dx i u x - dx i v x) := by
    simp only [dx, heq.self_of_nhds, smul_apply, sub_apply, smul_eq_mul]
  have hH := heq.fderiv_eq.trans ((fderiv_fun_const_smul (hud.sub hvd) r).trans
    (congrArg (r • ·) (fderiv_fun_sub hud hvd)))
  simp only [Ao, hgrad, hH, smul_apply, sub_apply, smul_eq_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [show ∀ a b : ℝ, a * (r * b) = r * (a * b) by intros; ring]
  simp only [← Finset.mul_sum]
  ring
lemma D2 {E V : Type*} [TopologicalSpace E] [TopologicalSpace V]
    {U : Set E} {I : Set ℝ} {w : E × ℝ → V} (hw : ContinuousOn w (U ×ˢ I))
    {x : E} (hx : x ∈ U) : ContinuousOn (fun r => w (x, r)) I :=
  hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨hx, hr⟩)
open MeasureTheory in
lemma Hb
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hIc : OrdConnected I)
    {u v : E × ℝ → G} {Du Dv : E × ℝ → E →L[ℝ] G}
    (hv : ContinuousOn v (U ×ˢ I)) (hDv : ContinuousOn Dv (U ×ˢ I))
    (hut : ∀ x ∈ U, ∀ t ∈ I, HasDerivAt (fun r => u (x, r)) (v (x, t)) t)
    (hux : ∀ x ∈ U, ∀ t ∈ I, HasFDerivAt (fun y => u (y, t)) (Du (x, t)) x)
    (hvx : ∀ x ∈ U, ∀ t ∈ I, HasFDerivAt (fun y => v (y, t)) (Dv (x, t)) x)
    {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r => Du (x, r)) (Dv (x, t)) t := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU x hx
  let S := Metric.closedBall x (ρ / 2)
  have hSU : S ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρU
  have hS : S ∈ 𝓝 x := Metric.closedBall_mem_nhds x (half_pos hρ)
  have hxS : x ∈ S := mem_of_mem_nhds hS
  have heq (r : ℝ) (hr : r ∈ I) : Du (x, r) - Du (x, t) = ∫ s in t..r, Dv (x, s) := by
    have hJ : uIcc t r ⊆ I := hIc.uIcc_subset ht hr
    have hB : IsCompact (S ×ˢ uIcc t r) := (isCompact_closedBall _ _).prod isCompact_uIcc
    obtain ⟨B, hB⟩ := hB.exists_bound_of_continuousOn (hDv.mono (Set.prod_mono hSU hJ))
    have hDx (y : E) (hy : y ∈ U) : ContinuousOn (fun s => v (y, s)) (uIcc t r) :=
      (D2 hv hy).mono hJ
    have hDvx : ContinuousOn (fun s => Dv (x, s)) (uIcc t r) :=
      (D2 hDv hx).mono hJ
    have hIntegral := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (a := t) (b := r)
      (F := fun y s => v (y, s)) (F' := fun y s => Dv (y, s)) (bound := fun _ => B) hS
      ((eventually_of_mem hS fun y hy => ((hDx y (hSU hy)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)) ((hDx x hx).intervalIntegrable)
      ((hDvx.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun s hs y hy => hB (y, s) ⟨hy, uIoc_subset_uIcc hs⟩)
      (intervalIntegrable_const) (Filter.Eventually.of_forall fun s hs y hy =>
        hvx y (hSU hy) s (hJ (uIoc_subset_uIcc hs)))
    have hsame : (fun y => u (y, r) - u (y, t)) =ᶠ[𝓝 x] fun y => ∫ s in t..r, v (y, s) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hut y hy s (hJ hs)) (hDx y hy).intervalIntegrable).symm
    exact ((hux x hx r hr).sub (hux x hx t ht)).unique (hIntegral.congr_of_eventuallyEq hsame)
  have hct := D2 hDv hx
  have hFt := intervalIntegral.integral_hasDerivAt_right
    ((hct.mono (hIc.uIcc_subset ht ht)).intervalIntegrable)
    (hct.stronglyMeasurableAtFilter hI t ht) (hct.continuousAt (hI.mem_nhds ht))
  have hlocal : (fun r => Du (x, r)) =ᶠ[𝓝 t] fun r => (∫ s in t..r, Dv (x, s)) + Du (x, t) := by
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [← heq r hr, sub_add_cancel]
  exact (hFt.add_const (Du (x, t))).congr_of_eventuallyEq hlocal
open MeasureTheory in
lemma On {E G : Type*} [MetricSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {S : Set E} {I : Set ℝ} {a b : ℝ} (hJ : uIcc a b ⊆ I)
    {f : E × ℝ → G} (hf : ContinuousOn f (S ×ˢ I)) :
    ContinuousOn (fun x => ∫ t in a..b, f (x, t)) S := by
  let ψ := projIcc (min a b) (max a b) (min_le_max : min a b ≤ max a b)
  let g (x : S) (t : ℝ) := f (x, ψ t)
  have hψ : Continuous (fun t => (ψ t : ℝ)) := continuous_subtype_val.comp continuous_projIcc
  have hφ : Continuous (fun q : S × ℝ => ((q.1 : E), (ψ q.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (hψ.comp continuous_snd)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp_continuous hφ (fun q => ⟨q.1.2, hJ (ψ q.2).2⟩)
  have h := (intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := a) hg).comp (continuous_id.prodMk (continuous_const (y := b)))
  change Continuous (fun x : S => ∫ t in a..b, g x t) at h
  have heq : (fun x : S => ∫ t in a..b, g x t) = fun x : S => ∫ t in a..b, f (x, t) := by
    funext x
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [g, ψ, projIcc_of_mem _ ht]
  rw [heq] at h
  exact continuousOn_iff_continuous_domRestrict.mpr h
open MeasureTheory in
lemma E7
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hIc : OrdConnected I)
    {u v : E × ℝ → G} {Du Dv : E × ℝ → E →L[ℝ] G}
    (hv : ContinuousOn v (U ×ˢ I))
    (hDu : ContinuousOn Du (closure U ×ˢ I)) (hDv : ContinuousOn Dv (closure U ×ˢ I))
    (hut : ∀ x ∈ U, ∀ t ∈ I, HasDerivAt (fun r => u (x, r)) (v (x, t)) t)
    (hux : ∀ x ∈ U, ∀ t ∈ I, HasFDerivAt (fun y => u (y, t)) (Du (x, t)) x)
    (hvx : ∀ x ∈ U, ∀ t ∈ I, HasFDerivAt (fun y => v (y, t)) (Dv (x, t)) x)
    {x : E} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r => Du (x, r)) (Dv (x, t)) t := by
  have hInt : ∀ y ∈ U, ∀ r ∈ I, HasDerivAt (fun s => Du (y, s)) (Dv (y, r)) r :=
    fun _ hy _ hr => Hb hU hI hIc hv
      (hDv.mono (Set.prod_mono subset_closure Subset.rfl)) hut hux hvx hy hr
  have hEq (r : ℝ) (hr : r ∈ I) : (∫ s in t..r, Dv (x, s)) = Du (x, r) - Du (x, t) := by
    have hJ := hIc.uIcc_subset ht hr
    have hC := On hJ hDv
    have hD (s : ℝ) (hs : s ∈ I) : ContinuousOn (fun y => Du (y, s)) (closure U) :=
      hDu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, hs⟩)
    have heq : EqOn (fun y => ∫ s in t..r, Dv (y, s)) (fun y => Du (y, r) - Du (y, t)) U := by
      intro y hy
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hInt y hy s (hJ hs))
        (((D2 hDv (subset_closure hy)).mono hJ).intervalIntegrable)
    exact heq.of_subset_closure hC ((hD r hr).sub (hD t ht)) subset_closure Subset.rfl hx
  have hct := D2 hDv hx
  have hFt := intervalIntegral.integral_hasDerivAt_right
    ((hct.mono (hIc.uIcc_subset ht ht)).intervalIntegrable)
    (hct.stronglyMeasurableAtFilter hI t ht) (hct.continuousAt (hI.mem_nhds ht))
  have hlocal : (fun r => Du (x, r)) =ᶠ[𝓝 t] fun r => (∫ s in t..r, Dv (x, s)) + Du (x, t) := by
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [hEq r hr, sub_add_cancel]
  exact (hFt.add_const (Du (x, t))).congr_of_eventuallyEq hlocal
lemma Fj {U : Set (U2 n)} {a s b : ℝ}
    {A : U4 n} {u F : U3 n} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (has : a < s) (hsb : s ≤ b) (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b)) (hu : ContinuousOn u (B9 U a b))
    (hux : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => u (y, t)) x)
    (hut : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => u (x, r)) t)
    (hP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun r => u (x, r)) t + Ao A t (fun y => u (y, t)) x = F (x, t))
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, u (x, t) = 0)
    (hinit : ∀ x ∈ U, u (x, a) = 0)
    (hF : ∀ x ∈ U, ∀ t ∈ Ioo a s, F (x, t) = 0) :
    EqOn u 0 (B9 U a s) := by
  have hsub : B9 U a s ⊆ B9 U a b := Set.prod_mono Subset.rfl (Icc_subset_Icc_right hsb)
  have hsub' : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hsb
  obtain ⟨C₀, hC₀⟩ := (hUb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hbound : ∀ z ∈ B9 U a s, -C ≤ A.c z := by
    intro z hz
    have h := (hC₀ z (hsub hz)).trans (le_max_right 0 C₀)
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hinit' (x : U2 n) (hx : x ∈ closure U) : u (x, a) = 0 := by
    by_cases hxU : x ∈ U
    · exact hinit x hxU
    · exact hlat x (by simpa [frontier, hU.interior_eq] using And.intro hx hxU) a
        (left_mem_Icc.mpr (has.le.trans hsb))
  obtain ⟨θ, hθ, hEll⟩ := hpar
  have hpar' : U6 A (B9 U a s) :=
    ⟨θ, hθ, fun z hz => hEll z (hsub hz)⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have h := K9 hU hUb has hpar'
    (hc.mono hsub) hC hbound (M := 0) le_rfl
    (hu.mono hsub) (fun y hy r hr => hux y hy r (hsub' hr))
    (fun y hy r hr => hut y hy r (hsub' hr))
    (fun y hy r hr => by rw [hP y hy r (hsub' hr), hF y hy r hr, abs_zero])
    (fun y hy r hr => hlat y hy r (Icc_subset_Icc_right hsb hr)) hinit' x hx t ht
  simpa using h
lemma Ke {U : Set (U2 n)} {a b : ℝ}
    {A : U4 n} {u v F : U3 n}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hab : a < b)
    (hpar : U6 A (B9 U a b)) (hc : ContinuousOn A.c (B9 U a b))
    (hu : ContinuousOn u (B9 U a b)) (hv : ContinuousOn v (B9 U a b))
    (hux : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => u (y, t)) x)
    (hvx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => v (y, t)) x)
    (hut : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => u (x, r)) t)
    (hvt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => v (x, r)) t)
    (huP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun r => u (x, r)) t + Ao A t (fun y => u (y, t)) x = F (x, t))
    (hvP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun r => v (x, r)) t + Ao A t (fun y => v (y, t)) x = F (x, t))
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, u (x, t) = v (x, t))
    (hinit : ∀ x ∈ U, u (x, a) = v (x, a)) :
    EqOn u v (B9 U a b) := by
  have h := Fj (s := b) (F := 0)
    hU hUb hab le_rfl hpar hc (hu.sub hv)
    (fun x hx t ht => (hux x hx t ht).sub (hvx x hx t ht))
    (fun x hx t ht => (hut x hx t ht).sub (hvt x hx t ht))
    (fun x hx t ht => ?_)
    (fun x hx t ht => sub_eq_zero.mpr (hlat x hx t ht))
    (fun x hx => sub_eq_zero.mpr (hinit x hx)) (fun _ _ _ _ => rfl)
  · intro z hz
    exact sub_eq_zero.mp (h hz)
  · have hs := M0 (A := A) (t := t) (r := 1)
      (hux x hx t ht) (hvx x hx t ht)
    simp only [one_mul] at hs
    change deriv (fun r => u (x, r) - v (x, r)) t +
      Ao A t (fun y => u (y, t) - v (y, t)) x = 0
    rw [deriv_fun_sub (hut x hx t ht) (hvt x hx t ht), hs, sub_add_sub_comm,
      huP x hx t ht, hvP x hx t ht, sub_self]
def F6 (p q : U2 n × ℝ) : ℝ :=
  dist p.1 q.1 ^ (1 / 2 : ℝ) + dist p.2 q.2 ^ (1 / 4 : ℝ)
def Bd {E : Type*} [PseudoMetricSpace E]
    (U : Set (U2 n)) (a b : ℝ) (f : U2 n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ B9 U a b, ∀ w ∈ B9 U a b,
    dist (f z) (f w) ≤ K * F6 z w
namespace Bd
lemma continuousOn {E : Type*} [PseudoMetricSpace E] {U : Set (U2 n)} {a b : ℝ}
    {f : U2 n × ℝ → E} (hf : Bd U a b f) : ContinuousOn f (B9 U a b) := by
  obtain ⟨K, _, hK⟩ := hf
  intro z hz
  have hC : Continuous (fun w => K * F6 w z) := by
    unfold F6
    exact continuous_const.mul
      (((continuous_fst.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)).add
       ((continuous_snd.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)))
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := z)) ε hε
  refine ⟨δ, hδ, fun w hw hd => (hK w hw z hz).trans_lt ?_⟩
  have hz0 : K * F6 z z = 0 := by
    simp [F6]
  exact (le_abs_self _).trans_lt (by simpa only [hz0, Real.dist_eq, sub_zero] using h hd)
end Bd
structure Am (n : ℕ) where
  value : U3 n
  gradient : U2 n × ℝ → U2 n →L[ℝ] ℝ
  hessian : U2 n × ℝ → U2 n →L[ℝ] U2 n →L[ℝ] ℝ
  time : U3 n
namespace Am
variable {U : Set (U2 n)} {a b c : ℝ}
structure Regular (u : Am n) (U : Set (U2 n)) (a b : ℝ) : Prop where
  value_holder : Bd U a b u.value
  gradient_holder : Bd U a b u.gradient
  hessian_holder : Bd U a b u.hessian
  time_holder : Bd U a b u.time
  dx : ∀ z ∈ B9 U a b,
    HasFDerivWithinAt (fun x => u.value (x, z.2)) (u.gradient z) (closure U) z.1
  dxx : ∀ z ∈ B9 U a b,
    HasFDerivWithinAt (fun x => u.gradient (x, z.2)) (u.hessian z) (closure U) z.1
  dt : ∀ z ∈ B9 U a b,
    HasDerivWithinAt (fun t => u.value (z.1, t)) (u.time z) (Icc a b) z.2
structure Aq (u : Am n) (U : Set (U2 n)) (a b : ℝ) : Prop where
  value_continuousOn : ContinuousOn u.value (B9 U a b)
  gradient_continuousOn : ContinuousOn u.gradient (B9 U a b)
  hessian_continuousOn : ContinuousOn u.hessian (B9 U a b)
  time_continuousOn : ContinuousOn u.time (B9 U a b)
  dx : ∀ z ∈ B9 U a b,
    HasFDerivWithinAt (fun x => u.value (x, z.2)) (u.gradient z) (closure U) z.1
  dxx : ∀ z ∈ B9 U a b,
    HasFDerivWithinAt (fun x => u.gradient (x, z.2)) (u.hessian z) (closure U) z.1
  dt : ∀ z ∈ B9 U a b,
    HasDerivWithinAt (fun t => u.value (z.1, t)) (u.time z) (Icc a b) z.2
lemma Regular.Ee {u : Am n} (hu : u.Regular U a b) :
    u.Aq U a b :=
  ⟨hu.value_holder.continuousOn, hu.gradient_holder.continuousOn,
    hu.hessian_holder.continuousOn, hu.time_holder.continuousOn, hu.dx, hu.dxx, hu.dt⟩
def spatial (A : U4 n) (u : Am n) : U3 n :=
  fun z => -(∑ i, ∑ j, A.a i j z * u.hessian z (Pi.single j 1) (Pi.single i 1)) +
    (∑ i, A.b i z * u.gradient z (Pi.single i 1)) + A.c z * u.value z
end Am
def Am.Gs (u : Am n) (U : Set (U2 n)) (a b : ℝ)
    (A : U4 n) (F : U3 n) : Prop :=
  u.Regular U a b ∧ (∀ z ∈ B9 U a b, u.time z + u.spatial A z = F z) ∧
  (∀ x ∈ frontier U, ∀ t ∈ Icc a b, u.value (x, t) = 0) ∧
  ∀ x ∈ closure U, u.value (x, a) = 0
lemma Am.N6 {u : Am n}
    {A : U4 n} {F : U3 n} {z : U2 n × ℝ} {i : Fin n}
    (hA : A.a i i z ≠ 0) (heq : u.time z + u.spatial A z = F z) :
    u.hessian z (Pi.single i 1) (Pi.single i 1) =
      (u.time z - F z + (∑ j, A.b j z * u.gradient z (Pi.single j 1)) + A.c z * u.value z -
        (∑ k ∈ Finset.univ.erase i, ∑ j, A.a k j z * u.hessian z (Pi.single j 1) (Pi.single k 1)) -
        (∑ j ∈ Finset.univ.erase i, A.a i j z * u.hessian z (Pi.single j 1) (Pi.single i 1))) /
        A.a i i z := by
  classical
  let B (k j : Fin n) := A.a k j z * u.hessian z (Pi.single j 1) (Pi.single k 1)
  have hsum : (∑ k, ∑ j, B k j) =
      (∑ k ∈ Finset.univ.erase i, ∑ j, B k j) + (∑ j ∈ Finset.univ.erase i, B i j) + B i i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    abel
  have hp := heq
  change u.time z + (-(∑ k, ∑ j, B k j) +
    (∑ j, A.b j z * u.gradient z (Pi.single j 1)) + A.c z * u.value z) = F z at hp
  rw [hsum] at hp
  apply (eq_div_iff hA).mpr
  dsimp only [B] at hp
  linarith only [hp]
namespace Am
variable {U : Set (U2 n)} {a b : ℝ}
lemma Aq.I1 {u : Am n} (hu : u.Aq U a b)
    (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun y => u.value (y, t)) (u.gradient (x, t)) x :=
  (hu.dx (x, t) ⟨subset_closure hx, ht⟩).hasFDerivAt
    (mem_of_superset (hU.mem_nhds hx) subset_closure)
lemma Aq.Jj {u : Am n} (hu : u.Aq U a b)
    (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun y => u.gradient (y, t)) (u.hessian (x, t)) x :=
  (hu.dxx (x, t) ⟨subset_closure hx, ht⟩).hasFDerivAt
    (mem_of_superset (hU.mem_nhds hx) subset_closure)
lemma Aq.D1 {u : Am n} (hu : u.Aq U a b)
    (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffAt ℝ 2 (fun y => u.value (y, t)) x := by
  have hD : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hh : ContinuousOn (fun y => u.hessian (y, t)) U :=
    hu.hessian_continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨subset_closure hy, ht⟩)
  have hg : ContDiffOn ℝ 1 (fun y => u.gradient (y, t)) U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin hD]
    refine ⟨fun y hy => (hu.Jj hU hy ht).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hh.congr ?_)⟩
    exact fun y hy => ((hu.Jj hU hy ht).hasFDerivWithinAt.fderivWithin (hD y hy))
  have H : ContDiffOn ℝ 2 (fun y => u.value (y, t)) U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin hD]
    refine ⟨fun y hy => (hu.I1 hU hy ht).differentiableAt.differentiableWithinAt,
      by simp, hg.congr ?_⟩
    exact fun y hy => ((hu.I1 hU hy ht).hasFDerivWithinAt.fderivWithin (hD y hy))
  exact (H x hx).contDiffAt (hU.mem_nhds hx)
lemma Regular.D1 {u : Am n} (hu : u.Regular U a b)
    (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffAt ℝ 2 (fun y => u.value (y, t)) x :=
  hu.Ee.D1 hU hx ht
lemma Regular.Gp {u : Am n} (hu : u.Regular U a b)
    {x : U2 n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => u.value (x, r)) (u.time (x, t)) t :=
  (hu.dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
lemma Aq.T5 {u : Am n} (hu : u.Aq U a b)
    (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    fderiv ℝ (fderiv ℝ (fun y => u.value (y, t))) x = u.hessian (x, t) := by
  have h : fderiv ℝ (fun y => u.value (y, t)) =ᶠ[𝓝 x] fun y => u.gradient (y, t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hu.I1 hU hy ht).fderiv
  exact h.fderiv_eq.trans (hu.Jj hU hx ht).fderiv
lemma Aq.H5 {u : Am n} (hu : u.Aq U a b)
    (hU : IsOpen U) (A : U4 n) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    u.spatial A (x, t) = Ao A t (fun y => u.value (y, t)) x := by
  simp only [spatial, Ao, S_mo_455308.dx, hu.T5 hU hx ht,
    (hu.I1 hU hx ht).fderiv]
lemma Regular.H5 {u : Am n} (hu : u.Regular U a b)
    (hU : IsOpen U) (A : U4 n) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    u.spatial A (x, t) = Ao A t (fun y => u.value (y, t)) x :=
  hu.Ee.H5 hU A hx ht
lemma Gs.U1 {u : Am n} {A : U4 n} {F : U3 n}
    (hu : u.Gs U a b A F) (hU : IsOpen U) {x : U2 n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv (fun r => u.value (x, r)) t + Ao A t (fun y => u.value (y, t)) x = F (x, t) := by
  rw [(hu.1.Gp (subset_closure hx) ht).deriv, ← hu.1.H5 hU A hx (Ioo_subset_Icc_self ht)]
  exact hu.2.1 (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
lemma Regular.Qw {u : Am n} {A : U4 n}
    {v F : U3 n} (hu : u.Regular U a b) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hab : a < b) (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b))
    (he : ∀ z ∈ B9 U a b, u.time z + u.spatial A z = F z)
    (hv : ContinuousOn v (B9 U a b))
    (hvx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => v (y, t)) x)
    (hvt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => v (x, r)) t)
    (hvP : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun r => v (x, r)) t + Ao A t (fun y => v (y, t)) x = F (x, t))
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, u.value (x, t) = v (x, t))
    (hinit : ∀ x ∈ U, u.value (x, a) = v (x, a)) :
    EqOn u.value v (B9 U a b) := by
  refine Ke hU hUb hab hpar hc hu.value_holder.continuousOn hv
    (fun x hx t ht => hu.D1 hU hx (Ioo_subset_Icc_self ht)) hvx
    (fun x hx t ht => (hu.Gp (subset_closure hx) ht).differentiableAt) hvt
    ?_ hvP hlat hinit
  intro x hx t ht
  rw [(hu.Gp (subset_closure hx) ht).deriv, ← hu.H5 hU A hx (Ioo_subset_Icc_self ht)]
  exact he (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
lemma Gs.Oo {u : Am n} {A : U4 n} {F : U3 n}
    (hu : u.Gs U a b A F) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hD : UniqueDiffOn ℝ (closure U)) {s : ℝ} (has : a < s) (hsb : s ≤ b)
    (hpar : U6 A (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b)) (hF : EqOn F 0 (B9 U a s)) :
    ∀ z ∈ B9 U a s, u.value z = 0 ∧ u.gradient z = 0 ∧ u.hessian z = 0 := by
  have h0 := Fj hU hUb has hsb hpar hc hu.1.value_holder.continuousOn
    (fun x hx t ht => hu.1.D1 hU hx (Ioo_subset_Icc_self ht))
    (fun x hx t ht => (hu.1.Gp (subset_closure hx) ht).differentiableAt)
    (fun _ hx _ ht => hu.U1 hU hx ht) hu.2.2.1 (fun x hx => hu.2.2.2 x (subset_closure hx))
    (fun x hx t ht => hF (x := (x, t)) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩)
  intro z hz
  have ht := Icc_subset_Icc_right hsb hz.2
  have hg (x : U2 n) (hx : x ∈ closure U) : u.gradient (x, z.2) = 0 := by
    have H := (hasFDerivWithinAt_const (𝕜 := ℝ) (c := (0 : ℝ)) x (closure U)).congr'
      (fun y hy => h0 (x := (y, z.2)) ⟨hy, hz.2⟩) hx
    exact ((hu.1.dx (x, z.2) ⟨hx, ht⟩).fderivWithin (hD x hx)).symm.trans
      (H.fderivWithin (hD x hx))
  have H := (hasFDerivWithinAt_const (𝕜 := ℝ) (c := (0 : U2 n →L[ℝ] ℝ)) z.1 (closure U)).congr'
    hg hz.1
  exact ⟨h0 hz, hg z.1 hz.1, ((hu.1.dxx z ⟨hz.1, ht⟩).fderivWithin (hD z.1 hz.1)).symm.trans
    (H.fderivWithin (hD z.1 hz.1))⟩
end Am
lemma Mo {U : Set (U2 n)} {I : Set ℝ} {m : ℕ}
    (hU : IsOpen U) (hI : IsOpen I) (hIc : Convex ℝ I)
    (hD : UniqueDiffOn ℝ (closure U ×ˢ I))
    {W : List (Fin n) → ℕ → U3 n}
    (hcont : ∀ l j, l.length + j ≤ m → ContinuousOn (W l j) (closure U ×ˢ I))
    (hspace : ∀ l j, l.length + j < m → ∀ z ∈ closure U ×ˢ I,
      HasFDerivWithinAt (fun y => W l j (y, z.2))
        (∑ i : Fin n, W (i :: l) j z • ContinuousLinearMap.proj (R := ℝ) i) (closure U) z.1)
    (hbase : ∀ j < m, ∀ z ∈ closure U ×ˢ I,
      HasDerivAt (fun t => W [] j (z.1, t)) (W [] (j + 1) z) z.2) :
    ContDiffOn ℝ (m : ℕ∞ω) (W [] 0) (closure U ×ˢ I) := by
  let D (l : List (Fin n)) (j : ℕ) (z : U2 n × ℝ) : U2 n →L[ℝ] ℝ :=
    ∑ i : Fin n, W (i :: l) j z • ContinuousLinearMap.proj (R := ℝ) i
  have hDc (l : List (Fin n)) (j : ℕ) (h : l.length + j < m) :
      ContinuousOn (D l j) (closure U ×ˢ I) :=
    continuousOn_finsetSum _ (fun i _ => (hcont (i :: l) j (by simp; omega)).smul continuousOn_const)
  have he (l : List (Fin n)) (j : ℕ) (z : U2 n × ℝ) (i : Fin n) :
      D l j z (Pi.single i 1) = W (i :: l) j z := by
    simp only [D, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i (fun q _ hq => by simp [hq]) (by simp)]
    simp
  have hphase (l : List (Fin n)) : ∀ j, l.length + j < m → ∀ z ∈ closure U ×ˢ I,
      HasDerivAt (fun t => W l j (z.1, t)) (W l (j + 1) z) z.2 := by
    induction l with
    | nil => simpa using hbase
    | cons i l ih =>
      intro j hj z hz
      have hj₁ : l.length + j < m := by simp at hj; omega
      have hj₂ : l.length + (j + 1) < m := by simp at hj; omega
      have hg {q : ℕ} (hq : l.length + q < m) (x : U2 n) (hx : x ∈ U) (t : ℝ) (ht : t ∈ I) :
          HasFDerivAt (fun y => W l q (y, t)) (D l q (x, t)) x :=
        (hspace l q hq (x, t) ⟨subset_closure hx, ht⟩).hasFDerivAt
          (mem_of_superset (hU.mem_nhds hx) subset_closure)
      have H := E7 hU hI hIc.ordConnected
        ((hcont l (j + 1) hj₂.le).mono (Set.prod_mono subset_closure Subset.rfl))
        (hDc l j hj₁) (hDc l (j + 1) hj₂)
        (fun x hx t ht => ih j hj₁ (x, t) ⟨subset_closure hx, ht⟩)
        (hg hj₁) (hg hj₂) hz.1 hz.2
      simpa only [he, map_zero, add_zero] using H.clm_apply (hasDerivAt_const z.2 (Pi.single i (1 : ℝ)))
  apply K7 hIc hD hcont hspace
  exact fun l j h z hz => (hphase l j h z hz).hasDerivWithinAt
lemma Rm (L : U2 n →L[ℝ] ℝ) :
    (∑ i : Fin n, L (Pi.single i 1) • ContinuousLinearMap.proj (R := ℝ) i) = L := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : (∑ i : Fin n, v i • (Pi.single i 1 : U2 n)) = v := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  calc
    _ = ∑ i : Fin n, v i * L (Pi.single i 1) := by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    _ = L (∑ i : Fin n, v i • Pi.single i 1) := by simp
    _ = L v := congrArg L hv
lemma Bd.S5 {E : Type*} [PseudoMetricSpace E]
    {U : Set (U2 n)} {a b : ℝ} {f : U2 n × ℝ → E} {L : NNReal}
    (hUb : Bornology.IsBounded U) (hf : LipschitzOnWith L f (B9 U a b)) :
    Bd U a b f := by
  have hB := (hUb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).isBounded
  let R := max 1 (Metric.diam (B9 U a b))
  have hR : 1 ≤ R := le_max_left _ _
  have hRn : 0 ≤ R := zero_le_one.trans hR
  have hpow (d q : ℝ) (hd : 0 ≤ d) (hdR : d ≤ R) (hq : 0 ≤ q) (hq₁ : q ≤ 1) : d ≤ R * d ^ q := by
    by_cases h : d ≤ 1
    · have hD := Real.rpow_le_rpow_of_exponent_ge' hd h hq hq₁
      rw [Real.rpow_one] at hD
      exact hD.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd _) hR)
    · exact hdR.trans (le_mul_of_one_le_right hRn (Real.one_le_rpow (le_of_not_ge h) hq))
  refine ⟨(L : ℝ) * R, by positivity, fun z hz w hw => (hf.dist_le_mul z hz w hw).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  have h := (Metric.dist_le_diam_of_mem hB hz hw).trans (le_max_right 1 _)
  rw [Prod.dist_eq] at h ⊢
  unfold F6
  apply max_le
  · exact (hpow _ _ dist_nonneg ((le_max_left _ _).trans h) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hRn)
  · exact (hpow _ _ dist_nonneg ((le_max_right _ _).trans h) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hRn)
lemma Bd.Qs {E : Type*} [PseudoMetricSpace E]
    {U : Set (U2 n)} {a b : ℝ} {f : U2 n × ℝ → E}
    (hUb : Bornology.IsBounded U) (hf : LocallyLipschitzOn (B9 U a b) f) :
    Bd U a b f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact (hUb.isCompact_closure.prod isCompact_Icc)
  exact Bd.S5 hUb hK
lemma Hk {U V : Set (U2 n)} {x : U2 n}
    {ρ : U2 n → ℝ} (hV : IsOpen V) (hxV : x ∈ V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hρx : ρ x = 0) (hL : fderiv ℝ ρ x ≠ 0)
    (hside : ∀ y ∈ V, y ∈ U ↔ ρ y < 0) :
    ∃ (e : OpenPartialHomeomorph (U2 n) (U2 n)) (i : Fin n),
      x ∈ e.source ∧ e x i = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ e.source ⊆ V ∧
      (∀ y ∈ e.source, y ∈ U ↔ e y i < 0) := by
  classical
  let L := fderiv ℝ ρ x
  let unit (i : Fin n) : U2 n := Pi.single i 1
  obtain ⟨i, hi⟩ : ∃ i, L (unit i) ≠ 0 := by
    by_contra! h
    apply hL
    ext y
    have hy := (Pi.basisFun ℝ (Fin n)).sum_repr y
    have hy' : ∑ j : Fin n, y j • unit j = y := by simpa [unit] using hy
    change L y = 0
    rw [← hy', map_sum]
    simp [h]
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  let J := ContinuousLinearMap.id ℝ (U2 n) - P.smulRight (unit i)
  let Φ (y : U2 n) := J y + ρ y • unit i
  have hΦ_coord (y : U2 n) : Φ y i = ρ y := by
    simp [Φ, J, P, unit]
  have hρ' : ContDiffAt ℝ ∞ ρ x := (hρ x hxV).contDiffAt (hV.mem_nhds hxV)
  have hΦ : ContDiffAt ℝ 1 Φ x :=
    J.contDiff.contDiffAt.add ((hρ'.of_le (by simp)).smul contDiffAt_const)
  let D := J + L.smulRight (unit i)
  have hD : HasFDerivAt Φ D x :=
    J.hasFDerivAt.add ((hρ'.differentiableAt (by simp)).hasFDerivAt.smul_const _)
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).2
    intro w hw
    have hwi : L w = 0 := by
      have := congrFun hw i
      simpa [D, J, P, unit] using this
    have hw' : ∀ j : Fin n, j ≠ i → w j = 0 := by
      intro j hj
      have := congrFun hw j
      simpa [D, J, P, unit, Pi.single_eq_of_ne hj] using this
    have hws : w = w i • unit i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [unit]
      · simp [hw' j hj, unit, Pi.single_eq_of_ne hj]
    have he := hwi
    conv_lhs at he => rw [hws]
    rw [map_smul, smul_eq_mul] at he
    rw [hws, (mul_eq_zero.mp he).resolve_right hi, zero_smul]
  let E : U2 n ≃L[ℝ] U2 n := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  let e := hΦ.toOpenPartialHomeomorph Φ (f' := E) hD one_ne_zero
  have hxe : x ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source (f' := E) hD one_ne_zero
  have hye : e x ∈ e.target := e.map_source hxe
  have hinv : ContDiffAt ℝ 1 e.symm (e x) := hΦ.to_localInverse (f' := E) hD one_ne_zero
  let W := e.target ∩ e.symm ⁻¹' V
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hV
  have hyW : e x ∈ W := ⟨hye, by simpa only [mem_preimage, e.left_inv hxe] using hxV⟩
  let S := {y | ContDiffAt ℝ 1 e.symm y}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 e.symm y from hy).eventually (by simp)
  let W' := W ∩ S
  have hW' : IsOpen W' := hW.inter hS
  let c := (e.symm.restrOpen W' hW').symm
  have hc_target : c.target = W' := inter_eq_right.mpr fun _ hy => hy.1.1
  have hc_source {y : U2 n} (hy : y ∈ c.source) : y ∈ e.source ∩ V := by
    have hz := c.map_source hy
    rw [hc_target] at hz
    have hleft : e.symm (c y) = y := c.left_inv hy
    exact ⟨hleft ▸ e.map_target hz.1.1, hleft ▸ hz.1.2⟩
  have hxc : x ∈ c.source :=
    c.map_target (show e x ∈ c.target by rw [hc_target]; exact ⟨hyW, hinv⟩)
    |> (fun h => (e.left_inv hxe) ▸ h)
  have hΦsmooth : ContDiffOn ℝ ∞ Φ V :=
    J.contDiff.contDiffOn.add (hρ.smul contDiffOn_const)
  refine ⟨c, i, hxc, (hΦ_coord x).trans hρx,
    hΦsmooth.mono (fun _ hy => (hc_source hy).2), ?_, fun _ hy => (hc_source hy).2, ?_⟩
  · intro z hz
    rw [hc_target] at hz
    have hzt : z ∈ e.target := hz.1.1
    have hy : e.symm z ∈ e.source := e.map_target hzt
    have hF := hΦsmooth.contDiffAt (hV.mem_nhds hz.1.2)
    have hG := (show ContDiffAt ℝ 1 e.symm z from hz.2).differentiableAt one_ne_zero
    have hFd := hF.differentiableAt (by simp)
    have hGF : e.symm ∘ Φ =ᶠ[𝓝 (e.symm z)] id := by
      filter_upwards [e.open_source.mem_nhds hy] with y hy
      exact e.left_inv hy
    have hderiv : HasFDerivAt e.symm (fderiv ℝ e.symm z) (Φ (e.symm z)) := by
      rw [show Φ (e.symm z) = z from e.right_inv hzt]
      exact hG.hasFDerivAt
    have hleft := (hderiv.comp (e.symm z) hFd.hasFDerivAt).unique
      ((hasFDerivAt_id (e.symm z)).congr_of_eventuallyEq hGF)
    have hinj : Function.Injective (fderiv ℝ Φ (e.symm z)) := by
      apply Function.LeftInverse.injective (g := fderiv ℝ e.symm z)
      intro y
      exact congrArg (fun L : U2 n →L[ℝ] U2 n => L y) hleft
    let D := fderiv ℝ Φ (e.symm z)
    let L : U2 n ≃L[ℝ] U2 n := ContinuousLinearEquiv.ofBijective D
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
    exact (e.contDiffAt_symm (f₀' := L) hzt hFd.hasFDerivAt hF).contDiffWithinAt
  · intro y hy
    rw [hside y (hc_source hy).2]
    change ρ y < 0 ↔ Φ y i < 0
    rw [hΦ_coord]
lemma Q1 {U V : Set (U2 n)} {x : U2 n}
    {ρ : U2 n → ℝ} (hV : IsOpen V) (hxV : x ∈ V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hρx : ρ x = 0) (hL : fderiv ℝ ρ x ≠ 0)
    (hside : ∀ y ∈ V, y ∈ U ↔ ρ y < 0) :
    ∃ (e : OpenPartialHomeomorph (U2 n) (U2 n)) (i : Fin n) (r : ℝ),
      x ∈ e.source ∧ 0 < r ∧ e x i = 0 ∧ ContDiffAt ℝ 1 e x ∧
      Metric.closedBall (e x) r ⊆ e.target ∧
      ContDiffOn ℝ 1 e.symm (Metric.closedBall (e x) r) ∧
      (∀ y ∈ e.source ∩ V, y ∈ closure U → e y i ≤ 0) ∧
      (∀ z ∈ Metric.closedBall (e x) r, z i ≤ 0 → e.symm z ∈ closure U) := by
  obtain ⟨e, i, hxe, hzero, he, he', _, hneg⟩ :=
    Hk hV hxV hρ hρx hL hside
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hxe))
  have hrsub : Metric.closedBall (e x) (R / 2) ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRsub
  refine ⟨e, i, R / 2, hxe, half_pos hR, hzero,
    (he.contDiffAt (e.open_source.mem_nhds hxe)).of_le (by simp), hrsub,
    (he'.mono hrsub).of_le (by simp), ?_, ?_⟩
  · intro y hy hycl
    have hcl : y ∈ closure (e.source ∩ U) := e.open_source.inter_closure ⟨hy.1, hycl⟩
    have hcont : ContinuousWithinAt (fun q => e q i) e.source y :=
      (continuous_apply i).continuousAt.comp_continuousWithinAt (he.continuousOn y hy.1)
    exact (hcont.mono inter_subset_left).closure_le hcl continuousWithinAt_const
      (fun q hq => ((hneg q hq.1).mp hq.2).le)
  · intro z hz hzi
    let v : U2 n := Pi.single i 1
    have hpath : Continuous (fun t : ℝ => z - t • v) := by fun_prop
    have htend : Tendsto (fun t : ℝ => z - t • v) (𝓝[>] 0) (𝓝 z) := by
      simpa [ContinuousWithinAt] using (hpath.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    apply mem_closure_of_tendsto ((e.continuousAt_symm (hrsub hz)).tendsto.comp htend)
    filter_upwards [htend.eventually (e.open_target.mem_nhds (hrsub hz)), self_mem_nhdsWithin]
      with t ht htpos
    apply (hneg _ (e.map_target ht)).mpr
    rw [e.right_inv ht]
    simpa [v] using sub_neg.mpr (hzi.trans_lt htpos)
lemma Dx {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} (hs : IsOpen s)
    {U : Set (U2 n)} {a b : ℝ} (hU : IsOpen U) (hB : U5 U)
    {f : P × (U2 n × ℝ) → E} (hf : ContDiffOn ℝ 1 f (s ×ˢ B9 U a b)) :
    LocallyLipschitzOn (s ×ˢ B9 U a b) f := by
  rintro ⟨p, x, t⟩ ⟨hp, hx, ht⟩
  obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hp)
  let P₀ := Metric.closedBall p (R₀ / 2)
  have hP₀ : P₀ ⊆ s := (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀s
  have hP₀N : P₀ ∈ 𝓝 p := Metric.closedBall_mem_nhds _ (half_pos hR₀)
  have hp₀ : p ∈ P₀ := mem_of_mem_nhds hP₀N
  by_cases hxU : x ∈ U
  · obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let C := P₀ ×ˢ (Metric.ball x R ×ˢ Icc a b)
    have hC : C ⊆ s ×ˢ B9 U a b := Set.prod_mono hP₀ (Set.prod_mono (hRU.trans subset_closure) Subset.rfl)
    have hconv : Convex ℝ C := (convex_closedBall _ _).prod ((convex_ball _ _).prod (convex_Icc _ _))
    obtain ⟨K, W, hW, hLip⟩ := ((hf.mono hC).locallyLipschitzOn hconv)
      (x := (p, x, t)) ⟨hp₀, Metric.mem_ball_self hR, ht⟩
    let O := P₀ ×ˢ (Metric.ball x R ×ˢ (univ : Set ℝ))
    have hn : O ∈ 𝓝 (p, x, t) := prod_mem_nhds hP₀N
      (prod_mem_nhds (Metric.ball_mem_nhds _ hR) univ_mem)
    have hC' : (s ×ˢ B9 U a b) ∩ O = C := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1, hz.2.2.1, hz.1.2.2⟩, fun hz => ⟨hC hz, hz.1, hz.2.1, mem_univ _⟩⟩
    exact ⟨K, W, by rwa [← hC', ← nhdsWithin_restrict' _ hn] at hW, hLip⟩
  have hxf : x ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨hx, hxU⟩
  obtain ⟨V, ρ, hV, hxV, hρ, hρx, hL, hside⟩ := hB x hxf
  obtain ⟨e, i, r, hxe, hr, _, hcd, _, hcdinv, hforward, hback⟩ :=
    Q1 hV hxV hρ hρx hL hside
  let C := P₀ ×ˢ ((Metric.closedBall (e x) r ∩ {y | y i ≤ 0}) ×ˢ Icc a b)
  let forward (z : P × (U2 n × ℝ)) : P × (U2 n × ℝ) := (z.1, e z.2.1, z.2.2)
  let backward (z : P × (U2 n × ℝ)) : P × (U2 n × ℝ) := (z.1, e.symm z.2.1, z.2.2)
  have hmaps : MapsTo backward C (s ×ˢ B9 U a b) := fun z hz =>
    ⟨hP₀ hz.1, hback z.2.1 hz.2.1.1 hz.2.1.2, hz.2.2⟩
  have hcb : ContDiffOn ℝ 1 backward C := contDiffOn_fst.prodMk
    ((hcdinv.comp (contDiffOn_fst.comp contDiffOn_snd (fun _ _ => mem_univ _))
      (fun _ hz => hz.2.1.1)).prodMk (contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)))
  have hconv : Convex ℝ C := (convex_closedBall _ _).prod (((convex_closedBall _ _).inter
    (convex_halfSpace_le
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toLinearMap.isLinear 0)).prod
    (convex_Icc _ _))
  have hcomp : IsCompact C := (isCompact_closedBall _ _).prod
    (((isCompact_closedBall _ _).inter_right (isClosed_le (continuous_apply i) continuous_const)).prod isCompact_Icc)
  obtain ⟨M, hM⟩ := (hf.comp hcb hmaps).exists_lipschitzOnWith one_ne_zero hconv hcomp
  have hcdf : ContDiffAt ℝ 1 forward (p, x, t) := contDiffAt_fst.prodMk
    ((hcd.comp (p, x, t) (contDiffAt_fst.comp (p, x, t) contDiffAt_snd)).prodMk
      (contDiffAt_snd.comp (p, x, t) contDiffAt_snd))
  obtain ⟨K, W, hW, hK⟩ := hcdf.exists_lipschitzOnWith
  let O := P₀ ×ˢ ((e.source ∩ V) ×ˢ (univ : Set ℝ))
  let N := (s ×ˢ B9 U a b) ∩ (W ∩ (O ∩ forward ⁻¹' (univ ×ˢ (Metric.ball (e x) r ×ˢ univ))))
  have hO : O ∈ 𝓝 (p, x, t) := prod_mem_nhds hP₀N
    (((e.open_source.inter hV).prod isOpen_univ).mem_nhds ⟨⟨hxe, hxV⟩, mem_univ _⟩)
  have hball : forward ⁻¹' (univ ×ˢ (Metric.ball (e x) r ×ˢ univ)) ∈ 𝓝 (p, x, t) :=
    hcdf.continuousAt.preimage_mem_nhds
      ((isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, Metric.mem_ball_self hr, mem_univ _⟩)
  have hN : N ∈ 𝓝[s ×ˢ B9 U a b] (p, x, t) := inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (inter_mem hW (inter_mem hO hball)))
  have hforwardN : MapsTo forward N C := fun z hz =>
    ⟨hz.2.2.1.1, ⟨Metric.ball_subset_closedBall hz.2.2.2.2.1,
      hforward z.2.1 hz.2.2.1.2.1 hz.1.2.1⟩, hz.1.2.2⟩
  have hEq : EqOn ((f ∘ backward) ∘ forward) f N := fun z hz => by
    change f (z.1, e.symm (e z.2.1), z.2.2) = f z
    rw [e.left_inv hz.2.2.1.2.1.1]
  refine ⟨M * K, N, hN, ?_⟩
  intro z hz w hw
  rw [← hEq hz, ← hEq hw]
  exact (hM.comp (hK.mono (fun _ h => h.2.1)) hforwardN) hz hw
lemma Nt {U : Set (U2 n)} {a b : ℝ}
    (hU : IsOpen U) (hB : U5 U) {f : U3 n}
    (hf : ContDiffOn ℝ 1 f (B9 U a b)) : LocallyLipschitzOn (B9 U a b) f := by
  let i (z : U2 n × ℝ) : ℝ × (U2 n × ℝ) := (0, z)
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hmap : MapsTo i (B9 U a b) (univ ×ˢ B9 U a b) := fun _ hz => ⟨mem_univ _, hz⟩
  have hL := Dx (s := (univ : Set ℝ)) isOpen_univ hU hB
    (hf.comp contDiffOn_snd (fun _ hz => hz.2))
  intro z hz
  obtain ⟨K, W, hW, hLip⟩ := hL (hmap hz)
  have ht := hi.continuousWithinAt.tendsto_nhdsWithin (x := z) hmap
  refine ⟨K, i ⁻¹' W, ht hW, ?_⟩
  intro x hx y hy
  simpa [i, Prod.edist_eq] using hLip hx hy
lemma Bd.Pv {U : Set (U2 n)} {a b : ℝ} {f : U3 n}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hB : U5 U)
    (hf : ContDiffOn ℝ 1 f (B9 U a b)) : Bd U a b f :=
  Bd.Qs hUb (Nt hU hB hf)
section
open Function
open scoped NNReal
lemma Ms {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {V : E → E} {L : ℝ≥0} (hV : ContDiff ℝ ∞ V) (hLip : LipschitzWith L V) (hL : L < 1) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x + V x) ∧ ContDiff ℝ ∞ (e.symm : E → E) := by
  let idE := ContinuousLinearEquiv.refl ℝ E
  have happ : ApproximatesLinearOn (fun x => x + V x) (idE : E →L[ℝ] E) univ L := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ]
    convert hLip using 1
    ext x
    simp [idE]
  let e := happ.toHomeomorph (fun x => x + V x) (Or.inr (by simpa [idE] using hL))
  have he : ∀ x, e x = x + V x := fun _ => rfl
  have hinj (x : E) : Injective (fderiv ℝ (fun y => y + V y) x) := by
    have hnorm := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)
    have hd := hV.differentiable (by simp) x
    change Injective (fderiv ℝ (id + V) x)
    rw [fderiv_add differentiableAt_id hd, fderiv_id]
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have h : fderiv ℝ V x v = -v := eq_neg_of_add_eq_zero_right hv
    have hn : ‖v‖ ≤ (L : ℝ) * ‖v‖ := by
      calc
        ‖v‖ = ‖fderiv ℝ V x v‖ := by rw [h, norm_neg]
        _ ≤ ‖fderiv ℝ V x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    have hL' : (L : ℝ) < 1 := hL
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  let D (x : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (fun y => y + V y) x)
      (LinearMap.ker_eq_bot.mpr (hinj x))
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (hinj x)))
  have hc : ContDiff ℝ ∞ (e : E → E) := contDiff_id.add hV
  refine ⟨e, he, e.contDiff_symm (f₀' := D) (fun x => ?_) hc⟩
  exact (hc.differentiable (by simp) x).hasFDerivAt
section
variable {E : Type*} [NormedAddCommGroup E]
def Gt (e : OpenPartialHomeomorph E E) (k : E → E) (y : E) : E := by
  classical
  exact if y ∈ e.target then e (k (e.symm y)) else y
lemma Fm (e : OpenPartialHomeomorph E E) (k : E → E) {y : E}
    (hy : y ∈ e.target) : Gt e k y = e (k (e.symm y)) := by
  simp [Gt, hy]
lemma Lx (e : OpenPartialHomeomorph E E) (k : E → E) {y : E}
    (hy : y ∉ e.target) : Gt e k y = y := by
  simp [Gt, hy]
variable [NormedSpace ℝ E]
lemma Qz (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    (k : E ≃ₜ E) (hkDiff : ContDiff ℝ ∞ (k : E → E))
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ e.source)
    (hk : ∀ x ∉ K, k x = x) :
    MapsTo k e.source e.source ∧ ContDiff ℝ ∞ (Gt e k) ∧
      (∀ y ∉ e '' K, Gt e k y = y) := by
  have hkin : MapsTo k K K := by
    intro x hx
    by_contra h
    have hky : k (k x) = k x := hk _ h
    exact h ((k.injective hky).symm ▸ hx)
  have hsrc : MapsTo k e.source e.source := by
    intro x hx
    by_cases hb : x ∈ K
    · exact hsub (hkin hb)
    · rw [hk x hb]
      exact hx
  have hKc : IsClosed (e '' K) :=
    (hK.image_of_continuousOn (he.continuousOn.mono hsub)).isClosed
  have hfix (y : E) (hy : y ∉ e '' K) : Gt e k y = y := by
    by_cases ht : y ∈ e.target
    · rw [Fm e k ht]
      have hn : e.symm y ∉ K := fun h => hy ⟨e.symm y, h, e.right_inv ht⟩
      rw [hk _ hn, e.right_inv ht]
    · exact Lx e k ht
  refine ⟨hsrc, contDiff_iff_contDiffAt.mpr ?_, hfix⟩
  intro y
  by_cases ht : y ∈ e.target
  · have h1 := he'.contDiffAt (e.open_target.mem_nhds ht)
    have h3 := he.contDiffAt (e.open_source.mem_nhds (hsrc (e.map_target ht)))
    apply (h3.comp y (hkDiff.contDiffAt.comp y h1)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact Fm e k hz
  · have hy : y ∉ e '' K := by
      rintro ⟨x, hx, rfl⟩
      exact ht (e.map_source (hsub hx))
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
    exact hfix z hz
lemma Os (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    (k : E ≃ₜ E) (hkDiff : ContDiff ℝ ∞ (k : E → E))
    (hkInv : ContDiff ℝ ∞ (k.symm : E → E))
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ e.source)
    (hk : ∀ x ∉ K, k x = x) :
    ∃ D : E ≃ₜ E, ContDiff ℝ ∞ (D : E → E) ∧ ContDiff ℝ ∞ (D.symm : E → E) ∧
      (∀ x ∈ e.source, D (e x) = e (k x)) ∧ (∀ y ∉ e '' K, D y = y) := by
  have hk' (x : E) (hx : x ∉ K) : k.symm x = x := by
    nth_rw 1 [← hk x hx]
    exact k.symm_apply_apply x
  obtain ⟨hs, hg, hfix⟩ := Qz e he he' k hkDiff hK hsub hk
  obtain ⟨hs', hg', _⟩ := Qz e he he' k.symm hkInv hK hsub hk'
  have left (y : E) : Gt e k.symm (Gt e k y) = y := by
    by_cases ht : y ∈ e.target
    · have hsy := e.map_target ht
      rw [Fm e k ht, Fm e k.symm (e.map_source (hs hsy)),
        e.left_inv (hs hsy), k.symm_apply_apply, e.right_inv ht]
    · rw [Lx e k ht, Lx e k.symm ht]
  have right (y : E) : Gt e k (Gt e k.symm y) = y := by
    by_cases ht : y ∈ e.target
    · have hsy := e.map_target ht
      rw [Fm e k.symm ht, Fm e k (e.map_source (hs' hsy)),
        e.left_inv (hs' hsy), k.apply_symm_apply, e.right_inv ht]
    · rw [Lx e k.symm ht, Lx e k ht]
  let D : E ≃ₜ E :=
    { toFun := Gt e k
      invFun := Gt e k.symm
      left_inv := left
      right_inv := right
      continuous_toFun := hg.continuous
      continuous_invFun := hg'.continuous }
  refine ⟨D, hg, hg', fun x hx => ?_, hfix⟩
  change Gt e k (e x) = e (k x)
  rw [Fm e k (e.map_source hx), e.left_inv hx]
end
def A2 (i : Fin n) (p : U2 n) : U2 n :=
  p - p i • Pi.single i 1
lemma Nx (i : Fin n) (p : U2 n) :
    A2 i p i = 0 := by
  simp [A2]
lemma Ks (i : Fin n) (x : U2 n) {r : ℝ} (hr : 0 < r) :
    ∃ (ε : ℝ) (k : (U2 n × U2 n) ≃ₜ (U2 n × U2 n)),
      0 < ε ∧ ContDiff ℝ ∞ (k : U2 n × U2 n → U2 n × U2 n) ∧
      ContDiff ℝ ∞ (k.symm : U2 n × U2 n → U2 n × U2 n) ∧
      (∀ p y, (k (p, y)).1 = p) ∧ (∀ p y, (k (p, y)).2 i = y i) ∧
      (∀ y, k (0, y) = (0, y)) ∧
      (∀ p y, p ∈ Metric.closedBall 0 1 → y ∈ Metric.closedBall x (r / 2) →
        k (p, y) = (p, y + ε • A2 i p)) ∧
      (∀ z ∉ Metric.closedBall 0 2 ×ˢ Metric.closedBall x r, k z = z) := by
  let : Nonempty (Fin n) := ⟨i⟩
  let χ : ContDiffBump (0 : U2 n) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let V (p : U2 n × U2 n) : U2 n × U2 n :=
    (0, (χ p.1 * ψ p.2) • A2 i p.1)
  have htang : ContDiff ℝ ∞ (A2 i) :=
    contDiff_id.sub (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff).smul
      contDiff_const)
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.prodMk
      (((χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)).smul
        (htang.comp contDiff_fst))
  let K := Metric.closedBall (0 : U2 n) 2 ×ˢ Metric.closedBall x r
  have hzero (z : U2 n × U2 n) (hz : z ∉ K) : V z = 0 := by
    by_cases hp : z.1 ∈ Metric.closedBall (0 : U2 n) 2
    · have hy : z.2 ∉ Metric.closedBall x r := fun h => hz ⟨hp, h⟩
      have hb : ψ z.2 = 0 := ψ.zero_of_le_dist (by
        exact le_of_not_ge hy)
      simp [V, hb]
    · have hb : χ z.1 = 0 := χ.zero_of_le_dist (by
        exact le_of_not_ge hp)
      simp [V, hb]
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsupp : HasCompactSupport V := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun z hz => by
      by_contra h
      exact hz (hzero z h)) hK.isClosed
  obtain ⟨L, hL⟩ := hV.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have hsmall : {ε : ℝ | ‖ε‖₊ * L < 1} ∈ 𝓝 (0 : ℝ) :=
    (continuous_nnnorm.mul_const L).continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεL : ‖ε‖₊ * L < 1 := hsub (show ε ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact half_lt_self hδ)
  obtain ⟨k, hk, hkinv⟩ :=
    Ms (V := fun z => ε • V z) (hV.const_smul ε)
      ((lipschitzWith_smul ε).comp hL) hεL
  refine ⟨ε, k, hε, ?_, hkinv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (k : U2 n × U2 n → U2 n × U2 n) = _ from funext hk]
    exact contDiff_id.add (hV.const_smul ε)
  · intro p y
    simp [hk, V]
  · intro p y
    simp [hk, V, Nx]
  · intro y
    simp [hk, V, A2]
  · intro p y hp hy
    simp [hk, V, χ.one_of_mem_closedBall hp, ψ.one_of_mem_closedBall hy]
  · intro z hz
    simp [hk, hzero z hz]
lemma Ji {U : Set (U2 n)} {x : U2 n}
    (e : OpenPartialHomeomorph (U2 n) (U2 n)) (i : Fin n)
    (hx : x ∈ e.source) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target)
    (hside : ∀ y ∈ e.source, y ∈ U ↔ e y i < 0) :
    ∃ (r ε : ℝ) (D : (U2 n × U2 n) ≃ₜ (U2 n × U2 n)),
      0 < r ∧ 0 < ε ∧ ContDiff ℝ ∞ (D : U2 n × U2 n → U2 n × U2 n) ∧
      ContDiff ℝ ∞ (D.symm : U2 n × U2 n → U2 n × U2 n) ∧
      (∀ p y, (D (p, y)).1 = p) ∧ (∀ y, D (0, y) = (0, y)) ∧
      (∀ p y, (D (p, y)).2 ∈ U ↔ y ∈ U) ∧
      (∀ p y, y ∈ e.source → (D (p, y)).2 ∈ e.source) ∧
      (∀ p y, p ∈ Metric.closedBall 0 1 → y ∈ e.source →
        e y ∈ Metric.closedBall (e x) (r / 2) →
        e (D (p, y)).2 = e y + ε • A2 i p) := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hball : Metric.closedBall (e x) r ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub
  obtain ⟨ε, k, hε, hk, hk', hk₁, hkN, hk0, hkTrans, hkFix⟩ :=
    Ks i (e x) hr
  let E := (OpenPartialHomeomorph.refl (U2 n)).prod e.symm
  let K := Metric.closedBall (0 : U2 n) 2 ×ˢ Metric.closedBall (e x) r
  have hKS : K ⊆ E.source := fun _ hz => ⟨mem_univ _, hball hz.2⟩
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hE : ContDiffOn ℝ ∞ E E.source := contDiffOn_fst.prodMk
    (he'.comp contDiffOn_snd (fun _ hz => hz.2))
  have hE' : ContDiffOn ℝ ∞ E.symm E.target := contDiffOn_fst.prodMk
    (he.comp contDiffOn_snd (fun _ hz => hz.2))
  obtain ⟨D, hD, hD', hDE, hfix⟩ := Os E hE hE' k hk hk' hK hKS hkFix
  have hc (p y) (hy : y ∈ e.source) : D (p, y) = (p, e.symm (k (p, e y)).2) := by
    have H := hDE (p, e y) (show (p, e y) ∈ E.source from ⟨mem_univ _, e.map_source hy⟩)
    change D (p, e.symm (e y)) = ((k (p, e y)).1, e.symm (k (p, e y)).2) at H
    simpa only [e.left_inv hy, hk₁] using H
  have ht (p y) (hy : y ∈ e.source) : (k (p, e y)).2 ∈ e.target := by
    by_cases hkMem : k (p, e y) ∈ K
    · exact hball hkMem.2
    · have h := k.injective (hkFix (k (p, e y)) hkMem)
      rw [h]
      exact e.map_source hy
  have hout (p y) (hy : y ∉ e.source) : D (p, y) = (p, y) :=
    hfix (p, y) (by
      rintro ⟨q, hq, heq⟩
      have h : e.symm q.2 = y := congrArg Prod.snd heq
      exact hy (h ▸ e.map_target (hball hq.2)))
  have hsrc (p y) (hy : y ∈ e.source) : (D (p, y)).2 ∈ e.source := by
    rw [hc p y hy]
    exact e.map_target (ht p y hy)
  have hcoord (p y) (hy : y ∈ e.source) : e (D (p, y)).2 = (k (p, e y)).2 := by
    rw [hc p y hy]
    exact e.right_inv (ht p y hy)
  refine ⟨r, ε, D, hr, hε, hD, hD', ?_, ?_, ?_, hsrc, ?_⟩
  · intro p y
    by_cases hy : y ∈ e.source
    · rw [hc p y hy]
    · rw [hout p y hy]
  · intro y
    by_cases hy : y ∈ e.source
    · rw [hc 0 y hy, hk0, e.left_inv hy]
    · exact hout 0 y hy
  · intro p y
    by_cases hy : y ∈ e.source
    · rw [hside _ (hsrc p y hy), hside y hy, hcoord p y hy, hkN]
    · rw [hout p y hy]
  · intro p y hp hy hb
    rw [hcoord p y hy, hkTrans p (e y) hp hb]
end
abbrev Bt (i : Fin n) : U2 n := Pi.single i 1
def Ff (S : Set (U2 n)) (i : Fin n) (f : U3 n) :
    U3 n :=
  fun z => fderivWithin ℝ (fun x => f (x, z.2)) S z.1 (Bt i)
def Af (S : Set (U2 n)) (I : Set ℝ) : ℕ → U3 n → Prop
  | 0, f => ContinuousOn f (S ×ˢ I)
  | k + 1, f => ContinuousOn f (S ×ˢ I) ∧
      (∀ t ∈ I, DifferentiableOn ℝ (fun x => f (x, t)) S) ∧
      ∀ i, Af S I k (Ff S i f)
namespace Af
variable {S : Set (U2 n)} {I : Set ℝ} {k : ℕ} {f g : U3 n}
lemma continuousOn (hf : Af S I k f) : ContinuousOn f (S ×ˢ I) := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1
lemma coord (hf : Af S I (k + 1) f) (i : Fin n) :
    Af S I k (Ff S i f) := hf.2.2 i
lemma of_le {l : ℕ} (hf : Af S I k f) (hl : l ≤ k) :
    Af S I l f := by
  induction k generalizing f l with
  | zero => simpa only [Nat.eq_zero_of_le_zero hl] using hf
  | succ k ih =>
    cases l with
    | zero => exact hf.continuousOn
    | succ l =>
      exact ⟨hf.continuousOn, hf.2.1, fun i => ih (hf.coord i) (Nat.le_of_succ_le_succ hl)⟩
lemma congr (hf : Af S I k f) (h : EqOn f g (S ×ˢ I)) :
    Af S I k g := by
  induction k generalizing f g with
  | zero => exact hf.continuousOn.congr h.symm
  | succ k ih =>
    have hs (t : ℝ) (ht : t ∈ I) : EqOn (fun x => f (x, t)) (fun x => g (x, t)) S :=
      fun x hx => h ⟨hx, ht⟩
    refine ⟨hf.continuousOn.congr h.symm, fun t ht => (hf.2.1 t ht).congr (hs t ht).symm, ?_⟩
    intro i
    apply ih (hf.coord i)
    intro z hz
    unfold Ff
    rw [fderivWithin_congr' (hs z.2 hz.2) hz.1]
lemma Bu (hS : UniqueDiffOn ℝ S)
    {D : U2 n × ℝ → U2 n →L[ℝ] ℝ}
    (hf : ContinuousOn f (S ×ˢ I))
    (hD : ∀ i, Af S I k (fun z => D z (Bt i)))
    (hd : ∀ z ∈ S ×ˢ I, HasFDerivWithinAt (fun x => f (x, z.2)) (D z) S z.1) :
    Af S I (k + 1) f := by
  refine ⟨hf, fun t ht x hx => (hd (x, t) ⟨hx, ht⟩).differentiableWithinAt, ?_⟩
  intro i
  apply (hD i).congr
  intro z hz
  rw [Ff, (hd z hz).fderivWithin (hS z.1 hz.1)]
lemma add (hS : UniqueDiffOn ℝ S) (hf : Af S I k f)
    (hg : Af S I k g) : Af S I k (fun z => f z + g z) := by
  induction k generalizing f g with
  | zero => exact hf.continuousOn.add hg.continuousOn
  | succ k ih =>
    exact Bu hS (hf.continuousOn.add hg.continuousOn)
      (fun i => ih (hf.coord i) (hg.coord i))
      (D := fun z => fderivWithin ℝ (fun x => f (x, z.2)) S z.1 +
        fderivWithin ℝ (fun x => g (x, z.2)) S z.1)
      (fun z hz => ((hf.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt).add
        ((hg.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt))
lemma sub (hS : UniqueDiffOn ℝ S) (hf : Af S I k f)
    (hg : Af S I k g) : Af S I k (fun z => f z - g z) := by
  induction k generalizing f g with
  | zero => exact hf.continuousOn.sub hg.continuousOn
  | succ k ih =>
    exact Bu hS (hf.continuousOn.sub hg.continuousOn)
      (fun i => ih (hf.coord i) (hg.coord i))
      (D := fun z => fderivWithin ℝ (fun x => f (x, z.2)) S z.1 -
        fderivWithin ℝ (fun x => g (x, z.2)) S z.1)
      (fun z hz => ((hf.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt).sub
        ((hg.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt))
lemma neg (hS : UniqueDiffOn ℝ S) (hf : Af S I k f) :
    Af S I k (fun z => -f z) := by
  induction k generalizing f with
  | zero => exact hf.continuousOn.neg
  | succ k ih =>
    exact Bu hS hf.continuousOn.neg
      (fun i => ih (hf.coord i))
      (D := fun z => -fderivWithin ℝ (fun x => f (x, z.2)) S z.1)
      (fun z hz => (hf.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt.neg)
lemma mul (hS : UniqueDiffOn ℝ S) (hf : Af S I k f)
    (hg : Af S I k g) : Af S I k (fun z => f z * g z) := by
  induction k generalizing f g with
  | zero => exact hf.continuousOn.mul hg.continuousOn
  | succ k ih =>
    refine Bu hS (hf.continuousOn.mul hg.continuousOn) ?_
      (D := fun z => f z • fderivWithin ℝ (fun x => g (x, z.2)) S z.1 +
        g z • fderivWithin ℝ (fun x => f (x, z.2)) S z.1) ?_
    · intro i
      exact (ih (hf.of_le (Nat.le_succ k)) (hg.coord i)).add hS
        (ih (hg.of_le (Nat.le_succ k)) (hf.coord i))
    · intro z hz
      exact ((hf.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt).mul
        ((hg.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt)
lemma inv (hS : UniqueDiffOn ℝ S) (hf : Af S I k f)
    (h₀ : ∀ z ∈ S ×ˢ I, f z ≠ 0) : Af S I k (fun z => (f z)⁻¹) := by
  induction k with
  | zero => exact hf.continuousOn.inv₀ h₀
  | succ k ih =>
    have hInv := ih (hf.of_le (Nat.le_succ k))
    refine Bu hS (hf.continuousOn.inv₀ h₀) ?_
      (D := fun z => (-(f z ^ 2)⁻¹) • fderivWithin ℝ (fun x => f (x, z.2)) S z.1) ?_
    · intro i
      simpa only [pow_two, mul_inv, smul_apply, smul_eq_mul, Ff] using
        ((hInv.mul hS hInv).neg hS).mul hS (hf.coord i)
    · intro z hz
      exact (hasDerivAt_inv (h₀ z hz)).comp_hasFDerivWithinAt z.1
        (hf.2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt
lemma const (hS : UniqueDiffOn ℝ S) (c : ℝ) :
    Af S I k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact Bu hS continuousOn_const
      (fun _ => ih 0) (D := 0) (fun z _ => hasFDerivWithinAt_const c z.1 S)
lemma sum {ι : Type*} {s : Finset ι} {f : ι → U3 n}
    (hS : UniqueDiffOn ℝ S) (h : ∀ i ∈ s, Af S I k (f i)) :
    Af S I k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (const (I := I) (k := k) hS 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hS
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma Pv (hS : UniqueDiffOn ℝ S) (hQ : UniqueDiffOn ℝ (S ×ˢ I))
    (hf : ContDiffOn ℝ (k : ℕ∞ω) f (S ×ˢ I)) : Af S I k f := by
  induction k generalizing f with
  | zero => exact hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ] at hf
    refine Bu hS hf.continuousOn
      (D := fun z => (fderivWithin ℝ f (S ×ˢ I) z).comp (ContinuousLinearMap.inl ℝ (U2 n) ℝ))
      ?_ ?_
    · intro i
      apply ih
      change ContDiffOn ℝ (k : ℕ∞ω)
        (fun z => fderivWithin ℝ f (S ×ˢ I) z (Bt i, 0)) (S ×ˢ I)
      exact (hf.fderivWithin hQ le_rfl).clm_apply contDiffOn_const
    · intro z hz
      have H : HasFDerivAt (fun x : U2 n => (x, z.2)) (ContinuousLinearMap.inl ℝ (U2 n) ℝ)
          z.1 := by
        refine ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)).congr_fderiv ?_
        ext v <;> rfl
      have hm : MapsTo (fun x : U2 n => (x, z.2)) S (S ×ˢ I) := fun x hx => ⟨hx, hz.2⟩
      exact (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp z.1
        H.hasFDerivWithinAt hm
end Af
namespace Am
variable {U : Set (U2 n)} {a b : ℝ} {u : Am n}
variable {I : Set ℝ} {k : ℕ}
lemma Aq.R8 (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b) (i : Fin n) :
    EqOn (Ff (closure U) i u.value) (fun z => u.gradient z (Bt i))
      (closure U ×ˢ I) := by
  intro z hz
  exact congrArg (fun L : U2 n →L[ℝ] ℝ => L (Bt i))
    ((hu.dx z ⟨hz.1, hI hz.2⟩).fderivWithin (hD z.1 hz.1))
lemma Aq.Gy (hu : u.Aq U a b)
    {z : U2 n × ℝ} (hz : z ∈ closure U ×ˢ Icc a b) (i : Fin n) :
    HasFDerivWithinAt (fun x => u.gradient (x, z.2) (Bt i))
      ((ContinuousLinearMap.apply ℝ ℝ (Bt i)).comp (u.hessian z)) (closure U) z.1 :=
  (ContinuousLinearMap.apply ℝ ℝ (Bt i)).hasFDerivAt.comp_hasFDerivWithinAt z.1
    (hu.dxx z hz)
lemma Aq.Ni (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b) (i j : Fin n) :
    EqOn
      (Ff (closure U) j (fun z => u.gradient z (Bt i)))
      (fun z => u.hessian z (Bt j) (Bt i)) (closure U ×ˢ I) := by
  intro z hz
  exact congrArg (fun L : U2 n →L[ℝ] ℝ => L (Bt j))
    ((hu.Gy ⟨hz.1, hI hz.2⟩ i).fderivWithin (hD z.1 hz.1))
lemma Aq.I2 (hu : u.Aq U a b)
    (hU : IsOpen U) (hD : UniqueDiffOn ℝ (closure U))
    {z : U2 n × ℝ} (hz : z ∈ closure U ×ˢ Icc a b) (v w : U2 n) :
    u.hessian z v w = u.hessian z w v := by
  let f (x : U2 n) := u.value (x, z.2)
  let g (x : U2 n) := u.gradient (x, z.2)
  have hd (x : U2 n) (hx : x ∈ closure U) :
      HasFDerivWithinAt f (g x) (closure U) x := hu.dx (x, z.2) ⟨hx, hz.2⟩
  have hdg (x : U2 n) (hx : x ∈ closure U) :
      HasFDerivWithinAt g (u.hessian (x, z.2)) (closure U) x := hu.dxx (x, z.2) ⟨hx, hz.2⟩
  have hg : ContDiffOn ℝ 1 g (closure U) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin hD]
    refine ⟨fun x hx => (hdg x hx).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact (hu.hessian_continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hz.2⟩)).congr
      (fun x hx => (hdg x hx).fderivWithin (hD x hx))
  have hf : ContDiffOn ℝ 2 f (closure U) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin hD]
    exact ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp,
      hg.congr (fun x hx => (hd x hx).fderivWithin (hD x hx))⟩
  have hin : z.1 ∈ closure (interior (closure U)) :=
    closure_mono (interior_maximal subset_closure hU) hz.1
  have hs := (hf z.1 hz.1).isSymmSndFDerivWithinAt (by simp) hD hin hz.1 v w
  have hgf : EqOn (fderivWithin ℝ f (closure U)) g (closure U) :=
    fun x hx => (hd x hx).fderivWithin (hD x hx)
  rw [fderivWithin_congr' hgf hz.1, (hdg z.1 hz.1).fderivWithin (hD z.1 hz.1)] at hs
  exact hs
lemma Aq.Ik (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    (hh : ∀ i j : Fin n, Af (closure U) I k
      (fun z => u.hessian z (Bt j) (Bt i))) :
    Af (closure U) I (k + 2) u.value := by
  have hsub : closure U ×ˢ I ⊆ closure U ×ˢ Icc a b := Set.prod_mono Subset.rfl hI
  apply Af.Bu hD (D := u.gradient)
    (hu.value_continuousOn.mono hsub) _ (fun z hz => hu.dx z (hsub hz))
  intro i
  exact Af.Bu hD
    ((hu.gradient_continuousOn.clm_apply continuousOn_const).mono hsub)
    (hh i) (fun z hz => hu.Gy (hsub hz) i)
lemma Aq.Qv (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b) :
    Af (closure U) I 2 u.value := by
  refine hu.Ik hD hI (k := 0) ?_
  intro i j
  have H := (hu.hessian_continuousOn.clm_apply
    (continuousOn_const (c := Bt j))).clm_apply (continuousOn_const (c := Bt i))
  exact H.mono (Set.prod_mono Subset.rfl hI)
lemma Aq.Gc (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    (hf : Af (closure U) I (k + 1) u.value) (i : Fin n) :
    Af (closure U) I k (fun z => u.gradient z (Bt i)) :=
  (hf.coord i).congr (hu.R8 hD hI i)
lemma Aq.Pd (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    (hf : Af (closure U) I (k + 2) u.value) (i j : Fin n) :
    Af (closure U) I k (fun z => u.hessian z (Bt j) (Bt i)) :=
  ((hu.Gc hD hI hf i).coord j).congr (hu.Ni hD hI i j)
lemma Aq.O4 (hu : u.Aq U a b)
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b) {A : U4 n}
    (ha : ∀ i j, Af (closure U) I k (A.a i j))
    (hb : ∀ i, Af (closure U) I k (A.b i))
    (hc : Af (closure U) I k A.c)
    (hf : Af (closure U) I (k + 2) u.value) :
    Af (closure U) I k (u.spatial A) := by
  have hp := Af.sum hD (s := Finset.univ) (fun i _ =>
    Af.sum hD (s := Finset.univ) (fun j _ =>
      (ha i j).mul hD (hu.Pd hD hI hf i j)))
  have hq := Af.sum hD (s := Finset.univ) (fun i _ =>
    (hb i).mul hD (hu.Gc hD hI (hf.of_le (by omega)) i))
  exact ((hp.neg hD).add hD hq).add hD (hc.mul hD (hf.of_le (by omega)))
lemma Aq.Mz (hu : u.Aq U a b)
    (hU : IsOpen U) (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    {A : U4 n} {F : U3 n} (i : Fin n)
    (heq : ∀ z ∈ closure U ×ˢ I, u.time z + u.spatial A z = F z)
    (hA : ∀ z ∈ closure U ×ˢ I, A.a i i z ≠ 0)
    (ha : ∀ l j, Af (closure U) I k (A.a l j))
    (hb : ∀ j, Af (closure U) I k (A.b j))
    (hc : Af (closure U) I k A.c)
    (hF : Af (closure U) I k F)
    (ht : Af (closure U) I k u.time)
    (hv : Af (closure U) I (k + 1) u.value)
    (htan : ∀ j : Fin n, j ≠ i → Af (closure U) I (k + 1)
      (fun z => u.gradient z (Bt j))) :
    Af (closure U) I (k + 2) u.value := by
  classical
  have hmix (l j : Fin n) (h : l ≠ i ∨ j ≠ i) :
      Af (closure U) I k (fun z => u.hessian z (Bt j) (Bt l)) := by
    rcases h with hl | hj
    · exact ((htan l hl).coord j).congr (hu.Ni hD hI l j)
    · apply (((htan j hj).coord l).congr (hu.Ni hD hI j l)).congr
      exact fun z hz => hu.I2 hU hD ⟨hz.1, hI hz.2⟩ _ _
  have hgrad := Af.sum hD (s := Finset.univ)
    (fun j _ => (hb j).mul hD (hu.Gc hD hI hv j))
  have hcross₁ := Af.sum hD (s := Finset.univ.erase i)
    (fun l hl => Af.sum hD (s := Finset.univ)
      (fun j _ => (ha l j).mul hD (hmix l j (Or.inl (Finset.ne_of_mem_erase hl)))))
  have hcross₂ := Af.sum hD (s := Finset.univ.erase i)
    (fun j hj => (ha i j).mul hD (hmix i j (Or.inr (Finset.ne_of_mem_erase hj))))
  have hlower := ((ht.sub hD hF).add hD hgrad).add hD (hc.mul hD (hv.of_le (by omega)))
  have hdiag := ((hlower.sub hD hcross₁).sub hD hcross₂).mul hD ((ha i i).inv hD hA)
  apply hu.Ik hD hI
  intro l j
  by_cases hl : l = i
  · subst l
    by_cases hj : j = i
    · subst j
      apply hdiag.congr
      intro z hz
      simpa only [div_eq_mul_inv] using (u.N6 (hA z hz) (heq z hz)).symm
    · exact hmix i j (Or.inr hj)
  · exact hmix l j (Or.inl hl)
lemma Regular.I2 (hu : u.Regular U a b)
    (hU : IsOpen U) (hD : UniqueDiffOn ℝ (closure U))
    {z : U2 n × ℝ} (hz : z ∈ closure U ×ˢ Icc a b) (v w : U2 n) :
    u.hessian z v w = u.hessian z w v :=
  hu.Ee.I2 hU hD hz v w
end Am
lemma Ha
    {S : Set (U2 n)} {I : Set ℝ} {m : ℕ} {u : ℕ → U3 n}
    (h : ∀ k j, k + j ≤ m → Af S I k (u j)) :
    ∃ W : List (Fin n) → ℕ → U3 n,
      (∀ j, W [] j = u j) ∧
      (∀ l j, l.length + j ≤ m → ContinuousOn (W l j) (S ×ˢ I)) ∧
      ∀ l j, l.length + j < m → ∀ z ∈ S ×ˢ I,
        HasFDerivWithinAt (fun y => W l j (y, z.2))
          (∑ i : Fin n, W (i :: l) j z • ContinuousLinearMap.proj (R := ℝ) i) S z.1 := by
  let W (l : List (Fin n)) (j : ℕ) := l.foldr (Ff S) (u j)
  have hW (l : List (Fin n)) : ∀ k j, k + l.length + j ≤ m → Af S I k (W l j) := by
    induction l with
    | nil =>
      intro k j hk
      exact h k j (by simpa only [List.length_nil, add_zero] using hk)
    | cons i l ih =>
      intro k j hkl
      have H := ih (k + 1) j (by simp only [List.length_cons] at hkl; omega)
      exact H.coord i
  refine ⟨W, fun _ => rfl, fun l j hj => hW l 0 j (by omega), ?_⟩
  intro l j hj z hz
  let L := fderivWithin ℝ (fun y => W l j (y, z.2)) S z.1
  change HasFDerivWithinAt (fun y => W l j (y, z.2))
    (∑ i : Fin n, L (Bt i) • ContinuousLinearMap.proj (R := ℝ) i) S z.1
  rw [Rm]
  exact ((hW l 1 j (by omega)).2.1 z.2 hz.2 z.1 hz.1).hasFDerivWithinAt
def Eg {ι : Type*} (u : ι → Am n)
    (L : List (U4 n × ι)) (z : U2 n × ℝ) : ℝ :=
  (L.map fun p => (u p.2).spatial p.1 z).sum
lemma Md {ι : Type*} {U : Set (U2 n)}
    {a b : ℝ} {I : Set ℝ} {r : ℕ} {u : ι → Am n}
    (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b) {L : List (U4 n × ι)}
    (hA : ∀ p ∈ L, (∀ i j, Af (closure U) I r (p.1.a i j)) ∧
      (∀ i, Af (closure U) I r (p.1.b i)) ∧
      Af (closure U) I r p.1.c)
    (hjet : ∀ p ∈ L, (u p.2).Aq U a b)
    (hu : ∀ p ∈ L, Af (closure U) I (r + 2) (u p.2).value) :
    Af (closure U) I r (Eg u L) := by
  induction L with
  | nil => exact Af.const hD 0
  | cons p L ih =>
    have hdata := hA p (List.mem_cons_self ..)
    exact ((hjet p (List.mem_cons_self ..)).O4 hD hI
      hdata.1 hdata.2.1 hdata.2.2 (hu p (List.mem_cons_self ..))).add hD
      (ih (fun q hq => hA q (List.mem_cons_of_mem _ hq))
        (fun q hq => hjet q (List.mem_cons_of_mem _ hq))
        (fun q hq => hu q (List.mem_cons_of_mem _ hq)))
lemma Ki {ι : Type*} {U : Set (U2 n)}
    {a b : ℝ} {I : Set ℝ} {m : ℕ}
    (hU : IsOpen U) (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    {A : U4 n} {G : ι → U3 n} {u : ι → Am n}
    (weight : ι → ℕ) (C : ι → List (U4 n × ι)) (i : Fin n)
    (hA : ∀ z ∈ closure U ×ˢ I, A.a i i z ≠ 0)
    (ha : ∀ l p, Af (closure U) I m (A.a l p))
    (hb : ∀ l, Af (closure U) I m (A.b l))
    (hc : Af (closure U) I m A.c)
    (hdata : ∀ j, weight j ≤ m → Af (closure U) I (m - weight j) (G j))
    (hcomm : ∀ j, weight j ≤ m → ∀ p ∈ C j, weight p.2 < weight j ∧
      (∀ l q, Af (closure U) I (m - weight j) (p.1.a l q)) ∧
      (∀ l, Af (closure U) I (m - weight j) (p.1.b l)) ∧
      Af (closure U) I (m - weight j) p.1.c)
    (hjet : ∀ j, weight j ≤ m → (u j).Aq U a b)
    (heq : ∀ j, weight j ≤ m → ∀ z ∈ closure U ×ˢ I,
      (u j).time z + (u j).spatial A z = (G j - Eg u (C j)) z)
    (hnext : ∀ r j, 0 < r → r + 2 + weight j ≤ m →
      (∀ q, r + 1 + weight q ≤ m → Af (closure U) I (r + 1) (u q).value) →
      Af (closure U) I r (u j).time ∧
      ∀ l : Fin n, l ≠ i → Af (closure U) I (r + 1)
        (fun z => (u j).gradient z (Bt l))) :
    ∀ k j, k + weight j ≤ m → Af (closure U) I k (u j).value := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk₂ : k ≤ 2
    · intro j hj
      exact ((hjet j (by omega)).Qv hD hI).of_le hk₂
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
    have hprev := ih (r + 1) (by omega)
    suffices H : ∀ d j, weight j = d → r + 2 + d ≤ m →
        Af (closure U) I (r + 2) (u j).value by
      exact fun j hj => H (weight j) j rfl hj
    intro d
    induction d using Nat.strong_induction_on with
    | h d id =>
      intro j hd hj
      have hj' : weight j ≤ m := by omega
      have hr : r ≤ m - weight j := by omega
      have hrm : r ≤ m := hr.trans (Nat.sub_le ..)
      have hp (p : U4 n × ι) (hp : p ∈ C j) : weight p.2 < weight j :=
        (hcomm j hj' p hp).1
      have hC := Md (u := u) hD hI (L := C j)
        (fun p hp => by
          obtain ⟨_, ha', hb', hc'⟩ := hcomm j hj' p hp
          exact ⟨fun l q => (ha' l q).of_le hr, fun l => (hb' l).of_le hr, hc'.of_le hr⟩)
        (fun p hp' => hjet p.2 ((hp p hp').le.trans hj'))
        (fun p hp' => id (weight p.2) (by have := hp p hp'; omega) p.2 rfl
          (by have := hp p hp'; omega))
      obtain ⟨ht, htan⟩ := hnext r j (by omega) (by omega) hprev
      exact (hjet j hj').Mz hU hD hI i
        (heq j hj') hA (fun l p => (ha l p).of_le hrm) (fun l => (hb l).of_le hrm) (hc.of_le hrm)
        (((hdata j hj').of_le hr).sub hD hC) ht (hprev j (by omega)) htan
lemma Hf {ι : Type*} {U : Set (U2 n)}
    {a b : ℝ} {I : Set ℝ} {m : ℕ}
    (hU : IsOpen U) (hD : UniqueDiffOn ℝ (closure U)) (hI : I ⊆ Icc a b)
    {A : U4 n} {G : ι → U3 n} {u : ι → Am n}
    (weight : ι → ℕ) (C : ι → List (U4 n × ι)) (i : Fin n)
    (hA : ∀ z ∈ closure U ×ˢ I, A.a i i z ≠ 0)
    (ha : ∀ l p, Af (closure U) I m (A.a l p))
    (hb : ∀ l, Af (closure U) I m (A.b l))
    (hc : Af (closure U) I m A.c)
    (hdata : ∀ j, weight j ≤ m → Af (closure U) I (m - weight j) (G j))
    (hcomm : ∀ j, weight j ≤ m → ∀ p ∈ C j, weight p.2 < weight j ∧
      (∀ l q, Af (closure U) I (m - weight j) (p.1.a l q)) ∧
      (∀ l, Af (closure U) I (m - weight j) (p.1.b l)) ∧
      Af (closure U) I (m - weight j) p.1.c)
    (hjet : ∀ j, weight j ≤ m → (u j).Aq U a b)
    (heq : ∀ j, weight j ≤ m → ∀ z ∈ closure U ×ˢ I,
      (u j).time z + (u j).spatial A z = (G j - Eg u (C j)) z)
    (hnext : ∀ j, weight j + 1 ≤ m →
      (∃ q, weight q ≤ weight j + 1 ∧ EqOn (u q).value (u j).time (closure U ×ˢ I)) ∧
      ∀ l : Fin n, l ≠ i → ∃ q, weight q ≤ weight j + 1 ∧
        EqOn (u q).value (fun z => (u j).gradient z (Bt l)) (closure U ×ˢ I)) :
    ∀ k j, k + weight j ≤ m → Af (closure U) I k (u j).value := by
  apply Ki hU hD hI weight C i hA ha hb hc hdata hcomm hjet heq
  intro r j _ hj H
  obtain ⟨⟨q, hq, hqEq⟩, htan⟩ := hnext j (by omega)
  refine ⟨((H q (by omega)).of_le (Nat.le_succ r)).congr hqEq, ?_⟩
  intro l hl
  obtain ⟨q, hq, hqEq⟩ := htan l hl
  exact (H q (by omega)).congr hqEq
section
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
end
section
open MeasureTheory
lemma Mu {P E F ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : ι → E →L[ℝ] F) (hinj : ∀ u v, (∀ i, L i u = L i v) → u = v)
    {s : Set P} (hs : IsOpen s) {p : P} (hp : p ∈ s) {f : P → E} {G : P → P →L[ℝ] E}
    (hG : ContinuousOn G s)
    (h : ∀ q ∈ s, ∀ i, HasFDerivAt (fun z => L i (f z)) ((L i).comp (G q)) q) :
    HasFDerivAt f (G p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear : {q | q ∈ s ∧ ‖G q - G p‖ < ε} ∈ 𝓝 p :=
    inter_mem (hs.mem_nhds hp) (by
      have H := (hG p hp).continuousAt (hs.mem_nhds hp)
      exact ((H.sub continuousAt_const).norm).eventually_lt continuousAt_const (by simpa using hε))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  let d := q - p
  let z (t : ℝ) := p + t • d
  have hz (t : ℝ) (ht : t ∈ Icc 0 1) : z t ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm, show z t - p = t • d by simp [z], norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm, d] using hq)
  have hzs : MapsTo z (Icc 0 1) s := fun t ht => (hδs (hz t ht)).1
  have hzt (t : ℝ) : HasDerivAt z d t := by
    simpa [z] using ((hasDerivAt_id t).smul_const d).const_add p
  let D (t : ℝ) := G (z t) d
  have hD : ContinuousOn D (Icc 0 1) :=
    (hG.comp ((show Continuous z from by dsimp [z]; fun_prop).continuousOn) hzs).clm_apply continuousOn_const
  have hDint : IntervalIntegrable D volume 0 1 := hD.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hI : f q - f p = ∫ t in (0 : ℝ)..1, D t := by
    apply hinj
    intro i
    rw [map_sub, ← (L i).intervalIntegral_comp_comm hDint]
    have hv : ∫ t in (0 : ℝ)..1, L i (D t) = L i (f (z 1)) - L i (f (z 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => L i (f (z t)))
        (f' := fun t => L i (D t)) ?_ ?_
      · intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (h (z t) (hzs ht) i).comp_hasDerivAt t (hzt t)
      · exact (L i).continuous.comp_continuousOn hD |>.intervalIntegrable_of_Icc (by norm_num)
    rw [hv]
    simp [z, d, add_sub_cancel]
  have hR : ‖∫ t in (0 : ℝ)..1, D t - G p d‖ ≤ ε * ‖d‖ := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => D t - G p d)
      (C := ε * ‖d‖) (a := 0) (b := 1) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          exact Ioc_subset_Icc_self (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
        change ‖(G (z t) - G p) d‖ ≤ ε * ‖d‖
        exact ((G (z t) - G p).le_opNorm d).trans
          (mul_le_mul_of_nonneg_right (hδs (hz t ht')).2.le (norm_nonneg d)))
    simpa using H
  rw [intervalIntegral.integral_sub hDint (intervalIntegrable_const (c := G p d)),
    intervalIntegral.integral_const, sub_zero, one_smul, ← hI] at hR
  exact hR
end
section
open Function ContinuousLinearMap
section Tc
variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
lemma Oi (D : P × E ≃ₜ P × E)
    (hD : ∀ p x, (D (p, x)).1 = p) (z : P × E) : (D.symm z).1 = z.1 := by
  calc
    (D.symm z).1 = (D ((D.symm z).1, (D.symm z).2)).1 := (hD _ _).symm
    _ = z.1 := congrArg Prod.fst (D.apply_symm_apply z)
def Fy (D : P × E ≃ₜ P × E)
    (hD : ∀ p x, (D (p, x)).1 = p) (p : P) : E ≃ₜ E where
  toFun x := (D (p, x)).2
  invFun x := (D.symm (p, x)).2
  left_inv x := by
    change (D.symm (p, (D (p, x)).2)).2 = x
    rw [show (p, (D (p, x)).2) = D (p, x) from Prod.ext (hD p x).symm rfl,
      D.symm_apply_apply]
  right_inv x := by
    change (D (p, (D.symm (p, x)).2)).2 = x
    rw [show (p, (D.symm (p, x)).2) = D.symm (p, x) from
      Prod.ext (Oi D hD (p, x)).symm rfl, D.apply_symm_apply]
  continuous_toFun := continuous_snd.comp (D.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp
    (D.symm.continuous.comp (continuous_const.prodMk continuous_id))
lemma Cd (D : P × E ≃ₜ P × E)
    (hD : ∀ p x, (D (p, x)).1 = p) {U : Set E}
    (hU : ∀ p x, (D (p, x)).2 ∈ U ↔ x ∈ U) (p : P) :
    (∀ x, (D (p, x)).2 ∈ closure U ↔ x ∈ closure U) ∧
      (∀ x, (D (p, x)).2 ∈ frontier U ↔ x ∈ frontier U) := by
  let e := Fy D hD p
  have he : e ⁻¹' U = U := Set.ext (hU p)
  have hcl : e ⁻¹' closure U = closure U := (e.preimage_closure U).trans (congrArg closure he)
  have hf : e ⁻¹' frontier U = frontier U := (e.preimage_frontier U).trans (congrArg frontier he)
  exact ⟨fun x => Set.ext_iff.mp hcl x, fun x => Set.ext_iff.mp hf x⟩
end Tc
section Rv
variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
def Bl (Φ : P × E → F) (z : P × E) : E →L[ℝ] F :=
  (fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ P E)
lemma Dw {Φ : P × E → F} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Bl Φ) :=
  (hΦ.fderiv_right (by simp)).clm_comp contDiff_const
lemma Cy {Φ : P × E → F} (hΦ : ContDiff ℝ ∞ Φ) (p : P) (x : E) :
    Bl Φ (p, x) = fderiv ℝ (fun y => Φ (p, y)) x := by
  exact (((hΦ.differentiable (by simp) (p, x)).hasFDerivAt).comp x
    (hasFDerivAt_prodMk_right p x)).fderiv.symm
lemma Il {Φ : P × E → F} (hΦ : ContDiff ℝ ∞ Φ) (p : P) (x : E) :
    Bl (Bl Φ) (p, x) =
      fderiv ℝ (fderiv ℝ (fun y => Φ (p, y))) x := by
  rw [Cy (Dw hΦ), show
    (fun y => Bl Φ (p, y)) = _ from funext (Cy hΦ p)]
lemma Pr {φ : E → F} {u : F → G} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u (φ x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w =
      fderiv ℝ (fderiv ℝ u) (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) +
        fderiv ℝ u (φ x) (fderiv ℝ (fderiv ℝ φ) x v w) := by
  have hφd := hφ.differentiableAt (by norm_num)
  have hφ₂ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := (hu₂.hasFDerivAt.comp x hφd.hasFDerivAt).clm_comp hφ₂.hasFDerivAt
  have hEq : fderiv ℝ (u ∘ φ) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ u (φ y)).comp (fderiv ℝ φ y)) := by
    filter_upwards [hφ.eventually (by simp),
      hφd.continuousAt.tendsto.eventually (hu.eventually (by simp))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  rw [(hcomp.congr_of_eventuallyEq hEq).fderiv]
  simp [add_comm]
end Rv
abbrev A7 (i : Fin n) : U2 n := Pi.single i 1
lemma Ky (x : U2 n) : ∑ i, x i • A7 i = x := by
  simpa only [A7, Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr x
section Rw
open ContinuousLinearMap
def Am.G5 (u : Am n) (S : Set (U2 n))
    (φ : U2 n → U2 n) : Am n where
  value z := u.value (φ z.1, z.2)
  gradient z := (u.gradient (φ z.1, z.2)).comp (fderivWithin ℝ φ S z.1)
  hessian z :=
    let J := fderivWithin ℝ φ S z.1
    (compL ℝ (U2 n) (U2 n) ℝ (u.gradient (φ z.1, z.2))).comp
      (fderivWithin ℝ (fderivWithin ℝ φ S) S z.1) +
      ((compL ℝ (U2 n) (U2 n) ℝ).flip J).comp ((u.hessian (φ z.1, z.2)).comp J)
  time z := u.time (φ z.1, z.2)
lemma Am.Aq.G5 {U V : Set (U2 n)} {a b : ℝ}
    {u : Am n} (hu : u.Aq U a b)
    {φ : U2 n → U2 n} (hφ : ContDiffOn ℝ ∞ φ (closure V))
    (hV : UniqueDiffOn ℝ (closure V)) (hmap : MapsTo φ (closure V) (closure U)) :
    (u.G5 (closure V) φ).Aq V a b := by
  let S := closure V
  let J := fderivWithin ℝ φ S
  let H := fderivWithin ℝ J S
  let ψ (z : U2 n × ℝ) := (φ z.1, z.2)
  have hf : MapsTo (Prod.fst : U2 n × ℝ → U2 n) (B9 V a b) S := fun _ hz => hz.1
  have hψ : ContinuousOn ψ (B9 V a b) :=
    (hφ.continuousOn.comp continuousOn_fst hf).prodMk continuousOn_snd
  have hm : MapsTo ψ (B9 V a b) (B9 U a b) := fun z hz => ⟨hmap hz.1, hz.2⟩
  have hJ : ContDiffOn ℝ ∞ J S := hφ.fderivWithin hV (by simp)
  have hH : ContDiffOn ℝ ∞ H S := hJ.fderivWithin hV (by simp)
  have hJc := hJ.continuousOn.comp continuousOn_fst hf
  have hHc := hH.continuousOn.comp continuousOn_fst hf
  have hg := hu.gradient_continuousOn.comp hψ hm
  have hh := hu.hessian_continuousOn.comp hψ hm
  refine ⟨hu.value_continuousOn.comp hψ hm, hg.clm_comp hJc, ?_,
    hu.time_continuousOn.comp hψ hm, ?_, ?_, fun z hz => hu.dt (ψ z) (hm hz)⟩
  · let C := compL ℝ (U2 n) (U2 n) ℝ
    have hg' := C.continuous.comp_continuousOn hg
    have hJ' := C.flip.continuous.comp_continuousOn hJc
    exact (hg'.clm_comp hHc).add (hJ'.clm_comp (hh.clm_comp hJc))
  · intro z hz
    exact (hu.dx (ψ z) (hm hz)).comp z.1
      ((hφ.differentiableOn (by simp) z.1 hz.1).hasFDerivWithinAt) hmap
  · intro z hz
    exact ((hu.dxx (ψ z) (hm hz)).comp z.1
      ((hφ.differentiableOn (by simp) z.1 hz.1).hasFDerivWithinAt) hmap).clm_comp
      ((hJ.differentiableOn (by simp) z.1 hz.1).hasFDerivWithinAt)
end Rw
def C1 (a : Fin n → Fin n → ℝ)
    (J : U2 n →L[ℝ] U2 n) (k l : Fin n) : ℝ :=
  ∑ i, ∑ j, a i j * J (A7 i) k * J (A7 j) l
def Ga (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (J : U2 n →L[ℝ] U2 n) (K : U2 n →L[ℝ] U2 n →L[ℝ] U2 n) : U2 n :=
  (∑ i, b i • J (A7 i)) - ∑ i, ∑ j, a i j • K (A7 j) (A7 i)
lemma Mp (a : Fin n → Fin n → ℝ)
    (J : U2 n →L[ℝ] U2 n) (H : U2 n →L[ℝ] U2 n →L[ℝ] ℝ) :
    (∑ i, ∑ j, a i j * H (J (A7 j)) (J (A7 i))) =
      ∑ k, ∑ l, C1 a J k l * H (A7 l) (A7 k) := by
  have hH (x y : U2 n) :
      H x y = ∑ l, ∑ k, (x l * y k) * H (A7 l) (A7 k) := by
    conv_lhs => rw [← Ky x, ← Ky y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring)
  let f (i j l k : Fin n) :=
    a i j * (J (A7 j) l * J (A7 i) k) * H (A7 l) (A7 k)
  calc
    _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j l k := by
      conv_lhs => arg 2; intro i; arg 2; intro j; rw [hH]
      simp only [Finset.mul_sum, f]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ l, ∑ i, ∑ j, ∑ k, f i j l k := by
      conv_lhs => arg 2; intro i; rw [Finset.sum_comm]
      exact Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ i, ∑ j, f i j l k := by
      apply Finset.sum_congr rfl
      intro l _
      conv_lhs => arg 2; intro i; rw [Finset.sum_comm]
      exact Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j l k := Finset.sum_comm
    _ = _ := by
      simp only [C1, Finset.sum_mul, f]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
lemma Oc (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (J : U2 n →L[ℝ] U2 n) (K : U2 n →L[ℝ] U2 n →L[ℝ] U2 n)
    (G : U2 n →L[ℝ] ℝ) :
    (∑ k, Ga a b J K k * G (A7 k)) =
      (∑ i, b i * G (J (A7 i))) -
        ∑ i, ∑ j, a i j * G (K (A7 j) (A7 i)) := by
  have hG (v : U2 n) : (∑ k, v k * G (A7 k)) = G v := by
    calc
      _ = G (∑ k, v k • A7 k) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := congrArg G (Ky v)
  rw [hG]
  simp only [Ga, map_sub, map_sum, map_smul, smul_eq_mul]
def C6 {P : Type*} (Φ : P × U2 n → U2 n)
    (q : P × (U2 n × ℝ)) : U2 n × ℝ := (Φ (q.1, q.2.1), q.2.2)
lemma Pz {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × U2 n → U2 n} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (C6 Φ) :=
  (hΦ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)
def Aw {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ Ψ : P × U2 n → U2 n) (A : U4 n) (p : P) : U4 n where
  a k l z :=
    let q := C6 Φ (p, z)
    C1 (fun i j => A.a i j q) (Bl Ψ (p, q.1)) k l
  b k z :=
    let q := C6 Φ (p, z)
    Ga (fun i j => A.a i j q) (fun i => A.b i q)
      (Bl Ψ (p, q.1)) (Bl (Bl Ψ) (p, q.1)) k
  c z := A.c (C6 Φ (p, z))
lemma It {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ Ψ : P × U2 n → U2 n) (A : U4 n)
    (hA : ∀ i j, A.a i j = A.a j i) (p : P) (k l : Fin n) :
    (Aw Φ Ψ A p).a k l =
      (Aw Φ Ψ A p).a l k := by
  funext z
  simp only [Aw, C1]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hA j i]
    ring
lemma Eo {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
    {Φ Ψ : P × U2 n → U2 n} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    {S : Set (P × (U2 n × ℝ))} {Q : Set (U2 n × ℝ)}
    (hmap : MapsTo (C6 Φ) S Q) {A : U4 n}
    (ha : ∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (A.a i j) Q)
    (hb : ∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) Q)
    (hc : ContDiffOn ℝ (m : ℕ∞ω) A.c Q) :
    (∀ k l, ContDiffOn ℝ (m : ℕ∞ω)
      (fun q : P × (U2 n × ℝ) => (Aw Φ Ψ A q.1).a k l q.2) S) ∧
    (∀ k, ContDiffOn ℝ (m : ℕ∞ω)
      (fun q : P × (U2 n × ℝ) => (Aw Φ Ψ A q.1).b k q.2) S) ∧
    ContDiffOn ℝ (m : ℕ∞ω)
      (fun q : P × (U2 n × ℝ) => (Aw Φ Ψ A q.1).c q.2) S := by
  let space (q : P × (U2 n × ℝ)) := Φ (q.1, q.2.1)
  have hs : ContDiff ℝ ∞ space :=
    hΦ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hq : ContDiff ℝ (m : ℕ∞ω) (C6 Φ) :=
    (Pz hΦ).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
  have hbase : ContDiff ℝ ∞ (fun q : P × (U2 n × ℝ) => (q.1, space q)) :=
    contDiff_fst.prodMk hs
  let J (q : P × (U2 n × ℝ)) := Bl Ψ (q.1, space q)
  let K (q : P × (U2 n × ℝ)) := Bl (Bl Ψ) (q.1, space q)
  have hJ : ContDiffOn ℝ (m : ℕ∞ω) J S :=
    (((Dw hΨ).comp hbase).of_le
      (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).contDiffOn
  have hK : ContDiffOn ℝ (m : ℕ∞ω) K S :=
    (((Dw (Dw hΨ)).comp hbase).of_le
      (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).contDiffOn
  have ha' i j := (ha i j).comp hq.contDiffOn hmap
  have hb' i := (hb i).comp hq.contDiffOn hmap
  have hJ' i : ContDiffOn ℝ (m : ℕ∞ω) (fun q => J q (A7 i)) S :=
    hJ.clm_apply contDiffOn_const
  have hcoord (k : Fin n) : ContDiff ℝ (m : ℕ∞ω) (fun x : U2 n => x k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff
  refine ⟨?_, ?_, hc.comp hq.contDiffOn hmap⟩
  · intro k l
    change ContDiffOn ℝ _ (fun q => ∑ i, ∑ j, A.a i j (C6 Φ q) *
      J q (A7 i) k * J q (A7 j) l) S
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((ha' i j).mul ((hcoord k).comp_contDiffOn (hJ' i))).mul ((hcoord l).comp_contDiffOn (hJ' j))
  · intro k
    change ContDiffOn ℝ _ (fun q => ((∑ i, A.b i (C6 Φ q) • J q (A7 i)) -
      ∑ i, ∑ j, A.a i j (C6 Φ q) • K q (A7 j) (A7 i)) k) S
    refine (hcoord k).comp_contDiffOn ((ContDiffOn.sum fun i _ => (hb' i).smul (hJ' i)).sub ?_)
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (ha' i j).smul ((hK.clm_apply (g := fun _ => A7 j) contDiffOn_const).clm_apply contDiffOn_const)
lemma Di {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ Ψ : P × U2 n → U2 n} (hΨ : ContDiff ℝ ∞ Ψ)
    (A : U4 n) (p : P) (x : U2 n) (t : ℝ)
    {w : U2 n → ℝ} (hw : ContDiffAt ℝ 2 w x) (hleft : Ψ (p, Φ (p, x)) = x) :
    Ao A t (w ∘ fun y => Ψ (p, y)) (Φ (p, x)) =
      Ao (Aw Φ Ψ A p) t w x := by
  let y := Φ (p, x)
  let ψ (y : U2 n) := Ψ (p, y)
  let a (i j : Fin n) := A.a i j (y, t)
  let b (i : Fin n) := A.b i (y, t)
  let J := Bl Ψ (p, y)
  let K := Bl (Bl Ψ) (p, y)
  let G := fderiv ℝ w x
  let H := fderiv ℝ (fderiv ℝ w) x
  have hψSmooth : ContDiff ℝ ∞ ψ := hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hψ : ContDiffAt ℝ 2 ψ y := hψSmooth.contDiffAt.of_le
    (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) : (2 : ℕ∞ω) ≤ ∞)
  have hw' : ContDiffAt ℝ 2 w (ψ y) := by
    rw [show ψ y = x from hleft]
    exact hw
  have hJ : fderiv ℝ ψ y = J := (Cy hΨ _ _).symm
  have hK : fderiv ℝ (fderiv ℝ ψ) y = K := (Il hΨ _ _).symm
  have hd (i : Fin n) : dx i (w ∘ ψ) y = G (J (A7 i)) := by
    rw [dx, fderiv_comp y (hw'.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, hJ]
    exact congrArg (fun q => fderiv ℝ w q (J (A7 i))) hleft
  have hh (i j : Fin n) : fderiv ℝ (fderiv ℝ (w ∘ ψ)) y (A7 j) (A7 i) =
      H (J (A7 j)) (J (A7 i)) + G (K (A7 j) (A7 i)) := by
    rw [Pr hψ hw', hJ, hK, show ψ y = x from hleft]
  change (-(∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ (w ∘ ψ)) y (A7 j) (A7 i)) +
      (∑ i, b i * dx i (w ∘ ψ) y) + A.c (y, t) * w (ψ y)) =
    -(∑ k, ∑ l, C1 a J k l * H (A7 l) (A7 k)) +
      (∑ k, Ga a b J K k * G (A7 k)) + A.c (y, t) * w x
  simp only [hh, hd, mul_add, Finset.sum_add_distrib,
    Mp, Oc, show ψ y = x from hleft]
  ring
lemma Gi {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ Ψ : P × U2 n → U2 n} (hΨ : ContDiff ℝ ∞ Ψ)
    (A : U4 n) (p : P)
    (hΦp : ∀ y, Φ (p, y) = y) (hΨp : ∀ y, Ψ (p, y) = y) :
    Aw Φ Ψ A p = A := by
  have hf : (fun y => Ψ (p, y)) = id := funext hΨp
  have hJ (x : U2 n) : Bl Ψ (p, x) = ContinuousLinearMap.id ℝ (U2 n) := by
    rw [Cy hΨ, hf, fderiv_id]
  have hK (x : U2 n) : Bl (Bl Ψ) (p, x) = 0 := by
    rw [Il hΨ, hf,
      show fderiv ℝ (id : U2 n → U2 n) = fun _ => ContinuousLinearMap.id ℝ (U2 n) from
        funext fun _ => fderiv_id, fderiv_const_apply]
  have hq (z : U2 n × ℝ) : C6 Φ (p, z) = z := Prod.ext (hΦp z.1) rfl
  obtain ⟨a, b, c⟩ := A
  change Coefficients.mk _ _ _ = Coefficients.mk a b c
  congr 1
  · funext k l z
    simp only [hq, hJ, C1, id_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp [A7]
      · intro j _ hj
        simp [A7, Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    · intro i _ hi
      simp [A7, Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  · funext k z
    simp only [hq, hJ, hK, Ga, id_apply, zero_apply, smul_zero,
      Finset.sum_const_zero, sub_zero]
    exact congrFun (Ky (fun i => b i z)) k
  · exact funext fun z => congrArg c (hq z)
end
lemma G9 {P : Type*} [TopologicalSpace P]
    {Q : Set (U2 n × ℝ)} (hQ : IsCompact Q) {A : P → U4 n} {p₀ : P}
    (h₀ : U6 (A p₀) Q)
    (ha : ∀ i j, ContinuousOn (fun q : P × (U2 n × ℝ) => (A q.1).a i j q.2)
      (univ ×ˢ Q)) :
    ∀ᶠ p in 𝓝 p₀, U6 (A p) Q := by
  obtain ⟨θ, hθ, h₀⟩ := h₀
  let S := Metric.sphere (0 : U2 n) 1
  let Z := Q × S
  let H (p : P) (z : U2 n × ℝ) (ξ : U2 n) :=
    (∑ i, ∑ j, (A p).a i j z * ξ i * ξ j) - (θ / 2) * (∑ i, (ξ i)^2)
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let h (q : P × Z) : ℝ := H q.1 q.2.1.1 q.2.2.1
  have hcoeff i j : Continuous (fun q : P × Z => (A q.1).a i j q.2.1.1) :=
    (ha i j).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
      (fun q => ⟨mem_univ _, q.2.1.2⟩)
  have hcoord (i : Fin n) : Continuous (fun q : P × Z => q.2.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hh : Continuous h := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hcoeff i j).mul (hcoord i)).mul (hcoord j)).sub
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (hcoord i).pow 2))
  have hpos (q : Z) : 0 < h (p₀, q) := by
    let v : U2 n := q.2.1
    have hv : v ≠ 0 := by
      intro hz
      have hs : dist v 0 = 1 := q.2.2
      simp [hz] at hs
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! H
      exact hv (funext H)
    obtain ⟨i, hi⟩ := hex
    have hsum : 0 < ∑ j, (v j)^2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hle := h₀ q.1.1 q.1.2 v
    change 0 < (∑ i, ∑ j, (A p₀).a i j q.1.1 * v i * v j) - θ / 2 * ∑ i, (v i)^2
    linarith only [hle, mul_pos hθ hsum]
  have hsub : ({p₀} : Set P) ×ˢ (univ : Set Z) ⊆ {q | 0 < h q} := by
    rintro ⟨p, q⟩ hp
    have he : p = p₀ := mem_singleton_iff.mp hp.1
    subst p
    exact hpos q
  obtain ⟨W, V, hW, _, hp₀, hV, hWV⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_lt continuous_const hh) hsub
  filter_upwards [hW.mem_nhds (hp₀ (mem_singleton p₀))] with p hp
  refine ⟨θ / 2, half_pos hθ, fun z hz ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  let r := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.mpr hξ
  let v := r⁻¹ • ξ
  have hv : v ∈ S := by
    change dist (r⁻¹ • ξ) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hnorm : ξ = r • v := by rw [show v = r⁻¹ • ξ from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let q : Z := (⟨z, hz⟩, ⟨v, hv⟩)
  have hgood := hWV (show (p, q) ∈ W ×ˢ V from ⟨hp, hV (mem_univ q)⟩)
  have hmul (c : ℝ) (w : U2 n) : H p z (c • w) = c^2 * H p z w := by
    simp only [H, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_sub]
    congr 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · ring
  have hpos' : 0 < H p z v := hgood
  have hnonneg : 0 ≤ H p z ξ := by
    rw [hnorm, hmul]
    exact mul_nonneg (sq_nonneg r) hpos'.le
  exact sub_nonneg.mp hnonneg
lemma Am.Aq.E6 {U : Set (U2 n)} {a b : ℝ}
    {u : Am n} (hu : u.Aq U a b) {A : U4 n}
    (ha : ∀ i j, ContinuousOn (A.a i j) (B9 U a b))
    (hb : ∀ i, ContinuousOn (A.b i) (B9 U a b))
    (hc : ContinuousOn A.c (B9 U a b)) : ContinuousOn (u.spatial A) (B9 U a b) := by
  have hg (i : Fin n) : ContinuousOn (fun z => u.gradient z (A7 i)) (B9 U a b) :=
    hu.gradient_continuousOn.clm_apply continuousOn_const
  have hh (j i : Fin n) :
      ContinuousOn (fun z => u.hessian z (A7 j) (A7 i)) (B9 U a b) :=
    (hu.hessian_continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ((continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (ha i j).mul (hh j i)).neg.add
    (continuousOn_finsetSum _ fun i _ => (hb i).mul (hg i))).add
    (hc.mul hu.value_continuousOn)
def Cl (φ ψ : U2 n → U2 n) (A : U4 n) :
    U4 n :=
  Aw (fun q : ℝ × U2 n => φ q.2) (fun q : ℝ × U2 n => ψ q.2) A 0
lemma J2 {Q : Set (U2 n × ℝ)} {A : U4 n}
    {φ ψ : U2 n → U2 n} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hpar : U6 A Q) {z : U2 n × ℝ} (hz : (φ z.1, z.2) ∈ Q)
    (hinv : ψ ∘ φ =ᶠ[𝓝 z.1] id) (i : Fin n) : 0 < (Cl φ ψ A).a i i z := by
  let J := fderiv ℝ ψ (φ z.1)
  let ξ (j : Fin n) := J (A7 j) i
  let v := fderiv ℝ φ z.1 (A7 i)
  have hcomp := hinv.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z.1 (hψ.differentiable (by simp) _) (hφ.differentiable (by simp) _), fderiv_id] at hcomp
  have hJi : J v i = 1 := by
    have H := congrArg (fun L : U2 n →L[ℝ] U2 n => L (A7 i) i) hcomp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, A7, Pi.single_eq_same] using H
  have hξ : ∃ j, ξ j ≠ 0 := by
    by_contra! h
    have Hz : J v i = 0 := by
      conv_lhs => rw [← Ky v, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, show ∀ j, J (A7 j) i = 0 from h,
        mul_zero, Finset.sum_const_zero]
    rw [Hz] at hJi
    exact zero_ne_one hJi
  obtain ⟨j, hj⟩ := hξ
  obtain ⟨θ, hθ, H⟩ := hpar
  have hpos : 0 < ∑ k : Fin n, (ξ k) ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg (ξ k)) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  change 0 < C1 (fun j k => A.a j k (φ z.1, z.2))
    (Bl (fun q : ℝ × U2 n => ψ q.2) (0, φ z.1)) i i
  have hJ : Bl (fun q : ℝ × U2 n => ψ q.2) (0, φ z.1) = J :=
    Cy (Φ := fun q : ℝ × U2 n => ψ q.2) (hψ.comp contDiff_snd) 0 (φ z.1)
  rw [hJ]
  exact (mul_pos hθ hpos).trans_le (H _ hz ξ)
lemma F0 {U V : Set (U2 n)} {a b : ℝ} {m : ℕ}
    {φ ψ : U2 n → U2 n} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hmap : MapsTo φ (closure V) (closure U)) {A : U4 n}
    (ha : ∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (A.a i j) (B9 U a b))
    (hb : ∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) (B9 U a b))
    (hc : ContDiffOn ℝ (m : ℕ∞ω) A.c (B9 U a b)) :
    (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) ((Cl φ ψ A).a i j) (B9 V a b)) ∧
    (∀ i, ContDiffOn ℝ (m : ℕ∞ω) ((Cl φ ψ A).b i) (B9 V a b)) ∧
    ContDiffOn ℝ (m : ℕ∞ω) (Cl φ ψ A).c (B9 V a b) := by
  have hmap' : MapsTo (C6 (fun q : ℝ × U2 n => φ q.2))
      ((univ : Set ℝ) ×ˢ B9 V a b) (B9 U a b) :=
    fun z hz => ⟨hmap hz.2.1, hz.2.2⟩
  obtain ⟨ha', hb', hc'⟩ := Eo
    (hφ.comp contDiff_snd) (hψ.comp contDiff_snd) hmap' ha hb hc
  have H {f : ℝ × (U2 n × ℝ) → ℝ}
      (hf : ContDiffOn ℝ (m : ℕ∞ω) f ((univ : Set ℝ) ×ˢ B9 V a b)) :
      ContDiffOn ℝ (m : ℕ∞ω) (fun z => f (0, z)) (B9 V a b) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨mem_univ _, hz⟩)
  exact ⟨fun i j => H (ha' i j), fun i => H (hb' i), H hc'⟩
lemma Am.Aq.Pw {U V : Set (U2 n)} {a b : ℝ}
    {u : Am n} (hu : u.Aq U a b) (hU : IsOpen U) (hV : IsOpen V)
    (hVD : UniqueDiffOn ℝ (closure V)) {φ ψ : U2 n → U2 n}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hmap : MapsTo φ (closure V) (closure U)) (hmap' : MapsTo φ V U)
    (hleft : ∀ y ∈ V, ψ (φ y) = y) (hright : ∀ y ∈ V, φ ∘ ψ =ᶠ[𝓝 (φ y)] id)
    {A : U4 n}
    (ha : ∀ i j, ContDiffOn ℝ (0 : ℕ∞ω) (A.a i j) (B9 U a b))
    (hb : ∀ i, ContDiffOn ℝ (0 : ℕ∞ω) (A.b i) (B9 U a b))
    (hc : ContDiffOn ℝ (0 : ℕ∞ω) A.c (B9 U a b)) :
    EqOn ((u.G5 (closure V) φ).spatial (Cl φ ψ A))
      (fun z => u.spatial A (φ z.1, z.2)) (B9 V a b) := by
  let v := u.G5 (closure V) φ
  let A' := Cl φ ψ A
  have hv := hu.G5 hφ.contDiffOn hVD hmap
  obtain ⟨ha', hb', hc'⟩ := F0 (m := 0) hφ hψ hmap ha hb hc
  have hC₁ := hv.E6 (fun i j => (ha' i j).continuousOn)
    (fun i => (hb' i).continuousOn) hc'.continuousOn
  have hC₂ := (hu.E6 (fun i j => (ha i j).continuousOn)
    (fun i => (hb i).continuousOn) hc.continuousOn).comp
    ((hφ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z (hz : z ∈ B9 V a b) => ⟨hmap hz.1, hz.2⟩)
  have hinter : EqOn (v.spatial A') (fun z => u.spatial A (φ z.1, z.2)) (V ×ˢ Icc a b) := by
    intro z hz
    change v.spatial A' (z.1, z.2) = u.spatial A (φ z.1, z.2)
    rw [hv.H5 hV A' hz.1 hz.2, hu.H5 hU A (hmap' hz.1) hz.2]
    have H := Di
      (Φ := fun q : ℝ × U2 n => φ q.2) (Ψ := fun q : ℝ × U2 n => ψ q.2)
      (hψ.comp contDiff_snd) A 0 z.1 z.2 (hv.D1 hV hz.1 hz.2) (hleft z.1 hz.1)
    have he : ((fun y => v.value (y, z.2)) ∘ ψ) =ᶠ[𝓝 (φ z.1)] fun y => u.value (y, z.2) :=
      (hright z.1 hz.1).mono fun y hy => congrArg (fun x => u.value (x, z.2)) hy
    exact H.symm.trans (Jq he)
  exact hinter.of_subset_closure hC₁ hC₂ (Set.prod_mono subset_closure Subset.rfl) (by
    rw [closure_prod_eq, isClosed_Icc.closure_eq])
lemma Pp (hn : 0 < n) {U : Set (U2 n)} (hU : IsOpen U)
    (hB : U5 U) {x : U2 n} (hx : x ∈ closure U) :
    ∃ (e : OpenPartialHomeomorph (U2 n) (U2 n)) (i : Fin n),
      x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ U ↔ e y i < 0 := by
  by_cases hxu : x ∈ U
  · let i : Fin n := ⟨0, hn⟩
    let v : U2 n := fun j => -1 - x j
    let W : Set (U2 n) := U ∩ {y | (y + v) i < 0}
    have hf : Continuous (fun y : U2 n => (y + v) i) :=
      (continuous_apply i).comp (continuous_id.add continuous_const)
    have hW : IsOpen W := hU.inter (isOpen_lt hf continuous_const)
    let e := (Homeomorph.addRight v).toOpenPartialHomeomorph.restrOpen W hW
    have hsource : e.source = W := by simp [e]
    have hxW : x ∈ W := ⟨hxu, by
      change x i + (-1 - x i) < 0
      linarith⟩
    have he : ContDiff ℝ ∞ (e : U2 n → U2 n) := contDiff_id.add contDiff_const
    have hes : ContDiff ℝ ∞ (e.symm : U2 n → U2 n) := contDiff_id.sub contDiff_const
    refine ⟨e, i, hsource ▸ hxW, he.contDiffOn, hes.contDiffOn, ?_⟩
    intro y hy
    rw [hsource] at hy
    exact iff_of_true hy.1 hy.2
  · have hxf : x ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hx, hxu⟩
    obtain ⟨V, ρ, hV, hxV, hρ, hρx, hL, hside⟩ := hB x hxf
    obtain ⟨e, i, hxe, _, he, hes, _, hs⟩ :=
      Hk hV hxV hρ hρx hL hside
    exact ⟨e, i, hxe, he, hes, hs⟩
structure Iz (U : Set (U2 n))
    (e : OpenPartialHomeomorph (U2 n) (U2 n)) (x : U2 n) (r : ℝ) where
  domain : Set (U2 n)
  isOpen_domain : IsOpen domain
  uniqueDiff_closure : UniqueDiffOn ℝ (closure domain)
  toPhysical : U2 n → U2 n
  fromPhysical : U2 n → U2 n
  smooth_toPhysical : ContDiff ℝ ∞ toPhysical
  smooth_fromPhysical : ContDiff ℝ ∞ fromPhysical
  target_mem : closure domain ⊆ e.target
  ball_mem : closure domain ⊆ Metric.ball (e x) r
  germ_toPhysical : ∀ y ∈ closure domain, toPhysical =ᶠ[𝓝 y] e.symm
  mapsTo_domain : MapsTo toPhysical domain U
  mapsTo_closure : MapsTo toPhysical (closure domain) (closure U)
  left_inv : ∀ y ∈ closure domain, fromPhysical ∘ toPhysical =ᶠ[𝓝 y] id
  right_inv : ∀ y ∈ closure domain, toPhysical ∘ fromPhysical =ᶠ[𝓝 (toPhysical y)] id
  near_inv : toPhysical ∘ fromPhysical =ᶠ[𝓝 x] id
  near_mapsTo : ∀ᶠ y in 𝓝[closure U] x, fromPhysical y ∈ closure domain
lemma Pq {U : Set (U2 n)} {e : OpenPartialHomeomorph (U2 n) (U2 n)}
    {x : U2 n} (hx : x ∈ closure U) (hxe : x ∈ e.source) (i : Fin n)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (hside : ∀ y ∈ e.source, y ∈ U ↔ e y i < 0)
    {r : ℝ} (hr : 0 < r) : Nonempty (Iz U e x r) := by
  have hxt := e.map_source hxe
  obtain ⟨ψ, hψ, hψe⟩ := Hj he e.open_source hxe
  obtain ⟨φ, hφ, hφe⟩ := Hj hes e.open_target hxt
  have hsN : {y | y ∈ e.source ∧ ψ y = e y} ∈ 𝓝 x := by
    filter_upwards [e.open_source.mem_nhds hxe, hψe] with y hy hy'
    exact ⟨hy, hy'⟩
  obtain ⟨s, hs, hsSub⟩ := Metric.mem_nhds_iff.mp hsN
  have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hxe] using (e.continuousAt_symm hxt).tendsto
  have hRN : {y | y ∈ e.target ∧ y ∈ Metric.ball (e x) r ∧ φ y = e.symm y ∧
      e.symm y ∈ Metric.ball x s} ∈ 𝓝 (e x) := by
    filter_upwards [e.open_target.mem_nhds hxt, Metric.ball_mem_nhds (e x) hr, hφe,
      hback.eventually (Metric.ball_mem_nhds x hs)] with y hy hb heq hs'
    exact ⟨hy, hb, heq, hs'⟩
  obtain ⟨R, hR, hRSub⟩ := Metric.mem_nhds_iff.mp hRN
  let B := Metric.ball (e x) (R / 2)
  let V := B ∩ {y | y i < 0}
  let W := e.source ∩ e ⁻¹' B
  have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt (continuous_apply i) continuous_const)
  have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxe, Metric.mem_ball_self (half_pos hR)⟩
  have hVR : closure V ⊆ Metric.ball (e x) R :=
    (closure_minimal (fun _ hy => Metric.ball_subset_closedBall hy.1) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (half_lt_self hR))
  have hmap : MapsTo φ V U := by
    intro y hy
    obtain ⟨hyt, _, hEq, _⟩ := hRSub (hVR (subset_closure hy))
    rw [hEq]
    apply (hside _ (e.map_target hyt)).mpr
    rw [e.right_inv hyt]
    exact hy.2
  have hψW : EqOn ψ e W := by
    intro y hy
    have hB : e y ∈ Metric.ball (e x) R := Metric.ball_subset_ball (half_le_self hR.le) hy.2
    have h := (hRSub hB).2.2.2
    rw [e.left_inv hy.1] at h
    exact (hsSub h).2
  have hbackW : MapsTo ψ (W ∩ U) V := by
    intro y hy
    rw [hψW hy.1]
    exact ⟨hy.1.2, (hside y hy.1.1).mp hy.2⟩
  have hbackCl : MapsTo ψ (W ∩ closure U) (closure V) :=
    (hbackW.closure hψ.continuous).mono_left hW.inter_closure
  have hVne : V.Nonempty := closure_nonempty_iff.mp ⟨ψ x, hbackCl ⟨hxW, hx⟩⟩
  have hc : Convex ℝ V := (convex_ball _ _).inter
    (convex_halfSpace_lt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).isLinear 0)
  have hVD : UniqueDiffOn ℝ (closure V) := uniqueDiffOn_convex hc.closure
    (hVne.mono (interior_maximal subset_closure hV))
  have hforward (y : U2 n) (hy : y ∈ Metric.ball (e x) R) : ψ (φ y) = y := by
    obtain ⟨hyt, _, heq, hys⟩ := hRSub hy
    rw [heq, (hsSub hys).2, e.right_inv hyt]
  have hinverse (y : U2 n) (hy : y ∈ Metric.ball x s)
      (hyR : e y ∈ Metric.ball (e x) R) : φ (ψ y) = y := by
    obtain ⟨hyS, heq⟩ := hsSub hy
    rw [heq, (hRSub hyR).2.2.1, e.left_inv hyS]
  refine ⟨⟨V, hV, hVD, φ, ψ, hφ, hψ, fun _ hy => (hRSub (hVR hy)).1,
    fun _ hy => (hRSub (hVR hy)).2.1, ?_, hmap, hmap.closure hφ.continuous,
    ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds (hVR hy)] with z hz
    exact (hRSub hz).2.2.1
  · intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds (hVR hy)] with z hz
    exact hforward z hz
  · intro y hy
    obtain ⟨hyt, _, heq, hys⟩ := hRSub (hVR hy)
    have hfS : φ y ∈ e.source := heq ▸ e.map_target hyt
    have heR : e (φ y) ∈ Metric.ball (e x) R := by
      rw [heq, e.right_inv hyt]
      exact hVR hy
    filter_upwards [Metric.isOpen_ball.mem_nhds (heq.symm ▸ hys : φ y ∈ Metric.ball x s),
      (e.continuousAt hfS).tendsto.eventually (Metric.isOpen_ball.mem_nhds heR)] with z hz hze
    exact hinverse z hz hze
  · filter_upwards [Metric.ball_mem_nhds x hs,
      (e.continuousAt hxe).tendsto.eventually (Metric.ball_mem_nhds (e x) hR)] with y hy hyR
    exact hinverse y hy hyR
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin] with y hy hyU
    exact hbackCl ⟨hy, hyU⟩
section Qy
lemma Qn {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ χ : ℝ → ℝ, ∃ r : ℝ, 0 < r ∧ ContDiff ℝ ∞ χ ∧
      (χ =ᶠ[𝓝 a] 0) ∧ (χ =ᶠ[𝓝 b] 0) ∧ (χ =ᶠ[𝓝 t] 1) ∧
      ∀ p : ℝ, |p| ≤ r →
        MapsTo (fun s => s + p * χ s) (Icc a b) (Icc a b) ∧
        MapsTo (fun s => s + p * χ s) (Ioo a b) (Ioo a b) := by
  let r := min (t - a) (b - t) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hra : 2 * r ≤ t - a := by
    have H := min_le_left (t - a) (b - t)
    dsimp only [r]
    linarith
  have hrb : 2 * r ≤ b - t := by
    have H := min_le_right (t - a) (b - t)
    dsimp only [r]
    linarith
  let χ : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hzero {c : ℝ} (hc : r < dist c t) : (χ : ℝ → ℝ) =ᶠ[𝓝 c] 0 := by
    have hc' : ∀ᶠ s in 𝓝 c, r < dist s t :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hc
    filter_upwards [hc'] with s hs
    exact χ.zero_of_le_dist hs.le
  have hza : r < dist a t := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.1)]; linarith
  have hzb : r < dist b t := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.2)]; linarith
  refine ⟨χ, r, hr, χ.contDiff, hzero hza, hzero hzb, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds t (half_pos hr)] with s hs
    exact χ.one_of_mem_closedBall hs
  · intro p hp
    have H (s : ℝ) (hs : χ s ≠ 0) : s + p * χ s ∈ Ioo a b := by
      have hdist : |s - t| < r := by
        have hm : s ∈ Function.support (χ : ℝ → ℝ) := hs
        rwa [χ.support_eq, Metric.mem_ball, Real.dist_eq] at hm
      have hbound : |p * χ s| ≤ r := by
        rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg p)).trans (by simpa using hp)
      obtain ⟨hsl, hsr⟩ := abs_lt.mp hdist
      obtain ⟨hpl, hpr⟩ := abs_le.mp hbound
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · intro s hs
      by_cases h : χ s = 0
      · simpa [h] using hs
      · exact Ioo_subset_Icc_self (H s h)
    · intro s hs
      by_cases h : χ s = 0
      · simpa [h] using hs
      · exact H s h
variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
def D7 (Φ : P × U2 n → U2 n) (κ : ℝ → P) (θ : ℝ → ℝ)
    (z : U2 n × ℝ) : U2 n × ℝ :=
  (Φ (κ z.2, z.1), θ z.2)
lemma O9 {Φ : P × U2 n → U2 n} {κ : ℝ → P} {θ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hκ : ContDiff ℝ ∞ κ) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (D7 Φ κ θ) :=
  (hΦ.comp ((hκ.comp contDiff_snd).prodMk contDiff_fst)).prodMk (hθ.comp contDiff_snd)
lemma Fw {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × ℝ → Y} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : X × ℝ => deriv (fun s => f (q.1, s)) q.2) := by
  have H : (fun q : X × ℝ => deriv (fun s => f (q.1, s)) q.2) =
      fun q => Bl f q 1 := by
    funext q
    rcases q with ⟨p, t⟩
    rw [Cy hf, fderiv_apply_one_eq_deriv]
  rw [H]
  exact (Dw hf).clm_apply contDiff_const
def El (Φ Ψ : P × U2 n → U2 n) (κ : ℝ → P)
    (z : U2 n × ℝ) : U2 n :=
  deriv (fun s => Ψ (κ s, Φ (κ z.2, z.1))) z.2
def Bi (Φ Ψ : P × U2 n → U2 n)
    (A : U4 n) (κ : ℝ → P) (θ : ℝ → ℝ) : U4 n where
  a i j z := deriv θ z.2 * (Aw Φ Ψ A (κ z.2)).a i j (z.1, θ z.2)
  b i z := deriv θ z.2 * (Aw Φ Ψ A (κ z.2)).b i (z.1, θ z.2) +
    El Φ Ψ κ z i
  c z := deriv θ z.2 * (Aw Φ Ψ A (κ z.2)).c (z.1, θ z.2)
lemma Fe {Φ Ψ : P × U2 n → U2 n}
    (hΨ : ContDiff ℝ ∞ Ψ) (A : U4 n) {p : P}
    (hΦp : ∀ y, Φ (p, y) = y) (hΨp : ∀ y, Ψ (p, y) = y)
    {κ : ℝ → P} {θ : ℝ → ℝ} {l t : ℝ} (hκ : κ =ᶠ[𝓝 t] fun _ => p)
    (hθ : θ =ᶠ[𝓝 t] fun s => l + s) (x : U2 n) :
    let B := Bi Φ Ψ A κ θ
    (∀ i j, B.a i j (x, t) = A.a i j (x, l + t)) ∧
      (∀ i, B.b i (x, t) = A.b i (x, l + t)) ∧ B.c (x, t) = A.c (x, l + t) := by
  have hθ' : deriv θ t = 1 := hθ.deriv_eq.trans (((hasDerivAt_id t).const_add l).deriv)
  have hv : El Φ Ψ κ (x, t) = 0 := by
    have H : (fun s => Ψ (κ s, Φ (κ t, x))) =ᶠ[𝓝 t] fun _ => x := by
      filter_upwards [hκ] with s hs
      change κ s = p at hs
      rw [hs, hκ.eq_of_nhds, hΦp, hΨp]
    exact H.deriv_eq.trans (hasDerivAt_const t x).deriv
  simp only [Bi, hκ.eq_of_nhds, hθ.eq_of_nhds, hθ',
    Gi hΨ A p hΦp hΨp, hv, Pi.zero_apply, one_mul, add_zero,
    implies_true, and_self]
set_option maxHeartbeats 800000 in
lemma Is {R : Type}
    [NormedAddCommGroup R] [NormedSpace ℝ R] {Φ Ψ : P × U2 n → U2 n}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {κ : R × ℝ → P} {θ : R × ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hθ : ContDiff ℝ ∞ θ) {m : ℕ}
    {S : Set (R × (U2 n × ℝ))} {Q : Set (U2 n × ℝ)} {A : U4 n}
    (hmap : MapsTo (fun q : R × (U2 n × ℝ) =>
      D7 Φ (fun s => κ (q.1, s)) (fun s => θ (q.1, s)) q.2) S Q)
    (ha : ∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (A.a i j) Q)
    (hb : ∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) Q)
    (hc : ContDiffOn ℝ (m : ℕ∞ω) A.c Q) :
    let B (p : R) := Bi Φ Ψ A (fun s => κ (p, s)) (fun s => θ (p, s))
    (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (B q.1).a i j q.2) S) ∧
    (∀ i, ContDiffOn ℝ (m : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (B q.1).b i q.2) S) ∧
    ContDiffOn ℝ (m : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (B q.1).c q.2) S := by
  let r (q : R × (U2 n × ℝ)) : R × ℝ := (q.1, q.2.2)
  let K (q : R × (U2 n × ℝ)) : P × (U2 n × ℝ) := (κ (r q), q.2.1, θ (r q))
  have hr : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hx : ContDiff ℝ ∞ (fun q : R × (U2 n × ℝ) => q.2.1) := contDiff_fst.comp contDiff_snd
  have hK : ContDiff ℝ ∞ K := (hκ.comp hr).prodMk (hx.prodMk (hθ.comp hr))
  have hmap' : MapsTo (C6 Φ) (K '' S) Q := by
    rintro _ ⟨q, hq, rfl⟩
    exact hmap hq
  obtain ⟨ha', hb', hc'⟩ := Eo hΦ hΨ hmap' ha hb hc
  let W (z : (R × U2 n) × ℝ) := Ψ (κ (z.1.1, z.2), z.1.2)
  have hW : ContDiff ℝ ∞ W := hΨ.comp
    ((hκ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst))
  let J (q : R × (U2 n × ℝ)) : (R × U2 n) × ℝ :=
    ((q.1, Φ (κ (r q), q.2.1)), q.2.2)
  have hJ : ContDiff ℝ ∞ J :=
    (contDiff_fst.prodMk (hΦ.comp ((hκ.comp hr).prodMk hx))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hle : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hscale := ((Fw hθ).comp hr).of_le hle
  have hvel := ((Fw hW).comp hJ).of_le hle
  have hKm := (hK.of_le hle).contDiffOn (s := S)
  have hV (i : Fin n) : ContDiff ℝ (m : ℕ∞ω)
      (fun q : R × (U2 n × ℝ) => El Φ Ψ (fun s => κ (q.1, s)) q.2 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hvel
  exact ⟨fun i j => hscale.contDiffOn.mul ((ha' i j).comp hKm (mapsTo_image K S)),
    fun i => (hscale.contDiffOn.mul ((hb' i).comp hKm (mapsTo_image K S))).add (hV i).contDiffOn,
    hscale.contDiffOn.mul (hc'.comp hKm (mapsTo_image K S))⟩
lemma Jr (Φ Ψ : P × U2 n → U2 n)
    (A : U4 n) (κ : ℝ → P) (θ : ℝ → ℝ) (w : U2 n → ℝ) (x : U2 n) (t : ℝ) :
    Ao (Bi Φ Ψ A κ θ) t w x =
      deriv θ t * Ao (Aw Φ Ψ A (κ t)) (θ t) w x +
        fderiv ℝ w x (El Φ Ψ κ (x, t)) := by
  let v := El Φ Ψ κ (x, t)
  have hv : (∑ i, v i * fderiv ℝ w x (Pi.single i 1)) = fderiv ℝ w x v := by
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Pi.single i (v i) = v i • Pi.single i (1 : ℝ) by rw [← Pi.single_smul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
  simp only [Ao, Bi, dx, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hv, v]
  ring
lemma Am.Aq.Pg {U : Set (U2 n)} {a b : ℝ}
    {u : Am n} (hu : u.Aq U a b) (hU : IsOpen U)
    {x : U2 n} {t : ℝ} (hx : x ∈ U) (ht : t ∈ Ioo a b) :
    HasFDerivAt u.value
      ((u.gradient (x, t)).comp (ContinuousLinearMap.fst ℝ (U2 n) ℝ) +
        (ContinuousLinearMap.snd ℝ (U2 n) ℝ).smulRight (u.time (x, t))) (x, t) := by
  have hz : (x, t) ∈ closure U ×ˢ Icc a b := ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
  apply (G8 (convex_Icc a b) hz (hu.dx (x, t) hz)
    hu.dt (hu.time_continuousOn (x, t) hz)).hasFDerivAt
  exact mem_of_superset ((hU.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
    (Set.prod_mono subset_closure Ioo_subset_Icc_self)
set_option maxHeartbeats 800000 in
lemma Am.Gs.Qu
    {U : Set (U2 n)} {a b : ℝ} {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hU : IsOpen U)
    {Φ Ψ : P × U2 n → U2 n} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : ∀ p x, Ψ (p, Φ (p, x)) = x) (hright : ∀ p y, Φ (p, Ψ (p, y)) = y)
    {κ : ℝ → P} {θ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hθ : ContDiff ℝ ∞ θ)
    {x : U2 n} {t : ℝ} (hx : Φ (κ t, x) ∈ U) (ht : θ t ∈ Ioo a b) :
    let v := u.value ∘ D7 Φ κ θ
    deriv (fun s => v (x, s)) t +
      Ao (Bi Φ Ψ A κ θ) t (fun z => v (z, t)) x =
      deriv θ t * F (Φ (κ t, x), θ t) := by
  let v := u.value ∘ D7 Φ κ θ
  let y := Φ (κ t, x)
  let w (z : U2 n) := v (z, t)
  let ψ (s : ℝ) := Ψ (κ s, y)
  let d := El Φ Ψ κ (x, t)
  let L := fderiv ℝ v (x, t)
  have hdV : DifferentiableAt ℝ v (x, t) :=
    (hu.1.Ee.Pg hU hx ht).differentiableAt.comp (x, t)
      ((O9 hΦ hκ hθ).differentiable (by simp) (x, t))
  have hL : HasFDerivAt v L (x, t) := hdV.hasFDerivAt
  have hsp := hL.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  change HasFDerivAt w _ x at hsp
  have hgrad : fderiv ℝ w x d = L (d, 0) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using
      congrArg (fun e : U2 n →L[ℝ] ℝ => e d) hsp.fderiv
  have htime : HasDerivAt (fun s => v (x, s)) (L (0, 1)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hdψ : HasDerivAt ψ d t :=
    ((hΨ.comp (hκ.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
  have hleft' : (x, t) = (ψ t, t) := Prod.ext (hleft (κ t) x).symm rfl
  have hcurve := hL.comp_hasDerivAt_of_eq t (hdψ.prodMk (hasDerivAt_id t)) hleft'
  have hcurveEq : v ∘ (fun s => (ψ s, s)) = (fun r => u.value (y, r)) ∘ θ := by
    funext s
    change u.value (Φ (κ s, Ψ (κ s, y)), θ s) = u.value (y, θ s)
    rw [hright]
  have hθ' := (hθ.differentiable (by simp) t).hasDerivAt
  have huTime := hu.1.Gp (subset_closure hx) ht
  have hcurve' := huTime.scomp t hθ'
  change HasDerivAt (v ∘ fun s => (ψ s, s)) _ t at hcurve
  rw [hcurveEq] at hcurve
  have hsum : deriv (fun s => v (x, s)) t + fderiv ℝ w x d = deriv θ t * u.time (y, θ t) := by
    rw [htime.deriv, hgrad, ← map_add]
    simpa only [Prod.mk_add_mk, zero_add, add_zero, smul_eq_mul, mul_comm] using hcurve.unique hcurve'
  have hw : ContDiffAt ℝ 2 w x := by
    let φ (z : U2 n) := Φ (κ t, z)
    have hφ : ContDiff ℝ ∞ φ := hΦ.comp (contDiff_const.prodMk contDiff_id)
    change ContDiffAt ℝ 2 ((fun y => u.value (y, θ t)) ∘ φ) x
    exact (hu.1.D1 hU hx (Ioo_subset_Icc_self ht)).comp x
      (hφ.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hwEq : w ∘ (fun z => Ψ (κ t, z)) = fun z => u.value (z, θ t) := by
    funext z
    change u.value (Φ (κ t, Ψ (κ t, z)), θ t) = u.value (z, θ t)
    rw [hright]
  have hspatial := Di hΨ A (κ t) x (θ t) hw (hleft (κ t) x)
  rw [hwEq, ← hu.1.H5 hU A hx (Ioo_subset_Icc_self ht)] at hspatial
  change deriv (fun s => v (x, s)) t +
      Ao (Bi Φ Ψ A κ θ) t w x = _
  rw [Jr, ← hspatial, add_left_comm, hsum, ← mul_add]
  rw [add_comm, hu.2.1 _ ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩]
end Qy
open ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace ContDiff Topology
noncomputable section Transposition
variable {V X : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
end Transposition
noncomputable section Sr
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end Sr
open MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section Ta
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
end Ta
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff
noncomputable section Sz
variable {Z E : Type*} [MeasurableSpace Z] (μ : Measure Z)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end Sz
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Tu
variable {n : ℕ}
end Tu
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section To
variable {n : ℕ}
end To
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Rr
variable {n : ℕ}
end Rr
end OMA.Av
noncomputable section
namespace K2
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end K2
end
noncomputable section
namespace K2
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end K2
end
namespace OMA.Av
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff ENNReal
noncomputable section Py
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
end Py
end OMA.Av
namespace OMA.Av
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
end OMA.Av
namespace OMA.Av
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ContDiff
end OMA.Av
namespace OMA.Av
open OMA.S_mo_455308 Matrix
open scoped InnerProductSpace Matrix
noncomputable section Rq
variable {n : ℕ}
end Rq
end OMA.Av
namespace OMA.Av
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section S8
variable {n : ℕ}
end S8
end OMA.Av
namespace OMA.Av
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology ENNReal Distributions
noncomputable section S7
variable {n : ℕ}
end S7
end OMA.Av
namespace OMA.Av
open Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section Rd
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end Rd
end OMA.Av
namespace OMA.Av
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section T2
variable {n : ℕ}
end T2
end OMA.Av
namespace OMA.Av
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Tn
variable {n : ℕ}
end Tn
end OMA.Av
end Pm
section Gg
section
noncomputable section
open Set Metric
open scoped NNReal
namespace As
abbrev Rn : Type := Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)
abbrev Ad (E : Type*) : Type _ := WithLp 1 (E × Rn)
namespace Ad
variable {E : Type*}
def Ft (x : E) (t : ℝ) : Ad E :=
  WithLp.toLp 1 (x, Snowflaking.toSnowflaking t)
def space (p : Ad E) : E := p.fst
def time (p : Ad E) : ℝ := p.snd.ofSnowflaking
@[simp]
lemma Us (x : E) (t : ℝ) : (Ft x t).space = x := (rfl)
@[simp]
lemma Uu (x : E) (t : ℝ) : (Ft x t).time = t := (rfl)
@[simp]
lemma T1 (p : Ad E) : Ft p.space p.time = p := (rfl)
def Bc (a b : ℝ) : Set (Ad E) := time ⁻¹' Icc a b
@[simp]
lemma U0 {a b : ℝ} {p : Ad E} : p ∈ Bc a b ↔ p.time ∈ Icc a b :=
  Iff.rfl
def Ai {a b : ℝ} (x : E) (t : Icc a b) : Bc (E := E) a b :=
  ⟨Ft x t, t.2⟩
@[simp]
lemma C3 {a b : ℝ} (x : E) (t : Icc a b) :
    (Ai x t : Ad E).space = x :=
  (rfl)
@[simp]
lemma Uy {a b : ℝ} (x : E) (t : Icc a b) :
    (Ai x t : Ad E).time = t :=
  (rfl)
def Bg {a b : ℝ} (p : Bc (E := E) a b) : Icc a b :=
  ⟨(p : Ad E).time, p.2⟩
@[simp]
lemma Uv {a b : ℝ} (p : Bc (E := E) a b) :
    (Bg p : ℝ) = (p : Ad E).time :=
  (rfl)
@[simp]
lemma N7 {a b : ℝ} (x : E) (t : Icc a b) : Bg (Ai x t) = t :=
  (rfl)
@[simp]
lemma A3 {a b : ℝ} (p : Bc (E := E) a b) :
    Ai (p : Ad E).space (Bg p) = p :=
  (rfl)
@[simp]
lemma Ui {a b a' b' : ℝ} (h : Bc (E := E) a' b' ⊆ Bc a b) (x : E)
    (t : Icc a' b') :
    inclusion h (Ai x t) = Ai x ⟨t, by simpa using h (Ai x t).2⟩ :=
  (rfl)
def Cr {E' : Type*} {a b : ℝ} (f : E → E') (p : Bc (E := E) a b) :
    Bc (E := E') a b :=
  Ai (f (p : Ad E).space) (Bg p)
@[simp]
lemma Be {E' : Type*} {a b : ℝ} (f : E → E') (x : E) (t : Icc a b) :
    Cr f (Ai x t) = Ai (f x) t :=
  (rfl)
@[simp]
lemma Tt {E' : Type*} {a b : ℝ} (f : E → E') (p : Bc (E := E) a b) :
    Bg (Cr f p) = Bg p :=
  (rfl)
@[simp]
lemma T7 {E' : Type*} {a b : ℝ} (f : E → E') (p : Bc (E := E) a b) :
    (Cr f p : Ad E').space = f (p : Ad E).space :=
  (rfl)
@[simp]
lemma Uf {E' : Type*} {a b : ℝ} (f : E → E') (p : Bc (E := E) a b) :
    (Cr f p : Ad E').time = (p : Ad E).time :=
  (rfl)
@[simp]
lemma Un {a b : ℝ} : Cr (a := a) (b := b) (id : E → E) = id :=
  (rfl)
@[simp]
lemma S6 {E' E'' : Type*} {a b : ℝ} (f : E' → E'') (g : E → E')
    (p : Bc (E := E) a b) : Cr f (Cr g p) = Cr (f ∘ g) p :=
  (rfl)
section PseudoEMetricSpace
variable [PseudoEMetricSpace E]
lemma S2 (x y : E) (t s : ℝ) :
    edist (Ft x t) (Ft y s) = edist x y + edist t s ^ (1 / 2 : ℝ) := by
  rw [WithLp.prod_edist_eq_add (by simp)]
  simp [Ft, Snowflaking.edist_def]
lemma Gx {a b : ℝ} (x y : E) (t s : Icc a b) :
    edist (Ai x t) (Ai y s) = edist x y + edist t s ^ (1 / 2 : ℝ) :=
  S2 x y t s
lemma Ib {a b : ℝ} (x : E) (t s : Icc a b) (α : ℝ≥0) :
    edist (Ai x t) (Ai x s) ^ (α : ℝ) = edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
  rw [Gx, edist_self, zero_add, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring
lemma S3 (p q : Ad E) : edist p.space q.space ≤ edist p q :=
  WithLp.edist_fst_le p q
lemma D5 {a b : ℝ} :
    LipschitzWith 1 fun p : Bc (E := E) a b ↦ (p : Ad E).space :=
  LipschitzWith.of_edist_le fun p q ↦ S3 (p : Ad E) q
lemma Ca {E' : Type*} [PseudoEMetricSpace E'] {a b : ℝ} {K : ℝ≥0}
    {f : E → E'} (hf : LipschitzWith K f) :
    LipschitzWith (max K 1) (Cr (a := a) (b := b) f) := by
  intro p q
  rw [← A3 p, ← A3 q, Be,
    Be, Gx, Gx, mul_add]
  gcongr
  · exact (hf _ _).trans (mul_le_mul_left (by exact_mod_cast le_max_left K 1) _)
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast le_max_right K 1)
end PseudoEMetricSpace
section PseudoMetricSpace
variable [PseudoMetricSpace E]
lemma Po (x y : E) (t s : ℝ) :
    dist (Ft x t) (Ft y s) = dist x y + √|t - s| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [Ft, Real.sqrt_eq_rpow, Real.dist_eq]
lemma dist_eq (p q : Ad E) :
    dist p q = dist p.space q.space + √|p.time - q.time| := by
  simpa using Po p.space q.space p.time q.time
@[simp]
lemma R7 (x y : E) (t : ℝ) :
    dist (Ft x t) (Ft y t) = dist x y := by
  simp [Po]
@[simp]
lemma R6 (x : E) (t s : ℝ) :
    dist (Ft x t) (Ft x s) = √|t - s| := by
  simp [Po]
end PseudoMetricSpace
section TopologicalSpace
variable [TopologicalSpace E]
def Na : Ad E ≃ₜ E × ℝ :=
  (WithLp.homeomorphProd 1 E Rn).trans
    ((Homeomorph.refl E).prodCongr Snowflaking.homeomorph)
@[simp]
lemma Tp (p : Ad E) :
    Na p = (p.space, p.time) := (rfl)
@[simp]
lemma Sx (z : E × ℝ) :
    Na.symm z = Ft z.1 z.2 := (rfl)
lemma Re : Continuous fun z : E × ℝ => Ft z.1 z.2 :=
  Na.symm.continuous
lemma Gv {a b : ℝ} :
    Continuous fun z : E × Icc a b => Ai (a := a) (b := b) z.1 z.2 :=
  (Re.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
def Qg {a b : ℝ} (t : Icc a b) : C(E, Bc (E := E) a b) :=
  ⟨fun x => Ai x t, Gv.comp (continuous_id.prodMk continuous_const)⟩
@[simp]
lemma R5 {a b : ℝ} (t : Icc a b) (x : E) : Qg t x = Ai x t :=
  (rfl)
def So {a b : ℝ} (x : E) : C(Icc a b, Bc (E := E) a b) :=
  ⟨Ai x, Gv.comp (continuous_const.prodMk continuous_id)⟩
@[simp]
lemma Sv {a b : ℝ} (x : E) (t : Icc a b) : So x t = Ai x t :=
  (rfl)
end TopologicalSpace
section Lu
variable [PseudoEMetricSpace E]
end Lu
end Ad
end As
end
end
end Gg
section Iq
section
open Set Filter Topology
open scoped NNReal ENNReal
lemma ENNReal.Rg {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r)
    (f : ι → ℝ≥0∞) : (⨅ i, f i) ^ r = ⨅ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact (ENNReal.orderIsoRpow r hr).map_iInf f
variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
  {C r : ℝ≥0} {f : X → Y} {s : Set X}
lemma HolderOnWith.R4 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)
lemma HolderOnWith.Qr {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K D δ r : ℝ≥0} {f : X → Y} {s : Set X} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) :
    HolderOnWith (K + D * δ ^ (-(r : ℝ))) r f s := by
  have hδ' : (0 : ℝ) < δ := hδ
  refine HolderOnWith.R4 fun x hx y hy => ?_
  have hK : 0 ≤ (K : ℝ) * dist x y ^ (r : ℝ) := by positivity
  have hD' : 0 ≤ (D : ℝ) * (δ : ℝ) ^ (-(r : ℝ)) * dist x y ^ (r : ℝ) := by positivity
  push_cast
  rw [add_mul]
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (hf x hx y hy h).trans (le_add_of_nonneg_right hD')
  · calc dist (f x) (f y) ≤ D := hD x hx y hy
      _ = D * (δ : ℝ) ^ (-(r : ℝ)) * (δ : ℝ) ^ (r : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hδ', neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ D * (δ : ℝ) ^ (-(r : ℝ)) * dist x y ^ (r : ℝ) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hK
lemma HolderOnWith.P6 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  refine HolderOnWith.Qr hδ (fun x hx y hy h => ?_) hD
  push_cast
  calc dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ) := hf x hx y hy h
    _ = K * dist x y ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hγβ') γ.coe_nonneg,
        sub_add_cancel]
    _ ≤ K * (δ : ℝ) ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by gcongr
lemma HolderOnWith.of_tendsto {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {l : Filter ι} [l.NeBot] {C r : ℝ≥0} {u : ι → X → Y} {v : X → Y} {s : Set X}
    (hu : ∀ x ∈ s, Tendsto (fun n ↦ u n x) l (𝓝 (v x)))
    (hC : ∀ᶠ n in l, HolderOnWith C r (u n) s) :
    HolderOnWith C r v s := fun x hx y hy ↦
  le_of_tendsto ((hu x hx).edist (hu y hy)) (hC.mono fun _ hn ↦ hn x hx y hy)
lemma HolderWith.of_tendsto {ι X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {l : Filter ι} [l.NeBot] {C r : ℝ≥0} {u : ι → X → Y} {v : X → Y}
    (hu : ∀ x, Tendsto (fun n ↦ u n x) l (𝓝 (v x))) (hC : ∀ᶠ n in l, HolderWith C r (u n)) :
    HolderWith C r v :=
  holderOnWith_univ.mp <| HolderOnWith.of_tendsto (fun x _ ↦ hu x)
    (hC.mono fun _ hn ↦ holderOnWith_univ.mpr hn)
namespace As
end As
lemma Qq {X : Type*} [MetricSpace X] {r : ℝ≥0} {a C : ℝ≥0∞}
    {x y : X} (hxy : x ≠ y) :
    a ≤ C * edist x y ^ (r : ℝ) ↔ a / edist x y ^ (r : ℝ) ≤ C :=
  (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.2 hxy) (edist_ne_top x y)).ne'
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).symm
lemma H1 {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} {C : ℝ≥0∞} :
    eHolderNorm r f ≤ C ↔ ∀ x y, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ) := by
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rw [Qq hxy]
    exact (le_iInf₂ fun c hc => ENNReal.div_le_of_le_mul (hc x y)).trans h
  · intro h
    rcases eq_or_ne C ∞ with rfl | hC
    · exact le_top
    lift C to ℝ≥0 using hC
    exact HolderWith.eHolderNorm_le h
lemma Kr {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] (r : ℝ≥0)
    (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eHolderNorm r f * edist x y ^ (r : ℝ) :=
  H1.1 le_rfl x y
lemma MemHolder.Rf {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    eHolderNorm (α * β) (f ∘ g) ≤ eHolderNorm α f * eHolderNorm β g ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have : Nonempty {D // HolderWith D β g} := ⟨⟨D, hD⟩⟩
  conv_rhs => rw [eHolderNorm, eHolderNorm, iInf_subtype', iInf_subtype',
    ENNReal.Rg α.coe_nonneg]
  refine ENNReal.le_iInf_mul_iInf ⟨⟨C, hC⟩, ENNReal.coe_ne_top⟩
    ⟨⟨D, hD⟩, ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.coe_ne_top⟩
    fun C D ↦ ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul]
  exact (C.2.comp D.2).eHolderNorm_le
lemma MemHolder.Q5 {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    nnHolderNorm (α * β) (f ∘ g) ≤ nnHolderNorm α f * nnHolderNorm β g ^ (α : ℝ) := by
  have hf' : (nnHolderNorm α f : ℝ≥0∞) = eHolderNorm α f :=
    ENNReal.coe_toNNReal hf.eHolderNorm_ne_top
  have hg' : (nnHolderNorm β g : ℝ≥0∞) = eHolderNorm β g :=
    ENNReal.coe_toNNReal hg.eHolderNorm_ne_top
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, hf', hg']
  exact coe_nnHolderNorm_le_eHolderNorm.trans (hf.Rf hg)
lemma nnHolderNorm_smul {X Y 𝕜 : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedRing 𝕜]
    [Module 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  rw [nnHolderNorm, nnHolderNorm, eHolderNorm_smul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
namespace As
end As
end
end Iq
section F7
section
open scoped NNReal Topology
namespace As
section Ug
variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
def Bn :
    (E [×2]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E →L[𝕜] F :=
  (continuousMultilinearCurryRightEquiv' 𝕜 1 E F).trans
    (continuousMultilinearCurryFin1 𝕜 E (E →L[𝕜] F))
@[simp]
lemma J8 (f : E [×2]→L[𝕜] F) (x y : E) :
    Bn 𝕜 E F f x y = f ![x, y] := by
  simp [Bn]
@[simp]
lemma H9
    (g : E →L[𝕜] E →L[𝕜] F) (m : Fin 2 → E) :
    (Bn 𝕜 E F).symm g m = g (m 0) (m 1) := by
  simp [Bn, Fin.init]
end Ug
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
@[simp]
lemma O7 (f : E → F) (x : E) :
    continuousMultilinearCurryFin1 𝕜 E F (iteratedFDeriv 𝕜 1 f x) = fderiv 𝕜 f x := by
  ext v
  simp [iteratedFDeriv_one_apply]
lemma Gh (f : E → F) (x : E) :
    Bn 𝕜 E F (iteratedFDeriv 𝕜 2 f x) =
      fderiv 𝕜 (fderiv 𝕜 f) x := by
  ext v w
  simp only [J8, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
end As
end
end F7
section Hy
section
open Set
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace HolderOnWith
lemma Ej {s : Set E} {g : E → F}
    {g' : E → E →L[ℝ] F} {H α : ℝ≥0} (hH : HolderOnWith H α g' s)
    (hg : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y) {x w : E}
    (hxw : segment ℝ x (x + w) ⊆ s) :
    ‖g (x + w) - g x - g' x w‖ ≤ H * ‖w‖ ^ (1 + (α : ℝ)) := by
  have hx : x ∈ segment ℝ x (x + w) := left_mem_segment ℝ x (x + w)
  have hbound : ∀ y ∈ segment ℝ x (x + w), ‖g' y - g' x‖ ≤ H * ‖w‖ ^ (α : ℝ) := by
    intro y hy
    have hyx : dist y x ≤ ‖w‖ := by
      simpa [dist_comm] using segment_subset_closedBall_left x (x + w) hy
    rw [← dist_eq_norm]
    exact (hH.dist_le (hxw hy) (hxw hx)).trans (by gcongr)
  have hmvt := (convex_segment x (x + w)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy => (hg y (hxw hy)).mono hxw) hbound hx (right_mem_segment ℝ x (x + w))
  rw [Real.rpow_add' (norm_nonneg w) (by positivity), Real.rpow_one, mul_comm (‖w‖)]
  simpa only [add_sub_cancel_left, mul_assoc] using hmvt
lemma La {s : Set E} {g : E → F} {g' : E → E →L[ℝ] F}
    {H α : ℝ≥0} (hH : HolderOnWith H α g' s) (hg : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y)
    {x w : E} (hxw : segment ℝ x (x + w) ⊆ s) :
    ‖g' x w‖ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
  have hT := hH.Ej hg hxw
  calc ‖g' x w‖ = ‖(g (x + w) - g x) - (g (x + w) - g x - g' x w)‖ := by abel_nf
    _ ≤ ‖g (x + w) - g x‖ + ‖g (x + w) - g x - g' x w‖ := norm_sub_le _ _
    _ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
      linarith [norm_sub_le (g (x + w)) (g x)]
end HolderOnWith
namespace HolderWith
lemma L4 {g : E → F} {g' : E → E →L[ℝ] F} {H α : ℝ≥0}
    (hH : HolderWith H α g') (hg : ∀ y, HasFDerivAt g (g' y) y) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖g' x‖ ≤ 2 * M / ε + H * ε ^ (α : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c := ε / ‖v‖ with hc_def
  have hc : 0 < c := div_pos hε hv'
  have hcv : ‖c • v‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, hc_def, div_mul_cancel₀ _ hv'.ne']
  have hD := (hH.holderOnWith univ).La
    (fun y _ => (hg y).hasFDerivWithinAt) (subset_univ _) (x := x) (w := c • v)
  rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le, hcv,
    Real.rpow_add' hε.le (by positivity), Real.rpow_one] at hD
  have hrhs : (2 * M / ε + H * ε ^ (α : ℝ)) * ‖v‖ =
      (2 * M + H * (ε * ε ^ (α : ℝ))) / c := by
    rw [hc_def]
    field_simp
  rw [hrhs, le_div_iff₀ hc, mul_comm]
  linarith [hM (x + c • v), hM x]
end HolderWith
namespace ContDiff
end ContDiff
namespace HolderWith
end HolderWith
namespace As
lemma F5 {u : E → ℝ → F}
    {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
    {a b : ℝ} {C₂ Cₜ α : ℝ≥0}
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hC₂ : ∀ y, HolderOnWith C₂ (α / 2) (u'' y) (Icc a b))
    (hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ α (uₜ · t)) (x : E) :
    HolderOnWith (C₂ + Cₜ) ((1 + α) / 2) (u' x) (Icc a b) := by
  refine HolderOnWith.R4 fun t ht s hs => ?_
  rw [dist_eq_norm, Real.dist_eq]
  rcases eq_or_ne t s with rfl | hts
  · simp only [sub_self, norm_zero, abs_zero]
    positivity
  obtain ⟨h, h_def⟩ : ∃ h, h = √|t - s| := ⟨_, rfl⟩
  have hh : 0 < h := h_def ▸ Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hts))
  have hsq : h ^ 2 = |t - s| := h_def ▸ Real.sq_sqrt (abs_nonneg _)
  have hrpow : ∀ r : ℝ, |t - s| ^ (r / 2) = h ^ r := fun r => by
    simpa only [h_def] using Real.rpow_div_two_eq_sqrt r (abs_nonneg (t - s))
  obtain ⟨K, hKcoe⟩ : ∃ K : ℝ≥0, (K : ℝ) = C₂ * h ^ (α : ℝ) :=
    ⟨_, Real.coe_toNNReal _ (by positivity)⟩
  have hK : ∀ y, ‖u'' y t - u'' y s‖ ≤ K := fun y => by
    have := (hC₂ y).dist_le ht hs
    rwa [dist_eq_norm, Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat, hrpow, ← hKcoe] at this
  have hlip : HolderOnWith K 1 (fun y => u' y t - u' y s) univ :=
    HolderOnWith.R4 fun y _ z _ => by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => ((hu'' t ht y).sub (hu'' s hs y)).hasFDerivWithinAt) (fun y _ => hK y)
        convex_univ (mem_univ z) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  set w := h • v with hw_def
  have hw : ‖w‖ = h := by rw [hw_def, norm_smul, hv, Real.norm_of_nonneg hh.le, mul_one]
  have hT := hlip.Ej
    (fun y _ => ((hu' t ht y).sub (hu' s hs y)).hasFDerivWithinAt) (subset_univ _) (x := x)
    (w := w)
  simp only [Pi.sub_apply, NNReal.coe_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.rpow_two] at hT
  have hincr : ‖(u (x + w) t - u x t) - (u (x + w) s - u x s)‖ ≤
      Cₜ * ‖w‖ ^ (α : ℝ) * ‖t - s‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (huₜ (x + w) τ hτ).sub (huₜ x τ hτ))
      (fun τ hτ => by simpa [dist_eq_norm] using (hCₜ τ hτ).dist_le (x + w) x)
      (convex_Icc a b) hs ht
  have key : h * ‖(u' x t - u' x s) v‖ ≤ (C₂ + Cₜ) * h ^ (α : ℝ) * h ^ 2 := by
    have hsplit : (u' x t - u' x s) w = ((u (x + w) t - u x t) - (u (x + w) s - u x s)) -
        ((u (x + w) t - u (x + w) s) - (u x t - u x s) - (u' x t - u' x s) w) := by abel
    have happ : (u' x t - u' x s) w = h • (u' x t - u' x s) v := by rw [hw_def, map_smul]
    have hle := norm_sub_le_of_le hincr hT
    rw [← hsplit, happ, norm_smul, Real.norm_of_nonneg hh.le, Real.norm_eq_abs, ← hsq, hw,
      hKcoe] at hle
    linarith
  have hexp : (((1 + α) / 2 : ℝ≥0) : ℝ) = (1 + α) / 2 := by push_cast; ring
  rw [hexp, hrpow, Real.rpow_add hh, Real.rpow_one]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hh
  push_cast
  ring
end As
end
end Hy
section K6
section
noncomputable section
namespace As
open scoped NNReal BoundedContinuousFunction
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y]
def Fn (α : ℝ≥0) (f : X →ᵇ Y) : ℝ := ‖f‖ + nnHolderNorm α (f : X → Y)
lemma L2 (α : ℝ≥0) (f : X →ᵇ Y) :
    Fn α f = ‖f‖ + nnHolderNorm α (f : X → Y) := by
  rfl
@[simp]
lemma St (α : ℝ≥0) : Fn α (0 : X →ᵇ Y) = 0 := by
  simp [L2]
lemma Sb {α : ℝ≥0} (f : X →ᵇ Y) : 0 ≤ Fn α f :=
  add_nonneg (norm_nonneg f) NNReal.zero_le_coe
lemma O0 {α : ℝ≥0} (f : X →ᵇ Y) :
    ‖f‖ ≤ Fn α f :=
  le_add_of_nonneg_right NNReal.zero_le_coe
lemma Jm {α : ℝ≥0} (f : X →ᵇ Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ Fn α f :=
  le_add_of_nonneg_left (norm_nonneg f)
lemma Sa {α : ℝ≥0} (f g : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) (hg : MemHolder α (g : X → Y)) :
    Fn α (f + g) ≤ Fn α f + Fn α g := by
  simp only [L2, FunLike.coe_add]
  calc
    ‖f + g‖ + (nnHolderNorm α ((f : X → Y) + (g : X → Y)) : ℝ) ≤
        (‖f‖ + ‖g‖) + (nnHolderNorm α (f : X → Y) + nnHolderNorm α (g : X → Y)) :=
      add_le_add (norm_add_le _ _) (by exact_mod_cast hf.nnHolderNorm_add_le hg)
    _ = (‖f‖ + (nnHolderNorm α (f : X → Y) : ℝ)) +
          (‖g‖ + (nnHolderNorm α (g : X → Y) : ℝ)) := add_add_add_comm _ _ _ _
@[simp]
lemma Qk {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {α : ℝ≥0} (c : 𝕜) (f : X →ᵇ Y) :
    Fn α (c • f) = ‖c‖ * Fn α f := by
  have hsup : ‖c • f‖ = ‖c‖ * ‖f‖ := by
    simp only [BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.smul_apply, norm_smul,
      ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
  have hcoe : (⇑(c • f) : X → Y) = c • (f : X → Y) := rfl
  simp only [L2, hsup, hcoe, nnHolderNorm_smul, NNReal.coe_mul,
    coe_nnnorm, mul_add]
variable (𝕜 : Type*) [SeminormedRing 𝕜] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y]
def K0 (α : ℝ≥0) : Submodule 𝕜 (X →ᵇ Y) where
  carrier := {f | MemHolder α (f : X → Y)}
  zero_mem' := memHolder_zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => hf.smul
variable {𝕜}
@[simp]
lemma Lk {α : ℝ≥0} (f : X →ᵇ Y) :
    f ∈ K0 𝕜 α ↔ MemHolder α (f : X → Y) := Iff.rfl
namespace K0
variable {α : ℝ≥0}
end K0
end As
end
end
end K6
section Kl
section
noncomputable section
namespace As
open Filter Topology
open scoped NNReal BoundedContinuousFunction
universe u v
variable (α : ℝ≥0) (X : Type u) (Y : Type v) [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
structure Aa where
  toHolderSubmodule : K0 (X := X) (Y := Y) ℝ α
namespace Aa
variable {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
instance : CoeFun (Aa α X Y) fun _ ↦ X → Y := ⟨fun f ↦ f.1.1⟩
def toBoundedContinuousFunction (f : Aa α X Y) : X →ᵇ Y := f.1.1
def Ar (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    Aa α X Y :=
  ⟨⟨f, (Lk f).mpr hf⟩⟩
@[simp]
lemma Bq (f : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) :
    (Ar f hf).toBoundedContinuousFunction = f := (rfl)
@[simp]
lemma toBoundedContinuousFunction_apply (f : Aa α X Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := (rfl)
@[simp]
lemma coe_toBoundedContinuousFunction (f : Aa α X Y) :
    (f.toBoundedContinuousFunction : X → Y) = f :=
  (rfl)
@[simp]
lemma Br (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y))
    (x : X) : Ar f hf x = f x := (rfl)
lemma continuous (f : Aa α X Y) : Continuous (f : X → Y) := by
  simpa using f.toBoundedContinuousFunction.continuous
lemma memHolder (f : Aa α X Y) :
    MemHolder α (f.toBoundedContinuousFunction : X → Y) :=
  (Lk f.toHolderSubmodule.1).mp f.toHolderSubmodule.2
@[simp]
lemma Nz (f : Aa α X Y) :
    Ar f.toBoundedContinuousFunction f.memHolder = f :=
  (rfl)
lemma ext {f g : Aa α X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      congr 1
      apply Subtype.ext
      ext x
      exact h x
instance : Zero (Aa α X Y) := ⟨⟨0⟩⟩
instance : Add (Aa α X Y) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
instance : Neg (Aa α X Y) := ⟨fun f ↦ ⟨-f.1⟩⟩
instance : Sub (Aa α X Y) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
instance : SMul ℝ (Aa α X Y) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
instance : SMul ℕ (Aa α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
instance : SMul ℤ (Aa α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
@[simp] lemma Ek :
    (0 : Aa α X Y).toBoundedContinuousFunction = 0 := (rfl)
@[simp] lemma Dj (f g : Aa α X Y) :
    (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction := (rfl)
@[simp] lemma M1 (f : Aa α X Y) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := (rfl)
@[simp] lemma Dk (f g : Aa α X Y) :
    (f - g).toBoundedContinuousFunction = f.toBoundedContinuousFunction -
      g.toBoundedContinuousFunction := (rfl)
@[simp] lemma Dh (c : ℝ) (f : Aa α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := (rfl)
@[simp] lemma Lr (n : ℕ) (f : Aa α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp] lemma Ls (n : ℤ) (f : Aa α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp]
lemma zero_apply (x : X) : (0 : Aa α X Y) x = 0 := (rfl)
@[simp]
lemma add_apply (f g : Aa α X Y) (x : X) : (f + g) x = f x + g x := (rfl)
@[simp]
lemma sub_apply (f g : Aa α X Y) (x : X) : (f - g) x = f x - g x := (rfl)
@[simp]
lemma smul_apply (c : ℝ) (f : Aa α X Y) (x : X) : (c • f) x = c • f x := (rfl)
@[simp]
lemma neg_apply (f : Aa α X Y) (x : X) : (-f) x = -f x := (rfl)
@[simp]
lemma nsmul_apply (n : ℕ) (f : Aa α X Y) (x : X) : (n • f) x = n • f x := (rfl)
@[simp]
lemma zsmul_apply (n : ℤ) (f : Aa α X Y) (x : X) : (n • f) x = n • f x := (rfl)
lemma holderWith (f : Aa α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) := by
  simpa only [coe_toBoundedContinuousFunction] using f.memHolder.holderWith
lemma Co :
    Function.Injective (toBoundedContinuousFunction : Aa α X Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
instance : AddCommGroup (Aa α X Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    Co Ek
    Dj M1
    Dk (fun f n ↦ Lr n f)
    (fun f n ↦ Ls n f)
instance : Module ℝ (Aa α X Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := Ek
       map_add' := Dj } : Aa α X Y →+ (X →ᵇ Y))
    Co Dh
instance instNorm : Norm (Aa α X Y) where
  norm f := Fn α f.toBoundedContinuousFunction
lemma Cb (f : Aa α X Y) :
    ‖f‖ = Fn α f.toBoundedContinuousFunction := (rfl)
lemma norm_def (f : Aa α X Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) := by
  rw [Cb, L2]
instance instNormedAddCommGroup : NormedAddCommGroup (Aa α X Y) :=
  let core : NormedSpace.Core ℝ (Aa α X Y) :=
    { norm_nonneg := fun f ↦ by
        rw [Cb]
        exact Sb f.toBoundedContinuousFunction
      norm_smul := fun c f ↦ by
        rw [Cb, Cb, Dh]
        exact Qk c f.toBoundedContinuousFunction
      norm_triangle := fun f g ↦ by
        rw [Cb, Cb, Cb,
          Dj]
        exact Sa f.toBoundedContinuousFunction g.toBoundedContinuousFunction
          f.memHolder g.memHolder
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          apply ext
          intro x
          apply norm_eq_zero.mp
          exact le_antisymm
            ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
              ((O0 f.toBoundedContinuousFunction).trans_eq
                ((Cb f).symm.trans hf)))
            (norm_nonneg (f x))
        · rintro rfl
          rw [Cb, Ek]
          exact St α }
  NormedAddCommGroup.ofCore core
instance instNormedSpace : NormedSpace ℝ (Aa α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [Cb, Cb, Dh]
      exact (Qk c f.toBoundedContinuousFunction).le }
lemma norm_toBoundedContinuousFunction_le (f : Aa α X Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  O0 f.toBoundedContinuousFunction
def toBoundedContinuousFunctionCLM : Aa α X Y →L[ℝ] (X →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := Dj
      map_smul' := Dh } 1 fun f ↦ by
        rw [one_mul]
        exact norm_toBoundedContinuousFunction_le f
@[simp]
lemma toBoundedContinuousFunctionCLM_apply (f : Aa α X Y) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := (rfl)
def evalCLM (x : X) : Aa α X Y →L[ℝ] Y :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM
lemma Tv (x : X) : evalCLM (α := α) (Y := Y) x =
    (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM := (rfl)
@[simp]
lemma evalCLM_apply (x : X) (f : Aa α X Y) : evalCLM x f = f x := by
  simp [Tv]
@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Aa α X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [evalCLM_apply] using map_sum (evalCLM (α := α) (Y := Y) x) f s
lemma B3 {f : Aa α X Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (hK : HolderWith K α f) : ‖f‖ ≤ M + K := by
  rw [norm_def]
  gcongr
  · exact (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by simpa using hM x
  · simpa using hK.nnholderNorm_le
lemma Ew {u : ℕ → Aa α X Y}
    {F : X →ᵇ Y} (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    HolderWith C α (fun x ↦ F x - u N x) := by
  refine HolderWith.of_tendsto (u := fun n x ↦ (u n).toBoundedContinuousFunction x - u N x)
    (fun x ↦ ((((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto F).comp hF).sub
      tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hseminorm :
      nnHolderNorm α ((u n - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    exact_mod_cast (Jm
      (u n - u N).toBoundedContinuousFunction).trans (hbound n hn)
  exact (u n - u N).memHolder.holderWith.mono hseminorm
lemma He
    {u : ℕ → Aa α X Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (N : ℕ) (C : ℝ) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    ‖F - (u N).toBoundedContinuousFunction‖ ≤ C := by
  rw [← dist_eq_norm]
  refine le_of_tendsto (hF.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    dist (u n).toBoundedContinuousFunction (u N).toBoundedContinuousFunction =
        ‖(u n - u N).toBoundedContinuousFunction‖ := by
      rw [dist_eq_norm, Dk]
    _ ≤ ‖u n - u N‖ := norm_toBoundedContinuousFunction_le _
    _ ≤ C := hbound n hn
lemma Lo {u : ℕ → Aa α X Y} {F : X →ᵇ Y}
    (hu : CauchySeq u) (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F)) :
    MemHolder α (F : X → Y) := by
  rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N, hN⟩
  have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ (1 : ℝ) := fun n hn ↦ by
    simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
  have h :=
    (Ew hF N 1 hbound).memHolder.add (u N).memHolder
  have heq :
      ((fun x ↦ F x - u N x) + ((u N).toBoundedContinuousFunction : X → Y)) = (F : X → Y) := by
    funext x
    exact sub_add_cancel (F x) (u N x)
  rwa [heq] at h
lemma Ja {u : ℕ → Aa α X Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (hholderF : MemHolder α (F : X → Y)) (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    ‖u N - Ar F hholderF‖ ≤ 2 * C := by
  have hfF : (Ar F hholderF).toBoundedContinuousFunction = F :=
    Bq F hholderF
  have hseminorm : nnHolderNorm α
      ((Ar F hholderF - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    rw [Dk, hfF]
    exact (Ew hF N C hbound).nnholderNorm_le
  have hsup :
      ‖(Ar F hholderF - u N).toBoundedContinuousFunction‖ ≤ C := by
    rw [Dk, hfF]
    exact_mod_cast He hF N C hbound
  rw [norm_sub_rev, norm_def]
  calc
    _ ≤ (C : ℝ) + C := add_le_add hsup (by exact_mod_cast hseminorm)
    _ = 2 * (C : ℝ) := by ring
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (Aa α X Y) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (fun n ↦ (u n).toBoundedContinuousFunction) :=
      (toBoundedContinuousFunctionCLM (α := α) (X := X) (Y := Y)).uniformContinuous.comp_cauchySeq
        hu
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨Ar F (Lo hu hF),
      Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let C : ℝ≥0 := ⟨ε / 4, div_nonneg hε.le (by norm_num)⟩
    have hC : (C : ℝ) = ε / 4 := rfl
    rcases Metric.cauchySeq_iff.mp hu (ε / 4) (div_pos hε (by norm_num)) with ⟨N, hN⟩
    have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C := fun n hn ↦ by
      rw [hC]
      simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖u n - Ar F _‖ =
          ‖(u n - u N) + (u N - Ar F _)‖ := congrArg norm (by abel)
      _ ≤ ‖u n - u N‖ + ‖u N - Ar F _‖ := norm_add_le _ _
      _ ≤ C + 2 * C := add_le_add (hbound n hn)
        (Ja hF _ N C hbound)
      _ < ε := by
        rw [hC]
        linarith
lemma Su (f : Aa α X Y) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤ ‖f‖ :=
  Jm f.toBoundedContinuousFunction
lemma Sc (f : Aa α X Y) : HolderWith ‖f‖₊ α f :=
  f.holderWith.mono f.Su
def const (c : Y) : Aa α X Y :=
  Ar (BoundedContinuousFunction.const X c) memHolder_const
@[simp]
lemma Lq (c : Y) :
    (const (α := α) (X := X) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const X c := (rfl)
@[simp]
lemma const_apply (c : Y) (x : X) : const (α := α) c x = c := (rfl)
lemma norm_const_le (c : Y) : ‖const (α := α) (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, Lq]
  have h : nnHolderNorm α ((BoundedContinuousFunction.const X c) : X → Y) = 0 :=
    nnHolderNorm_const X α c
  rw [h, NNReal.coe_zero, add_zero]
  exact BoundedContinuousFunction.norm_const_le c
@[simp]
lemma norm_const [Nonempty X] (c : Y) : ‖const (α := α) (X := X) c‖ = ‖c‖ := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ((const (α := α) c).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (const c).norm_toBoundedContinuousFunction_le
@[simp]
lemma const_zero : const (α := α) (X := X) (0 : Y) = 0 :=
  Aa.ext fun _ => rfl
@[simp]
lemma const_add (c d : Y) :
    const (α := α) (X := X) (c + d) = const c + const d := by
  apply Co
  ext x
  simp
@[simp]
lemma const_smul (c : ℝ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  apply Co
  ext x
  simp
def constL : Y →L[ℝ] Aa α X Y :=
  LinearMap.mkContinuous
    { toFun := const
      map_add' := const_add
      map_smul' := const_smul } 1 fun c ↦ by simpa using norm_const_le (α := α) (X := X) c
@[simp]
lemma Uw (c : Y) : constL (α := α) (X := X) c = const c := (rfl)
@[simp]
lemma Ux [Nonempty X] [Nontrivial Y] :
    ‖constL (α := α) (X := X) (Y := Y)‖ = 1 :=
  ContinuousLinearMap.homothety_norm _ (by simp)
@[simp]
lemma Tz (x : X) :
    (evalCLM (α := α) (Y := Y) x).comp constL = ContinuousLinearMap.id ℝ Y := by
  ext y
  simp
section Td
variable {X' : Type*} [MetricSpace X'] {K : ℝ≥0}
def B7 (g : X' → X) (hg : LipschitzWith K g) :
    Aa α X Y →L[ℝ] Aa α X' Y :=
  LinearMap.mkContinuous
    { toFun f := Ar
        (f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩) (by
          have h := f.memHolder.holderWith.comp (holderWith_one.2 hg)
          rw [mul_one] at h
          simpa only [BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk] using
            h.memHolder)
      map_add' f₁ f₂ := Aa.ext fun _ => rfl
      map_smul' c f := Aa.ext fun _ => rfl }
    (max 1 ((K : ℝ) ^ (α : ℝ))) fun f ↦ by
      have h₁ := BoundedContinuousFunction.norm_compContinuous_le
        f.toBoundedContinuousFunction ⟨g, hg.continuous⟩
      have h₂ : (nnHolderNorm α ((f : X → Y) ∘ g) : ℝ) ≤
          nnHolderNorm α (f : X → Y) * (K : ℝ) ^ (α : ℝ) := by
        have h := f.holderWith.memHolder.Q5 hg.holderWith.memHolder
        rw [mul_one] at h
        exact_mod_cast h.trans (by gcongr; exact hg.holderWith.nnholderNorm_le)
      have hM₁ : (1 : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_left _ _
      have hMK : (K : ℝ) ^ (α : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_right _ _
      have hH : (0 : ℝ) ≤ nnHolderNorm α (f : X → Y) := NNReal.coe_nonneg _
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, norm_def f,
        Bq,
        BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
        coe_toBoundedContinuousFunction]
      nlinarith [norm_nonneg f.toBoundedContinuousFunction]
variable {g : X' → X}
@[simp]
lemma E4 (hg : LipschitzWith K g) (f : Aa α X Y) (x : X') :
    B7 g hg f x = f (g x) := (rfl)
@[simp]
lemma Ub (hg : LipschitzWith K (id : X → X)) :
    B7 (α := α) (Y := Y) id hg = ContinuousLinearMap.id ℝ (Aa α X Y) := by
  exact ContinuousLinearMap.ext fun _ => Aa.ext fun _ => rfl
@[simp]
lemma Qh (hg : LipschitzWith K g)
    (f : Aa α X Y) : (B7 g hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩ := (rfl)
lemma L3 (hg : LipschitzWith K g) :
    ‖B7 (α := α) (Y := Y) g hg‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left zero_le_one) _
lemma Oz (hg : LipschitzWith 1 g) :
    ‖B7 (α := α) (Y := Y) g hg‖ ≤ 1 := by
  simpa using L3 (α := α) (Y := Y) hg
end Td
section compLeft
variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
def Ok (g : Y →L[ℝ] Y') : Aa α X Y →L[ℝ] Aa α X Y' :=
  LinearMap.mkContinuous
    { toFun f := Ar
        (g.compLeftContinuousBounded X f.toBoundedContinuousFunction) (by
          have h := (holderWith_one.2 g.lipschitz).comp f.memHolder.holderWith
          rw [NNReal.coe_one, one_mul] at h
          have e : ⇑(g.compLeftContinuousBounded X f.toBoundedContinuousFunction) =
              ⇑g ∘ ⇑f.toBoundedContinuousFunction :=
            funext fun x ↦ g.compLeftContinuousBounded_apply _ x
          rw [e]
          exact h.memHolder)
      map_add' f₁ f₂ := Aa.ext fun _ => by simp [Br]
      map_smul' c f := Aa.ext fun _ => by simp [Br] }
    ‖g‖ fun f ↦ by
      have hH : HolderWith (‖g‖₊ * nnHolderNorm α (f : X → Y)) α (fun x ↦ g (f x)) := by
        have h := (holderWith_one.2 g.lipschitz).comp f.holderWith
        rwa [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (B3 (M := ‖g‖ * ‖f.toBoundedContinuousFunction‖)
        (K := ‖g‖₊ * nnHolderNorm α (f : X → Y)) (by positivity) (fun x ↦ ?_) ?_).trans ?_
      · rw [Br, g.compLeftContinuousBounded_apply]
        exact g.le_of_opNorm_le_of_le le_rfl (f.toBoundedContinuousFunction.norm_coe_le_norm x)
      · convert hH using 1
        exact funext fun x ↦ g.compLeftContinuousBounded_apply _ x
      · rw [norm_def f, mul_add, coe_toBoundedContinuousFunction]
        push_cast
        exact le_rfl
@[simp]
lemma Qj (g : Y →L[ℝ] Y') (f : Aa α X Y) (x : X) :
    Ok g f x = g (f x) := by
  simp [Ok, Br]
end compLeft
end Aa
end As
end
end
end Kl
section F8
section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace HolderOnWith
variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
  {C α : ℝ≥0} {g : ℝ → F}
end HolderOnWith
namespace HolderWith
end HolderWith
namespace As.Ad
variable {E F : Type*} {a b : ℝ}
variable [PseudoEMetricSpace F]
def Da [PseudoEMetricSpace E] (α : ℝ≥0) (v : Bc (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ t : Icc a b, eHolderNorm α fun x => v (Ai x t)
def B6 (γ : ℝ≥0) (v : Bc (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ x : E, eHolderNorm γ fun t : Icc a b => v (Ai x t)
lemma Cs [MetricSpace E] {α : ℝ≥0} {v : Bc (E := E) a b → F} {C : ℝ≥0∞} :
    Da α v ≤ C ↔ ∀ (t : Icc a b) (x y : E),
      edist (v (Ai x t)) (v (Ai y t)) ≤ C * edist x y ^ (α : ℝ) := by
  simp only [Da, iSup_le_iff, H1]
lemma C4 {γ : ℝ≥0} {v : Bc (E := E) a b → F} {C : ℝ≥0∞} :
    B6 γ v ≤ C ↔ ∀ (x : E) (t s : Icc a b),
      edist (v (Ai x t)) (v (Ai x s)) ≤ C * edist t s ^ (γ : ℝ) := by
  simp only [B6, iSup_le_iff, H1]
variable [MetricSpace E]
lemma My (α : ℝ≥0) (v : Bc (E := E) a b → F) :
    Da α v ≤ eHolderNorm α v := by
  refine Cs.2 fun t x y => ?_
  simpa [Gx] using Kr α v (Ai x t) (Ai y t)
lemma Js (α : ℝ≥0) (v : Bc (E := E) a b → F) :
    B6 (α / 2) v ≤ eHolderNorm α v := by
  refine C4.2 fun x t s => ?_
  rw [← Ib x t s]
  exact Kr α v (Ai x t) (Ai x s)
lemma F4 (α : ℝ≥0)
    (v : Bc (E := E) a b → F) :
    eHolderNorm α v ≤ Da α v + B6 (α / 2) v := by
  refine H1.2 fun p q => ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, Ai x t = p := ⟨_, _, A3 p⟩
  obtain ⟨y, s, rfl⟩ : ∃ y s, Ai y s = q := ⟨_, _, A3 q⟩
  have hspace : edist x y ^ (α : ℝ) ≤ edist (Ai x t) (Ai y s) ^ (α : ℝ) := by
    rw [Gx]
    gcongr
    exact le_self_add
  have htime : edist t s ^ ((α / 2 : ℝ≥0) : ℝ) ≤ edist (Ai x t) (Ai y s) ^ (α : ℝ) := by
    rw [← Ib x t s, Gx, Gx, edist_self, zero_add]
    gcongr
    exact le_add_self
  calc edist (v (Ai x t)) (v (Ai y s))
      ≤ edist (v (Ai x t)) (v (Ai y t)) + edist (v (Ai y t)) (v (Ai y s)) :=
        edist_triangle _ _ _
    _ ≤ Da α v * edist x y ^ (α : ℝ) +
        B6 (α / 2) v * edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
        gcongr
        · exact Cs.1 le_rfl t x y
        · exact C4.1 le_rfl y t s
    _ ≤ (Da α v + B6 (α / 2) v) *
        edist (Ai x t) (Ai y s) ^ (α : ℝ) := by
        rw [add_mul]
        gcongr
end As.Ad
namespace As.Ad
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {u : E → ℝ → F}
  {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
lemma Fg (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    B6 ((1 + α) / 2)
        (fun p : Bc (E := E) a b => u' (p : Ad E).space (Bg p)) ≤
      B6 (α / 2)
          (fun p : Bc (E := E) a b => u'' (p : Ad E).space (Bg p)) +
        Da α
          (fun p : Bc (E := E) a b => uₜ (p : Ad E).space (Bg p)) := by
  set C₂ := B6 (α / 2)
    (fun p : Bc (E := E) a b => u'' (p : Ad E).space (Bg p))
  set Cₜ := Da α
    (fun p : Bc (E := E) a b => uₜ (p : Ad E).space (Bg p))
  rcases eq_or_ne C₂ ∞ with h₂ | h₂
  · simp [h₂]
  rcases eq_or_ne Cₜ ∞ with hₜ | hₜ
  · simp [hₜ]
  have hC₂ : ∀ y, HolderOnWith C₂.toNNReal (α / 2) (u'' y) (Icc a b) := fun y t ht s hs => by
    simpa [ENNReal.coe_toNNReal h₂] using C4.1 (le_refl C₂) y ⟨t, ht⟩ ⟨s, hs⟩
  have hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ.toNNReal α (uₜ · t) := fun t ht y z => by
    simpa [ENNReal.coe_toNNReal hₜ] using Cs.1 (le_refl Cₜ) ⟨t, ht⟩ y z
  refine C4.2 fun x t s => ?_
  have := F5 hu' hu'' huₜ hC₂ hCₜ x t t.2 s s.2
  simpa [ENNReal.coe_toNNReal h₂, ENNReal.coe_toNNReal hₜ, Subtype.edist_eq] using this
lemma G6 (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    B6 ((1 + α) / 2)
        (fun p : Bc (E := E) a b => u' (p : Ad E).space (Bg p)) ≤
      eHolderNorm α
          (fun p : Bc (E := E) a b => u'' (p : Ad E).space (Bg p)) +
        eHolderNorm α
          (fun p : Bc (E := E) a b => uₜ (p : Ad E).space (Bg p)) :=
  (Fg α hu' hu'' huₜ).trans
    (add_le_add (Js α _) (My α _))
end As.Ad
namespace As.Aa
variable {α : ℝ≥0} {E Y : Type*} [MetricSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a b : ℝ}
open Ad
end As.Aa
end
end
end F8
section Fr
section
open Set Filter Topology
open scoped ContDiff
namespace As
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {f g : ℝ → F}
lemma Kb
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (g x) (Icc a b) x := by
  rcases lt_or_ge a b with hab | hba
  swap
  · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact .of_subsingleton (subsingleton_Icc_of_ge hba)
  have hlim : Tendsto (fderiv ℝ f) (𝓝[Ioo a b] x)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (g x))) := by
    have h := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).continuous.tendsto (g x)
    apply (h.comp ((hg x hx).mono Ioo_subset_Icc_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).hasFDerivAt.fderiv.symm
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hab.ne]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo _ hlim
  intro y hy
  rw [closure_Ioo hab.ne] at hy
  exact (hf y hy).mono Ioo_subset_Icc_self
end As
end
end Fr
section Ge
section
namespace As
open Filter Topology
open scoped BoundedContinuousFunction
universe u v
lemma Mx {𝕜 : Type*} {E : Type u} {Y Z : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [PseudoMetricSpace Z]
    (L : Z → E →L[𝕜] Y) (hL : UniformContinuous L) :
    IsClosed {J : (E →ᵇ Y) × (E →ᵇ Z) | ∀ x, HasFDerivAt (J.1 : E → Y) (L (J.2 x)) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hjlim x
  apply hasFDerivAt_of_tendstoUniformly
      (f := fun n ↦ (J n).1) (f' := fun n y ↦ L ((J n).2 y))
      (g := j.1) (g' := fun y ↦ L (j.2 y)) (l := atTop)
  · exact hL.comp_tendstoUniformly
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
        ((continuous_snd.tendsto j).comp hjlim))
  · intro n y
    exact hJ n y
  · intro y
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto j).comp hjlim)).tendsto_at y
lemma Ox {𝕜 : Type*} {E : Type u} {Y : Type v}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsClosed {J : (E →ᵇ Y) × (E →ᵇ (E →L[𝕜] Y)) |
      ∀ x, HasFDerivAt (J.1 : E → Y) (J.2 x) x} :=
  Mx id uniformContinuous_id
lemma Kt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) :
    IsClosed {J : (Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F) |
      ∀ t : Set.Icc a b,
        HasDerivWithinAt (fun s : ℝ ↦ J.1 (Set.projIcc a b hab.le s))
          (J.2 t) (Set.Icc a b) t} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hjlim t
  have hv := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((continuous_fst.tendsto j).comp hjlim)).comp (Set.projIcc a b hab.le)
  have hd := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((continuous_snd.tendsto j).comp hjlim)).comp (Set.projIcc a b hab.le)
  have hinter : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ j.1 (Set.projIcc a b hab.le s))
        (j.2 (Set.projIcc a b hab.le x)) x := by
    intro x hx
    apply hasDerivAt_of_tendstoUniformlyOn
      (f := fun n s ↦ (J n).1 (Set.projIcc a b hab.le s))
      isOpen_Ioo hd.tendstoUniformlyOn _ _ hx
    · filter_upwards [] with n y hy
      have h := (hJ n ⟨y, Set.Ioo_subset_Icc_self hy⟩).hasDerivAt
        (Icc_mem_nhds hy.1 hy.2)
      simpa only [Function.comp_def, Set.projIcc_of_mem hab.le
        (Set.Ioo_subset_Icc_self hy)] using h
    · intro y _
      exact hv.tendsto_at y
  simpa only [Function.comp_def, Set.projIcc_val] using
    Kb
      (j.1.continuous.comp continuous_projIcc).continuousOn
      (j.2.continuous.comp continuous_projIcc).continuousOn hinter t.property
end As
end
end Ge
section Fv
section
namespace As
open Set
open scoped BoundedContinuousFunction
namespace Ad
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
lemma Ez {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (t : Icc a b) :
    IsClosed {p : (Bc (E := E) a b →ᵇ G) × (Bc (E := E) a b →ᵇ (E →L[ℝ] G)) |
      ∀ x, HasFDerivAt (fun y ↦ p.1 (Ai y t)) (p.2 (Ai x t)) x} := by
  simpa only [preimage_ofPred_eq, Prod.map_fst, Prod.map_snd,
    BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.compContinuous_apply,
    Function.comp_def, R5] using
    (Ox (𝕜 := ℝ) (E := E) (Y := G)).preimage
      ((BoundedContinuousFunction.continuous_compContinuous (Qg t)).prodMap
        (BoundedContinuousFunction.continuous_compContinuous (Qg t)))
end Ad
end As
end
end Fv
section Hg
section
noncomputable section
namespace As
open Set Filter Topology Ad
open scoped NNReal ENNReal BoundedContinuousFunction
variable (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
namespace Ac
variable (E F) (a b : ℝ)
local instance : NormedAddCommGroup (Bc (E := E) a b →ᵇ F) := inferInstance
local instance : NormedAddCommGroup (Bc (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (Bc (E := E) a b →ᵇ F) := inferInstance
local instance : NormedSpace ℝ (Bc (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ
    (Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (Aa α (Bc (E := E) a b) F) := inferInstance
abbrev Ru := WithLp 1
  (WithLp 1 ((Bc (E := E) a b →ᵇ F) × (Bc (E := E) a b →ᵇ (E →L[ℝ] F))) ×
    WithLp 1 (Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
      Aa α (Bc (E := E) a b) F))
variable {α E F a b}
def Gq : Ru α E F a b →L[ℝ] (Bc (E := E) a b →ᵇ F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
def Er : Ru α E F a b →L[ℝ] (Bc (E := E) a b →ᵇ (E →L[ℝ] F)) :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
def Ld : Ru α E F a b →L[ℝ]
    Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
def O6 : Ru α E F a b →L[ℝ] Aa α (Bc (E := E) a b) F :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
def At (hab : a ≤ b) (f : Bc (E := E) a b → F) (x : E) (t : ℝ) : F :=
  f (Ai x (projIcc a b hab t))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma Bo (hab : a ≤ b) (f : Bc (E := E) a b → F) (x : E) :
    At hab f x = fun t ↦ f (Ai x (projIcc a b hab t)) := (rfl)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp]
lemma Ue (hab : a ≤ b) (f g : Bc (E := E) a b → F) :
    At hab (f + g) = At hab f + At hab g := by
  funext x t
  simp only [Bo, Pi.add_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
lemma T9 (hab : a ≤ b) (c : ℝ) (f : Bc (E := E) a b → F) :
    At hab (c • f) = c • At hab f := by
  funext x t
  simp only [Bo, Pi.smul_apply]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Pn (hab : a ≤ b) {f : Bc (E := E) a b → F}
    (hf : Continuous f) : Continuous (fun p : ℝ × E => At hab f p.2 p.1) := by
  simpa only [Bo, Function.comp_def] using hf.comp (Gv.comp
    (continuous_snd.prodMk ((continuous_projIcc (h := hab)).comp continuous_fst)))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
lemma A9 (hab : a ≤ b) (f : Bc (E := E) a b → F)
    (x : E) (t : Icc a b) : At hab f x t = f (Ai x t) := by
  simp [At, projIcc_of_mem hab t.2]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma Dz (hab : a ≤ b) (f : Bc (E := E) a b → F) :
    (fun p : Bc (E := E) a b ↦
      At hab f (p : Ad E).space (Bg p)) = f :=
  funext fun p ↦ by rw [A9, A3]
def Je (hab : a < b) (J : Ru α E F a b) : Prop :=
  (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Gq J (Ai y t))
    (Er J (Ai x t)) x) ∧
  (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Er J (Ai y t))
    (Ld J (Ai x t)) x) ∧
  ∀ (x : E) (t : Icc a b), HasDerivWithinAt (At hab.le (Gq J) x)
    (O6 J (Ai x t)) (Icc a b) t
variable (α E F) in
def _root_.As.Ac (hab : a < b) : Type _ :=
  let Ru := WithLp 1
    (WithLp 1 ((Bc (E := E) a b →ᵇ F) × (Bc (E := E) a b →ᵇ (E →L[ℝ] F))) ×
      WithLp 1 (Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
        Aa α (Bc (E := E) a b) F))
  let Gq : Ru →L[ℝ] (Bc (E := E) a b →ᵇ F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let Er : Ru →L[ℝ] (Bc (E := E) a b →ᵇ (E →L[ℝ] F)) :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let Ld : Ru →L[ℝ]
      Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let O6 : Ru →L[ℝ] Aa α (Bc (E := E) a b) F :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let Je (J : Ru) : Prop :=
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Gq J (Ai y t))
      (Er J (Ai x t)) x) ∧
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Er J (Ai y t))
      (Ld J (Ai x t)) x) ∧
    ∀ (x : E) (t : Icc a b), HasDerivWithinAt (At hab.le (Gq J) x)
      (O6 J (Ai x t)) (Icc a b) t
  let graph : Submodule ℝ Ru :=
    { carrier := {J | Je J}
      zero_mem' := by
        constructor
        · intro t x
          simpa [Gq, Er] using hasFDerivAt_const (x := x) (c := (0 : F))
        constructor
        · intro t x
          simpa [Er, Ld] using
            hasFDerivAt_const (x := x) (c := (0 : E →L[ℝ] F))
        · intro x t
          simpa [Gq, O6, Bo] using
            (hasDerivWithinAt_const (x := (t : ℝ)) (s := Icc a b) (c := (0 : F)))
      add_mem' := by
        rintro J K ⟨hJ, hJ', hJt⟩ ⟨hK, hK', hKt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_add, BoundedContinuousFunction.add_apply, Pi.add_def] using
            (hJ t x).add (hK t x)
        · simpa only [map_add, BoundedContinuousFunction.add_apply,
            Aa.add_apply, Pi.add_def] using
            (hJ' t x).add (hK' t x)
        · simpa only [map_add, Bo, BoundedContinuousFunction.add_apply,
            Aa.add_apply, Pi.add_def] using (hJt x t).add (hKt x t)
      smul_mem' := by
        rintro c J ⟨hJ, hJ', hJt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply, Pi.smul_def] using
            (hJ t x).const_smul c
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply,
            Aa.smul_apply, Pi.smul_def] using
            (hJ' t x).const_smul c
        · simpa only [map_smul, Bo, BoundedContinuousFunction.smul_apply,
            Aa.smul_apply, Pi.smul_def] using (hJt x t).const_smul c }
  graph
variable {hab : a < b}
instance : NormedAddCommGroup (Ac α E F hab) := by
  unfold Ac
  infer_instance
instance : NormedSpace ℝ (Ac α E F hab) := by
  unfold Ac
  infer_instance
def Ra : Ac α E F hab →L[ℝ] Ru α E F a b :=
  (by unfold Ac; exact Submodule.subtypeL _)
def Cm : Ac α E F hab →L[ℝ] (Bc (E := E) a b →ᵇ F) :=
  Gq.comp Ra
def Ak : Ac α E F hab →L[ℝ]
    (Bc (E := E) a b →ᵇ (E →L[ℝ] F)) := Er.comp Ra
def Ae : Ac α E F hab →L[ℝ]
    Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) := Ld.comp Ra
def A0 : Ac α E F hab →L[ℝ]
    Aa α (Bc (E := E) a b) F := O6.comp Ra
instance : CoeFun (Ac α E F hab) fun _ ↦ Bc (E := E) a b → F :=
  ⟨fun f ↦ Cm f⟩
@[simp]
lemma J3 (f : Ac α E F hab) (p : Bc (E := E) a b) :
    Cm f p = f p := (rfl)
lemma add_apply (f g : Ac α E F hab) (p : Bc (E := E) a b) :
    (f + g) p = f p + g p := by
  simpa only [J3, BoundedContinuousFunction.add_apply] using
    congrArg (fun g : Bc (E := E) a b →ᵇ F ↦ g p) (Cm.map_add f g)
lemma smul_apply (c : ℝ) (f : Ac α E F hab) (p : Bc (E := E) a b) :
    (c • f) p = c • f p := by
  simpa only [J3, BoundedContinuousFunction.smul_apply] using
    congrArg (fun g : Bc (E := E) a b →ᵇ F ↦ g p) (Cm.map_smul c f)
lemma C0 (f : Ac α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ f (Ai y t)) (Ak f (Ai x t)) x := f.2.1 t x
lemma Bw (f : Ac α E F hab)
    (t : Icc a b) (x : E) : HasFDerivAt (fun y ↦ Ak f (Ai y t))
      (Ae f (Ai x t)) x := f.2.2.1 t x
lemma E8 (f : Ac α E F hab) (x : E) (t : Icc a b) :
    HasDerivWithinAt (At hab.le f x) (A0 f (Ai x t)) (Icc a b) t :=
  f.2.2.2 x t
@[simp]
lemma fderiv_eq (f : Ac α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fun y ↦ f (Ai y t)) x = Ak f (Ai x t) :=
  (f.C0 t x).fderiv
@[simp]
lemma Fi (f : Ac α E F hab)
    (t : Icc a b) (x : E) : fderiv ℝ (fun y ↦ Ak f (Ai y t)) x =
      Ae f (Ai x t) := (f.Bw t x).fderiv
@[simp]
lemma Hm (f : Ac α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ f (Ai y t)) x = Ae f (Ai x t) := by
  have hx : fderiv ℝ (fun y ↦ f (Ai y t)) =
      fun y ↦ Ak f (Ai y t) := funext (f.fderiv_eq t)
  rw [hx, f.Fi]
@[simp]
lemma derivWithin_eq (f : Ac α E F hab) (x : E) (t : Icc a b) :
    derivWithin (At hab.le f x) (Icc a b) t = A0 f (Ai x t) :=
  (f.E8 x t).derivWithin (uniqueDiffOn_Icc hab t t.2)
section Locality
variable {f g : Ac α E F hab} {U : Set (Bc (E := E) a b)}
end Locality
def mk (u : Bc (E := E) a b →ᵇ F) (ux : Bc (E := E) a b →ᵇ (E →L[ℝ] F))
    (uxx : Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F))
    (ut : Aa α (Bc (E := E) a b) F)
    (hx : ∀ t x, HasFDerivAt (fun y ↦ u (Ai y t)) (ux (Ai x t)) x)
    (hxx : ∀ t x, HasFDerivAt (fun y ↦ ux (Ai y t)) (uxx (Ai x t)) x)
    (ht : ∀ x (t : Icc a b), HasDerivWithinAt (At hab.le u x)
      (ut (Ai x t)) (Icc a b) t) : Ac α E F hab :=
  ⟨WithLp.toLp 1 (WithLp.toLp 1 (u, ux), WithLp.toLp 1 (uxx, ut)), hx, hxx, ht⟩
@[simp]
lemma Tm (u ux uxx ut hx hxx ht) :
    Cm (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = u := (rfl)
lemma mk_apply (u ux uxx ut hx hxx ht) (p : Bc (E := E) a b) :
    mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht p = u p := by
  rw [← J3, Tm]
@[simp]
lemma Me (u ux uxx ut hx hxx ht) :
    Ak (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ux :=
  (rfl)
@[simp]
lemma Fk (u ux uxx ut hx hxx ht) :
    Ae (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) =
      uxx := (rfl)
@[simp]
lemma No (u ux uxx ut hx hxx ht) :
    A0 (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ut := (rfl)
lemma ext {f g : Ac α E F hab} (h : ∀ p, f p = g p) : f = g := by
  have hv : Cm f = Cm g := DFunLike.ext _ _ h
  have hx : Ak f = Ak g := by
    apply DFunLike.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Ai x t = p := ⟨_, _, A3 p⟩
    rw [← f.fderiv_eq, ← g.fderiv_eq]
    exact congrArg (fun q : E → F ↦ fderiv ℝ q x) (funext fun y ↦ h (Ai y t))
  have hxx : Ae f = Ae g := by
    apply Aa.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Ai x t = p := ⟨_, _, A3 p⟩
    rw [← f.Fi, ← g.Fi, hx]
  have ht : A0 f = A0 g := by
    apply Aa.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Ai x t = p := ⟨_, _, A3 p⟩
    rw [← f.derivWithin_eq, ← g.derivWithin_eq]
    congr 1
    exact funext fun s ↦ h _
  apply Subtype.ext
  exact congrArg (WithLp.toLp 1) (Prod.ext
    (congrArg (WithLp.toLp 1) (Prod.ext hv hx))
    (congrArg (WithLp.toLp 1) (Prod.ext hxx ht)))
lemma R2 (f : Ac α E F hab) :
    ‖Ra f‖ = ‖f‖ := Submodule.norm_coe f
lemma norm_eq (f : Ac α E F hab) :
    ‖f‖ = ‖Cm f‖ + ‖Ak f‖ +
      (‖Ae f‖ + ‖A0 f‖) := by
  rw [← R2 f]
  simp only [WithLp.prod_norm_eq_add (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by norm_num),
    Real.rpow_one, ENNReal.toReal_one, one_div_one]
  rfl
lemma norm_def (f : Ac α E F hab) :
    ‖f‖ = ‖Cm f‖ + ‖Ak f‖ +
      (‖(Ae f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _)) +
      (‖(A0 f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((A0 f).toBoundedContinuousFunction : _ → _)) := by
  rw [norm_eq, Aa.norm_def, Aa.norm_def]
  ring
lemma Q8 (f : Ac α E F hab) : ‖Cm f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (Ak f), norm_nonneg (Ae f),
    norm_nonneg (A0 f)]
lemma iteratedFDeriv_two_apply (f : Ac α E F hab)
    (t : Icc a b) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y ↦ f (Ai y t)) x v =
      Ae f (Ai x t) (v 0) (v 1) := by
  rw [_root_.iteratedFDeriv_two_apply, f.Hm]
lemma P4 (f : Ac α E F hab)
    (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f (Ai y t)) x‖ =
      ‖Ae f (Ai x t)‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, f.Hm]
lemma Qo (t : Icc a b) : IsClosed {J : Ru α E F a b |
      ∀ x, HasFDerivAt (fun y ↦ Gq J (Ai y t))
        (Er J (Ai x t)) x} :=
  (Ez t).preimage
    (Gq.continuous.prodMk Er.continuous)
lemma Q4 (t : Icc a b) : IsClosed {J : Ru α E F a b |
      ∀ x, HasFDerivAt (fun y ↦ Er J (Ai y t))
        (Ld J (Ai x t)) x} := by
  simpa only [preimage_ofPred_eq, Function.comp_def,
    Aa.toBoundedContinuousFunctionCLM_apply,
    Aa.toBoundedContinuousFunction_apply] using
    (Ez (G := E →L[ℝ] F) t).preimage
      (Er.continuous.prodMk
        (Aa.toBoundedContinuousFunctionCLM.continuous.comp Ld.continuous))
lemma R1 (x : E) : IsClosed {J : Ru α E F a b |
      ∀ t : Icc a b, HasDerivWithinAt (At hab.le (Gq J) x)
        (O6 J (Ai x t)) (Icc a b) t} := by
    simpa only [preimage_ofPred_eq, Function.comp_def,
      BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.compContinuous_apply,
      Aa.toBoundedContinuousFunctionCLM_apply,
      Aa.toBoundedContinuousFunction_apply, Sv,
      Bo] using
      (Kt (F := F) hab).preimage
      (((BoundedContinuousFunction.continuous_compContinuous (So x)).comp
        Gq.continuous).prodMk
          ((BoundedContinuousFunction.continuous_compContinuous (So x)).comp
            (Aa.toBoundedContinuousFunctionCLM.continuous.comp O6.continuous)))
lemma Rh : IsClosed {J : Ru α E F a b | Je hab J} := by
  simpa only [Je, ofPred_and, ofPred_forall] using
    (isClosed_iInter (Qo (α := α) (E := E) (F := F))).inter
      ((isClosed_iInter (Q4 (α := α) (E := E) (F := F))).inter
        (isClosed_iInter (R1 (α := α) (E := E) (F := F) (hab := hab))))
instance [CompleteSpace F] : CompleteSpace (Ac α E F hab) := by
  unfold Ac
  exact (Rh (α := α) (E := E) (F := F) (hab := hab)).completeSpace_coe
end Ac
end As
end
end
end Hg
section E2
section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace As.Ad
variable {E F : Type*} {a b : ℝ}
lemma Ix [PseudoMetricSpace F]
    {v : Bc (E := E) a b → F} {β γ K D δ : ℝ≥0} (h : B6 β v ≤ K)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hγ : γ ≤ β) (hδ : 0 < δ) :
    B6 γ v ≤ ↑(K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) := by
  refine C4.2 fun x => ?_
  have hx : HolderOnWith K β (fun t => v (Ai x t)) univ :=
    fun t _ s _ => C4.1 h x t s
  exact fun t s => HolderOnWith.P6 (fun _ ht _ hs _ => hx.dist_le ht hs)
    (fun _ _ _ _ => hD _ _) hγ hδ t (mem_univ t) s (mem_univ s)
lemma Cq [MetricSpace E]
    [PseudoMetricSpace F] {v : Bc (E := E) a b → F} {α β₁ β₂ K₁ K₂ D δ₁ δ₂ : ℝ≥0}
    (h₁ : Da β₁ v ≤ K₁) (h₂ : B6 β₂ v ≤ K₂)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hα₁ : α ≤ β₁) (hα₂ : α / 2 ≤ β₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    eHolderNorm α v ≤ ↑(K₁ * δ₁ ^ ((β₁ : ℝ) - α) + D * δ₁ ^ (-(α : ℝ)) +
      (K₂ * δ₂ ^ ((β₂ : ℝ) - (α / 2 : ℝ≥0)) + D * δ₂ ^ (-((α / 2 : ℝ≥0) : ℝ)))) := by
  refine (F4 α v).trans ?_
  rw [ENNReal.coe_add]
  gcongr
  · refine Cs.2 fun t => ?_
    have ht : HolderOnWith K₁ β₁ (fun x => v (Ai x t)) univ :=
      fun x _ y _ => Cs.1 h₁ t x y
    exact fun x y => HolderOnWith.P6 (fun _ hx _ hy _ => ht.dist_le hx hy)
      (fun _ _ _ _ => hD _ _) hα₁ hδ₁ x (mem_univ x) y (mem_univ y)
  · exact Ix h₂ hD hα₂ hδ₂
lemma Jh [SeminormedAddCommGroup F] {w : E → ℝ → F} {C : ℝ≥0}
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w y t‖ ≤ C) (p q : Bc (E := E) a b) :
    dist (w (p : Ad E).space (Bg p))
      (w (q : Ad E).space (Bg q)) ≤ ((2 * C : ℝ≥0) : ℝ) := by
  have := add_le_add (hC (p : Ad E).space _ (Bg p).2)
    (hC (q : Ad E).space _ (Bg q).2)
  push_cast
  linarith [dist_le_norm_add_norm (w (p : Ad E).space (Bg p))
    (w (q : Ad E).space (Bg q))]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma H6 {w wₜ : E → ℝ → F} {C : ℝ≥0}
    (hw : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (w y) (wₜ y t) (Icc a b) t)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖wₜ y t‖ ≤ C) :
    B6 1
        (fun p : Bc (E := E) a b => w (p : Ad E).space (Bg p)) ≤ C := by
  refine C4.2 fun x t s => ?_
  have hlip := ((convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hw x)
    fun t ht => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC x t ht).to_restrict
  simpa only [C3, N7, Set.domRestrict_apply] using holderWith_one.2 hlip t s
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Fd {w : E → ℝ → F} {w' : E → ℝ → E →L[ℝ] F}
    {C : ℝ≥0} (hw : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (w · t) (w' y t) y)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w' y t‖ ≤ C) :
    Da 1
        (fun p : Bc (E := E) a b => w (p : Ad E).space (Bg p)) ≤ C := by
  refine Cs.2 fun t x y => ?_
  have hlip := lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z _ => (hw t t.2 z).hasFDerivWithinAt)
    fun z _ => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC z t t.2)
  simpa only [C3, N7] using holderWith_one.2 hlip x y
lemma Qb {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (2 * M₀ / ε + M₂ * ε) * ε ^ (((1 : ℝ≥0) : ℝ) - α) + 2 * M₀ * ε ^ (-(α : ℝ)) +
        (Mₜ * (ε ^ 2) ^ (((1 : ℝ≥0) : ℝ) - (α / 2 : ℝ≥0)) +
          2 * M₀ * (ε ^ 2) ^ (-((α / 2 : ℝ≥0) : ℝ))) +
      (M₂ * ε ^ (((1 : ℝ≥0) : ℝ) - α) + 2 * (2 * M₀ / ε + M₂ * ε) * ε ^ (-(α : ℝ)) +
        ((H₂ + Hₜ) * (ε ^ 2) ^ ((((1 + α) / 2 : ℝ≥0) : ℝ) - (α / 2 : ℝ≥0)) +
          2 * (2 * M₀ / ε + M₂ * ε) * (ε ^ 2) ^ (-((α / 2 : ℝ≥0) : ℝ)))) ≤
      6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀ := by
  rw [← NNReal.coe_le_coe]
  have hε' : (0 : ℝ) < ε := hε
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  have hsq : ∀ r : ℝ, ((ε : ℝ) ^ 2) ^ r = (ε : ℝ) ^ (2 * r) := fun r => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  have h₁ : (ε : ℝ) ^ (1 - (α : ℝ)) = ε * (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hε', Real.rpow_one]
  have h₂ : (ε : ℝ) ^ (2 * (1 - (α : ℝ) / 2)) = ε ^ 2 * (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [show 2 * (1 - (α : ℝ) / 2) = 2 + -α by ring, Real.rpow_add hε', Real.rpow_two]
  have h₃ : (ε : ℝ) ^ (2 * -((α : ℝ) / 2)) = (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [show 2 * -((α : ℝ) / 2) = -α by ring]
  have h₄ : (ε : ℝ) ^ (2 * ((1 + (α : ℝ)) / 2 - (α : ℝ) / 2)) = ε := by
    rw [show 2 * ((1 + (α : ℝ)) / 2 - (α : ℝ) / 2) = 1 by ring, Real.rpow_one]
  have h₅ : (ε : ℝ) ^ (-(1 + (α : ℝ))) = (ε : ℝ) ^ (-(α : ℝ)) / ε := by
    rw [neg_add, Real.rpow_add hε', Real.rpow_neg_one, inv_mul_eq_div]
  have hP : 1 ≤ (ε : ℝ) ^ (-(α : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε₁' (neg_nonpos.2 α.coe_nonneg)
  push_cast
  simp only [hsq, h₁, h₂, h₃, h₄, h₅]
  generalize (ε : ℝ) ^ (-(α : ℝ)) = P at hP ⊢
  rw [← sub_nonneg]
  have key : 6 * (ε * P) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * (P / ε) * M₀ -
      ((2 * M₀ / ε + M₂ * ε) * (ε * P) + 2 * M₀ * P + (Mₜ * (ε ^ 2 * P) + 2 * M₀ * P) +
        (M₂ * (ε * P) + 2 * (2 * M₀ / ε + M₂ * ε) * P + ((H₂ + Hₜ) * ε +
          2 * (2 * M₀ / ε + M₂ * ε) * P))) =
      M₂ * (ε * P * (1 - ε)) + Mₜ * (ε * P * (6 - ε)) + (H₂ + Hₜ) * (ε * (6 * P - 1)) +
        6 * M₀ * (P * (1 / ε - 1)) := by
    field_simp
    ring
  rw [key]
  have h1e : 1 ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε']; linarith
  have : 0 ≤ (1 : ℝ) - ε := by linarith
  have : 0 ≤ (6 : ℝ) - ε := by linarith
  have : 0 ≤ 6 * P - 1 := by linarith
  have : 0 ≤ 1 / (ε : ℝ) - 1 := by linarith
  positivity
variable {u : E → ℝ → F} {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F}
  {uₜ : E → ℝ → F}
lemma Nd {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hα : α ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hM₀ : ∀ y, ∀ t ∈ Icc a b, ‖u y t‖ ≤ M₀) (hM₂ : ∀ y, ∀ t ∈ Icc a b, ‖u'' y t‖ ≤ M₂)
    (hMₜ : ∀ y, ∀ t ∈ Icc a b, ‖uₜ y t‖ ≤ Mₜ)
    (hH₂ : eHolderNorm α
      (fun p : Bc (E := E) a b => u'' (p : Ad E).space (Bg p)) ≤ H₂)
    (hHₜ : eHolderNorm α
      (fun p : Bc (E := E) a b => uₜ (p : Ad E).space (Bg p)) ≤ Hₜ) :
    eHolderNorm α (fun p : Bc (E := E) a b => u (p : Ad E).space (Bg p)) +
        eHolderNorm α
          (fun p : Bc (E := E) a b => u' (p : Ad E).space (Bg p)) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀) := by
  have hS₂ := Fd hu'' hM₂
  set M₁ : ℝ≥0 := 2 * M₀ / ε + M₂ * ε with hM₁_def
  have hM₁ : ∀ y, ∀ t ∈ Icc a b, ‖u' y t‖ ≤ M₁ := fun y t ht => by
    have hlip : HolderWith M₂ 1 fun x => u' x t := fun x z => by
      simpa only [C3, N7] using Cs.1 hS₂ ⟨t, ht⟩ x z
    simpa [hM₁_def] using hlip.L4 (hu' t ht) (fun z => hM₀ z t ht)
      (NNReal.coe_pos.2 hε) y
  have hK : B6 ((1 + α) / 2)
      (fun p : Bc (E := E) a b => u' (p : Ad E).space (Bg p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (G6 α hu' hu'' huₜ).trans
      (add_le_add hH₂ hHₜ)
  have hα₂ : α / 2 ≤ 1 := (half_le_self α.coe_nonneg).trans hα
  have hα₂' : α / 2 ≤ (1 + α) / 2 := by gcongr; exact le_add_self
  have hε₂ : 0 < ε ^ 2 := by positivity
  have hU := Cq
    (Fd hu' hM₁)
    (H6 huₜ hMₜ) (Jh hM₀) hα
    hα₂ hε hε₂
  have hU' := Cq hS₂ hK
    (Jh hM₁) hα hα₂' hε hε₂
  refine (add_le_add hU hU').trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact Qb hε hε₁
end As.Ad
end
end
end E2
section Fl
section
noncomputable section
namespace As
open Set Ad
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Ac
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
lemma Qf (f : Ac α E F hab) {ε : ℝ} (hε : 0 < ε) :
    ‖Ak f‖ ≤
      2 * ‖Cm f‖ / ε + ‖(Ae f).toBoundedContinuousFunction‖ * ε := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, Ai x t = p := ⟨_, _, A3 p⟩
  have hlip : HolderWith ‖(Ae f).toBoundedContinuousFunction‖₊ 1
      fun y ↦ Ak f (Ai y t) := by
    refine holderWith_one.2 (lipschitzWith_of_nnnorm_fderiv_le
      (fun y ↦ (f.Bw t y).differentiableAt) fun y ↦ ?_)
    rw [f.Fi, ← Aa.toBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.nnnorm_coe_le_nnnorm _ _
  simpa using hlip.L4 (f.C0 t)
    (fun y ↦ (Cm f).norm_coe_le_norm (Ai y t)) hε x
lemma B8 (hα : α ≤ 1)
    (f : Ac α E F hab) {ε : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    eHolderNorm α (Cm f : Bc (E := E) a b → F) +
        eHolderNorm α (Ak f : Bc (E := E) a b → E →L[ℝ] F) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) *
          (‖(Ae f).toBoundedContinuousFunction‖₊ +
            ‖(A0 f).toBoundedContinuousFunction‖₊ +
            nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _) +
            nnHolderNorm α ((A0 f).toBoundedContinuousFunction : _ → _)) +
        14 * ε ^ (-(1 + (α : ℝ))) * ‖Cm f‖₊) := by
  have hx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ At hab.le f z t)
        (At hab.le (Ak f) y t) y := by
    intro t ht y
    simpa [Bo, projIcc_of_mem hab.le ht] using f.C0 ⟨t, ht⟩ y
  have hxx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ At hab.le (Ak f) z t)
        (At hab.le (Ae f) y t) y := by
    intro t ht y
    simpa [Bo, projIcc_of_mem hab.le ht] using
      f.Bw ⟨t, ht⟩ y
  have ht : ∀ y, ∀ t ∈ Icc a b,
      HasDerivWithinAt (At hab.le f y)
        (At hab.le (A0 f) y t) (Icc a b) t := by
    intro y t ht
    simpa [Bo, projIcc_of_mem hab.le ht] using f.E8 y ⟨t, ht⟩
  have h := Ad.Nd hα hε hε₁ hx hxx ht
    (M₀ := ‖Cm f‖₊) (M₂ := ‖(Ae f).toBoundedContinuousFunction‖₊)
    (Mₜ := ‖(A0 f).toBoundedContinuousFunction‖₊)
    (H₂ := nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _))
    (Hₜ := nnHolderNorm α ((A0 f).toBoundedContinuousFunction : _ → _))
    (fun y t _ ↦ by
      rw [Bo, coe_nnnorm]
      exact (Cm f).norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [Bo, Aa.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (Ae f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [Bo, Aa.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (A0 f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (by
      rw [Dz, ← Aa.coe_toBoundedContinuousFunction,
        (Ae f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
    (by
      rw [Dz, ← Aa.coe_toBoundedContinuousFunction,
        (A0 f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
  rwa [Dz, Dz] at h
lemma P2 (hα : α ≤ 1) (f : Ac α E F hab) :
    MemHolder α (Cm f : Bc (E := E) a b → F) := by
  have h := B8 hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_self_add.trans h).trans_lt ENNReal.coe_lt_top)
lemma Ku (hα : α ≤ 1) (f : Ac α E F hab) :
    MemHolder α (Ak f : Bc (E := E) a b → E →L[ℝ] F) := by
  have h := B8 hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_add_self.trans h).trans_lt ENNReal.coe_lt_top)
lemma F3 (hα : α ≤ 1)
    (f : Ac α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖Cm f‖ + nnHolderNorm α (Cm f : Bc (E := E) a b → F) +
        (‖Ak f‖ +
          nnHolderNorm α (Ak f : Bc (E := E) a b → E →L[ℝ] F)) ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖Cm f‖ := by
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε := NNReal.coe_pos.1 hε
  have h := B8 hα f hε' hε₁
  rw [← (P2 hα f).coe_nnHolderNorm_eq_eHolderNorm,
    ← (Ku hα f).coe_nnHolderNorm_eq_eHolderNorm, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h
  push_cast at h
  have hN : ‖(Ae f).toBoundedContinuousFunction‖ +
      ‖(A0 f).toBoundedContinuousFunction‖ +
      nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _) +
      nnHolderNorm α ((A0 f).toBoundedContinuousFunction : _ → _) ≤ ‖f‖ := by
    rw [norm_def]
    linarith [norm_nonneg (Cm f), norm_nonneg (Ak f)]
  have hM₂ : ‖(Ae f).toBoundedContinuousFunction‖ ≤ ‖f‖ :=
    le_trans (by linarith [NNReal.coe_nonneg (nnHolderNorm α
      ((Ae f).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm α ((A0 f).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (A0 f).toBoundedContinuousFunction]) hN
  have hD := f.Qf hε
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  have hpow₁ : (ε : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε₁' (by linarith [α.coe_nonneg] :
      1 - (α : ℝ) ≤ 1)
  have hpow₂ : (ε : ℝ)⁻¹ ≤ ε ^ (-(1 + (α : ℝ))) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁'
      (by linarith [α.coe_nonneg] : -(1 + (α : ℝ)) ≤ -1)
  have hpow₃ : (1 : ℝ) ≤ ε ^ (-(1 + (α : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁' (by linarith [α.coe_nonneg])
  have hM₀ := norm_nonneg (Cm f)
  have hf := norm_nonneg f
  have hP : (0 : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by positivity
  have hdiv : 2 * ‖Cm f‖ / ε = 2 * (ε : ℝ)⁻¹ * ‖Cm f‖ := by ring
  rw [hdiv] at hD
  nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 6 * ε ^ (1 - (α : ℝ))),
    mul_le_mul_of_nonneg_right hpow₂ hM₀, mul_le_mul_of_nonneg_right hpow₃ hM₀,
    mul_le_mul hpow₁ hM₂ (norm_nonneg _) hP]
def Fz (hα : α ≤ 1) :
    Ac α E F hab →L[ℝ] Aa α (Bc (E := E) a b) F :=
  LinearMap.mkContinuous
    { toFun f := Aa.Ar (Cm f) (P2 hα f)
      map_add' f g := Aa.ext fun p ↦ by simp [Aa.add_apply]
      map_smul' c f := Aa.ext fun p ↦ by simp [Aa.smul_apply] }
    24 fun f ↦ by
      have h := F3 hα f one_pos le_rfl
      have hD := add_nonneg (norm_nonneg (Ak f)) (NNReal.coe_nonneg
        (nnHolderNorm α (Ak f : Bc (E := E) a b → E →L[ℝ] F)))
      have hv := Q8 f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Aa.norm_def,
        Aa.Bq]
      simp only [Real.one_rpow] at h
      linarith
def Ch (hα : α ≤ 1) :
    Ac α E F hab →L[ℝ] Aa α (Bc (E := E) a b) (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun f := Aa.Ar (Ak f)
        (Ku hα f)
      map_add' f g := Aa.ext fun p ↦ by simp [Aa.add_apply]
      map_smul' c f := Aa.ext fun p ↦ by simp [Aa.smul_apply] }
    24 fun f ↦ by
      have h := F3 hα f one_pos le_rfl
      have hV := add_nonneg (norm_nonneg (Cm f)) (NNReal.coe_nonneg
        (nnHolderNorm α (Cm f : Bc (E := E) a b → F)))
      have hv := Q8 f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Aa.norm_def,
        Aa.Bq]
      simp only [Real.one_rpow] at h
      linarith
@[simp]
lemma Iy (hα : α ≤ 1)
    (f : Ac α E F hab) :
    (Fz hα f).toBoundedContinuousFunction = Cm f := by
  simp [Fz]
@[simp]
lemma Gd (hα : α ≤ 1) (f : Ac α E F hab)
    (p : Bc (E := E) a b) : Fz hα f p = f p := by
  rw [← Aa.toBoundedContinuousFunction_apply, Iy,
    J3]
@[simp]
lemma Go (hα : α ≤ 1)
    (f : Ac α E F hab) :
    (Ch hα f).toBoundedContinuousFunction = Ak f := by
  simp [Ch]
@[simp]
lemma Dp (hα : α ≤ 1) (f : Ac α E F hab)
    (p : Bc (E := E) a b) : Ch hα f p = Ak f p := by
  rw [← Aa.toBoundedContinuousFunction_apply,
    Go]
end Ac
end As
end
end
end Fl
section Jy
section
noncomputable section
namespace As
open scoped NNReal BoundedContinuousFunction
universe u v
variable (k : ℕ) (α : ℝ≥0) (E : Type u) (F : Type v)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance Ap.Ph (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance
def Ap : Type _ :=
  let field (i : Fin (k + 1)) :
      WithLp 1 ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
        Aa α E (E [×k]→L[ℝ] F)) →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
    Fin.lastCases (motive := fun i : Fin (k + 1) ↦ WithLp 1
        ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
          Aa α E (E [×k]→L[ℝ] F)) →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
      (Aa.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
      (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i
  let graph : Submodule ℝ (WithLp 1 ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
      Aa α E (E [×k]→L[ℝ] F))) :=
    { carrier := {J | ∀ (j : Fin k) (x : E),
        HasFDerivAt (field j.castSucc J : E → E [×j]→L[ℝ] F)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
            (field j.succ J x)) x}
      zero_mem' := fun j x ↦ by
        simp only [map_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
        exact hasFDerivAt_const (x := x) (c := (0 : E [×j]→L[ℝ] F))
      add_mem' := fun {J K} hJ hK j x ↦ by
        simp only [Set.mem_ofPred_eq, map_add, BoundedContinuousFunction.coe_add,
          Pi.add_apply] at hJ hK ⊢
        exact (hJ j x).add (hK j x)
      smul_mem' := fun c {J} hJ j x ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, BoundedContinuousFunction.coe_smul] at hJ ⊢
        exact (hJ j x).const_smul c }
  graph
namespace Ap
variable {k α E F}
variable (k α E F) in
abbrev Ru := WithLp 1
  ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) × Aa α E (E [×k]→L[ℝ] F))
def Ou (i : Fin (k + 1)) : Ru k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
  Fin.lastCases (motive := fun i : Fin (k + 1) ↦ Ru k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
    (Aa.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i
lemma Kz (j : Fin k) (J : Ru k α E F) :
    Ou j.castSucc J = J.ofLp.1 j :=
  congrArg (· J) (Fin.lastCases_castSucc (motive := fun i : Fin (k + 1) ↦
    Ru k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F))) j)
lemma Np (J : Ru k α E F) :
    Ou (Fin.last k) J = J.ofLp.2.toBoundedContinuousFunction :=
  (congrArg (· J) (Fin.lastCases_last (motive := fun i : Fin (k + 1) ↦
    Ru k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
    (last := Aa.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (cast := fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)))).trans (by simp)
variable (E F) in
def Qc (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [×j]→L[ℝ] F) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).toContinuousLinearEquiv
lemma Sk (j : ℕ) (g : E [×j + 1]→L[ℝ] F) :
    Qc E F j g = g.curryLeft := by
  ext x v
  simp [Qc]
def Je (J : Ru k α E F) : Prop :=
  ∀ (j : Fin k) (x : E), HasFDerivAt (Ou j.castSucc J : E → E [×j]→L[ℝ] F)
    (Qc E F j (Ou j.succ J x)) x
def equivSubtype : Ap k α E F ≃ {J : Ru k α E F // Je J} :=
  Equiv.refl _
def Rp (f : Ap k α E F) : Ru k α E F := (equivSubtype f).1
def mk (J : Ru k α E F) (hJ : Je J) : Ap k α E F :=
  equivSubtype.symm ⟨J, hJ⟩
lemma Sw : Function.Injective (Rp (k := k) (α := α) (E := E) (F := F)) :=
  fun _ _ h ↦ equivSubtype.injective (Subtype.ext h)
lemma Ut (J : Ru k α E F) (hJ) : Rp (mk J hJ) = J := by
  rw [Rp, mk, Equiv.apply_symm_apply]
lemma R0 (f : Ap k α E F) (j : Fin k) (x : E) :
    HasFDerivAt (Ou j.castSucc (Rp f) : E → E [×j]→L[ℝ] F)
      (Qc E F j (Ou j.succ (Rp f) x)) x :=
  (equivSubtype f).2 j x
instance instNormedAddCommGroup : NormedAddCommGroup (Ap k α E F) := by
  unfold Ap
  infer_instance
instance instNormedSpace : NormedSpace ℝ (Ap k α E F) := by
  unfold Ap
  infer_instance
lemma R2 (f : Ap k α E F) : ‖Rp f‖ = ‖f‖ :=
  Submodule.norm_coe f
def Ra : Ap k α E F →L[ℝ] Ru k α E F := by
  unfold Ap
  exact Submodule.subtypeL _
lemma Ts (f : Ap k α E F) : Ra f = Rp f :=
  rfl
def iteratedFDeriv (f : Ap k α E F) (i : Fin (k + 1)) : E →ᵇ (E [×i]→L[ℝ] F) :=
  Ou i (Rp f)
def D4 (f : Ap k α E F) : Aa α E (E [×k]→L[ℝ] F) :=
  (Rp f).ofLp.2
def toFun (f : Ap k α E F) (x : E) : F :=
  (f.iteratedFDeriv ⟨0, k.succ_pos⟩ x).curry0
def series (f : Ap k α E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m ↦ if h : m < k + 1 then f.iteratedFDeriv ⟨m, h⟩ x else 0
lemma L7 (f : Ap k α E F) (x : E) {m : ℕ} (h : m < k + 1) :
    series f x m = f.iteratedFDeriv ⟨m, h⟩ x := by
  simp [series, h]
lemma Nr (f : Ap k α E F) :
    HasFTaylorSeriesUpTo k f.toFun (series f) where
  zero_eq x := by
    rw [L7 f x k.succ_pos, toFun]
  fderiv m hm x := by
    have hmk : m < k := by exact_mod_cast hm
    have hfun : (fun y ↦ series f y m) = (Ou (⟨m, hmk⟩ : Fin k).castSucc (Rp f) : _) :=
      funext fun y ↦ L7 f y (by omega)
    rw [hfun, L7 f x (by omega), ← Sk]
    exact R0 f ⟨m, hmk⟩ x
  cont m hm := by
    have hmk : m < k + 1 := by
      have : m ≤ k := by exact_mod_cast hm
      omega
    have hfun : (fun y ↦ series f y m) = (f.iteratedFDeriv ⟨m, hmk⟩ : _) :=
      funext fun y ↦ L7 f y hmk
    rw [hfun]
    exact (f.iteratedFDeriv ⟨m, hmk⟩).continuous
lemma Jl (f : Ap k α E F) (i : Fin (k + 1)) (x : E) :
    _root_.iteratedFDeriv ℝ i f.toFun x = f.iteratedFDeriv i x := by
  rw [← (Nr f).eq_iteratedFDeriv (by exact_mod_cast i.is_le) x,
    L7 f x i.2]
lemma toFun_injective : Function.Injective (toFun (k := k) (α := α) (E := E) (F := F)) := by
  intro f g hfg
  have hfield : ∀ i, f.iteratedFDeriv i = g.iteratedFDeriv i := fun i ↦ by
    ext1 x
    rw [← Jl, ← Jl, hfg]
  apply Sw
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · apply WithLp.ofLp_injective 1
    funext j
    have := hfield j.castSucc
    rwa [iteratedFDeriv, iteratedFDeriv, Kz, Kz] at this
  · apply Aa.ext
    intro x
    have := DFunLike.congr_fun (hfield (Fin.last k)) x
    rwa [iteratedFDeriv, iteratedFDeriv, Np, Np,
      Aa.toBoundedContinuousFunction_apply,
      Aa.toBoundedContinuousFunction_apply] at this
instance instFunLike : FunLike (Ap k α E F) E F where
  coe := toFun
  coe_injective := toFun_injective
@[simp]
lemma toFun_eq_coe (f : Ap k α E F) : f.toFun = ⇑f :=
  (rfl)
lemma ext {f g : Ap k α E F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
lemma iteratedFDeriv_eq (f : Ap k α E F) (i : Fin (k + 1)) (x : E) :
    _root_.iteratedFDeriv ℝ i f x = f.iteratedFDeriv i x :=
  Jl f i x
@[simp]
lemma T3 (f : Ap k α E F) (i : Fin (k + 1)) :
    ⇑(f.iteratedFDeriv i) = _root_.iteratedFDeriv ℝ i f :=
  funext fun x ↦ (iteratedFDeriv_eq f i x).symm
lemma contDiff (f : Ap k α E F) : ContDiff ℝ k f :=
  (Nr f).contDiff
@[simp]
lemma Gn (f : Ap k α E F) :
    f.D4.toBoundedContinuousFunction = f.iteratedFDeriv (Fin.last k) := by
  rw [iteratedFDeriv, Np, D4]
lemma Oy (f : Ap k α E F) (x : E) :
    f.D4 x = _root_.iteratedFDeriv ℝ k f x := by
  rw [← Aa.toBoundedContinuousFunction_apply,
    Gn]
  exact (iteratedFDeriv_eq f (Fin.last k) x).symm
@[simp]
lemma Kp (f : Ap k α E F) :
    (f.D4 : E → E [×k]→L[ℝ] F) = _root_.iteratedFDeriv ℝ k f :=
  funext (Oy f)
lemma Pt (f : Ap k α E F) :
    MemHolder α (_root_.iteratedFDeriv ℝ k f) := by
  rw [← Kp, ← Aa.coe_toBoundedContinuousFunction]
  exact f.D4.memHolder
lemma norm_eq (f : Ap k α E F) :
    ‖f‖ = ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ +
      nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) := by
  rw [← R2, WithLp.prod_norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_castSucc,
    Aa.norm_def, ← Kp, ← Aa.coe_toBoundedContinuousFunction,
    add_assoc]
  simp only [iteratedFDeriv, Kz, Np, D4,
    WithLp.ofLp_fst, WithLp.ofLp_snd]
lemma Gj (f : Ap k α E F) (x : E) :
    ‖f x‖ ≤ ‖f.iteratedFDeriv 0‖ := by
  calc ‖f x‖ = ‖f.iteratedFDeriv 0 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_zero, norm_iteratedFDeriv_zero]
    _ ≤ _ := (f.iteratedFDeriv 0).norm_coe_le_norm x
lemma Gk (f : Ap (k + 1) α E F) (x : E) :
    ‖fderiv ℝ f x‖ ≤ ‖f.iteratedFDeriv 1‖ := by
  calc ‖fderiv ℝ f x‖ = ‖f.iteratedFDeriv 1 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_one, norm_iteratedFDeriv_one]
    _ ≤ _ := (f.iteratedFDeriv 1).norm_coe_le_norm x
lemma Dd (f : Ap (k + 2) α E F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖f.iteratedFDeriv 2‖ := by
  calc ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖f.iteratedFDeriv 2 x‖ := by
        rw [← iteratedFDeriv_eq, Fin.val_two, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    _ ≤ _ := (f.iteratedFDeriv 2).norm_coe_le_norm x
lemma N4 (f : Ap (k + 1) α E F) : ContDiff ℝ k (fderiv ℝ f) :=
  f.contDiff.fderiv_right (by norm_cast)
lemma G4 (f : Ap 2 α E F) :
    HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 f)) α (fderiv ℝ (fderiv ℝ f)) := by
  have he : (fun x ↦ Bn ℝ E F (_root_.iteratedFDeriv ℝ 2 f x)) =
      fderiv ℝ (fderiv ℝ f) :=
    funext fun x ↦ Gh _ x
  simpa [Function.comp_def, he] using
    (Bn ℝ E F).isometry.lipschitz.holderWith.comp
      f.Pt.holderWith
def Ic (i : Fin (k + 1)) :
    Ap k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
  (Ou i).comp Ra
@[simp]
lemma Iu (i : Fin (k + 1)) (f : Ap k α E F) :
    Ic i f = f.iteratedFDeriv i := by
  rw [Ic, ContinuousLinearMap.comp_apply, Ts, iteratedFDeriv]
@[simp]
lemma iteratedFDeriv_zero (i : Fin (k + 1)) :
    (0 : Ap k α E F).iteratedFDeriv i = 0 := by
  simpa only [Iu] using (Ic (α := α) (E := E) (F := F) i).map_zero
@[simp]
lemma iteratedFDeriv_add (f g : Ap k α E F) (i : Fin (k + 1)) :
    (f + g).iteratedFDeriv i = f.iteratedFDeriv i + g.iteratedFDeriv i := by
  simpa only [Iu] using (Ic i).map_add f g
@[simp]
lemma Ri (c : ℝ) (f : Ap k α E F) (i : Fin (k + 1)) :
    (c • f).iteratedFDeriv i = c • f.iteratedFDeriv i := by
  simpa only [Iu] using (Ic i).map_smul c f
@[simp]
lemma coe_zero : ⇑(0 : Ap k α E F) = 0 := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_zero, Pi.zero_apply,
    FunLike.coe_zero]
  simp
@[simp]
lemma coe_add (f g : Ap k α E F) : ⇑(f + g) = f + g := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_add, Pi.add_apply,
    BoundedContinuousFunction.add_apply]
  simp
@[simp]
lemma coe_smul (c : ℝ) (f : Ap k α E F) : ⇑(c • f) = c • ⇑f := by
  ext x
  simp only [← toFun_eq_coe, toFun, Ri, Pi.smul_apply,
    BoundedContinuousFunction.smul_apply]
  simp
def Ua {G : Type*} [NormedAddCommGroup G] (g : E → G) (hg : Continuous g)
    (hbdd : ∃ C, ∀ x, ‖g x‖ ≤ C) : E →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup g hg hbdd.choose hbdd.choose_spec
def Tl (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : Ru k α E F :=
  WithLp.toLp 1
    (WithLp.toLp 1 fun j : Fin k ↦ Ua (_root_.iteratedFDeriv ℝ j f)
        (hf.continuous_iteratedFDeriv (by exact_mod_cast j.2.le)) (hbdd j j.2.le),
      Aa.Ar
        (Ua (_root_.iteratedFDeriv ℝ k f) (hf.continuous_iteratedFDeriv le_rfl)
          (hbdd k le_rfl)) hholder)
lemma Qd (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) (i : Fin (k + 1)) (x : E) :
    Ou i (Tl f hf hbdd hholder) x = _root_.iteratedFDeriv ℝ i f x := by
  induction i using Fin.lastCases with
  | last =>
    rw [Np]
    simp [Tl, Ua]
  | cast j =>
    rw [Kz]
    simp [Tl, Ua]
lemma Sn (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    Je (Tl f hf hbdd hholder) := fun j x ↦ by
  have hfun : (Ou j.castSucc (Tl f hf hbdd hholder) : E → E [×j]→L[ℝ] F) =
      _root_.iteratedFDeriv ℝ j f :=
    funext (Qd f hf hbdd hholder j.castSucc)
  have h := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast j.2) x).hasFDerivAt
  rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
  rw [hfun, Qd]
  exact h
def R3 (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : Ap k α E F :=
  mk (Tl f hf hbdd hholder) (Sn f hf hbdd hholder)
@[simp]
lemma S0 (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    ⇑(R3 f hf hbdd hholder) = f := by
  ext x
  rw [← toFun_eq_coe, toFun, iteratedFDeriv, R3, Ut, Qd,
    iteratedFDeriv_zero_eq_comp]
  simp
end Ap
end As
end
end
end Jy
section G2
section
noncomputable section
namespace As.Ac
open Set Ad
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
lemma Qm (f : Ac α E F hab) (t : Icc a b) :
    ContDiff ℝ 2 (fun x ↦ f (Ai x t)) := by
  have hx : _root_.fderiv ℝ (fun x ↦ f (Ai x t)) =
      fun x ↦ Ak f (Ai x t) := funext (f.fderiv_eq t)
  have hxx : _root_.fderiv ℝ (_root_.fderiv ℝ fun x ↦ f (Ai x t)) =
      fun x ↦ Ae f (Ai x t) :=
    funext (f.Hm t)
  have hc : Continuous (fun x : E ↦ Ai x t) :=
    Gv.comp (continuous_id.prodMk continuous_const)
  rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (f.C0 t x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_fderiv, hxx, hx]
  exact ⟨fun x ↦ (f.Bw t x).differentiableAt,
    (Ae f).continuous.comp hc⟩
lemma Ef
    (f : Ac α E F hab) (t : Icc a b) :
    HolderWith (nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _))
      α (iteratedFDeriv ℝ 2 (fun x ↦ f (Ai x t))) := by
  have hh : HolderWith
      (nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _))
      α (fun x : E ↦ Ae f (Ai x t)) := by
    intro x y
    simpa [Gx] using
      (Ae f).memHolder.holderWith (Ai x t) (Ai y t)
  have he : (fun x ↦ (Bn ℝ E F).symm
      (Ae f (Ai x t))) =
      iteratedFDeriv ℝ 2 (fun x ↦ f (Ai x t)) := by
    funext x
    ext v
    rw [H9, f.iteratedFDeriv_two_apply]
  simpa [Function.comp_def, he] using
    (Bn ℝ E F).symm.isometry.lipschitz.holderWith.comp hh
lemma Ey
    (f : Ac α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 0 (fun y ↦ f (Ai y t)) x‖ ≤ ‖Cm f‖ := by
  simpa using (Cm f).norm_coe_le_norm (Ai x t)
lemma E0
    (f : Ac α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ f (Ai y t)) x‖ ≤ ‖Ak f‖ := by
  simpa using (Ak f).norm_coe_le_norm (Ai x t)
lemma E1
    (f : Ac α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f (Ai y t)) x‖ ≤
      ‖(Ae f).toBoundedContinuousFunction‖ := by
  simpa [f.P4 t x] using
    (Ae f).toBoundedContinuousFunction.norm_coe_le_norm (Ai x t)
lemma Ko
    (f : Ac α E F hab) (t : Icc a b) :
    ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ f (Ai y t)) x‖ ≤ C := by
  intro i hi
  interval_cases i
  · exact ⟨_, Ey f t⟩
  · exact ⟨_, E0 f t⟩
  · exact ⟨_, E1 f t⟩
def Bx (f : Ac α E F hab) (t : Icc a b) :
    Ap 2 α E F :=
  Ap.R3 (fun x ↦ f (Ai x t)) (f.Qm t)
    (Ko f t)
    (f.Ef t).memHolder
lemma Jz (f : Ac α E F hab) (t : Icc a b) :
    ⇑(f.Bx t) = fun x ↦ f (Ai x t) :=
  Ap.S0 _ _ _ _
@[simp]
lemma T8 (f : Ac α E F hab) (t : Icc a b) (x : E) :
    f.Bx t x = f (Ai x t) := by
  simp [Bx]
@[simp]
lemma T0 (f : Ac α E F hab) (t : Icc a b) (x : E) :
    _root_.fderiv ℝ (f.Bx t) x = Ak f (Ai x t) := by
  rw [Jz, f.fderiv_eq]
@[simp]
lemma Rc (f : Ac α E F hab)
    (t : Icc a b) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (f.Bx t) x v =
      Ae f (Ai x t) (v 0) (v 1) := by
  rw [Jz, f.iteratedFDeriv_two_apply]
lemma Dy
    (f : Ac α E F hab) (t : Icc a b) (i : Fin 3)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖iteratedFDeriv ℝ (i : ℕ) (fun y ↦ f (Ai y t)) x‖ ≤ C) :
    ‖(f.Bx t).iteratedFDeriv i‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [← Ap.iteratedFDeriv_eq, Jz]
  exact h x
lemma Iv
    (f : Ac α E F hab) (t : Icc a b) :
    ‖(f.Bx t).iteratedFDeriv 0‖ ≤ ‖Cm f‖ :=
  Dy f t 0 (norm_nonneg (Cm f))
    (Ey f t)
lemma I8
    (f : Ac α E F hab) (t : Icc a b) :
    ‖(f.Bx t).iteratedFDeriv 1‖ ≤ ‖Ak f‖ :=
  Dy f t 1 (norm_nonneg (Ak f))
    (E0 f t)
lemma I9
    (f : Ac α E F hab) (t : Icc a b) :
    ‖(f.Bx t).iteratedFDeriv 2‖ ≤
      ‖(Ae f).toBoundedContinuousFunction‖ :=
  Dy f t 2
    (norm_nonneg (Ae f).toBoundedContinuousFunction)
    (E1 f t)
lemma Q7 (f : Ac α E F hab) (t : Icc a b) :
    ‖f.Bx t‖ ≤ ‖f‖ := by
  have h0 := f.Iv t
  have h1 := f.I8 t
  have h2 := f.I9 t
  have hh := (f.Ef t).nnholderNorm_le
  have hh' : (nnHolderNorm α (iteratedFDeriv ℝ 2 (fun x ↦ f (Ai x t))) : ℝ) ≤
      nnHolderNorm α ((Ae f).toBoundedContinuousFunction : _ → _) :=
    NNReal.coe_le_coe.mpr hh
  rw [Ap.norm_eq, Jz, Fin.sum_univ_three]
  have hn := f.norm_def
  have ht := (A0 f).norm_def
  linarith [norm_nonneg (A0 f)]
def In (t : Icc a b) :
    Ac α E F hab →L[ℝ] Ap 2 α E F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.Bx t
      map_add' := fun f g ↦ by
        apply Ap.ext
        intro x
        simp [Ap.coe_add]
      map_smul' := fun c f ↦ by
        apply Ap.ext
        intro x
        simp [Ap.coe_smul] }
    1 (fun f ↦ by simpa using f.Q7 t)
@[simp]
lemma Rl (t : Icc a b) (f : Ac α E F hab) :
    In t f = f.Bx t := (rfl)
@[simp]
lemma Uj (f g : Ac α E F hab) (t : Icc a b) :
    (f + g).Bx t = f.Bx t + g.Bx t :=
  (In t).map_add f g
@[simp]
lemma Uk (f g : Ac α E F hab) (t : Icc a b) :
    (f - g).Bx t = f.Bx t - g.Bx t :=
  (In t).map_sub f g
@[simp]
lemma Uc (c : ℝ) (f : Ac α E F hab) (t : Icc a b) :
    (c • f).Bx t = c • f.Bx t :=
  (In t).map_smul c f
@[simp]
lemma Ud (t : Icc a b) :
    (0 : Ac α E F hab).Bx t = 0 :=
  (In t).map_zero
section Lu
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end Lu
end As.Ac
namespace As.Qa
open Set Ad
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
section Lu
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end Lu
end As.Qa
end
end
end G2
section Hs
section
open Set
open scoped NNReal ENNReal
namespace ContinuousLinearMap
variable {𝕜 𝕜₂ 𝕜₃ X E F G : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [PseudoEMetricSpace X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜₃ G]
  {σ₁₃ : 𝕜 →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomIsometric σ₁₃] [RingHomIsometric σ₂₃]
lemma Q3 (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
    {α Kf Kg Mf Mg : ℝ≥0} {f : X → E} {g : X → F} {s : Set X}
    (hf : HolderOnWith Kf α f s) (hg : HolderOnWith Kg α g s)
    (hfnorm : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgnorm : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    HolderOnWith (‖B‖₊ * (Mf * Kg + Mg * Kf)) α (fun x ↦ B (f x) (g x)) s := by
  intro x hx y hy
  have hsplit : B (f x) (g x) - B (f y) (g y) =
      B (f x) (g x - g y) + B (f x - f y) (g y) := by
    simp only [map_sub, sub_apply]
    abel
  have hle : ‖B (f x) (g x) - B (f y) (g y)‖ ≤
      ‖B‖ * ‖f x‖ * ‖g x - g y‖ + ‖B‖ * ‖f x - f y‖ * ‖g y‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
  calc
    edist (B (f x) (g x)) (B (f y) (g y)) ≤
        ‖B‖₊ * ‖f x‖₊ * edist (g x) (g y) + ‖B‖₊ * edist (f x) (f y) * ‖g y‖₊ := by
      simp only [edist_nndist, nndist_eq_nnnorm]
      exact_mod_cast hle
    _ ≤ ‖B‖₊ * Mf * (Kg * edist x y ^ (α : ℝ)) + ‖B‖₊ * (Kf * edist x y ^ (α : ℝ)) * Mg := by
      gcongr
      · exact_mod_cast hfnorm x hx
      · exact hg.edist_le hx hy
      · exact hf.edist_le hx hy
      · exact_mod_cast hgnorm y hy
    _ = _ := by
      push_cast
      ring
lemma Ow (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
    {α Kf Kg Mf Mg : ℝ≥0} {f : X → E} {g : X → F}
    (hf : HolderWith Kf α f) (hg : HolderWith Kg α g)
    (hfnorm : ∀ x, ‖f x‖ ≤ Mf) (hgnorm : ∀ x, ‖g x‖ ≤ Mg) :
    HolderWith (‖B‖₊ * (Mf * Kg + Mg * Kf)) α (fun x ↦ B (f x) (g x)) :=
  holderOnWith_univ.mp (B.Q3 (hf.holderOnWith univ)
    (hg.holderOnWith univ) (fun x _ ↦ hfnorm x) (fun x _ ↦ hgnorm x))
end ContinuousLinearMap
namespace HolderWith
variable {𝕜 X G : Type*} [NontriviallyNormedField 𝕜] [PseudoEMetricSpace X]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
end HolderWith
end
end Hs
section Jx
section
noncomputable section
open scoped NNReal BoundedContinuousFunction
open As
namespace ContinuousLinearMap
variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0}
def L1 (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) : Aa α X G :=
  Aa.Ar
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ B (f x) (g x))
      ((B.continuous.comp f.continuous).clm_apply g.continuous)
      (‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
      (fun x ↦ (B.le_opNorm₂ _ _).trans (by
        gcongr
        · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
        · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)))
    (by
      simpa using (B.Ow
        (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
        f.memHolder.holderWith g.memHolder.holderWith
        f.toBoundedContinuousFunction.norm_coe_le_norm
        g.toBoundedContinuousFunction.norm_coe_le_norm).memHolder)
lemma Dn (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) (x : X) :
    L1 B f g x = B (f x) (g x) := by
  simp [L1]
lemma Qe (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) :
    ‖L1 B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  have hholder := B.Ow
    (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
    f.memHolder.holderWith g.memHolder.holderWith
    f.toBoundedContinuousFunction.norm_coe_le_norm
    g.toBoundedContinuousFunction.norm_coe_le_norm
  refine (Aa.B3
    (M := ‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
    (by positivity) (fun x ↦ ?_)
    (by rw [funext (Dn B f g)]; simpa using hholder)).trans ?_
  · rw [Dn]
    exact (B.le_opNorm₂ _ _).trans (by
      gcongr
      · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
      · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)
  · simp only [Aa.norm_def, NNReal.coe_mul, NNReal.coe_add, coe_nnnorm,
      Aa.coe_toBoundedContinuousFunction]
    nlinarith [mul_nonneg (norm_nonneg B)
      (mul_nonneg (NNReal.coe_nonneg (nnHolderNorm α (f : X → E)))
        (NNReal.coe_nonneg (nnHolderNorm α (g : X → F))))]
def Ns (B : E →L[ℝ] F →L[ℝ] G) :
    Aa α X E →ₗ[ℝ] Aa α X F →ₗ[ℝ] Aa α X G :=
  LinearMap.mk₂ ℝ (L1 B)
    (fun f₁ f₂ g ↦ Aa.ext fun x ↦ by
      simp [Dn])
    (fun c f g ↦ Aa.ext fun x ↦ by
      simp [Dn])
    (fun f g₁ g₂ ↦ Aa.ext fun x ↦ by
      simp [Dn])
    (fun c f g ↦ Aa.ext fun x ↦ by
      simp [Dn])
def Bj (B : E →L[ℝ] F →L[ℝ] G) :
    Aa α X E →L[ℝ] Aa α X F →L[ℝ] Aa α X G :=
  (Ns B).mkContinuous₂ ‖B‖ (Qe B)
@[simp]
lemma Tx (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) (x : X) :
    B.Bj f g x = B (f x) (g x) := by
  simp [Bj, Ns, Dn]
lemma M4 (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.Bj (α := α) (X := X)‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _
lemma Oj (B : E →L[ℝ] F →L[ℝ] G) (f : Aa α X E)
    (g : Aa α X F) : ‖B.Bj f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
  (B.Bj.le_opNorm₂ f g).trans (by gcongr; exact B.M4)
lemma Nl (f : Aa α X (F →L[ℝ] G)) (g : Aa α X F) :
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] G)).Bj f g‖ ≤ ‖f‖ * ‖g‖ :=
  (Oj _ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg f) ContinuousLinearMap.norm_id_le) (norm_nonneg g))
@[simp]
lemma T6 [Nonempty X] (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.Bj (α := α) (X := X)‖ = ‖B‖ := by
  refine le_antisymm B.M4
    (B.opNorm_le_bound₂ (norm_nonneg (B.Bj (α := α) (X := X))) ?_)
  intro e f
  obtain ⟨x⟩ := ‹Nonempty X›
  calc
    ‖B e f‖ = ‖B.Bj (Aa.const (α := α) (X := X) e)
        (Aa.const f) x‖ := by
      simp
    _ ≤ ‖B.Bj (Aa.const (α := α) e) (Aa.const f)‖ := by
      let h := B.Bj (Aa.const (α := α) (X := X) e) (Aa.const f)
      simpa only [Aa.toBoundedContinuousFunction_apply] using
        (h.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          h.norm_toBoundedContinuousFunction_le
    _ ≤ _ := by
      simpa only [Aa.norm_const] using (B.Bj (α := α) (X := X)).le_opNorm₂
        (Aa.const e) (Aa.const f)
@[simp]
lemma T4 (B : E →L[ℝ] F →L[ℝ] G) :
    B.flip.Bj (α := α) (X := X) = B.Bj.flip := by
  ext f g : 2
  apply Aa.ext
  intro x
  simp
@[simp]
lemma Ty (B : E →L[ℝ] F →L[ℝ] G) (e : E) (f : F) :
    B.Bj (Aa.const (α := α) (X := X) e) (Aa.const f) =
      Aa.const (B e f) := by
  apply Aa.ext
  intro x
  simp
section ExtendByZero
variable {s : Set X}
end ExtendByZero
end ContinuousLinearMap
end
end
end Jx
section Fu
section
noncomputable section
namespace As
open Set Ad
open scoped NNReal BoundedContinuousFunction
namespace Ac
variable {α : ℝ≥0} {E E' E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
private local instance Tq :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance Um : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance Tk :
    NormedAddCommGroup (E' →L[ℝ] E' →L[ℝ] F) := inferInstance
private local instance Uh : NormedSpace ℝ (E' →L[ℝ] E' →L[ℝ] F) := inferInstance
def Db (e : E →L[ℝ] E') (u : Ac α E' F hab) :
    Ac α E F hab :=
  mk ((Cm u).compContinuous ⟨_, (Ca e.lipschitz).continuous⟩)
    ((e.precomp F).compLeftContinuousBounded _
      ((Ak u).compContinuous
        ⟨_, (Ca e.lipschitz).continuous⟩))
    ((ContinuousLinearMap.id ℝ _).Bj
      (Aa.const
        (ContinuousLinearMap.postcomp E (e.precomp F) ∘L e.precomp (E' →L[ℝ] F)))
      (Aa.B7 _ (Ca e.lipschitz)
        (Ae u)))
    (Aa.B7 _ (Ca e.lipschitz) (A0 u))
    (fun t x ↦ by
      simpa [Function.comp_def] using (u.C0 t (e x)).comp x e.hasFDerivAt)
    (fun t x ↦ by
      simpa [Function.comp_def] using (e.precomp F).hasFDerivAt.comp x
        ((u.Bw t (e x)).comp x e.hasFDerivAt))
    (fun x t ↦ by
      simpa [Bo] using u.E8 (e x) t)
lemma Lw (e : E →L[ℝ] E') (u : Ac α E' F hab)
    (p : Bc (E := E) a b) : Db e u p = u (Cr e p) := by
  simp [Db]
lemma F2 {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : E →L[ℝ] E') (f : Aa α (Bc (E := E') a b) G) :
    ‖Aa.B7 _
        (Ca (a := a) (b := b) e.lipschitz) f‖ ≤
      max ‖e‖ 1 ^ (α : ℝ) * ‖f‖ := by
  have hMα : 1 ≤ max ‖e‖ 1 ^ (α : ℝ) := Real.one_le_rpow (le_max_right _ _) (by positivity)
  have hK : max 1 (((max ‖e‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) = max ‖e‖ 1 ^ (α : ℝ) := by
    simpa using max_eq_right hMα
  have h := (Aa.B7 _ _).le_of_opNorm_le
    (Aa.L3
      (Ca (a := a) (b := b) e.lipschitz)) f
  rwa [hK] at h
lemma Rj (e : E →L[ℝ] E') (u : Ac α E' F hab) :
    ‖Db e u‖ ≤ max ‖e‖ 1 ^ 2 * max ‖e‖ 1 ^ (α : ℝ) * ‖u‖ := by
  set M := max ‖e‖ 1
  have hM : 1 ≤ M := le_max_right _ _
  have hMα : 1 ≤ M ^ (α : ℝ) := Real.one_le_rpow hM (by positivity)
  have h₀ : ‖Cm (Db e u)‖ ≤ ‖Cm u‖ := by
    rw [Db, Tm]
    exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have h₁ : ‖Ak (Db e u)‖ ≤ ‖e‖ * ‖Ak u‖ := by
    rw [Db, Me]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [ContinuousLinearMap.compLeftContinuousBounded_apply, ContinuousLinearMap.precomp_apply]
    calc ‖(Ak u (Cr e p)).comp e‖
        ≤ ‖Ak u (Cr e p)‖ * ‖e‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Ak u‖ * ‖e‖ := by gcongr; exact (Ak u).norm_coe_le_norm _
      _ = ‖e‖ * ‖Ak u‖ := mul_comm _ _
  have h₂ : ‖Ae (Db e u)‖ ≤
      ‖e‖ ^ 2 * (M ^ (α : ℝ) * ‖Ae u‖) := by
    rw [Db, Fk]
    refine (ContinuousLinearMap.Nl _ _).trans ?_
    gcongr
    · refine (Aa.norm_const_le _).trans <|
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
        ContinuousLinearMap.precomp_apply]
      calc ‖H (e v) (e w)‖ ≤ ‖H‖ * ‖e v‖ * ‖e w‖ := H.le_opNorm₂ _ _
        _ ≤ ‖H‖ * (‖e‖ * ‖v‖) * (‖e‖ * ‖w‖) := by gcongr <;> exact e.le_opNorm _
        _ = ‖e‖ ^ 2 * ‖H‖ * ‖v‖ * ‖w‖ := by ring
    · exact F2 e _
  have h₃ : ‖A0 (Db e u)‖ ≤ M ^ (α : ℝ) * ‖A0 u‖ := by
    rw [Db, No]
    exact F2 e _
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hB₀ : 1 ≤ M ^ 2 * M ^ (α : ℝ) := one_le_mul_of_one_le_of_one_le (by nlinarith) hMα
  have hB₁ : ‖e‖ ≤ M ^ 2 * M ^ (α : ℝ) :=
    (le_max_left _ _).trans (hM2.trans (le_mul_of_one_le_right (by positivity) hMα))
  have hB₂ : ‖e‖ ^ 2 * M ^ (α : ℝ) ≤ M ^ 2 * M ^ (α : ℝ) := by
    gcongr
    exact le_max_left _ _
  have hB₃ : M ^ (α : ℝ) ≤ M ^ 2 * M ^ (α : ℝ) :=
    le_mul_of_one_le_left (by positivity) (by nlinarith)
  rw [norm_eq, norm_eq u]
  linarith [mul_le_mul_of_nonneg_right hB₀ (norm_nonneg (Cm u)),
    mul_le_mul_of_nonneg_right hB₁ (norm_nonneg (Ak u)),
    mul_le_mul_of_nonneg_right hB₂ (norm_nonneg (Ae u)),
    mul_le_mul_of_nonneg_right hB₃ (norm_nonneg (A0 u))]
variable (α F hab) in
def E3 (e : E →L[ℝ] E') :
    Ac α E' F hab →L[ℝ] Ac α E F hab :=
  LinearMap.mkContinuous
    { toFun := Db e
      map_add' u v := by apply Ac.ext; intro p; simp only [Lw, add_apply]
      map_smul' c u := by apply Ac.ext; intro p; simp only [Lw, smul_apply, RingHom.id_apply] }
    (max ‖e‖ 1 ^ 2 * max ‖e‖ 1 ^ (α : ℝ)) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact Rj e u
lemma D8 (e : E →L[ℝ] E')
    (u : Ac α E' F hab) : E3 α F hab e u = Db e u :=
  (rfl)
@[simp]
lemma Ol (e : E →L[ℝ] E') (u : Ac α E' F hab)
    (p : Bc (E := E) a b) : E3 α F hab e u p = u (Cr e p) := by
  rw [D8, Lw]
@[simp]
lemma Fx (e : E →L[ℝ] E') (u : Ac α E' F hab)
    (p : Bc (E := E) a b) :
    Ak (E3 α F hab e u) p = (Ak u (Cr e p)).comp e := by
  rw [D8, Db, Me]
  simp
@[simp]
lemma Ec (e : E →L[ℝ] E')
    (u : Ac α E' F hab) (p : Bc (E := E) a b) :
    Ae (E3 α F hab e u) p =
      (Ae u (Cr e p)).bilinearComp e e := by
  rw [D8, Db, Fk]
  ext v w
  simp
@[simp]
lemma Hp (e : E →L[ℝ] E') (u : Ac α E' F hab)
    (p : Bc (E := E) a b) :
    A0 (E3 α F hab e u) p = A0 u (Cr e p) := by
  rw [D8, Db, No, Aa.E4]
@[simp]
lemma Ul (u : Ac α E F hab) :
    E3 α F hab (ContinuousLinearMap.id ℝ E) u = u := by
  apply Ac.ext
  intro p
  simp
end Ac
end As
end
end
end Fu
section D9
section
noncomputable section
namespace As.PDE
open Matrix
open scoped ContDiff Topology
section Tb
variable {n : ℕ}
section Projections
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
end Projections
end Tb
section S9
variable {n : ℕ}
end S9
section N2
variable {n : ℕ}
def Dl (lam₀ Lam₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2
lemma Nj {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    Dl lam₀ Lam₀ A ↔
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  rw [Dl]
end N2
section Mm
variable {n : ℕ}
end Mm
end As.PDE
end
end
end D9
section M9
open Set As
open As.Ad As.Ac
open scoped NNReal
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {a b : ℝ}
lemma Cp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a ≤ b) (f : Aa (1 / 2 : ℝ≥0) (Bc (E := U2 n) a b) E)
    (U : Set (U2 n)) :
    Bd U a b (fun z => At hab f z.1 z.2) := by
  refine ⟨‖f‖, norm_nonneg _, ?_⟩
  intro z hz w hw
  have hz' : z.2 ∈ Icc a b := hz.2
  have hw' : w.2 ∈ Icc a b := hw.2
  simp only [A9 hab f z.1 ⟨z.2, hz'⟩, A9 hab f w.1 ⟨w.2, hw'⟩]
  have hd := f.Sc.dist_le (Ai z.1 ⟨z.2, hz'⟩) (Ai w.1 ⟨w.2, hw'⟩)
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
  have hdist : dist (Ai z.1 ⟨z.2, hz'⟩) (Ai w.1 ⟨w.2, hw'⟩) =
      dist z.1 w.1 + dist z.2 w.2 ^ (1 / 2 : ℝ) := by
    rw [Subtype.dist_eq, Ad.dist_eq]
    simp [Real.dist_eq, Real.sqrt_eq_rpow]
  change dist (Ai z.1 ⟨z.2, hz'⟩) (Ai w.1 ⟨w.2, hw'⟩) ^ (↑(1 / 2 : ℝ≥0) : ℝ) ≤
    dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ)
  rw [hdist, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  calc
    _ ≤ dist z.1 w.1 ^ (1 / 2 : ℝ) + (dist z.2 w.2 ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_add_le_add_rpow dist_nonneg (Real.rpow_nonneg dist_nonneg _) (by norm_num) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul dist_nonneg]; norm_num
def Am.Ll (hab : a < b)
    (u : Ac (1 / 2 : ℝ≥0) (U2 n) ℝ hab) : Am n where
  value z := At hab.le u z.1 z.2
  gradient z := At hab.le (Ak u) z.1 z.2
  hessian z := At hab.le (Ae u) z.1 z.2
  time z := At hab.le (A0 u) z.1 z.2
lemma Am.L6 (hab : a < b)
    (u : Ac (1 / 2 : ℝ≥0) (U2 n) ℝ hab) (U : Set (U2 n)) :
    (Ll hab u).Regular U a b := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hvalue : (fun z => At hab.le (Fz hα u) z.1 z.2) =
      (Ll hab u).value := by
    funext z
    simp [Ll, Bo, Gd]
  have hgrad : (fun z => At hab.le (Ch hα u) z.1 z.2) =
      (Ll hab u).gradient := by
    funext z
    simp [Ll, Bo, Dp]
  refine ⟨hvalue ▸ Cp hab.le (Fz hα u) U,
    hgrad ▸ Cp hab.le (Ch hα u) U,
    Cp (E := U2 n →L[ℝ] (U2 n →L[ℝ] ℝ))
      hab.le (Ae u) U,
    Cp hab.le (A0 u) U, ?_, ?_, ?_⟩
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasFDerivWithinAt (fun x => At hab.le u x t)
      (At hab.le (Ak u) z.1 t) (closure U) z.1
    simp only [A9]
    exact (u.C0 t z.1).hasFDerivWithinAt
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasFDerivWithinAt (fun x => At hab.le (Ak u) x t)
      (At hab.le (Ae u) z.1 t) (closure U) z.1
    simp only [A9]
    exact (u.Bw t z.1).hasFDerivWithinAt
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasDerivWithinAt (At hab.le u z.1)
      (At hab.le (A0 u) z.1 t) (Icc a b) t
    rw [A9]
    exact u.E8 z.1 t
end OMA.Av
end M9
section Gf
section
noncomputable section
namespace As.Ac
open Set Ad
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
section General
def Nm (hα : α ≤ 1)
    (A : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : Aa α (Bc (E := E) t₀ t₁) (F →L[ℝ] F)) :
    Ac α E F ht →L[ℝ] Aa α (Bc (E := E) t₀ t₁) F :=
  (ContinuousLinearMap.id ℝ _).Bj A ∘L Ae +
    (ContinuousLinearMap.id ℝ _).Bj B ∘L Ch hα +
    (ContinuousLinearMap.id ℝ _).Bj C ∘L Fz hα
def Lc (hα : α ≤ 1)
    (A : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : Aa α (Bc (E := E) t₀ t₁) (F →L[ℝ] F)) :
    Ac α E F ht →L[ℝ] Aa α (Bc (E := E) t₀ t₁) F :=
  A0 - Nm hα A B C
variable (hα : α ≤ 1)
  {A A' : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F)}
  {B B' : Aa α (Bc (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F)}
  {C C' : Aa α (Bc (E := E) t₀ t₁) (F →L[ℝ] F)}
@[simp]
lemma Tr (u : Ac α E F ht)
    (p : Bc (E := E) t₀ t₁) :
    Nm hα A B C u p =
      A p (Ae u p) + B p (Ak u p) + C p (u p) := by
  simp [Nm]
@[simp]
lemma Te (u : Ac α E F ht)
    (p : Bc (E := E) t₀ t₁) :
    Lc hα A B C u p =
      A0 u p - (A p (Ae u p) + B p (Ak u p) +
        C p (u p)) := by
  simp [Lc]
end General
section Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
def Cw
    (a : ι → ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁)
      ((EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ).Bj (a i j)
    (Aa.const ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))))
def C8 (b : ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ((EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.lsmul ℝ ℝ).Bj (b i)
    (Aa.const (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)))
omit [DecidableEq ι] in
def Cx (c : Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) (ℝ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).Bj c (Aa.const (ContinuousLinearMap.id ℝ ℝ))
@[simp]
lemma Sf
    (a : ι → ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Bc (E := EuclideanSpace ℝ ι) t₀ t₁)
    (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    Cw a p H =
      ∑ i, ∑ j, a i j p * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [Cw]
@[simp]
lemma Sm
    (b : ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Bc (E := EuclideanSpace ℝ ι) t₀ t₁) (v : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    C8 b p v = ∑ i, b i p * v (EuclideanSpace.single i 1) := by
  simp [C8]
omit [DecidableEq ι] in
@[simp]
lemma Sg
    (c : Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Bc (E := EuclideanSpace ℝ ι) t₀ t₁) (y : ℝ) :
    Cx c p y = c p * y := by
  simp [Cx]
@[simp]
lemma Sp
    (a a' : ι → ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Cw (a - a') =
      Cw a - Cw a' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun H ↦ by
    simp [Aa.sub_apply, sub_mul, Finset.sum_sub_distrib]
@[simp]
lemma Ss
    (b b' : ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    C8 (b - b') =
      C8 b - C8 b' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [Aa.sub_apply, sub_mul, Finset.sum_sub_distrib]
omit [DecidableEq ι] in
@[simp]
lemma Sq
    (c c' : Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Cx (c - c') =
      Cx c - Cx c' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun y ↦ by
    simp [Aa.sub_apply, sub_mul]
def Bh (hα : α ≤ 1)
    (a : ι → ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Ac α (EuclideanSpace ℝ ι) ℝ ht →L[ℝ]
      Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
  Lc hα (Cw a) (C8 b)
    (Cx c)
variable (hα : α ≤ 1) {a : ι → ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : Aa α (Bc (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
@[simp]
lemma By
    (u : Ac α (EuclideanSpace ℝ ι) ℝ ht)
    (p : Bc (E := EuclideanSpace ℝ ι) t₀ t₁) :
    Bh hα a b c u p = A0 u p -
      (∑ i, ∑ j, a i j p * Ae u p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i p * Ak u p (EuclideanSpace.single i 1) +
        c p * u p) := by
  simp [Bh]
end Euclidean
end As.Ac
end
end
end Gf
section Ck
section
noncomputable section
namespace As.PDE
open Filter Function Metric Set Topology Finset Ad
open scoped NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
lemma L5 {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} {f : X → Y} {C : ℝ≥0}
    (h : ∀ a b, ‖f a - f b‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ)) : HolderWith C α f := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h a b)
section Ob
abbrev Bf (Q : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Type :=
  {p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ // p.1.space ∈ closure Q}
def C9 {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    Aa α (Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ →L[ℝ]
      Aa α (Bf Q τ) ℝ :=
  Aa.B7
    (Subtype.val : Bf Q τ → Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq])
lemma Tf {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    C9 (α := α) (Q := Q) (τ := τ) =
      Aa.B7
        (Subtype.val : Bf Q τ → Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ)
        (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq]) := rfl
@[simp]
lemma Ep {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (f : Aa α (Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) (p : Bf Q τ) :
    C9 f p = f p.1 := by
  rw [Tf, Aa.E4]
lemma Ry (M x y : ℝ) : |min M x - min M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [min_eq_right hx, min_eq_right hy]
lemma Rx (M x y : ℝ) : |max M x - max M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [max_eq_left hx, max_eq_left hy]
lemma Sj (M x y : ℝ) :
    |max (-M) (min M x) - max (-M) (min M y)| ≤ |x - y| :=
  (Rx (-M) (min M x) (min M y)).trans (Ry M x y)
def Fp {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} (h : Aa α (Bf Q τ) ℝ)
    (p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) : ℝ :=
  let M : ℝ := ‖h.toBoundedContinuousFunction‖
  let K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ) : ℝ)
  max (-M) (min M (⨅ q : Bf Q τ, h q + K * dist p q.1 ^ (α : ℝ)))
lemma M3 {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : Aa α (Bf Q τ) ℝ) (p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    BddBelow (Set.range fun q : Bf Q τ ↦
      h q + (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ) : ℝ) *
        dist p q.1 ^ (α : ℝ)) := by
  refine ⟨-‖h.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq : |h q| ≤ ‖h.toBoundedContinuousFunction‖ := by
    simpa only [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm q
  have h1 := (abs_le.mp hq).1
  have h2 : 0 ≤ (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ) : ℝ) *
      dist p q.1 ^ (α : ℝ) := by positivity
  linarith
lemma Pc {α : ℝ≥0} (hα₀ : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) {p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    Fp h p = h ⟨p, hp⟩ := by
  have : Nonempty (Bf Q τ) :=
    ⟨⟨Ai hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [C3] using subset_closure hQ_ne.some_mem⟩⟩
  set M := ‖h.toBoundedContinuousFunction‖
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ) : ℝ)
  have hinf_eq : (⨅ q : Bf Q τ, h q + K * dist p q.1 ^ (α : ℝ)) = h ⟨p, hp⟩ := by
    apply le_antisymm
    · refine (ciInf_le (M3 h p) ⟨p, hp⟩).trans_eq ?_
      rw [dist_self, Real.zero_rpow (by exact_mod_cast hα₀.ne'), mul_zero, add_zero]
    · refine le_ciInf fun q ↦ ?_
      have hh := h.holderWith ⟨p, hp⟩ q
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : dist (h ⟨p, hp⟩) (h q) ≤ K * dist p q.1 ^ (α : ℝ) := by
        simpa [Aa.coe_toBoundedContinuousFunction, Subtype.dist_eq, K] using
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      rw [Real.dist_eq] at hreal
      linarith [(abs_le.mp hreal).2]
  have hp_bd : |h ⟨p, hp⟩| ≤ M := by
    simpa only [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm ⟨p, hp⟩
  have hle := (abs_le.mp hp_bd).1
  have hri := (abs_le.mp hp_bd).2
  dsimp only [Fp]
  rw [hinf_eq, min_eq_right hri, max_eq_right hle]
lemma Lv {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : Aa α (Bf Q τ) ℝ) (p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |Fp h p| ≤ ‖h.toBoundedContinuousFunction‖ := by
  have hM : 0 ≤ ‖h.toBoundedContinuousFunction‖ := norm_nonneg _
  dsimp only [Fp]
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)
lemma Jk {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) :
    HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ)) α
      (Fp h) := by
  have : Nonempty (Bf Q τ) :=
    ⟨⟨Ai hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [C3] using subset_closure hQ_ne.some_mem⟩⟩
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ) : ℝ)
  have hraw : ∀ p₁ p₂,
      (⨅ q : Bf Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) ≤
        (⨅ q : Bf Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ)) + K * dist p₁ p₂ ^ (α : ℝ) := by
    intro p₁ p₂
    have h1 : ∀ q : Bf Q τ,
        (⨅ r : Bf Q τ, h r + K * dist p₁ r.1 ^ (α : ℝ)) - K * dist p₁ p₂ ^ (α : ℝ) ≤
          h q + K * dist p₂ q.1 ^ (α : ℝ) := fun q ↦ by
      have hc := ciInf_le (M3 h p₁) q
      have htri : dist p₁ q.1 ^ (α : ℝ) ≤ dist p₁ p₂ ^ (α : ℝ) + dist p₂ q.1 ^ (α : ℝ) :=
        (Real.rpow_le_rpow dist_nonneg (dist_triangle p₁ p₂ q.1) α.coe_nonneg).trans
          (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα₀.le (by exact_mod_cast hα₁))
      have hK : 0 ≤ K := NNReal.coe_nonneg _
      nlinarith
    linarith [le_ciInf h1]
  refine L5 fun p₁ p₂ ↦ ?_
  rw [Real.norm_eq_abs]
  have h2 := hraw p₂ p₁
  rw [dist_comm p₂ p₁] at h2
  have habs_raw :
      |(⨅ q : Bf Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) -
          (⨅ q : Bf Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ))| ≤
        K * dist p₁ p₂ ^ (α : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith [hraw p₁ p₂], by linarith⟩
  exact (Sj _ _ _).trans habs_raw
def Fo {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) :
    Aa α (Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hK := Jk hα₀ hα₁ hQ_ne hτ h
  Aa.Ar
    (BoundedContinuousFunction.ofNormedAddCommGroup (Fp h) (hK.continuous hα₀)
      ‖h.toBoundedContinuousFunction‖ fun p ↦ by
        rw [Real.norm_eq_abs]; exact Lv h p)
    hK.memHolder
lemma Kc {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) (p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Fo hα₀ hα₁ hQ_ne hτ h p = Fp h p :=
  rfl
@[simp]
lemma Ev {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) {p : Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    Fo hα₀ hα₁ hQ_ne hτ h p = h ⟨p, hp⟩ := by
  rw [Kc, Pc hα₀ hQ_ne hτ h hp]
lemma P5 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (Bf Q τ) ℝ) :
    ‖Fo hα₀ hα₁ hQ_ne hτ h‖ ≤ ‖h‖ := by
  have hK : HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : Bf Q τ → ℝ)) α
      (Fo hα₀ hα₁ hQ_ne hτ h :
        Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    intro p q
    simpa only [Kc] using Jk hα₀ hα₁ hQ_ne hτ h p q
  refine (Aa.B3 (norm_nonneg _) (fun p ↦ by
    rw [Real.norm_eq_abs, Kc]; exact Lv h p) hK).trans_eq ?_
  exact (Aa.norm_def h).symm
end Ob
end As.PDE
end
end
end Ck
section Ea
section
noncomputable section
namespace Km.Analysis.PDE.Ce
open Filter Function Matrix Metric Set Topology Finset As As.PDE Ad Ac
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
section Rt
lemma Ci {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (u : Ac α E F hab)
    {x : E} (hu : ∀ s : Icc a b, u (Ai x s) = 0) (t : Icc a b) :
    A0 u (Ai x t) = 0 := by
  have hd := u.E8 x t
  have hconst : HasDerivWithinAt (At hab.le (Cm u) x) (0 : F) (Icc a b) t.1 := by
    refine (hasDerivWithinAt_const t.1 (Icc a b) (0 : F)).congr (fun s hs ↦ ?_) ?_
    · rw [A9 hab.le (Cm u) x ⟨s, hs⟩, J3, hu ⟨s, hs⟩]
    · rw [A9 hab.le (Cm u) x t, J3, hu t]
  have huniq : UniqueDiffWithinAt ℝ (Icc a b) t.1 := (uniqueDiffOn_Icc hab) t.1 t.2
  have heq := huniq.eq hd hconst.hasFDerivWithinAt
  simpa using congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) heq
end Rt
section Si
end Si
end Km.Analysis.PDE.Ce
end
end
end Ea
section J6
open Set Filter Function
open scoped ContDiff NNReal Topology
namespace OMA.Av
open As As.PDE As.Ad As.Ac
open Km.Analysis.PDE.Ce
abbrev Az (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev B0 (n : ℕ) (τ : ℝ) :=
  Aa (1 / 2 : ℝ≥0) (Bc (E := Az n) 0 τ) ℝ
abbrev QH {n : ℕ} (Q : Set (Az n)) (τ : ℝ) :=
  Aa (1 / 2 : ℝ≥0) (Bf Q τ) ℝ
abbrev A6 (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :=
  Ac (1 / 2 : ℝ≥0) (Az n) ℝ hτ
def Hr {τ : ℝ} (hτ : 0 < τ) : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
def En {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ev : ι → E →L[ℝ] ℝ) : ClosedSubmodule ℝ E :=
  ⨅ i, (⊥ : ClosedSubmodule ℝ ℝ).comap (ev i)
lemma Kd {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ev : ι → E →L[ℝ] ℝ} {u : E} : u ∈ En ev ↔ ∀ i, ev i u = 0 := by
  simp [En]
def Sd {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (p : Bc (E := Az n) 0 τ) : A6 n hτ →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ p).comp Cm
lemma Ps {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (p : Bc (E := Az n) 0 τ) (u : A6 n hτ) : Sd hτ p u = u p := by
  simp [Sd]
def Ax {n : ℕ} (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :
    ClosedSubmodule ℝ (A6 n hτ) :=
  En (fun x : Az n => Sd hτ (Ai x (Hr hτ))) ⊓
  En (fun p : frontier Q × Icc (0 : ℝ) τ => Sd hτ (Ai p.1.1 p.2))
lemma Fa {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    {u : A6 n hτ} : u ∈ Ax Q hτ ↔
      (∀ x, u (Ai x (Hr hτ)) = 0) ∧
      ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (Ai x t) = 0 := by
  rw [Ax]
  change (u ∈ En _ ∧ u ∈ En _) ↔ _
  simp only [Kd, Ps, Prod.forall, Subtype.forall]
def B4 {n : ℕ} (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :
    ClosedSubmodule ℝ ↥(Ax Q hτ).toSubmodule :=
  En (fun p : Bf Q τ =>
    (Sd hτ p.1).comp (Ax Q hτ).toSubmodule.subtypeL)
lemma I3 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    {u : ↥(Ax Q hτ).toSubmodule} : u ∈ B4 Q hτ ↔
      ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, (u : A6 n hτ) (Ai x t) = 0 := by
  rw [B4, Kd]
  constructor
  · intro h x hx t
    have H := h ⟨Ai x t, by simpa only [C3] using hx⟩
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Ps] using H
  · intro h p
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Ps]
    simpa only [A3] using h p.1.1.space p.2 (Bg p.1)
def corner {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ) (x : frontier Q) :
    Bf Q τ :=
  ⟨Ai x.1 (Hr hτ), by simpa only [C3] using frontier_subset_closure x.2⟩
def A8 {n : ℕ} (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :
    ClosedSubmodule ℝ (QH Q τ) :=
  En (fun x : frontier Q => Aa.evalCLM (corner hτ x))
lemma Fb {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    {f : QH Q τ} : f ∈ A8 Q hτ ↔ ∀ x : frontier Q, f (corner hτ x) = 0 := by
  simp [A8, Kd]
abbrev Bb {n : ℕ} (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :=
  ↥(Ax Q hτ).toSubmodule ⧸ (B4 Q hτ).toSubmodule
instance {n : ℕ} (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :
    IsClosed ((B4 Q hτ).toSubmodule : Set ↥(Ax Q hτ).toSubmodule) :=
  (B4 Q hτ).isClosed
lemma Nu {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (u : ↥(Ax Q hτ).toSubmodule) :
    C9 (Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c (u : A6 n hτ)) ∈
      A8 Q hτ := by
  rw [Fb]
  intro x
  rw [Ep]
  change Bh _ a b c (u : A6 n hτ) (Ai x.1 (Hr hτ)) = 0
  rw [By]
  obtain ⟨hinit, hboundary⟩ := Fa.mp u.2
  have hf₀ : (fun y => (u : A6 n hτ) (Ai y (Hr hτ))) = Function.const _ 0 := funext hinit
  have hdx : Ak (u : A6 n hτ) (Ai x.1 (Hr hτ)) = 0 := by
    rw [← (u : A6 n hτ).fderiv_eq (Hr hτ) x.1, hf₀]
    simp
  have hdxx : Ae (u : A6 n hτ) (Ai x.1 (Hr hτ)) = 0 := by
    rw [← (u : A6 n hτ).Hm (Hr hτ) x.1, hf₀]
    simp
  simp [hinit, hdx, hdxx, Ci hτ (u : A6 n hτ) (hboundary x.1 x.2)]
def Cn {n : ℕ}
    (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ)
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ) :
    ↥(Ax Q hτ).toSubmodule →L[ℝ] QH Q τ :=
  C9.comp ((Bh (by norm_num) a b c).comp
    (Ax Q hτ).toSubmodule.subtypeL)
lemma Es {n : ℕ}
    (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ)
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (u : ↥(Ax Q hτ).toSubmodule) :
    Cn Q hτ a b c u =
      C9 (Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c
        (u : A6 n hτ)) := by
  simp only [Cn, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
set_option maxHeartbeats 1000000 in
lemma Q0 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (hQ : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ) :
    (B4 Q hτ).toSubmodule ≤ (Cn Q hτ a b c).ker := by
  intro u h
  have hzero := I3.mp h
  change Cn Q hτ a b c u = 0
  rw [Es]
  apply Aa.ext
  intro p
  rw [Aa.zero_apply, Ep,
    ← A3 p.1, By]
  let t := Bg p.1
  let x := p.1.1.space
  have hx : x ∈ closure Q := p.2
  have hdx (y : Az n) (hy : y ∈ closure Q) : Ak (u : A6 n hτ) (Ai y t) = 0 := by
    have hd := ((u : A6 n hτ).C0 t y).hasFDerivWithinAt (s := closure Q)
    have hc := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) y (closure Q)).congr'
      (fun z hz => hzero z hz t) hy
    exact ((hd.fderivWithin (hQ y hy)).symm.trans (hc.fderivWithin (hQ y hy)))
  have hdxx : Ae (u : A6 n hτ) (Ai x t) = 0 := by
    have hd := ((u : A6 n hτ).Bw t x).hasFDerivWithinAt (s := closure Q)
    have hc := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : Az n →L[ℝ] ℝ) x (closure Q)).congr'
      hdx hx
    exact ((hd.fderivWithin (hQ x hx)).symm.trans (hc.fderivWithin (hQ x hx)))
  change A0 (u : A6 n hτ) (Ai x t) - _ = 0
  have hdt := Ci hτ (u : A6 n hτ) (hzero x hx) t
  have hv := hzero x hx t
  have hd := hdx x hx
  dsimp only [x, t] at hdt hdxx hv hd
  rw [hdt, hdxx, hd, hv]
  simp
def Fc {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hQ : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ) :
    Bb Q hτ →L[ℝ] QH Q τ :=
  (B4 Q hτ).toSubmodule.liftQL (Cn Q hτ a b c)
    (Q0 hQ a b c)
lemma Hv {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (hQ : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (u : ↥(Ax Q hτ).toSubmodule) :
    Fc hτ hQ a b c (Submodule.Quotient.mk u) =
      Cn Q hτ a b c u := by
  unfold Fc
  rw [Submodule.liftQL_apply, Submodule.liftQ_apply]
  rfl
def Bv {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hQ : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ) :
    Bb Q hτ →L[ℝ] ↥(A8 Q hτ).toSubmodule :=
  (Fc hτ hQ a b c).codRestrict (A8 Q hτ).toSubmodule (by
    intro q
    obtain ⟨u, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective q
    change Fc hτ hQ a b c (Submodule.Quotient.mk u) ∈
      (A8 Q hτ).toSubmodule
    rw [Hv, Es]
    exact Nu a b c u)
lemma Dm {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (hQ : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (u : ↥(Ax Q hτ).toSubmodule) (p : Bf Q τ) :
    (Bv hτ hQ a b c (Submodule.Quotient.mk u) : QH Q τ) p =
      Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c (u : A6 n hτ) p.1 := by
  change Fc hτ hQ a b c (Submodule.Quotient.mk u) p = _
  rw [Hv, Es, Ep]
lemma N5 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (hQne : Q.Nonempty) (hD : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (hsolve : ∀ f : B0 n τ, (∀ x ∈ frontier Q, f (Ai x (Hr hτ)) = 0) →
      ∃ u : A6 n hτ, u ∈ Ax Q hτ ∧
        ∀ p : Bf Q τ,
          Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c u p.1 = f p.1) :
    Function.Surjective (Bv hτ hD a b c) := by
  let α : ℝ≥0 := 1 / 2
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α ≤ 1 := by norm_num [α]
  intro f
  let fext := Fo hα₀ hα₁ hQne hτ (f : QH Q τ)
  have hfext (p : Bf Q τ) : fext p.1 = (f : QH Q τ) p :=
    Ev hα₀ hα₁ hQne hτ (f : QH Q τ) p.2
  have hf₀ (x : Az n) (hx : x ∈ frontier Q) : fext (Ai x (Hr hτ)) = 0 := by
    exact (hfext (corner hτ ⟨x, hx⟩)).trans (Fb.mp f.2 ⟨x, hx⟩)
  obtain ⟨j, hj, hP⟩ := hsolve fext hf₀
  let v : ↥(Ax Q hτ).toSubmodule := ⟨j, hj⟩
  refine ⟨Submodule.Quotient.mk v, Subtype.ext (Aa.ext ?_)⟩
  intro p
  have hOp := Dm hD a b c v p
  have hv : (v : A6 n hτ) = j := rfl
  rw [hv] at hOp
  have hEq (q : Bf Q τ) := Eq.trans (hP q) (hfext q)
  exact Eq.trans hOp (hEq p)
open OMA.S_mo_455308
abbrev Aj {n : ℕ} (U : Set (U2 n)) : Set (Az n) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' U
lemma E9 {n : ℕ} {U : Set (U2 n)}
    {x : Az n} : x ∈ closure (Aj U) ↔ EuclideanSpace.equiv (Fin n) ℝ x ∈ closure U := by
  change x ∈ closure ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' U) ↔ _
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_closure]
  rfl
lemma Nk {n : ℕ} {U : Set (U2 n)}
    {x : Az n} : x ∈ frontier (Aj U) ↔ EuclideanSpace.equiv (Fin n) ℝ x ∈ frontier U := by
  change x ∈ frontier ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' U) ↔ _
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_frontier]
  rfl
set_option maxHeartbeats 1000000 in
lemma Nf {n : ℕ} {U : Set (U2 n)} {τ : ℝ} {hτ : 0 < τ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hD : UniqueDiffOn ℝ (closure U))
    (A : U4 n)
    (hpar : U6 A (closure U ×ˢ Icc 0 τ))
    (hsym : ∀ z ∈ closure U ×ˢ Icc 0 τ, ∀ i j, A.a i j z = A.a j i z)
    (hc : ContinuousOn A.c (closure U ×ˢ Icc 0 τ))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (ha' : ∀ x ∈ closure (Aj U), ∀ t : Icc (0 : ℝ) τ, ∀ i j,
      a i j (Ai x t) = A.a i j (EuclideanSpace.equiv (Fin n) ℝ x, t))
    (hb' : ∀ x ∈ closure (Aj U), ∀ t : Icc (0 : ℝ) τ, ∀ i,
      b i (Ai x t) = -A.b i (EuclideanSpace.equiv (Fin n) ℝ x, t))
    (hc' : ∀ x ∈ closure (Aj U), ∀ t : Icc (0 : ℝ) τ,
      c (Ai x t) = -A.c (EuclideanSpace.equiv (Fin n) ℝ x, t))
    (j : A6 n hτ)
    (hinit : ∀ x, j (Ai x (Hr hτ)) = 0)
    (hlat : ∀ x ∈ frontier (Aj U), ∀ t : Icc (0 : ℝ) τ, j (Ai x t) = 0)
    (hP₀ : ∀ x ∈ closure (Aj U), ∀ t : Icc (0 : ℝ) τ,
      Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c j (Ai x t) = 0) :
    ∀ x ∈ closure (Aj U), ∀ t : Icc (0 : ℝ) τ, j (Ai x t) = 0 := by
  let Q := Aj U
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let v := E3 (1 / 2 : ℝ≥0) ℝ hτ e.symm.toContinuousLinearMap j
  let w := Am.Ll hτ v
  have he (i : Fin n) : e.symm (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  have hval (x : U2 n) (t : Icc (0 : ℝ) τ) : w.value (x, t) = j (Ai (e.symm x) t) := by
    change At hτ.le v x t = _
    simp [v, Be]
  have hgrad (x : U2 n) (t : Icc (0 : ℝ) τ) (i : Fin n) :
      w.gradient (x, t) (Pi.single i 1) = Ak j (Ai (e.symm x) t) (EuclideanSpace.single i 1) := by
    change At hτ.le (Ak v) x t (Pi.single i 1) = _
    simp only [v, A9, Fx, ContinuousLinearMap.comp_apply,
      Be, ContinuousLinearEquiv.coe_coe, he]
  have hhess (x : U2 n) (t : Icc (0 : ℝ) τ) (l i : Fin n) :
      w.hessian (x, t) (Pi.single l 1) (Pi.single i 1) =
        Ae j (Ai (e.symm x) t) (EuclideanSpace.single l 1) (EuclideanSpace.single i 1) := by
    change At hτ.le (Ae v) x t (Pi.single l 1) (Pi.single i 1) = _
    simp only [v, A9, Ec, ContinuousLinearMap.bilinearComp_apply,
      Be, ContinuousLinearEquiv.coe_coe, he]
  have htime (x : U2 n) (t : Icc (0 : ℝ) τ) :
      w.time (x, t) = A0 j (Ai (e.symm x) t) := by
    change At hτ.le (A0 v) x t = _
    simp only [v, A9, Hp, Be,
      ContinuousLinearEquiv.coe_coe]
  have hzero : w.Gs U 0 τ A 0 := by
    refine ⟨Am.L6 hτ v U, ?_, ?_, ?_⟩
    · intro z hz
      let t : Icc (0 : ℝ) τ := ⟨z.2, hz.2⟩
      let x := e.symm z.1
      have hx : x ∈ closure Q := E9.mpr (by
        change e (e.symm z.1) ∈ closure U
        rw [e.apply_symm_apply]
        exact hz.1)
      have h := (By (a := a) (b := b) (c := c)
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) j (Ai x t)).symm.trans (hP₀ x hx t)
      change w.time (z.1, t) + w.spatial A (z.1, t) = 0
      simp only [Am.spatial, hval, hgrad, hhess, htime]
      have ha'' (i l : Fin n) : a i l (Ai x t) = A.a i l (z.1, t) := by
        simpa only [show (EuclideanSpace.equiv (Fin n) ℝ) x = z.1 from e.apply_symm_apply z.1] using ha' x hx t i l
      have hb'' (i : Fin n) : b i (Ai x t) = -A.b i (z.1, t) := by
        simpa only [show (EuclideanSpace.equiv (Fin n) ℝ) x = z.1 from e.apply_symm_apply z.1] using hb' x hx t i
      have hc'' : c (Ai x t) = -A.c (z.1, t) := by
        simpa only [show (EuclideanSpace.equiv (Fin n) ℝ) x = z.1 from e.apply_symm_apply z.1] using hc' x hx t
      change A0 j (Ai x t) -
        ((∑ i, ∑ l, a i l (Ai x t) * Ae j (Ai x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) +
         (∑ i, b i (Ai x t) * Ak j (Ai x t) (EuclideanSpace.single i 1)) +
         c (Ai x t) * j (Ai x t)) = 0 at h
      have hswap :
          (∑ i, ∑ l, A.a i l (z.1, t) * Ae j (Ai x t)
            (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) =
          (∑ i, ∑ l, A.a i l (z.1, t) * Ae j (Ai x t)
            (EuclideanSpace.single l 1) (EuclideanSpace.single i 1)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsym z hz l i]
      simp only [ha'', hb'', hc'', hswap, neg_mul, Finset.sum_neg_distrib] at h
      change A0 j (Ai x t) + _ = 0
      linarith only [h]
    · intro x hx t ht
      have hxe : e.symm x ∈ frontier Q := Nk.mpr (by
        change e (e.symm x) ∈ frontier U
        rwa [e.apply_symm_apply])
      exact (hval x ⟨t, ht⟩).trans (hlat (e.symm x) hxe ⟨t, ht⟩)
    · intro x _
      exact (hval x (Hr hτ)).trans (hinit (e.symm x))
  intro x hx t
  have h := hzero.Oo hU hUb hD hτ le_rfl hpar hc
    (fun _ _ => rfl) (e x, t) ⟨E9.mp hx, t.2⟩
  simpa only [hval, e.symm_apply_apply] using h.1
lemma Oe {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (hD : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    {lam Lam : ℝ} (hlam : 0 < lam) (hpar : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
      Dl lam Lam (Matrix.of fun i j => a i j (Ai x t))) :
    Function.Injective (Bv hτ hD a b c) := by
  let L := Bv hτ hD a b c
  apply (injective_iff_map_eq_zero L.toLinearMap.toAddMonoidHom).mpr
  intro q hq
  obtain ⟨v, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective q
  change (Submodule.Quotient.mk v : Bb Q hτ) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  apply I3.mpr
  let j : A6 n hτ := v
  have hv : (v : A6 n hτ) = j := rfl
  have hmem : j ∈ Ax Q hτ := hv ▸ v.2
  obtain ⟨hinit, hlat⟩ := (Fa (u := j)).mp hmem
  have hEq (x : Az n) (hx : x ∈ closure Q) (t : Icc (0 : ℝ) τ) :
      Bh (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) a b c j (Ai x t) = 0 := by
    let p : Bf Q τ := ⟨Ai x t, by simpa only [C3] using hx⟩
    have he := Dm hD a b c v p
    have he₀ : Bv hτ hD a b c (Submodule.Quotient.mk v) = 0 := hq
    rw [hv, he₀] at he
    change (0 : QH Q τ) p = Bh _ a b c j (Ai x t) at he
    exact Eq.trans he.symm (Aa.zero_apply p)
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let U : Set (U2 n) := e.symm ⁻¹' Q
  have htransport : Aj U = Q := by
    ext x
    change e.symm (e x) ∈ Q ↔ x ∈ Q
    rw [e.symm_apply_apply]
  have hU : IsOpen U := hQ.preimage e.symm.continuous
  have hUb : Bornology.IsBounded U := by
    rw [show U = e '' Q from (e.image_eq_preimage_symm Q).symm]
    exact e.lipschitz.isBounded_image hQb
  have hDU : UniqueDiffOn ℝ (closure U) := by
    rw [show closure U = e.symm.toHomeomorph ⁻¹' closure Q from
      (e.symm.toHomeomorph.preimage_closure Q).symm]
    exact e.symm.uniqueDiffOn_preimage_iff.mpr hD
  let A : U4 n :=
    ⟨fun i k z => At hτ.le (a i k) (e.symm z.1) z.2,
      fun i z => -At hτ.le (b i) (e.symm z.1) z.2,
      fun z => -At hτ.le c (e.symm z.1) z.2⟩
  have hc : Continuous A.c := by
    exact ((Pn hτ.le c.continuous).comp
      (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))).neg
  have hclosure (y : U2 n) (hy : y ∈ closure U) : e.symm y ∈ closure Q := by
    rw [← htransport, E9]
    change e (e.symm y) ∈ closure U
    rwa [e.apply_symm_apply]
  have hparA : U6 A (closure U ×ˢ Icc 0 τ) := by
    refine ⟨lam, hlam, ?_⟩
    rintro ⟨y, t⟩ ⟨hy, ht⟩ ξ
    have H := (hpar (e.symm y) (hclosure y hy) ⟨t, ht⟩).2.2.2 (e.symm ξ)
    rw [EuclideanSpace.real_norm_sq_eq] at H
    have ht' (i k : Fin n) : A.a i k (y, t) = a i k (Ai (e.symm y) ⟨t, ht⟩) :=
      A9 hτ.le (a i k) (e.symm y) ⟨t, ht⟩
    simp only [ht']
    exact H.1
  have hsym : ∀ z ∈ closure U ×ˢ Icc 0 τ, ∀ i k, A.a i k z = A.a k i z := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩ i k
    have H := Matrix.IsSymm.ext_iff.mp (hpar (e.symm y) (hclosure y hy) ⟨t, ht⟩).2.2.1 k i
    have ht' (j l : Fin n) : A.a j l (y, t) = a j l (Ai (e.symm y) ⟨t, ht⟩) :=
      A9 hτ.le (a j l) (e.symm y) ⟨t, ht⟩
    rw [ht', ht']
    exact H
  have ha' (x : Az n) (_ : x ∈ closure (Aj U)) (t : Icc (0 : ℝ) τ) (i k : Fin n) :
      a i k (Ai x t) = A.a i k (e x, t) := by simp [A, e.symm_apply_apply]
  have hb' (x : Az n) (_ : x ∈ closure (Aj U)) (t : Icc (0 : ℝ) τ) (i : Fin n) :
      b i (Ai x t) = -A.b i (e x, t) := by simp [A, e.symm_apply_apply]
  have hc' (x : Az n) (_ : x ∈ closure (Aj U)) (t : Icc (0 : ℝ) τ) :
      c (Ai x t) = -A.c (e x, t) := by simp [A, e.symm_apply_apply]
  have hz := Nf hU hUb hDU A hparA hsym hc.continuousOn a b c
    ha' hb' hc' j hinit (by rw [htransport]; exact hlat) (by rw [htransport]; exact hEq)
  rw [htransport] at hz
  rw [hv]
  exact hz
lemma Nc {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ)
    (hinj : Function.Injective (Bv hτ hD a b c))
    (hsurj : Function.Surjective (Bv hτ hD a b c)) :
    (Bv hτ hD a b c).IsInvertible := by
  haveI : CompleteSpace ↥(A8 Q hτ).toSubmodule := by
    change CompleteSpace ↥(A8 Q hτ)
    infer_instance
  haveI : CompleteSpace ↥(Ax Q hτ).toSubmodule := by
    change CompleteSpace ↥(Ax Q hτ)
    infer_instance
  let L := Bv hτ hD a b c
  let hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  let hrange : L.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  exact ⟨ContinuousLinearEquiv.ofBijective L hker hrange, ContinuousLinearEquiv.coe_ofBijective L hker hrange⟩
end OMA.Av
end J6
section Jd
open Set Filter Function
open scoped ContDiff NNReal Topology
namespace OMA.Av
open As As.PDE As.Ad As.Ac
open Km.Analysis.PDE.Ce
abbrev Rs (n : ℕ) (τ : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Aa (1 / 2 : ℝ≥0) (Bc (E := Az n) 0 τ) E
abbrev Hu {n : ℕ} (Q : Set (Az n)) (τ : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] := Aa (1 / 2 : ℝ≥0) (Bf Q τ) E
lemma Jg {n : ℕ} {Q : Set (Az n)} {τ : ℝ} {hτ : 0 < τ}
    (hD : UniqueDiffOn ℝ (closure Q))
    {v : ↥(Ax Q hτ).toSubmodule} (hv : v ∈ B4 Q hτ) (p : Bf Q τ) :
    (v : A6 n hτ) p.1 = 0 ∧ Ak (v : A6 n hτ) p.1 = 0 ∧
      Ae (v : A6 n hτ) p.1 = 0 ∧ A0 (v : A6 n hτ) p.1 = 0 := by
  have hz := I3.mp hv
  let t := Bg p.1
  let x := p.1.1.space
  have hx : x ∈ closure Q := p.2
  have hd (y : Az n) (hy : y ∈ closure Q) : Ak (v : A6 n hτ) (Ai y t) = 0 := by
    have H := ((v : A6 n hτ).C0 t y).hasFDerivWithinAt (s := closure Q)
    have H₀ := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) y (closure Q)).congr'
      (fun z hz' => hz z hz' t) hy
    exact (H.fderivWithin (hD y hy)).symm.trans (H₀.fderivWithin (hD y hy))
  have hdd : Ae (v : A6 n hτ) (Ai x t) = 0 := by
    have H := ((v : A6 n hτ).Bw t x).hasFDerivWithinAt (s := closure Q)
    have H₀ := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : Az n →L[ℝ] ℝ) x (closure Q)).congr' hd hx
    exact (H.fderivWithin (hD x hx)).symm.trans (H₀.fderivWithin (hD x hx))
  have hdt := Ci hτ (v : A6 n hτ) (hz x hx) t
  have hval := hz x hx t
  have hgrad := hd x hx
  dsimp only [x, t] at hval hgrad hdd hdt
  rw [← A3 p.1]
  exact ⟨hval, hgrad, hdd, hdt⟩
def J1 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : A6 n hτ →L[ℝ] Rs n τ E)
    (hL : ∀ v : ↥(Ax Q hτ).toSubmodule, v ∈ B4 Q hτ →
      ∀ p : Bf Q τ, L (v : A6 n hτ) p.1 = 0) :
    Bb Q hτ →L[ℝ] Hu Q τ E :=
  let res : Rs n τ E →L[ℝ] Hu Q τ E :=
    Aa.B7 Subtype.val (LipschitzWith.of_edist_le fun _ _ => by simp [Subtype.edist_eq])
  (B4 Q hτ).toSubmodule.liftQL
    (res.comp (L.comp (Ax Q hτ).toSubmodule.subtypeL)) (by
      intro v hv
      apply Aa.ext
      intro p
      change res (L (v : A6 n hτ)) p = (0 : Hu Q τ E) p
      unfold res
      rw [Aa.zero_apply, Aa.E4]
      exact hL v hv p)
lemma Gm {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : A6 n hτ →L[ℝ] Rs n τ E)
    (hL : ∀ v : ↥(Ax Q hτ).toSubmodule, v ∈ B4 Q hτ →
      ∀ p : Bf Q τ, L (v : A6 n hτ) p.1 = 0)
    (v : ↥(Ax Q hτ).toSubmodule) (p : Bf Q τ) :
    J1 hτ L hL (Submodule.Quotient.mk v) p = L (v : A6 n hτ) p.1 := by
  rfl
def Ia {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) : Bb Q hτ →L[ℝ] Hu Q τ ℝ :=
  J1 hτ (Fz (by norm_num)) fun v hv p => by
    rw [Gd]
    exact (Jg hD hv p).1
def F9 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) : Bb Q hτ →L[ℝ] Hu Q τ (Az n →L[ℝ] ℝ) :=
  J1 hτ (Ch (by norm_num)) fun v hv p => by
    rw [Dp]
    exact (Jg hD hv p).2.1
def Gw {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) :
    Bb Q hτ →L[ℝ] Hu Q τ (Az n →L[ℝ] Az n →L[ℝ] ℝ) :=
  J1 hτ Ae fun _ hv p => (Jg hD hv p).2.2.1
lemma Kq {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) (v : ↥(Ax Q hτ).toSubmodule) (p : Bf Q τ) :
    Ia hτ hD (Submodule.Quotient.mk v) p = (v : A6 n hτ) p.1 := by
  rw [Ia, Gm, Gd]
lemma I0 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) (v : ↥(Ax Q hτ).toSubmodule) (p : Bf Q τ) :
    F9 hτ hD (Submodule.Quotient.mk v) p = Ak (v : A6 n hτ) p.1 := by
  rw [F9, Gm, Dp]
lemma Jf {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) (v : ↥(Ax Q hτ).toSubmodule) (p : Bf Q τ) :
    Gw hτ hD (Submodule.Quotient.mk v) p = Ae (v : A6 n hτ) p.1 := by
  rw [Gw, Gm]
end OMA.Av
end Jd
section Jt
open Set Filter Function
open scoped ContDiff NNReal Topology
namespace OMA.Av
open As As.PDE As.Ad As.Ac
open Km.Analysis.PDE.Ce
variable {n : ℕ} {Q : Set (Az n)} {τ : ℝ}
abbrev Al (Q : Set (Az n)) (τ : ℝ) :=
  (Fin n → Fin n → Hu Q τ ℝ) × (Fin n → Hu Q τ ℝ) × Hu Q τ ℝ
def Q2 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (i : Fin n) : Bb Q hτ →L[ℝ] Hu Q τ ℝ :=
  (Aa.Ok (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))).comp
    (F9 hτ hD)
def Ro (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (i j : Fin n) : Bb Q hτ →L[ℝ] Hu Q τ ℝ :=
  (Aa.Ok ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
    (ContinuousLinearMap.apply ℝ (Az n →L[ℝ] ℝ) (EuclideanSpace.single i 1)))).comp
    (Gw hτ hD)
def G0 {hτ : 0 < τ}
    (D : Bb Q hτ →L[ℝ] Hu Q τ ℝ) :
    Hu Q τ ℝ →L[ℝ] Bb Q hτ →L[ℝ] Hu Q τ ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).Bj.precompR (Bb Q hτ)).flip D
lemma P3 {hτ : 0 < τ}
    (D : Bb Q hτ →L[ℝ] Hu Q τ ℝ) (f : Hu Q τ ℝ) (u : Bb Q hτ) (p : Bf Q τ) :
    G0 D f u p = f p * D u p := by
  simp [G0]
def Uo (i j : Fin n) : Al Q τ →L[ℝ] Hu Q τ ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Hu Q τ ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → Hu Q τ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _))
def Up (i : Fin n) : Al Q τ →L[ℝ] Hu Q τ ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Hu Q τ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def Uq : Al Q τ →L[ℝ] Hu Q τ ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def Dq (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Al Q τ →L[ℝ] Bb Q hτ →L[ℝ] Hu Q τ ℝ :=
  -((∑ i : Fin n, ∑ j : Fin n, (G0 (Ro hτ hD i j)).comp (Uo i j)) +
    (∑ i : Fin n, (G0 (Q2 hτ hD i)).comp (Up i)) +
    (G0 (Ia hτ hD)).comp Uq)
lemma If (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) (u : Bb Q hτ) (p : Bf Q τ) :
    Dq hτ hD A u p =
      -((∑ i : Fin n, ∑ j : Fin n, A.1 i j p *
        Gw hτ hD u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, A.2.1 i p * F9 hτ hD u p (EuclideanSpace.single i 1)) +
        A.2.2 p * Ia hτ hD u p) := by
  simp only [Dq, _root_.neg_apply, _root_.add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, Uo, Up, Uq, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Aa.neg_apply,
    Aa.add_apply, Aa.sum_apply, P3, Ro, Q2,
    Aa.Qj, ContinuousLinearMap.apply_apply]
def Oh (hτ : 0 < τ) (x : frontier Q) : Bf Q τ :=
  ⟨Ai x.1 ⟨0, left_mem_Icc.mpr hτ.le⟩,
    by simpa only [C3] using frontier_subset_closure x.2⟩
lemma J0 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (q : Bb Q hτ) (x : frontier Q) :
    Ia hτ hD q (Oh hτ x) = 0 ∧
      F9 hτ hD q (Oh hτ x) = 0 ∧
      Gw hτ hD q (Oh hτ x) = 0 := by
  obtain ⟨v, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective q
  simp only [Submodule.mkQ_apply]
  have hinit := (Fa.mp v.2).1
  let t₀ : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  have he : (fun y => (v : A6 n hτ) (Ai y t₀)) = Function.const _ 0 := funext hinit
  rw [Kq, I0, Jf]
  change (v : A6 n hτ) (Ai x.1 t₀) = 0 ∧
    Ak (v : A6 n hτ) (Ai x.1 t₀) = 0 ∧
    Ae (v : A6 n hτ) (Ai x.1 t₀) = 0
  rw [← (v : A6 n hτ).fderiv_eq t₀ x.1, ← (v : A6 n hτ).Hm t₀ x.1, he]
  exact ⟨hinit x.1, by simp, by simp⟩
lemma O1 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) (u : Bb Q hτ) :
    Dq hτ hD A u ∈ A8 Q hτ := by
  rw [Fb]
  intro x
  change Dq hτ hD A u (Oh hτ x) = 0
  obtain ⟨hval, hgrad, hhess⟩ := J0 hτ hD u x
  rw [If, hval, hgrad, hhess]
  simp
def N8 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Al Q τ →L[ℝ] Bb Q hτ →L[ℝ] ↥(A8 Q hτ).toSubmodule :=
  letI : NormedAddCommGroup (Bb Q hτ) := inferInstance
  letI : NormedSpace ℝ (Bb Q hτ) := inferInstance
  letI : NormedAddCommGroup (Bb Q hτ →L[ℝ] Hu Q τ ℝ) := inferInstance
  letI : NormedSpace ℝ (Bb Q hτ →L[ℝ] Hu Q τ ℝ) := inferInstance
  let L := Dq hτ hD
  LinearMap.mkContinuous
    { toFun := fun A => (L A).codRestrict (A8 Q hτ).toSubmodule
        (O1 hτ hD A)
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro u
        apply Subtype.ext
        change L (A + B) u = L A u + L B u
        rw [map_add, _root_.add_apply]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext
        intro u
        apply Subtype.ext
        change L (c • A) u = c • L A u
        rw [map_smul, _root_.smul_apply] } ‖L‖ (fun A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    intro u
    change ‖L A u‖ ≤ (‖L‖ * ‖A‖) * ‖u‖
    exact ((L A).le_opNorm u).trans (mul_le_mul_of_nonneg_right (L.le_opNorm A) (norm_nonneg _)))
def Ay (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) : Bb Q hτ →L[ℝ] ↥(A8 Q hτ).toSubmodule :=
  Bv hτ hD 0 0 0 + N8 hτ hD A
lemma E5 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {r : ℕ∞ω} {p : P}
    {A : P → Al Q τ} (hA : ContDiffAt ℝ r A p) :
    ContDiffAt ℝ r (fun q => Ay hτ hD (A q)) p :=
  by
    letI : NormedAddCommGroup (Bb Q hτ) := inferInstance
    letI : NormedSpace ℝ (Bb Q hτ) := inferInstance
    letI : NormedAddCommGroup (Bb Q hτ →L[ℝ] ↥(A8 Q hτ).toSubmodule) := inferInstance
    letI : NormedSpace ℝ (Bb Q hτ →L[ℝ] ↥(A8 Q hτ).toSubmodule) := inferInstance
    exact contDiffAt_const.add ((N8 hτ hD).contDiff.contDiffAt.comp p hA)
lemma G7 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (a : Fin n → Fin n → B0 n τ) (b : Fin n → B0 n τ) (c : B0 n τ) :
    Ay hτ hD
      (fun i j => C9 (a i j), fun i => C9 (b i), C9 c) =
    Bv hτ hD a b c := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective q
  simp only [Submodule.mkQ_apply]
  apply Subtype.ext
  apply Aa.ext
  intro p
  have h0 := Dm hD (0 : Fin n → Fin n → B0 n τ) 0 0 v p
  have h1 := Dm hD a b c v p
  rw [By] at h0 h1
  simp only [Pi.zero_apply, Aa.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at h0
  rw [h1]
  change (↑(Bv hτ hD 0 0 0 (Submodule.Quotient.mk v)) : Hu Q τ ℝ) p +
    Dq hτ hD (fun i j => C9 (a i j), fun i => C9 (b i), C9 c)
      (Submodule.Quotient.mk v) p = _
  rw [h0, If]
  simp only [Jf, I0, Kq, Ep,
    sub_eq_add_neg]
end OMA.Av
end Jt
section Oa
open Set As
open As.Ad
open scoped NNReal ENNReal
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ}
lemma K8 {U : Set (U2 n)} (hU : U.Nonempty) {a b : ℝ} (hab : a ≤ b)
    {F : U3 n} (hF : Bd U a b F)
    {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ z ∈ closure U ×ˢ Icc a b, ‖F z‖ ≤ M) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let Q := e ⁻¹' U
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r τ : ℝ), 0 < τ →
      ∃ h : Aa (1 / 2 : ℝ≥0) (Bc (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        ‖h‖ ≤ B ∧ ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
          h (Ai x t) = F (e x, projIcc a b hab (r + t)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let Q := e ⁻¹' U
  have hQ : Q.Nonempty := ⟨e.symm hU.some, by simpa [Q] using hU.some_mem⟩
  have hecl : ∀ x ∈ closure Q, e x ∈ closure U := by
    intro x hx
    change x ∈ closure (e.toHomeomorph ⁻¹' U) at hx
    rw [← e.toHomeomorph.preimage_closure] at hx
    exact hx
  obtain ⟨K, hK, hF⟩ := hF
  let R := max 1 ‖e.toContinuousLinearMap‖
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  let C : ℝ≥0 := ⟨K * (R ^ (1 / 2 : ℝ) + 1), by positivity⟩
  refine ⟨M + C, by positivity, ?_⟩
  intro r τ hτ
  let clip (t : ℝ) : Icc a b := projIcc a b hab (r + t)
  let g (p : As.PDE.Bf Q τ) : ℝ := F (e p.1.1.space, clip p.1.1.time)
  have hmem (p : As.PDE.Bf Q τ) :
      (e p.1.1.space, (clip p.1.1.time : ℝ)) ∈ closure U ×ˢ Icc a b :=
    ⟨hecl _ p.2, (clip _).2⟩
  have hgh : HolderWith C (1 / 2 : ℝ≥0) g := by
    intro p q
    have h := hF _ (hmem p) _ (hmem q)
    change dist (g p) (g q) ≤
      K * (dist (e p.1.1.space) (e q.1.1.space) ^ (1 / 2 : ℝ) +
        dist (clip p.1.1.time : ℝ) (clip q.1.1.time : ℝ) ^ (1 / 4 : ℝ)) at h
    let D := dist p q
    have hd : D = dist p.1.1.space q.1.1.space + dist p.1.1.time q.1.1.time ^ (1 / 2 : ℝ) := by
      change dist p q = _
      rw [Subtype.dist_eq, Subtype.dist_eq, Ad.dist_eq]
      simp only [Real.dist_eq, Real.sqrt_eq_rpow]
    have hsp : dist (e p.1.1.space) (e q.1.1.space) ≤ R * D := calc
      _ ≤ ‖e.toContinuousLinearMap‖ * dist p.1.1.space q.1.1.space := by
        simpa [dist_eq_norm, ← map_sub] using
          e.toContinuousLinearMap.le_opNorm (p.1.1.space - q.1.1.space)
      _ ≤ R * D := by
        exact mul_le_mul (le_max_right _ _) (by rw [hd]; exact le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)) dist_nonneg hR
    have hcl : dist (clip p.1.1.time : ℝ) (clip q.1.1.time : ℝ) ≤
        dist p.1.1.time q.1.1.time := by
      simpa only [clip, ← Subtype.dist_eq, NNReal.coe_one, one_mul, dist_add_left] using
        (LipschitzWith.projIcc hab).dist_le_mul (r + p.1.1.time) (r + q.1.1.time)
    have htime := Real.rpow_le_rpow dist_nonneg hcl (by norm_num : 0 ≤ (1 / 4 : ℝ))
    have htD : dist p.1.1.time q.1.1.time ^ (1 / 4 : ℝ) ≤ D ^ (1 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul dist_nonneg]
      exact Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _)
        (by rw [hd]; exact le_add_of_nonneg_left dist_nonneg) (by norm_num)
    have hspD := Real.rpow_le_rpow dist_nonneg hsp (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [Real.mul_rpow hR (show 0 ≤ D from dist_nonneg)] at hspD
    have H : dist (g p) (g q) ≤ (C : ℝ) * D ^ (1 / 2 : ℝ) := h.trans (by
      change _ ≤ (K * (R ^ (1 / 2 : ℝ) + 1)) * D ^ (1 / 2 : ℝ)
      rw [mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hspD (htime.trans htD)) hK)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by simpa only [D, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using H)
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα' : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let gB := BoundedContinuousFunction.ofNormedAddCommGroup g (hgh.continuous hα) M
    (fun p => hFM _ (hmem p))
  let gH := Aa.Ar gB hgh.memHolder
  let h := As.PDE.Fo hα hα' hQ hτ gH
  have hnorm : ‖gH‖ ≤ M + C := Aa.B3 hM
    (fun p => hFM _ (hmem p)) hgh
  refine ⟨h, (As.PDE.P5 hα hα' hQ hτ gH).trans hnorm, ?_⟩
  intro x hx t
  exact As.PDE.Ev hα hα' hQ hτ gH (p := Ai x t) hx
end OMA.Av
end Oa
section Hx
open Set Filter Function
open scoped ContDiff NNReal Topology
namespace OMA.Av
open As As.PDE As.Ad As.Ac
open Km.Analysis.PDE.Ce
lemma N3 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ∞ω} {p : P} {A : P → Al Q τ}
    {f : P → ↥(A8 Q hτ).toSubmodule} (hA : ContDiffAt ℝ r A p)
    (hf : ContDiffAt ℝ r f p) (hInv : (Ay hτ hD (A p)).IsInvertible) :
    ContDiffAt ℝ r (fun q => (Ay hτ hD (A q)).inverse (f q)) p := by
  have : CompleteSpace ↥(Ax Q hτ).toSubmodule := by
    change CompleteSpace ↥(Ax Q hτ)
    infer_instance
  have : CompleteSpace (Bb Q hτ) := inferInstance
  exact ((hInv.contDiffAt_map_inverse.comp p (E5 hτ hD hA))).clm_apply hf
end OMA.Av
end Hx
section Mi
open Set Filter Function As
open scoped ContDiff NNReal Topology
namespace OMA.Av
lemma R9 {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
section
variable {P X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Half (X E : Type*) [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Aa (1 / 2 : ℝ≥0) X E
lemma Of (f : Half X E) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K f) : ‖f‖ ≤ M + Real.sqrt (2 * M * K) := by
  let C := (Real.sqrt (2 * M * K)).toNNReal
  have hC : (C : ℝ) = Real.sqrt (2 * M * K) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hincr : ∀ x y, ‖f x - f y‖ ≤ 2 * M := fun x y =>
    (norm_sub_le _ _).trans (by linarith only [hbound x, hbound y])
  have h := R9 f (α := 1) (A := 2 * M) (B := K) (by positivity) K.coe_nonneg hincr
    (fun x y => by simpa only [← dist_eq_norm, Real.rpow_one] using hK.dist_le_mul x y)
  have hh : HolderWith C (1 / 2 : ℝ≥0) f := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, hC]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h x y)
  rw [← hC]
  exact Aa.B3 hM hbound hh
lemma Lz [TopologicalSpace P] [CompactSpace X]
    {F : P → Half X E} {p : P}
    (hF : ∀ x, ContinuousAt (fun z : P × X => F z.1 z.2) (p, x))
    {K : ℝ≥0} (hK : ∀ᶠ q in 𝓝 p, LipschitzWith K (F q)) : ContinuousAt F p := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let ρ (r : ℝ) := r + Real.sqrt (2 * r * (↑(K + K) : ℝ))
  have hρ : Continuous ρ := by dsimp [ρ]; fun_prop
  have hρ₀ : ρ 0 = 0 := by simp [ρ]
  obtain ⟨δ, hδ, hδε⟩ := Metric.mem_nhds_iff.mp
    ((hρ.continuousAt (x := 0)).eventually_lt continuousAt_const (hρ₀ ▸ hε))
  let M := δ / 2
  have hM : 0 < M := half_pos hδ
  have hMε : ρ M < ε := by
    apply hδε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hM.le]
    exact half_lt_self hδ
  have hU : ∀ᶠ q in 𝓝 p, ∀ x : X, ‖F q x - F p x‖ ≤ M := by
    have ht : ∀ᶠ q in 𝓝 p, ∀ x ∈ (univ : Set X), ‖F q x - F p x‖ < M := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hC : ContinuousAt (fun z : P × X => ‖F z.1 z.2 - F p z.2‖) (p, x) :=
        ((hF x).sub ((F p).continuous.continuousAt.comp continuous_snd.continuousAt)).norm
      exact hC.eventually_lt continuousAt_const (by simpa using hM)
    exact ht.mono fun q hq x => (hq x (mem_univ x)).le
  filter_upwards [hU, hK] with q hq hL
  have hdiff : LipschitzWith (K + K) (F q - F p : Half X E) := by
    have H := hL.sub (hK.self_of_nhds)
    exact H
  rw [dist_eq_norm]
  exact (Of (F q - F p) hM.le hq hdiff).trans_lt hMε
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
def Ct : Half X (P →L[ℝ] E) →L[ℝ] P →L[ℝ] Half X E :=
  ((ContinuousLinearMap.id ℝ (P →L[ℝ] E)).Bj.precompR P).flip Aa.constL
@[simp]
lemma S4 (D : Half X (P →L[ℝ] E)) (v : P) (x : X) :
    Ct D v x = D x v := by
  simp [Ct]
lemma Nh [CompleteSpace E] {F : P → Half X E}
    {D : P → Half X (P →L[ℝ] E)} {s : Set P} (hs : IsOpen s) {p : P} (hp : p ∈ s)
    (hD : ContinuousOn D s)
    (h : ∀ q ∈ s, ∀ x, HasFDerivAt (fun z => F z x) (D q x) q) :
    HasFDerivAt F (Ct (D p)) p := by
  refine Mu Aa.evalCLM (fun f g he => Aa.ext he)
    hs hp ((Ct : Half X (P →L[ℝ] E) →L[ℝ] P →L[ℝ] Half X E).continuous.comp_continuousOn hD) ?_
  intro q hq x
  have he : (Aa.evalCLM x).comp (Ct (D q)) = D q x := by
    ext v
    simp
  change HasFDerivAt (fun z => Aa.evalCLM x (F z))
    ((Aa.evalCLM x).comp (Ct (D q))) q
  simpa only [Aa.evalCLM_apply, he] using h q hq x
end
end OMA.Av
end Mi
section Ju
open Set Filter Function As
open scoped ContDiff NNReal ENNReal Topology BoundedContinuousFunction
namespace OMA.Av
universe u v w
lemma Ng {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f : X → E} (hf : LipschitzWith K f) :
    ∃ F : Half X E, ∀ x, F x = f x := by
  let bcf : X →ᵇ E := BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous⟩
  let R := (Metric.ediam (univ : Set X)).toNNReal
  have hR : (R : ℝ≥0∞) = Metric.ediam (univ : Set X) :=
    ENNReal.coe_toNNReal (isCompact_univ (X := X)).isBounded.ediam_ne_top
  have hD (x y : X) : edist x y ≤ (R : ℝ≥0∞) := by
    rw [hR]
    exact Metric.edist_le_ediam_of_mem (mem_univ x) (mem_univ y)
  have hhalf := hf.holderWith.of_le hD (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  have hmem : MemHolder (1 / 2 : ℝ≥0) (bcf : X → E) := hhalf.memHolder
  exact ⟨Aa.Ar bcf hmem, fun x => Aa.Br _ _ x⟩
lemma Gz {P : Type v} {X : Type w} {Z : Type*} {E : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [MetricSpace X] [MetricSpace Z] [MetricSpace E]
    {s : Set P} (hs : IsOpen s) {S : Set Z} (hS : IsCompact S) {p : P} (hp : p ∈ s)
    {J : ℝ≥0} {ψ : X → Z} (hψ : LipschitzWith J ψ) (hmap : ∀ x, ψ x ∈ S)
    {f : P × Z → E} (hf : LocallyLipschitzOn (s ×ˢ S) f) :
    ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, LipschitzWith K (fun x => f (q, ψ x)) := by
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hp)
  let s' := Metric.closedBall p (r / 2)
  have hsub : s' ⊆ s := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrsub
  obtain ⟨K, hK⟩ := (hf.mono (Set.prod_mono hsub Subset.rfl)).exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall _ _).prod hS)
  refine ⟨K * J, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p (half_pos hr)] with q hq
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H := hK.dist_le_mul (q, ψ x) ⟨hq, hmap x⟩ (q, ψ y) ⟨hq, hmap y⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at H
  rw [NNReal.coe_mul, mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left (hψ.dist_le_mul x y) K.coe_nonneg)
lemma D0 {P : Type v} {X : Type w} {Z : Type*} {E : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [MetricSpace X] [CompactSpace X] [MetricSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set P} (hs : IsOpen s) {S : Set Z} (hS : IsCompact S)
    {J : ℝ≥0} {ψ : X → Z} (hψ : LipschitzWith J ψ) (hmap : ∀ x, ψ x ∈ S)
    {f : P × Z → E} (hf : LocallyLipschitzOn (s ×ˢ S) f) :
    ∃ F : P → Half X E, ∀ p ∈ s, ∀ x, F p x = f (p, ψ x) := by
  have h p (hp : p ∈ s) : ∃ F : Half X E, ∀ x, F x = f (p, ψ x) := by
    obtain ⟨K, hK⟩ := Gz hs hS hp hψ hmap hf
    exact Ng hK.self_of_nhds
  classical
  refine ⟨fun p => if hp : p ∈ s then (h p hp).choose else 0, ?_⟩
  intro p hp x
  simpa only [dif_pos hp] using (h p hp).choose_spec x
lemma H8
    {P Z X E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set P} (hs : IsOpen s) {S : Set Z} (hS : IsCompact S) (hDS : UniqueDiffOn ℝ S)
    {J : ℝ≥0} {ψ : X → Z} (hψ : LipschitzWith J ψ) (hmap : ∀ x, ψ x ∈ S)
    (hLoc : ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : P × Z → V},
      ContDiffOn ℝ 1 g (s ×ˢ S) → LocallyLipschitzOn (s ×ˢ S) g)
    (m : ℕ) {f : P × Z → E} (hf : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f (s ×ˢ S))
    {F : P → Half X E} (hF : ∀ p ∈ s, ∀ x, F p x = f (p, ψ x)) :
    ∀ p ∈ s, ContDiffAt ℝ (m : ℕ∞ω) F p := by
  induction m generalizing E with
  | zero =>
    have h0 : ContinuousOn F s := by
      intro p hp
      have hpN := hs.mem_nhds hp
      have hl := hLoc (by simpa using hf)
      obtain ⟨K, hK⟩ := Gz hs hS hp hψ hmap hl
      apply ContinuousAt.continuousWithinAt
      apply Lz (K := K)
      · intro x
        let ψ' (y : P × X) : P × Z := (y.1, ψ y.2)
        have hψ' : Continuous ψ' := continuous_fst.prodMk (hψ.continuous.comp continuous_snd)
        have hmap' : MapsTo ψ' (s ×ˢ (univ : Set X)) (s ×ˢ S) := fun y hy => ⟨hy.1, hmap y.2⟩
        have H := (hf.continuousOn (ψ' (p, x)) ⟨hp, hmap x⟩).comp
          (hψ'.continuousWithinAt (s := s ×ˢ (univ : Set X)) (x := (p, x))) hmap'
        apply (H.continuousAt ((hs.prod isOpen_univ).mem_nhds ⟨hp, mem_univ x⟩)).congr_of_eventuallyEq
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hpN] with y hy
        exact hF y.1 hy y.2
      · filter_upwards [hK, hpN] with q hq hqs
        have he : (F q : X → E) = fun x => f (q, ψ x) := funext (hF q hqs)
        rw [he]
        exact hq
    intro p hp
    exact contDiffAt_zero.mpr ⟨s, hs.mem_nhds hp, h0⟩
  | succ m ih =>
    let I := ContinuousLinearMap.inl ℝ P Z
    let D₀ : P × Z → P →L[ℝ] E := fun z => (fderivWithin ℝ f (s ×ˢ S) z).comp I
    have hD₀ : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) D₀ (s ×ˢ S) := by
      apply ContDiffOn.clm_comp _ contDiffOn_const
      exact hf.fderivWithin (hs.uniqueDiffOn.prod hDS) (by push_cast; norm_num [add_assoc])
    have hD₁ : ContDiffOn ℝ 1 D₀ (s ×ˢ S) := hD₀.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    obtain ⟨D, hD⟩ := D0 hs hS hψ hmap (hLoc hD₁)
    have hDiffD : ∀ p ∈ s, ContDiffAt ℝ (m : ℕ∞ω) D p := ih hD₀ hD
    have hcontD : ContinuousOn D s := fun p hp => (hDiffD p hp).continuousAt.continuousWithinAt
    have hd : ∀ q ∈ s, ∀ x, HasFDerivAt (fun p => F p x) (D q x) q := by
      intro q hq x
      have H : HasFDerivWithinAt f (fderivWithin ℝ f (s ×ˢ S) (q, ψ x)) (s ×ˢ S) (q, ψ x) :=
        ((hf (q, ψ x) ⟨hq, hmap x⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hpair : HasFDerivAt (fun p : P => (p, ψ x)) I q := (hasFDerivAt_id q).prodMk (hasFDerivAt_const (ψ x) q)
      have hnear : ∀ᶠ p in 𝓝 q, (p, ψ x) ∈ s ×ˢ S := by
        filter_upwards [hs.mem_nhds hq] with p hp
        exact ⟨hp, hmap x⟩
      rw [hD q hq x]
      apply (H.comp_hasFDerivAt q hpair hnear).congr_of_eventuallyEq
      filter_upwards [hs.mem_nhds hq] with p hp
      exact hF p hp x
    intro p hp
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun q => Ct (D q), ⟨s, hs.mem_nhds hp, ?_⟩, ?_⟩
    · intro q hq
      exact Nh hs hq hcontD hd
    · exact Ct.contDiff.contDiffAt.comp p (hDiffD p hp)
end OMA.Av
end Ju
section M5
open Set Filter Function As As.PDE
open As.Ad Km.Analysis.PDE.Ce
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {τ : ℝ}
abbrev Cj (U : Set (U2 n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' U
def An {U : Set (U2 n)} (p : Bf (Cj U) τ) : U2 n × ℝ :=
  ((EuclideanSpace.equiv (Fin n) ℝ) p.1.1.space, p.1.1.time)
lemma C5 {U : Set (U2 n)} (p : Bf (Cj U) τ) :
    An p ∈ closure U ×ˢ Icc 0 τ := by
  refine ⟨?_, p.1.2⟩
  have hx := p.2
  change p.1.1.space ∈ closure ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' U) at hx
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_closure] at hx
  exact hx
lemma Rz {U : Set (U2 n)} (hUb : Bornology.IsBounded U) :
    CompactSpace (Bf (Cj U) τ) := by
  have : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp hUb.isCompact_closure
  have : CompactSpace ↥(Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let mk (z : closure U × Icc (0 : ℝ) τ) : Bf (Cj U) τ :=
    ⟨Ai (e.symm z.1.1) z.2, by
      rw [C3]
      change e.symm z.1.1 ∈ closure (e.toHomeomorph ⁻¹' U)
      rw [← e.toHomeomorph.preimage_closure]
      change e (e.symm z.1.1) ∈ closure U
      simpa only [e.apply_symm_apply] using z.1.2⟩
  have hmk : Continuous mk := (Gv.comp
    ((e.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).subtype_mk _
  have hsurj : Surjective mk := by
    intro p
    refine ⟨⟨⟨(An p).1, (C5 p).1⟩, Bg p.1⟩, Subtype.ext ?_⟩
    change Ai (e.symm (e p.1.1.space)) (Bg p.1) = p.1
    rw [e.symm_apply_apply, A3]
  exact ⟨by simpa only [hsurj.range_eq] using isCompact_range hmk⟩
lemma Mq {U : Set (U2 n)} (hτ : τ ≤ 1) :
    ∃ K : ℝ≥0, LipschitzWith K (An (τ := τ) (U := U)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  refine ⟨max ‖e.toContinuousLinearMap‖₊ 1, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  have ht₀ := p.1.2
  have ht₁ := q.1.2
  change p.1.1.time ∈ Icc 0 τ at ht₀
  change q.1.1.time ∈ Icc 0 τ at ht₁
  have ht : |p.1.1.time - q.1.1.time| ≤ 1 := abs_le.mpr ⟨by linarith [ht₀.1, ht₁.2], by linarith [ht₀.2, ht₁.1]⟩
  have ht₂ : |p.1.1.time - q.1.1.time| ≤ Real.sqrt |p.1.1.time - q.1.1.time| := by
    apply (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr
    nlinarith only [mul_nonneg (abs_nonneg (p.1.1.time - q.1.1.time)) (sub_nonneg.mpr ht)]
  let K := max ‖e.toContinuousLinearMap‖₊ 1
  have hK : (‖e.toContinuousLinearMap‖₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left ‖e.toContinuousLinearMap‖₊ 1
  have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right ‖e.toContinuousLinearMap‖₊ 1
  change dist (An p) (An q) ≤ (K : ℝ) * dist p q
  rw [An, An, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Ad.dist_eq]
  apply max_le
  · exact (e.toContinuousLinearMap.lipschitz.dist_le_mul p.1.1.space q.1.1.space).trans
      ((mul_le_mul_of_nonneg_right hK dist_nonneg).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) K.coe_nonneg))
  · rw [Real.dist_eq]
    exact ht₂.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) h1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) K.coe_nonneg))
lemma F1 {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set P} (hs : IsOpen s) {U : Set (U2 n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hB : U5 U) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (m : ℕ) {f : P × (U2 n × ℝ) → E}
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f (s ×ˢ (closure U ×ˢ Icc 0 τ))) :
    ∃ F : P → Aa (1 / 2 : ℝ≥0) (Bf (Cj U) τ) E,
      (∀ p ∈ s, ∀ x, F p x = f (p, An x)) ∧ ∀ p ∈ s, ContDiffAt ℝ (m : ℕ∞ω) F p := by
  have : CompactSpace (Bf (Cj U) τ) := Rz hUb
  obtain ⟨K, hK⟩ := Mq (U := U) hτ₁
  have hS : IsCompact (closure U ×ˢ Icc 0 τ) := hUb.isCompact_closure.prod isCompact_Icc
  have hD : UniqueDiffOn ℝ (closure U ×ˢ Icc 0 τ) := (Lh hU hB).prod (uniqueDiffOn_Icc hτ)
  have h1 : ContDiffOn ℝ 1 f (s ×ˢ (closure U ×ˢ Icc 0 τ)) := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  obtain ⟨F, hF⟩ := D0 hs hS hK C5
    (Dx hs hU hB h1)
  exact ⟨F, hF, H8 hs hS hD hK C5
    (fun h => Dx hs hU hB h) m hf hF⟩
end OMA.Av
end M5
section Kj
open Set Filter Function
open scoped ContDiff Topology
namespace OMA.Av
universe u
section
variable {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma J4 (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x v : X) :
    fderiv ℝ (e ∘ f) x v ∈ e.toLinearMap.range := by
  let S := e.toLinearMap.range
  let : IsClosed (S : Set Z) := e.isometry.isClosedEmbedding.isClosed_range
  by_cases hd : DifferentiableAt ℝ (e ∘ f) x
  · have he : (fun y => S.mkQL (e (f y))) = fun _ : X => (0 : Z ⧸ S) := by
      funext y
      exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨f y, rfl⟩
    have hh := S.mkQL.hasFDerivAt.comp x hd.hasFDerivAt
    change HasFDerivAt (fun y => S.mkQL (e (f y))) _ x at hh
    rw [he] at hh
    have hv := congrArg (fun L : X →L[ℝ] (Z ⧸ S) => L v)
      (hh.unique (hasFDerivAt_const (0 : Z ⧸ S) x))
    exact (Submodule.Quotient.mk_eq_zero S).mp hv
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact S.zero_mem
def Ql (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x : X) : X →L[ℝ] Y :=
  e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ (e ∘ f) x).codRestrict e.toLinearMap.range
      (J4 e f x))
lemma Nv (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x : X) :
    e.toContinuousLinearMap.comp (Ql e f x) = fderiv ℝ (e ∘ f) x := by
  ext v
  exact congrArg Subtype.val (e.equivRange.apply_symm_apply
    ⟨fderiv ℝ (e ∘ f) x v, J4 e f x v⟩)
lemma M2 (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x : X)
    (hd : DifferentiableAt ℝ (e ∘ f) x) :
    HasFDerivAt f (Ql e f x) x := by
  have hh := hd.hasFDerivAt
  rw [← Nv e f x] at hh
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hh ⊢
  rw [← Asymptotics.isLittleO_norm_left] at hh ⊢
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← map_sub, e.norm_map] using hh
lemma Ot (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x : X) :
    e.toContinuousLinearMap.comp (fderiv ℝ f x) = fderiv ℝ (e ∘ f) x := by
  by_cases hd : DifferentiableAt ℝ (e ∘ f) x
  · rw [(M2 e f x hd).fderiv]
    exact Nv e f x
  · have hdf : ¬ DifferentiableAt ℝ f x := by
      intro hf
      exact hd (e.toContinuousLinearMap.differentiableAt.comp x hf)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hdf]
    simp
lemma Mn (m : ℕ) (e : Y →ₗᵢ[ℝ] Z) (f : X → Y) (x : X)
    (hf : ContDiffAt ℝ m (e ∘ f) x) : ContDiffAt ℝ m f x := by
  induction m generalizing Y Z with
  | zero =>
    obtain ⟨U,hU,hc⟩ := contDiffAt_zero.mp hf
    apply contDiffAt_zero.mpr
    refine ⟨U,hU,?_⟩
    intro y hy
    exact e.isEmbedding.isInducing.continuousWithinAt_iff.mpr (hc y hy)
  | succ m ih =>
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fderiv ℝ f,?_,?_⟩
    · have hlocal := hf.eventually (by simp)
      refine ⟨{y | ContDiffAt ℝ ((m+1 : ℕ) : ℕ∞ω) (e ∘ f) y},hlocal,?_⟩
      intro y hy
      change ContDiffAt ℝ ((m+1 : ℕ) : ℕ∞ω) (e ∘ f) y at hy
      have hd := (M2 e f y (hy.differentiableAt (by simp)))
      rw [hd.fderiv]
      exact hd
    · let ep : (X →L[ℝ] Y) →ₗᵢ[ℝ] (X →L[ℝ] Z) := e.postcomp
      apply ih ep (fderiv ℝ f)
      have he : ep ∘ fderiv ℝ f = fderiv ℝ (e ∘ f) := by
        funext y
        exact Ot e f y
      rw [he]
      exact hf.fderiv_right (by simp)
end
lemma Om {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {S : Submodule ℝ Y} (hS : IsClosed (S : Set Y)) (m : ℕ) {f : X → S} {x : X}
    (hf : ContDiffAt ℝ (m : ℕ∞ω) (fun y => (f y : Y)) x) : ContDiffAt ℝ (m : ℕ∞ω) f x := by
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  exact Mn m S.subtypeₗᵢ f x hf
end OMA.Av
end Kj
section K4
open Set Filter Function As As.PDE
open As.Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {τ : ℝ}
lemma Hh {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] {s : Set P} (hs : IsOpen s) {U : Set (U2 n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hB : U5 U) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (m : ℕ)
    {a : Fin n → Fin n → P × (U2 n × ℝ) → ℝ} {b : Fin n → P × (U2 n × ℝ) → ℝ}
    {c : P × (U2 n × ℝ) → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (a i j) (s ×ˢ (closure U ×ˢ Icc 0 τ)))
    (hb : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (b i) (s ×ˢ (closure U ×ˢ Icc 0 τ)))
    (hc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) c (s ×ˢ (closure U ×ˢ Icc 0 τ))) :
    ∃ A : P → Al (Cj U) τ,
      (∀ p ∈ s, ∀ x : Bf (Cj U) τ,
        (∀ i j, (A p).1 i j x = a i j (p, An x)) ∧
        (∀ i, (A p).2.1 i x = b i (p, An x)) ∧ (A p).2.2 x = c (p, An x)) ∧
      ∀ p ∈ s, ContDiffAt ℝ (m : ℕ∞ω) A p := by
  let Q := Cj U
  let H := Aa (1 / 2 : ℝ≥0) (Bf Q τ) ℝ
  have lift {f : P × (U2 n × ℝ) → ℝ}
      (hf : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f (s ×ˢ (closure U ×ˢ Icc 0 τ))) :
      ∃ F : P → H, (∀ p ∈ s, ∀ x : Bf Q τ, F p x = f (p, An x)) ∧
        ∀ p ∈ s, ContDiffAt ℝ (m : ℕ∞ω) F p :=
    F1 hs hU hUb hB hτ hτ₁ m hf
  choose A hA hAc using fun i j => lift (ha i j)
  choose B hB' hBc using fun i => lift (hb i)
  obtain ⟨C, hC, hCc⟩ := lift hc
  refine ⟨fun p => (fun i j => A i j p, fun i => B i p, C p), ?_, ?_⟩
  · exact fun p hp x => ⟨fun i j => hA i j p hp x, fun i => hB' i p hp x, hC p hp x⟩
  · exact fun p hp =>
      (contDiffAt_pi' fun i => contDiffAt_pi' fun j => hAc i j p hp).prodMk
        ((contDiffAt_pi' fun i => hBc i p hp).prodMk (hCc p hp))
end OMA.Av
end K4
section Hw
open Set Filter Function As As.PDE
open As.Ad As.Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
lemma I7 {P X Y : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : P} {L : P → X →L[ℝ] Y}
    (hc : ContinuousAt L p) (h0 : (L p).IsInvertible) : ∀ᶠ q in 𝓝 p, (L q).IsInvertible := by
  obtain ⟨e, he⟩ := h0
  let T (q : P) := (e.symm : Y →L[ℝ] X).comp (L q)
  have hT : ContinuousAt T p :=
    ((ContinuousLinearMap.compL ℝ X Y X) (e.symm : Y →L[ℝ] X)).continuous.continuousAt.comp hc
  have hT₀ : T p = 1 := by
    ext x
    change e.symm (L p x) = x
    rw [← he, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
  have hnear : ∀ᶠ q in 𝓝 p, IsUnit (T q) := hT.tendsto (by
    rw [hT₀]
    simpa only [Units.val_one] using Units.nhds (1 : (X →L[ℝ] X)ˣ))
  filter_upwards [hnear] with q hq
  obtain ⟨u, hu⟩ := hq
  apply (ContinuousLinearMap.isInvertible_equiv_comp (e := e.symm)).mp
  exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩
set_option maxHeartbeats 600000 in
lemma J9 {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hQ : Q.Nonempty) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) (v : ↥(Ax Q hτ).toSubmodule) (z : Bf Q τ) :
    ((Ay hτ hD A (Submodule.Quotient.mk v) :
        Aa (1 / 2 : ℝ≥0) (Bf Q τ) ℝ) z) =
      A0 (v : A6 n hτ) z.1 -
      ((∑ i : Fin n, ∑ j : Fin n, A.1 i j z * Ae (v : A6 n hτ) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, A.2.1 i z * Ak (v : A6 n hτ) z.1 (EuclideanSpace.single i 1)) +
        A.2.2 z * (v : A6 n hτ) z.1) := by
  let extend := Fo (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) hQ hτ
  have hres (g : Aa (1 / 2 : ℝ≥0) (Bf Q τ) ℝ) : C9 (extend g) = g := by
    apply Aa.ext
    intro q
    rw [Ep]
    exact Ev _ _ hQ hτ g q.2
  have he (g : Aa (1 / 2 : ℝ≥0) (Bf Q τ) ℝ) : extend g z.1 = g z :=
    Ev _ _ hQ hτ g z.2
  have hA : (fun i j => C9 (extend (A.1 i j)), fun i => C9 (extend (A.2.1 i)),
      C9 (extend A.2.2)) = A := by
    simp only [hres, Prod.mk.eta]
  have hOp : Ay hτ hD A =
      Bv hτ hD (fun i j => extend (A.1 i j)) (fun i => extend (A.2.1 i)) (extend A.2.2) := by
    conv_lhs => rw [← hA, G7]
  rw [hOp, Dm, By]
  simp only [he]
lemma Ka {n : ℕ} {Q : Set (Az n)} {τ : ℝ} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure Q)) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ∞ω} {p : P} {A : P → Al Q τ}
    {f : P → ↥(A8 Q hτ).toSubmodule} (hA : ContDiffAt ℝ r A p)
    (hf : ContDiffAt ℝ r f p) (hInv : (Ay hτ hD (A p)).IsInvertible) :
    ∃ u : P → Bb Q hτ, ContDiffAt ℝ r u p ∧
      ∀ᶠ q in 𝓝 p, Ay hτ hD (A q) (u q) = f q := by
  let L (q : P) := Ay hτ hD (A q)
  refine ⟨fun q => (L q).inverse (f q), N3 hτ hD hA hf hInv, ?_⟩
  have : CompleteSpace ↥(Ax Q hτ).toSubmodule := by
    change CompleteSpace ↥(Ax Q hτ)
    infer_instance
  have : CompleteSpace (Bb Q hτ) := inferInstance
  have hL : ContinuousAt L p := (E5 hτ hD hA).continuousAt
  filter_upwards [I7 hL hInv] with q hq
  exact hq.self_apply_inverse (f q)
end OMA.Av
end Hw
section N9
noncomputable section
open Set As Ad Ac
open scoped ContDiff NNReal BoundedContinuousFunction
namespace OMA.Av
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def Cz {a b : ℝ} (hab : a < b) (u₀ : Ap 2 α E F) :
    Ac α E F hab := by
  let v_bcf : Bc (E := E) a b →ᵇ F :=
    (BoundedContinuousFunction.ofNormedAddCommGroup (u₀ : E → F) u₀.contDiff.continuous
      ‖u₀.iteratedFDeriv 0‖ u₀.Gj).compContinuous
      ⟨fun p : Bc (E := E) a b ↦ (p : Ad E).space,
        D5.continuous⟩
  let vx_bcf : Bc (E := E) a b →ᵇ (E →L[ℝ] F) :=
    (BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ u₀)
      (u₀.contDiff.continuous_fderiv (by decide))
      ‖u₀.iteratedFDeriv 1‖ u₀.Gk).compContinuous
      ⟨fun p : Bc (E := E) a b ↦ (p : Ad E).space,
        D5.continuous⟩
  let vxx_bcf : E →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (fderiv ℝ u₀))
      (u₀.N4.continuous_fderiv one_ne_zero)
      ‖u₀.iteratedFDeriv 2‖ u₀.Dd
  have hvxx_mem : MemHolder α (vxx_bcf : E → (E →L[ℝ] E →L[ℝ] F)) :=
    u₀.G4.memHolder
  let vxx_space : Aa α E (E →L[ℝ] E →L[ℝ] F) :=
    Aa.Ar vxx_bcf hvxx_mem
  let vxx_h : Aa α (Bc (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
    Aa.B7 _ D5 vxx_space
  refine Ac.mk v_bcf vx_bcf vxx_h 0 ?_ ?_ ?_
  · intro t x
    have hv_eq : (fun y ↦ v_bcf (Ai y t)) = (u₀ : E → F) := by
      funext y; simp [v_bcf]
    have hvx_eq : vx_bcf (Ai x t) = fderiv ℝ u₀ x := by simp [vx_bcf]
    rw [hv_eq, hvx_eq]
    exact (u₀.contDiff.differentiable (by decide) x).hasFDerivAt
  · intro t x
    have hvx_eq : (fun y ↦ vx_bcf (Ai y t)) = fderiv ℝ u₀ := by
      funext y; simp [vx_bcf]
    have hvxx_eq : vxx_h (Ai x t) = fderiv ℝ (fderiv ℝ u₀) x := by
      dsimp only [vxx_h, vxx_space]
      rw [Aa.E4, C3]
      exact Aa.Br _ _ x
    rw [hvx_eq, hvxx_eq]
    exact (u₀.N4.differentiable one_ne_zero x).hasFDerivAt
  · intro x t
    simpa [Bo, v_bcf] using
      hasDerivWithinAt_const (x := (t : ℝ)) (s := Icc a b) (c := u₀ x)
set_option maxHeartbeats 1000000 in
lemma Q6 {a b : ℝ} (hab : a < b) (u₀ : Ap 2 α E F) :
    ‖Cz hab u₀‖ ≤ 1 * ‖u₀‖ := by
  rw [one_mul]
  have h0 : ‖Cm (Cz hab u₀)‖ ≤ ‖u₀.iteratedFDeriv 0‖ := by
    refine (BoundedContinuousFunction.norm_le (f := Cm (Cz hab u₀))
      (norm_nonneg (u₀.iteratedFDeriv 0))).mpr fun p => ?_
    change ‖u₀ p.1.space‖ ≤ _
    exact u₀.Gj p.1.space
  have h1 : ‖Ak (Cz hab u₀)‖ ≤ ‖u₀.iteratedFDeriv 1‖ := by
    refine (BoundedContinuousFunction.norm_le (f := Ak (Cz hab u₀))
      (norm_nonneg (u₀.iteratedFDeriv 1))).mpr fun p => ?_
    change ‖fderiv ℝ u₀ p.1.space‖ ≤ _
    exact u₀.Gk p.1.space
  have h2 : ‖Ae (Cz hab u₀)‖ ≤
      ‖u₀.iteratedFDeriv 2‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 u₀) := by
    dsimp only [Cz]; rw [Fk]
    let vxx_bcf : E →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (fderiv ℝ u₀))
        (u₀.N4.continuous_fderiv one_ne_zero)
        ‖u₀.iteratedFDeriv 2‖ u₀.Dd
    have hvxx_mem : MemHolder α (vxx_bcf : E → (E →L[ℝ] E →L[ℝ] F)) :=
      u₀.G4.memHolder
    have hcomp := (Aa.B7 (α := α) (Y := E →L[ℝ] E →L[ℝ] F)
      _ (D5 (E := E) (a := a) (b := b))).le_of_opNorm_le
        (Aa.Oz D5)
      (Aa.Ar vxx_bcf hvxx_mem)
    refine hcomp.trans ?_
    rw [one_mul]
    have hvxx_eq : ∀ x : E,
        (Aa.Ar vxx_bcf hvxx_mem :
          Aa α E (E →L[ℝ] E →L[ℝ] F)) x = fderiv ℝ (fderiv ℝ u₀) x := by
      intro x
      rw [Aa.Br]
      rfl
    exact Aa.B3 (norm_nonneg (u₀.iteratedFDeriv 2))
      (fun x ↦ by rw [hvxx_eq x]; exact u₀.Dd x)
      (fun x y ↦ by rw [hvxx_eq x, hvxx_eq y]; exact u₀.G4 x y)
  have h3 : ‖A0 (Cz hab u₀)‖ = 0 := by
    dsimp only [Cz]; rw [No, norm_zero]
  rw [norm_eq, h3, add_zero, u₀.norm_eq, Fin.sum_univ_three]
  linarith only [h0, h1, h2]
def Gu {a b : ℝ} (hab : a < b) :
    Ap 2 α E F →L[ℝ] Ac α E F hab :=
  LinearMap.mkContinuous
    { toFun := Cz hab
      map_add' u v := by apply Ac.ext; intro p; simp [Cz]
      map_smul' c u := by apply Ac.ext; intro p; simp [Cz] }
    1 (Q6 hab)
lemma Lj {a b : ℝ} (hab : a < b) (u₀ : Ap 2 α E F) :
    Gu hab u₀ = Cz hab u₀ := rfl
@[simp]
lemma S1 {a b : ℝ} (hab : a < b) (u₀ : Ap 2 α E F)
    (p : Bc (E := E) a b) :
    Gu hab u₀ p = u₀ (p : Ad E).space := by
  rw [Lj]; simp [Cz]
@[simp]
lemma Sh {a b : ℝ} (hab : a < b) (u₀ : Ap 2 α E F) :
    A0 (Gu hab u₀) = 0 := by
  rw [Lj]; simp [Cz]
def L0 {a b c d : ℝ} {hab : a < b} (hcd : c < d) (t : Icc a b) :
    Ac α E F hab →L[ℝ] Ac α E F hcd :=
  (Gu hcd).comp (In t)
lemma Ov {a b c d : ℝ} {hab : a < b} (hcd : c < d) (t : Icc a b)
    (u : Ac α E F hab) (p : Bc (E := E) c d) :
    L0 hcd t u p = u (Ai p.1.space t) := by
  simp [L0, Rl]
end OMA.Av
end
end N9
section Px
open Set As As.PDE Ad Ac
open Km.Analysis.PDE.Ce
open scoped ContDiff NNReal
namespace OMA.Av
abbrev Ed (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :=
  Ac (1 / 2 : ℝ≥0) (Az n) ℝ hτ
abbrev Tg {n : ℕ} (Q : Set (Az n)) (τ : ℝ) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Aa (1 / 2 : ℝ≥0) (Bf Q τ) Y
variable {n : ℕ} {Q : Set (Az n)} {τ σ : ℝ}
def Dc (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :
    ClosedSubmodule ℝ (Ed n hτ) :=
  ⨅ p : Bf Q τ, (⊥ : ClosedSubmodule ℝ ℝ).comap
    ((BoundedContinuousFunction.evalCLM ℝ p.1).comp Cm)
lemma Ie {hτ : 0 < τ} {u : Ed n hτ} :
    u ∈ Dc Q hτ ↔ ∀ p : Bf Q τ, u p.1 = 0 := by
  simp [Dc]
abbrev Bp (Q : Set (Az n)) {τ : ℝ} (hτ : 0 < τ) :=
  Ed n hτ ⧸ (Dc Q hτ).toSubmodule
instance (Q : Set (Az n)) (hτ : 0 < τ) :
    IsClosed ((Dc Q hτ).toSubmodule : Set (Ed n hτ)) :=
  (Dc Q hτ).isClosed
def Em (hτ : 0 < τ) : Bb Q hτ →L[ℝ] Bp Q hτ :=
  (B4 Q hτ).toSubmodule.liftQL
    ((Dc Q hτ).toSubmodule.mkQL.comp (Ax Q hτ).toSubmodule.subtypeL) (by
      intro v hv
      change Submodule.Quotient.mk (v : Ed n hτ) = (0 : Bp Q hτ)
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply Ie.mpr
      intro p
      rw [← A3 p.1]
      exact (I3.mp hv) _ p.2 _)
lemma Ii (hτ : 0 < τ)
    (v : ↥(Ax Q hτ).toSubmodule) :
    Em hτ (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (v : Ed n hτ) : Bp Q hτ) :=
  rfl
def O3 (hτ : 0 < τ) (hσ : 0 < σ) (t : Icc (0 : ℝ) τ) :
    Bp Q hτ →L[ℝ] Bp Q hσ :=
  (Dc Q hτ).toSubmodule.liftQL
    ((Dc Q hσ).toSubmodule.mkQL.comp (L0 hσ t)) (by
      intro v hv
      change Submodule.Quotient.mk (L0 hσ t v) = (0 : Bp Q hσ)
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply Ie.mpr
      intro p
      let q : Bf Q τ :=
        ⟨Ai p.1.1.space t, by simpa only [C3] using p.2⟩
      exact (Ov hσ t v p.1).trans ((Ie.mp hv) q))
lemma P8 (hτ : 0 < τ) (hσ : 0 < σ) (t : Icc (0 : ℝ) τ)
    (v : Ed n hτ) :
    O3 (Q := Q) hτ hσ t (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (L0 hσ t v) : Bp Q hσ) :=
  rfl
lemma Le {hτ : 0 < τ} (hD : UniqueDiffOn ℝ (closure Q))
    {v : Ed n hτ} (hv : v ∈ Dc Q hτ) (p : Bf Q τ) :
    v p.1 = 0 ∧ Ak v p.1 = 0 ∧ Ae v p.1 = 0 ∧
      A0 v p.1 = 0 := by
  have hz (x : Az n) (hx : x ∈ closure Q) (t : Icc (0 : ℝ) τ) :
      v (Ai x t) = 0 :=
    (Ie.mp hv) ⟨Ai x t, by simpa only [C3] using hx⟩
  let t := Bg p.1
  let x := p.1.1.space
  have hx : x ∈ closure Q := p.2
  have hd (y : Az n) (hy : y ∈ closure Q) : Ak v (Ai y t) = 0 := by
    have H := (v.C0 t y).hasFDerivWithinAt (s := closure Q)
    have H₀ := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) y (closure Q)).congr'
      (fun z hz' => hz z hz' t) hy
    exact (H.fderivWithin (hD y hy)).symm.trans (H₀.fderivWithin (hD y hy))
  have hdd : Ae v (Ai x t) = 0 := by
    have H := (v.Bw t x).hasFDerivWithinAt (s := closure Q)
    have H₀ := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : Az n →L[ℝ] ℝ) x (closure Q)).congr' hd hx
    exact (H.fderivWithin (hD x hx)).symm.trans (H₀.fderivWithin (hD x hx))
  have hval := hz x hx t
  have hgrad := hd x hx
  have htime := Ci hτ v (hz x hx) t
  dsimp only [x, t] at hval hgrad hdd htime
  rw [← A3 p.1]
  exact ⟨hval, hgrad, hdd, htime⟩
def Nn (hτ : 0 < τ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Ed n hτ →L[ℝ] Aa (1 / 2 : ℝ≥0) (Bc (E := Az n) 0 τ) Y)
    (hL : ∀ v ∈ Dc Q hτ, ∀ p : Bf Q τ, L v p.1 = 0) :
    Bp Q hτ →L[ℝ] Tg Q τ Y :=
  let res : Aa (1 / 2 : ℝ≥0) (Bc (E := Az n) 0 τ) Y →L[ℝ] Tg Q τ Y :=
    Aa.B7 Subtype.val (LipschitzWith.of_edist_le fun _ _ => by simp [Subtype.edist_eq])
  (Dc Q hτ).toSubmodule.liftQL (res.comp L) (by
    intro v hv
    apply Aa.ext
    intro p
    exact (hL v hv p).trans (Aa.zero_apply p).symm)
def Bk (hτ : 0 < τ) : Bp Q hτ →L[ℝ] Tg Q τ ℝ :=
  Nn hτ (Fz (by norm_num)) fun v hv p => by
    rw [Gd]
    exact (Ie.mp hv) p
def Ho (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Bp Q hτ →L[ℝ] Tg Q τ (Az n →L[ℝ] ℝ) :=
  Nn hτ (Ch (by norm_num)) fun _ hv p => by
    rw [Dp]
    exact (Le hD hv p).2.1
def Ih (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Bp Q hτ →L[ℝ] Tg Q τ (Az n →L[ℝ] Az n →L[ℝ] ℝ) :=
  Nn hτ Ae fun _ hv p => (Le hD hv p).2.2.1
def L9 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Bp Q hτ →L[ℝ] Tg Q τ ℝ :=
  Nn hτ A0 fun _ hv p => (Le hD hv p).2.2.2
lemma C2 (hτ : 0 < τ) (v : Ed n hτ) (p : Bf Q τ) :
    Bk hτ (Submodule.Quotient.mk v) p = v p.1 := by
  change Fz (by norm_num) v p.1 = v p.1
  exact Gd _ v p.1
lemma J5 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (v : Ed n hτ) (p : Bf Q τ) :
    Ho hτ hD (Submodule.Quotient.mk v) p = Ak v p.1 := by
  change Ch (by norm_num) v p.1 = Ak v p.1
  exact Dp _ v p.1
lemma Kx (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (v : Ed n hτ) (p : Bf Q τ) :
    Ih hτ hD (Submodule.Quotient.mk v) p = Ae v p.1 :=
  rfl
lemma Iw (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (v : Ed n hτ) (p : Bf Q τ) :
    L9 hτ hD (Submodule.Quotient.mk v) p = A0 v p.1 :=
  rfl
lemma L8 (hτ : 0 < τ) (u : Bb Q hτ) (p : Bf Q τ)
    (hp : (Bg p.1 : ℝ) = 0 ∨ p.1.1.space ∈ frontier Q) :
    Bk hτ (Em hτ u) p = 0 := by
  obtain ⟨v, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective u
  rw [Submodule.mkQ_apply, Ii, C2]
  obtain ⟨hini, hlat⟩ := Fa.mp v.2
  rcases hp with ht | hx
  · have ht' : Bg p.1 = ⟨0, left_mem_Icc.mpr hτ.le⟩ := Subtype.ext ht
    rw [← A3 p.1, ht']
    exact hini _
  · rw [← A3 p.1]
    exact hlat _ hx _
end OMA.Av
end Px
section N0
open Set Filter Function As As.PDE Ad Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
variable {n : ℕ} {Q : Set (Az n)} {τ : ℝ}
def O2 (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (i : Fin n) : Bp Q hτ →L[ℝ] QH Q τ :=
  (Aa.Ok (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))).comp
    (Ho hτ hD)
def Pj (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (i j : Fin n) : Bp Q hτ →L[ℝ] QH Q τ :=
  (Aa.Ok ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
    (ContinuousLinearMap.apply ℝ (Az n →L[ℝ] ℝ) (EuclideanSpace.single i 1)))).comp
    (Ih hτ hD)
def Gb {hτ : 0 < τ}
    (D : Bp Q hτ →L[ℝ] QH Q τ) :
    QH Q τ →L[ℝ] Bp Q hτ →L[ℝ] QH Q τ :=
  ((ContinuousLinearMap.mul ℝ ℝ).Bj.precompR (Bp Q hτ)).flip D
lemma Pu {hτ : 0 < τ}
    (D : Bp Q hτ →L[ℝ] QH Q τ) (f : QH Q τ) (u : Bp Q hτ) (p : Bf Q τ) :
    Gb D f u p = f p * D u p := by
  simp [Gb]
def Th (i j : Fin n) : Al Q τ →L[ℝ] QH Q τ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => QH Q τ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → QH Q τ) i).comp
      (ContinuousLinearMap.fst ℝ _ _))
def Ti (i : Fin n) : Al Q τ →L[ℝ] QH Q τ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => QH Q τ) i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def Tj : Al Q τ →L[ℝ] QH Q τ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def Cg (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q)) :
    Al Q τ →L[ℝ] Bp Q hτ →L[ℝ] QH Q τ :=
  -((∑ i : Fin n, ∑ j : Fin n, (Gb (Pj hτ hD i j)).comp (Th i j)) +
    (∑ i : Fin n, (Gb (O2 hτ hD i)).comp (Ti i)) +
    (Gb (Bk hτ)).comp Tj)
lemma Jp (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) (u : Bp Q hτ) (p : Bf Q τ) :
    Cg hτ hD A u p =
      -((∑ i : Fin n, ∑ j : Fin n, A.1 i j p *
        Ih hτ hD u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, A.2.1 i p * Ho hτ hD u p (EuclideanSpace.single i 1)) +
        A.2.2 p * Bk hτ u p) := by
  simp only [Cg, _root_.neg_apply, _root_.add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, Th, Ti, Tj, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Aa.neg_apply,
    Aa.add_apply, Aa.sum_apply, Pu, Pj, O2,
    Aa.Qj, ContinuousLinearMap.apply_apply]
def Au (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) : Bp Q hτ →L[ℝ] QH Q τ :=
  L9 hτ hD + Cg hτ hD A
lemma Lm (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {r : ℕ∞ω} {p : P}
    {A : P → Al Q τ} (hA : ContDiffAt ℝ r A p) :
    ContDiffAt ℝ r (fun q => Au hτ hD (A q)) p := by
  letI : NormedAddCommGroup (Bp Q hτ) := inferInstance
  letI : NormedSpace ℝ (Bp Q hτ) := inferInstance
  letI : NormedAddCommGroup (Bp Q hτ →L[ℝ] QH Q τ) := inferInstance
  letI : NormedSpace ℝ (Bp Q hτ →L[ℝ] QH Q τ) := inferInstance
  exact contDiffAt_const.add ((Cg hτ hD).contDiff.contDiffAt.comp p hA)
lemma Et (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure Q))
    (A : Al Q τ) (v : Ed n hτ) (p : Bf Q τ) :
    Au hτ hD A (Submodule.Quotient.mk v) p =
      A0 v p.1 -
      ((∑ i : Fin n, ∑ j : Fin n, A.1 i j p *
        Ae v p.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin n, A.2.1 i p * Ak v p.1 (EuclideanSpace.single i 1)) +
        A.2.2 p * v p.1) := by
  simp only [Au, _root_.add_apply, Aa.add_apply, Jp,
    C2, J5, Kx, Iw,
    sub_eq_add_neg]
set_option maxHeartbeats 600000 in
lemma Lf (hτ : 0 < τ) (hQ : Q.Nonempty)
    (hD : UniqueDiffOn ℝ (closure Q)) (A : Al Q τ) (v : Bb Q hτ) :
    Au hτ hD A (Em hτ v) =
      (Ay hτ hD A v : QH Q τ) := by
  obtain ⟨u, rfl⟩ := (B4 Q hτ).toSubmodule.mkQ_surjective v
  apply Aa.ext
  intro p
  simp only [Submodule.mkQ_apply, Ii, Et,
    J9 hτ hQ hD]
end OMA.Av
end N0
section Jv
open Set Filter Function As As.PDE Ad Ac
open Km.Analysis.PDE.Ce
open scoped ContDiff NNReal Topology
namespace OMA.Av
variable {n : ℕ} {Q : Set (Az n)} {τ σ : ℝ}
set_option maxHeartbeats 800000 in
lemma G3 (hτ : 0 < τ) (hQ : Q.Nonempty)
    (hD : UniqueDiffOn ℝ (closure Q)) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ℕ) {p : P} {A : P → Al Q τ} {g : P → QH Q τ}
    {initial : P → Bp Q hτ}
    (hA : ContDiffAt ℝ (m : ℕ∞ω) A p) (hg : ContDiffAt ℝ (m : ℕ∞ω) g p)
    (hi : ContDiffAt ℝ (m : ℕ∞ω) initial p)
    (hInv : (Ay hτ hD (A p)).IsInvertible)
    (hcorner : ∀ᶠ q in 𝓝 p,
      g q - Au hτ hD (A q) (initial q) ∈ A8 Q hτ) :
    ∃ v : P → Bp Q hτ, ContDiffAt ℝ (m : ℕ∞ω) v p ∧
      ∀ᶠ q in 𝓝 p, Au hτ hD (A q) (v q) = g q ∧
        ∃ w : Bb Q hτ, v q = initial q + Em hτ w := by
  classical
  let residual (q : P) := g q - Au hτ hD (A q) (initial q)
  let f (q : P) : ↥(A8 Q hτ).toSubmodule :=
    if h : residual q ∈ A8 Q hτ then ⟨residual q, h⟩ else 0
  have hr : ContDiffAt ℝ (m : ℕ∞ω) residual p :=
    hg.sub ((Lm hτ hD hA).clm_apply hi)
  have hfEq : (fun q => (f q : QH Q τ)) =ᶠ[𝓝 p] residual := by
    filter_upwards [hcorner] with q hq
    exact congrArg Subtype.val (dif_pos hq)
  have hf : ContDiffAt ℝ (m : ℕ∞ω) f p :=
    Om (A8 Q hτ).isClosed m (hr.congr_of_eventuallyEq hfEq)
  obtain ⟨w, hw, hwe⟩ := Ka hτ hD hA hf hInv
  refine ⟨fun q => initial q + Em hτ (w q),
    hi.add ((Em hτ).contDiff.contDiffAt.comp p hw), ?_⟩
  filter_upwards [hwe, hfEq] with q hq hfq
  refine ⟨?_, w q, rfl⟩
  rw [map_add, Lf hτ hQ hD, hq, hfq]
  change Au hτ hD (A q) (initial q) +
    (g q - Au hτ hD (A q) (initial q)) = g q
  abel
abbrev Jn (x : closure Q) (t : Icc (0 : ℝ) τ) : Bf Q τ :=
  ⟨Ai x.1 t, by simpa only [C3] using x.2⟩
end OMA.Av
end Jv
section N1
open Set As As.PDE Ad Ac
open scoped NNReal ContDiff Topology
namespace OMA.Av
variable {n : ℕ} {Q : Set (Az n)} {τ σ : ℝ}
lemma Q9 (hτ : 0 < τ) (hσ : 0 < σ) (t : Icc (0 : ℝ) τ)
    (u : Bp Q hτ) (p : Bf Q σ) :
    Bk hσ (O3 hτ hσ t u) p =
      Bk hτ u (Jn ⟨p.1.1.space, p.2⟩ t) := by
  obtain ⟨j, rfl⟩ := (Dc Q hτ).toSubmodule.mkQ_surjective u
  rw [Submodule.mkQ_apply, P8, C2, C2]
  exact Ov hσ t j p.1
end OMA.Av
end N1
section M6
open Set Filter Function As As.PDE Ad Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {a b τ : ℝ}
abbrev Cv (U : Set (U2 n)) : Set (Az n) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' U
lemma Mr (hab : a < b) (U : Set (U2 n))
    (A : U4 n) (F : U3 n)
    (u : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hP : ∀ x ∈ closure U, ∀ t : Icc a b,
      let p := Ai ((EuclideanSpace.equiv (Fin n) ℝ).symm x) t
      A0 u p -
        ((∑ i, ∑ j, A.a i j (x, t) * Ae u p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) -
        (∑ i, A.b i (x, t) * Ak u p (EuclideanSpace.single i 1)) - A.c (x, t) * u p) =
        F (x, t)) :
    ∃ w : Am n, w.Regular U a b ∧
      (∀ z ∈ closure U ×ˢ Icc a b, w.time z + w.spatial A z = F z) ∧
      ∀ (x : U2 n) (t : Icc a b),
        w.value (x, t) = u (Ai ((EuclideanSpace.equiv (Fin n) ℝ).symm x) t) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let v := E3 (1 / 2 : ℝ≥0) ℝ hab e u
  let w := Am.Ll hab v
  have he (i : Fin n) : e (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  have hval (x : U2 n) (t : Icc a b) : w.value (x, t) = u (Ai (e x) t) := by
    change At hab.le v x t = _
    simp [v, Be]
  have hgrad (x : U2 n) (t : Icc a b) (i : Fin n) :
      w.gradient (x, t) (Pi.single i 1) = Ak u (Ai (e x) t) (EuclideanSpace.single i 1) := by
    change At hab.le (Ak v) x t (Pi.single i 1) = _
    simp [v, Be, he]
  have hhess (x : U2 n) (t : Icc a b) (j i : Fin n) :
      w.hessian (x, t) (Pi.single j 1) (Pi.single i 1) =
        Ae u (Ai (e x) t) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    change At hab.le (Ae v) x t (Pi.single j 1) (Pi.single i 1) = _
    simp [v, Be, he]
  have htime (x : U2 n) (t : Icc a b) : w.time (x, t) = A0 u (Ai (e x) t) := by
    change At hab.le (A0 v) x t = _
    simp [v, Be]
  refine ⟨w, Am.L6 hab v U, ?_, hval⟩
  intro z hz
  let t : Icc a b := ⟨z.2, hz.2⟩
  change w.time (z.1, t) + w.spatial A (z.1, t) = F (z.1, t)
  simp only [Am.spatial, hval, hgrad, hhess, htime]
  have H := hP z.1 hz.1 t
  dsimp [e] at H ⊢
  linarith only [H]
lemma Hl {U : Set (U2 n)} (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Cv U)))
    (A : U4 n) (F : U3 n) (hsym : ∀ i j, A.a i j = A.a j i)
    (B : Al (Cv U) τ)
    (d : Bp (Cv U) hτ) (f : QH (Cv U) τ)
    (hB : ∀ z : Bf (Cv U) τ,
      (∀ i j, B.1 i j z = A.a i j (An z)) ∧
      (∀ i, B.2.1 i z = -A.b i (An z)) ∧ B.2.2 z = -A.c (An z))
    (hf : ∀ z : Bf (Cv U) τ, f z = F (An z))
    (heq : Au hτ hD B d = f) :
    ∃ w : Am n, w.Regular U 0 τ ∧
      (∀ z ∈ closure U ×ˢ Icc 0 τ, w.time z + w.spatial A z = F z) ∧
      ∀ z : Bf (Cv U) τ, w.value (An z) = Bk hτ d z := by
  let Q := Cv U
  obtain ⟨u, hu⟩ := (Dc Q hτ).toSubmodule.mkQ_surjective d
  change (Submodule.Quotient.mk u : Bp Q hτ) = d at hu
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hec : e ⁻¹' closure U = closure Q := e.preimage_closure U
  have hmapc (x : U2 n) (hx : x ∈ closure U) : e.symm x ∈ closure Q := by
    rwa [← hec, mem_preimage, e.apply_symm_apply]
  have hP (x : U2 n) (hx : x ∈ closure U) (t : Icc (0 : ℝ) τ) :
      let p := Ai (e.symm x) t
      A0 u p -
        ((∑ i, ∑ j, A.a i j (x, t) * Ae u p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) -
        (∑ i, A.b i (x, t) * Ak u p (EuclideanSpace.single i 1)) -
        A.c (x, t) * u p) = F (x, t) := by
    dsimp only
    let p := Ai (e.symm x) t
    let z : Bf Q τ := ⟨p, by simpa only [p, C3] using hmapc x hx⟩
    have hz : An z = (x, (t : ℝ)) := by
      change (e (e.symm x), (t : ℝ)) = (x, (t : ℝ))
      rw [e.apply_symm_apply]
    have h := Et hτ hD B u z
    rw [hu, heq, hf, hz] at h
    obtain ⟨ha, hb, hc⟩ := hB z
    rw [hz] at ha hb hc
    have hswap :
        (∑ i, ∑ j, A.a i j (x, t) * Ae u p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        ∑ i, ∑ j, A.a i j (x, t) * Ae u p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]
    change F (x, t) = _ at h
    simp only [ha, hb, hc, neg_mul, Finset.sum_neg_distrib] at h
    rw [show z.1 = p from rfl, hswap] at h
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact h.symm
  obtain ⟨w, hreg, hPde, hwval⟩ := Mr hτ U A F u hP
  refine ⟨w, hreg, hPde, fun z => ?_⟩
  have hvalue := C2 hτ u z
  rw [hu] at hvalue
  change w.value (e z.1.1.space, (Bg z.1 : ℝ)) = _
  rw [hwval, show (EuclideanSpace.equiv (Fin n) ℝ).symm (e z.1.1.space) = z.1.1.space from
    e.symm_apply_apply _, A3]
  exact hvalue.symm
end OMA.Av
end M6
section Kk
open Set Filter Function As As.PDE Ad Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
def K1 {n : ℕ} {U : Set (U2 n)} {τ : ℝ}
    (x : closure U) (t : Icc (0 : ℝ) τ) : Bf (Aj U) τ :=
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  ⟨Ai (e.symm x.1) t, by
    change e.symm x.1 ∈ closure (e ⁻¹' U)
    rw [← e.preimage_closure, mem_preimage, e.apply_symm_apply]
    exact x.2⟩
lemma Jo {n : ℕ} {U : Set (U2 n)} {τ : ℝ}
    (x : closure U) (t : Icc (0 : ℝ) τ) :
    An (K1 x t) = (x.1, t.1) := by
  change ((EuclideanSpace.equiv (Fin n) ℝ) ((EuclideanSpace.equiv (Fin n) ℝ).symm x.1), t.1) =
    (x.1, t.1)
  rw [ContinuousLinearEquiv.apply_symm_apply]
lemma Qt {n : ℕ} {U : Set (U2 n)} {τ : ℝ}
    {x : U2 n} (hx : x ∈ frontier U) (t : Icc (0 : ℝ) τ) :
    (K1 (⟨x, frontier_subset_closure hx⟩ : closure U) t).1.1.space ∈
      frontier (Aj U) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  change e.symm x ∈ frontier (e ⁻¹' U)
  rwa [← e.preimage_frontier, mem_preimage, e.apply_symm_apply]
variable {n : ℕ} {U : Set (U2 n)} {τ : ℝ}
set_option maxHeartbeats 800000 in
lemma Hi
    (hτ : 0 < τ) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hQ : (Aj U).Nonempty) (hD : UniqueDiffOn ℝ (closure (Aj U)))
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (m : ℕ) {p : P}
    {B : P → Al (Aj U) τ}
    {f : P → QH (Aj U) τ} {initial : P → Bp (Aj U) hτ}
    {A : P → U4 n} {F u : P → U3 n}
    (hBc : ContDiffAt ℝ (m : ℕ∞ω) B p) (hfc : ContDiffAt ℝ (m : ℕ∞ω) f p)
    (hinitc : ContDiffAt ℝ (m : ℕ∞ω) initial p)
    (hInv : (Ay hτ hD (B p)).IsInvertible)
    (hcorner : ∀ᶠ q in 𝓝 p,
      f q - Au hτ hD (B q) (initial q) ∈ A8 (Aj U) hτ)
    (hdata : ∀ᶠ q in 𝓝 p,
      (∀ i j, (A q).a i j = (A q).a j i) ∧
      U6 (A q) (closure U ×ˢ Icc 0 τ) ∧
      ContinuousOn (A q).c (closure U ×ˢ Icc 0 τ) ∧
      (∀ z : Bf (Aj U) τ,
        (∀ i j, (B q).1 i j z = (A q).a i j (An z)) ∧
        (∀ i, (B q).2.1 i z = -(A q).b i (An z)) ∧ (B q).2.2 z = -(A q).c (An z)) ∧
      (∀ z : Bf (Aj U) τ, f q z = F q (An z)))
    (hsol : ∀ᶠ q in 𝓝 p,
      ContinuousOn (u q) (closure U ×ˢ Icc 0 τ) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ, ContDiffAt ℝ 2 (fun y => u q (y, t)) x) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ (fun r => u q (x, r)) t) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ,
        deriv (fun r => u q (x, r)) t + Ao (A q) t (fun y => u q (y, t)) x =
          F q (x, t)) ∧
      ∀ z : Bf (Aj U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Aj U) →
        Bk hτ (initial q) z = u q (An z)) :
    ∃ v : P → Bp (Aj U) hτ, ContDiffAt ℝ (m : ℕ∞ω) v p ∧
      ∀ᶠ q in 𝓝 p, Au hτ hD (B q) (v q) = f q ∧
        ∀ z : Bf (Aj U) τ, Bk hτ (v q) z = u q (An z) := by
  obtain ⟨v, hvc, hve⟩ :=
    G3 hτ hQ hD m hBc hfc hinitc hInv hcorner
  refine ⟨v, hvc, ?_⟩
  filter_upwards [hdata, hsol, hve] with q hdataq hsolq hveq
  obtain ⟨hsym, hpar, hc, hB, hf⟩ := hdataq
  obtain ⟨hcont, hcd, hdiff, hpde, htrace⟩ := hsolq
  obtain ⟨he, w, hw⟩ := hveq
  obtain ⟨k, hk, hkpde, hkval⟩ :=
    Hl hτ hD (A q) (F q) hsym (B q) (v q) (f q) hB hf he
  have hmatch (z : Bf (Aj U) τ)
      (hz : (Bg z.1 : ℝ) = 0 ∨ z.1.1.space ∈ frontier (Aj U)) :
      k.value (An z) = u q (An z) := by
    rw [hkval, hw, map_add, Aa.add_apply, L8 hτ w z hz, add_zero]
    exact htrace z hz
  have hlat (x : U2 n) (hx : x ∈ frontier U) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      k.value (x, t) = u q (x, t) := by
    let z := K1 (⟨x, frontier_subset_closure hx⟩ : closure U) ⟨t, ht⟩
    exact (Jo _ _).subst (motive := fun p => k.value p = u q p)
      (hmatch z (Or.inr (Qt hx ⟨t, ht⟩)))
  have hini (x : U2 n) (hx : x ∈ U) : k.value (x, 0) = u q (x, 0) := by
    let z := K1 (⟨x, subset_closure hx⟩ : closure U) ⟨0, left_mem_Icc.mpr hτ.le⟩
    exact (Jo _ _).subst (motive := fun p => k.value p = u q p)
      (hmatch z (Or.inl rfl))
  have hu := hk.Qw hU hUb hτ hpar hc hkpde hcont hcd hdiff hpde hlat hini
  exact ⟨he, fun z => (hkval z).symm.trans (hu (C5 z))⟩
end OMA.Av
end Kk
section J7
open Set Filter Function As As.PDE Ad Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {τ a b : ℝ}
def G1 (x : closure U) (t : Icc (0 : ℝ) τ) :
    Bf (Aj U) τ :=
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  ⟨Ai (e.symm x.1) t, by
    change e.symm x.1 ∈ closure (e ⁻¹' U)
    rw [← e.preimage_closure, mem_preimage, e.apply_symm_apply]
    exact x.2⟩
lemma D6 (x : closure U) (t : Icc (0 : ℝ) τ) :
    An (G1 x t) = (x.1, (t : ℝ)) := by
  change ((EuclideanSpace.equiv (Fin n) ℝ) ((EuclideanSpace.equiv (Fin n) ℝ).symm x.1), t.1) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
lemma P7 (p : Bf (Aj U) τ) :
    G1 (⟨(An p).1, (C5 p).1⟩ : closure U) (Bg p.1) = p := by
  apply Subtype.ext
  let e := EuclideanSpace.equiv (Fin n) ℝ
  change Ai (e.symm (e p.1.1.space)) (Bg p.1) = p.1
  rw [e.symm_apply_apply, A3]
lemma Dg (p : Bf (Aj U) τ) :
    (An p).1 ∈ frontier U ↔ p.1.1.space ∈ frontier (Aj U) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  change p.1.1.space ∈ e ⁻¹' frontier U ↔ p.1.1.space ∈ frontier (e ⁻¹' U)
  rw [e.preimage_frontier]
set_option maxHeartbeats 1000000 in
lemma Fh (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Aj U)))
    (d : Bp (Aj U) hτ) :
    ∃ w : Am n, (∀ V, w.Regular V 0 τ) ∧
      ∀ z : Bf (Aj U) τ,
        w.value (An z) = Bk hτ d z ∧
        w.time (An z) = L9 hτ hD d z ∧
        (∀ i, w.gradient (An z) (Pi.single i 1) =
          Ho hτ hD d z (EuclideanSpace.single i 1)) ∧
        (∀ i j, w.hessian (An z) (Pi.single i 1) (Pi.single j 1) =
          Ih hτ hD d z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  obtain ⟨u, rfl⟩ := (Dc (Aj U) hτ).toSubmodule.mkQ_surjective d
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let L := e.symm.toContinuousLinearMap
  let v := E3 (1 / 2 : ℝ≥0) ℝ hτ L u
  let w := Am.Ll hτ v
  refine ⟨w, Am.L6 hτ v, ?_⟩
  intro z
  rw [Submodule.mkQ_apply, C2, Iw,
    J5, Kx]
  let x := e z.1.1.space
  let t := Bg z.1
  have he (i : Fin n) : L (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  have hst : Ai (L x) t = z.1 := by
    change Ai (e.symm (e _)) t = _
    rw [e.symm_apply_apply, A3]
  refine ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩
  · change At hτ.le v x t = _
    simp only [A9, v, Ol, Be, hst]
  · change At hτ.le (A0 v) x t = _
    simp only [A9, v, Hp, Be, hst]
  · change At hτ.le (Ak v) x t (Pi.single i 1) = _
    simp only [A9, v, Fx, Be, hst,
      ContinuousLinearMap.comp_apply, he]
  · change At hτ.le (Ae v) x t (Pi.single i 1) (Pi.single j 1) = _
    rw [A9]
    dsimp only [v]
    rw [Ec, Be, hst]
    simp only [ContinuousLinearMap.bilinearComp_apply, he]
def Ba (B : Al (Aj U) τ)
    (A : U4 n) : Prop :=
  ∀ z : Bf (Aj U) τ,
    (∀ i j, B.1 i j z = A.a i j (An z)) ∧
    (∀ i, B.2.1 i z = -A.b i (An z)) ∧ B.2.2 z = -A.c (An z)
lemma Ba.unique {B C : Al (Aj U) τ}
    {A : U4 n} (hB : Ba B A) (hC : Ba C A) :
    B = C := by
  apply Prod.ext
  · funext i j
    apply Aa.ext
    intro z
    exact ((hB z).1 i j).trans ((hC z).1 i j).symm
  · apply Prod.ext
    · funext i
      apply Aa.ext
      intro z
      exact ((hB z).2.1 i).trans ((hC z).2.1 i).symm
    · apply Aa.ext
      intro z
      exact (hB z).2.2.trans (hC z).2.2.symm
lemma Do (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Aj U))) {A : U4 n}
    {B : Al (Aj U) τ}
    (hB : Ba B A) (d : Bp (Aj U) hτ)
    (w : Am n) (hwreg : w.Regular univ 0 τ)
    (hw : ∀ z : Bf (Aj U) τ,
      w.value (An z) = Bk hτ d z ∧
      (∀ i, w.gradient (An z) (Pi.single i 1) =
        Ho hτ hD d z (EuclideanSpace.single i 1)) ∧
      ∀ i j, w.hessian (An z) (Pi.single i 1) (Pi.single j 1) =
        Ih hτ hD d z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    ∀ z : Bf (Aj U) τ,
      Cg hτ hD B d z = w.spatial A (An z) := by
  intro z
  obtain ⟨hvalue, hgrad, hhess⟩ := hw z
  obtain ⟨ha, hb, hc⟩ := hB z
  have hs (i j : Fin n) : w.hessian (An z) (Pi.single i 1) (Pi.single j 1) =
      w.hessian (An z) (Pi.single j 1) (Pi.single i 1) :=
    hwreg.I2 isOpen_univ (by rw [closure_univ]; exact uniqueDiffOn_univ)
      ⟨by simp, (C5 z).2⟩ _ _
  have hswap :
      (∑ i, ∑ j, A.a i j (An z) * w.hessian (An z) (Pi.single i 1) (Pi.single j 1)) =
      ∑ i, ∑ j, A.a i j (An z) * w.hessian (An z) (Pi.single j 1) (Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hs i j)
  simp only [Jp, Am.spatial, ← hvalue, ← hgrad, ← hhess,
    ha, hb, hc, neg_mul, Finset.sum_neg_distrib, hswap]
  ring
end OMA.Av
end J7
section K5
open Set Filter Function As As.PDE Ad Ac
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
abbrev Ah {n : ℕ} (U : Set (U2 n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' U
abbrev A1 {n : ℕ} (U : Set (U2 n)) (a b : ℝ) := closure U ×ˢ Icc a b
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
def Cf (l : ℝ) (z : U2 n × ℝ) : U2 n × ℝ := (z.1, l + z.2)
def Bm (l : ℝ) (A : U4 n) : U4 n :=
  ⟨fun i j => A.a i j ∘ Cf l, fun i => A.b i ∘ Cf l, A.c ∘ Cf l⟩
lemma H0 (l : ℝ) : ContDiff ℝ ∞ (Cf (n := n) l) :=
  contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
lemma Cu (hl : a ≤ l) (hr : l + τ ≤ b) :
    MapsTo (Cf l) (A1 U 0 τ) (A1 U a b) :=
  fun _ hz => ⟨hz.1, hl.trans (le_add_of_nonneg_right hz.2.1),
    (add_le_add_right hz.2.2 l).trans hr⟩
lemma Am.Regular.E6 {u : Am n}
    (hu : u.Regular U a b) {A : U4 n}
    (ha : ∀ i j, ContinuousOn (A.a i j) (A1 U a b))
    (hb : ∀ i, ContinuousOn (A.b i) (A1 U a b))
    (hc : ContinuousOn A.c (A1 U a b)) :
    ContinuousOn (u.spatial A) (A1 U a b) := by
  have hd (i : Fin n) : ContinuousOn (fun z => u.gradient z (Pi.single i 1)) (A1 U a b) :=
    hu.gradient_holder.continuousOn.clm_apply continuousOn_const
  have hdd (j i : Fin n) :
      ContinuousOn (fun z => u.hessian z (Pi.single j 1) (Pi.single i 1)) (A1 U a b) :=
    (hu.hessian_holder.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ((continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (ha i j).mul (hdd j i)).neg.add
    (continuousOn_finsetSum _ fun i _ => (hb i).mul (hd i))).add
    (hc.mul hu.value_holder.continuousOn)
lemma Im
    (hU : IsOpen U) (D : P × U2 n ≃ₜ P × U2 n) (hD₁ : ∀ p x, (D (p, x)).1 = p)
    (hDU : ∀ p x, (D (p, x)).2 ∈ U ↔ x ∈ U)
    (hDinv : ContDiff ℝ ∞ (D.symm : P × U2 n → P × U2 n))
    (p : P) (A : U4 n) {v w : U2 n → ℝ}
    (hval : ∀ y ∈ U, w y = v ((D (p, y)).2))
    {x : U2 n} (hx : x ∈ U) (t : ℝ) (hw : ContDiffAt ℝ 2 w x) :
    Ao (Aw
      (fun q => (D q).2) (fun q => (D.symm q).2) A p) t w x =
      Ao A t v ((D (p, x)).2) := by
  let e := Fy D hD₁ p
  have hΨ : ContDiff ℝ ∞ (fun q : P × U2 n => (D.symm q).2) := contDiff_snd.comp hDinv
  have hleft : (D.symm (p, (D (p, x)).2)).2 = x := e.symm_apply_apply x
  have heq : (w ∘ e.symm) =ᶠ[𝓝 (e x)] v := by
    filter_upwards [hU.mem_nhds ((hDU p x).mpr hx)] with y hy
    have hmem : e.symm y ∈ U := (hDU p (e.symm y)).mp
      (show e (e.symm y) ∈ U by simpa only [e.apply_symm_apply] using hy)
    exact (hval _ hmem).trans (congrArg v (e.apply_symm_apply y))
  exact (Di (Φ := fun q => (D q).2) hΨ
    A p x t hw hleft).symm.trans (Jq heq)
set_option maxHeartbeats 800000 in
lemma Ij
    (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure (Ah U))) (hU : IsOpen U)
    (D : P × U2 n ≃ₜ P × U2 n) (hD₁ : ∀ p x, (D (p, x)).1 = p)
    (hDU : ∀ p x, (D (p, x)).2 ∈ U ↔ x ∈ U)
    (hDinv : ContDiff ℝ ∞ (D.symm : P × U2 n → P × U2 n))
    (p : P) (A : U4 n) {u : Am n} (hu : u.Regular U a b)
    (t : Icc (0 : ℝ) τ) (ht : l + t ∈ Icc a b)
    (B : Al (Ah U) τ) (d : Bp (Ah U) hτ)
    (hB : Ba B (Aw
      (fun q => (D q).2) (fun q => (D.symm q).2) (Bm l A) p))
    (ha : ∀ i j, ContinuousOn (A.a i j) (A1 U a b))
    (hb : ∀ i, ContinuousOn (A.b i) (A1 U a b))
    (hc : ContinuousOn A.c (A1 U a b))
    (hAc :
      let A' := Aw
        (fun q => (D q).2) (fun q => (D.symm q).2) (Bm l A) p
      (∀ i j, ContinuousOn (A'.a i j) (A1 U 0 τ)) ∧
      (∀ i, ContinuousOn (A'.b i) (A1 U 0 τ)) ∧ ContinuousOn A'.c (A1 U 0 τ))
    (hd : ∀ x : closure U, Bk hτ d (G1 x t) =
      u.value ((D (p, x.1)).2, l + t)) :
    ∀ x : closure U, Cg hτ hD B d (G1 x t) =
      u.spatial A ((D (p, x.1)).2, l + t) := by
  let A' := Aw
    (fun q => (D q).2) (fun q => (D.symm q).2) (Bm l A) p
  let e := Fy D hD₁ p
  have hcl := (Cd D hD₁ hDU p).1
  obtain ⟨w, hwreg, hwfields⟩ := Fh hτ hD d
  have hw := hwreg U
  have hoperator := Do hτ hD hB d w (hwreg univ)
    (fun z => ⟨(hwfields z).1, (hwfields z).2.2⟩)
  have hwval (x : closure U) : w.value (x.1, t) = u.value (e x.1, l + t) := by
    have h := (hwfields (G1 x t)).1.trans (hd x)
    rw [D6] at h
    exact h
  have hcont₁ : ContinuousOn (fun x => w.spatial A' (x, t)) (closure U) :=
    (hw.E6 hAc.1 hAc.2.1 hAc.2.2).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, t.2⟩)
  have hcont₂ : ContinuousOn (fun x => u.spatial A (e x, l + t)) (closure U) :=
    (hu.E6 ha hb hc).comp
      (e.continuous.prodMk continuous_const).continuousOn (fun x hx => ⟨(hcl x).mpr hx, ht⟩)
  have hinter : EqOn (fun x => w.spatial A' (x, t)) (fun x => u.spatial A (e x, l + t)) U := by
    intro x hx
    change w.spatial A' (x, t) = u.spatial A (e x, l + t)
    have hmem : e x ∈ U := (hDU p x).mpr hx
    rw [hw.H5 hU A' hx t.2, hu.H5 hU A hmem ht]
    have h := Im hU D hD₁ hDU hDinv p
      (Bm l A) (v := fun y => u.value (y, l + t))
      (w := fun y => w.value (y, t)) (fun y hy => hwval ⟨y, subset_closure hy⟩) hx t
      (hw.D1 hU hx t.2)
    exact h
  intro x
  rw [hoperator, D6]
  exact hinter.of_subset_closure hcont₁ hcont₂ subset_closure Subset.rfl x.2
end OMA.Av
end K5
section Mj
open Set Filter Function As As.PDE Ad Ac
open Km.Analysis.PDE.Ce
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
abbrev Uz (n : ℕ) (U : Set (U2 n)) (τ : ℝ) :=
  Aa (1 / 2 : ℝ≥0) (Bf (Aj U) τ) ℝ
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
structure B5 (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} (U : Set (U2 n)) where
  toHomeomorph : P × U2 n ≃ₜ P × U2 n
  parameter : ∀ p x, (toHomeomorph (p, x)).1 = p
  at_zero : ∀ x, toHomeomorph (0, x) = (0, x)
  mem_domain : ∀ p x, (toHomeomorph (p, x)).2 ∈ U ↔ x ∈ U
  smooth : ContDiff ℝ ∞ (toHomeomorph : P × U2 n → P × U2 n)
  smooth_inv : ContDiff ℝ ∞ (toHomeomorph.symm : P × U2 n → P × U2 n)
namespace B5
variable (D : B5 P U)
def space (p : P) (x : U2 n) := (D.toHomeomorph (p, x)).2
def point (l : ℝ) (p : P) (z : U2 n × ℝ) := (D.space p z.1, l + z.2)
def coefficients (l : ℝ) (A : U4 n) (p : P) : U4 n :=
  Aw
    (fun q => (D.toHomeomorph q).2) (fun q => (D.toHomeomorph.symm q).2)
    (Bm l A) p
lemma Pk (p : P) (x : U2 n) :
    D.space p x ∈ closure U ↔ x ∈ closure U :=
  (Cd D.toHomeomorph D.parameter D.mem_domain p).1 x
lemma Lg (p : P) (x : U2 n) :
    D.space p x ∈ frontier U ↔ x ∈ frontier U :=
  (Cd D.toHomeomorph D.parameter D.mem_domain p).2 x
lemma Pf (l : ℝ) (A : U4 n) :
    D.coefficients l A 0 = Bm l A := by
  apply Gi (contDiff_snd.comp D.smooth_inv)
  · intro x
    exact congrArg Prod.snd (D.at_zero x)
  · intro x
    have h : D.toHomeomorph.symm (0, x) = (0, x) := by
      apply D.toHomeomorph.injective
      rw [D.toHomeomorph.apply_symm_apply, D.at_zero]
    exact congrArg Prod.snd h
end B5
lemma Nw (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Aj U)))
    (d : Bp (Aj U) hτ) (x : frontier (Aj U))
    (hz : ∀ t : Icc (0 : ℝ) τ,
      Bk hτ d (Jn ⟨x.1, frontier_subset_closure x.2⟩ t) = 0)
    (t : Icc (0 : ℝ) τ) :
    L9 hτ hD d (Jn ⟨x.1, frontier_subset_closure x.2⟩ t) = 0 := by
  obtain ⟨v, rfl⟩ := (Dc (Aj U) hτ).toSubmodule.mkQ_surjective d
  rw [Submodule.mkQ_apply, Iw]
  apply Ci hτ
  intro s
  have h := hz s
  rw [Submodule.mkQ_apply, C2] at h
  exact h
set_option maxHeartbeats 1000000 in
lemma Ig
    (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure (Aj U))) (hU : IsOpen U)
    (hl : a ≤ l) (hr : l + τ ≤ b) (D : B5 P U) (p : P)
    {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F)
    (B : Al (Aj U) τ) (d : Bp (Aj U) hτ)
    (f : Uz n U τ)
    (hB : Ba B (D.coefficients l A p))
    (hf : ∀ z, f z = F (D.point l p (An z)))
    (ha : ∀ i j, ContinuousOn (A.a i j) (A1 U a b))
    (hb : ∀ i, ContinuousOn (A.b i) (A1 U a b))
    (hc : ContinuousOn A.c (A1 U a b))
    (hAc : (∀ i j, ContinuousOn ((D.coefficients l A p).a i j) (A1 U 0 τ)) ∧
      (∀ i, ContinuousOn ((D.coefficients l A p).b i) (A1 U 0 τ)) ∧
      ContinuousOn (D.coefficients l A p).c (A1 U 0 τ))
    (hd : ∀ z : Bf (Aj U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Aj U) →
      Bk hτ d z = u.value (D.point l p (An z))) :
    f - Au hτ hD B d ∈ A8 (Aj U) hτ := by
  rw [Fb]
  intro x
  let t₀ : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let z := Jn ⟨x.1, frontier_subset_closure x.2⟩ t₀
  let y : closure U := ⟨(An z).1, (C5 z).1⟩
  have hz : G1 y t₀ = z := P7 z
  have ht : l + t₀ ∈ Icc a b := ⟨by simpa only [t₀, add_zero] using hl,
    (add_le_add_right t₀.2.2 l).trans hr⟩
  have hsp := Ij hτ hD hU D.toHomeomorph D.parameter
    D.mem_domain D.smooth_inv p A hu.1 t₀ ht B d hB ha hb hc hAc
    (fun y => by
      rw [hd _ (Or.inl rfl), D6]
      rfl) y
  rw [hz] at hsp
  have hdt := Nw hτ hD d x (fun t => by
    let w := Jn ⟨x.1, frontier_subset_closure x.2⟩ t
    rw [hd w (Or.inr x.2)]
    exact hu.2.2.1 _ ((D.Lg p _).mpr ((Dg w).mpr x.2)) _
      ⟨hl.trans (le_add_of_nonneg_right t.2.1), (add_le_add_right t.2.2 l).trans hr⟩) t₀
  have hfront : D.space p y.1 ∈ frontier U :=
    (D.Lg p y.1).mpr ((Dg z).mpr x.2)
  have hmem : (D.space p y.1, l + t₀) ∈ A1 U a b :=
    ⟨frontier_subset_closure hfront, ht⟩
  have hdtime : u.time (D.space p y.1, l + t₀) = 0 := by
    have h := hu.1.dt _ hmem
    have hz' : HasDerivWithinAt (fun s : ℝ => u.value (D.space p y.1, s)) 0 (Icc a b) (l + t₀) :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem (fun s hs => hu.2.2.1 _ hfront s hs) ht
    have hab : a < b := hl.trans_lt ((lt_add_of_pos_right l hτ).trans_le hr)
    exact (h.derivWithin (uniqueDiffOn_Icc hab _ ht)).symm.trans
      (hz'.derivWithin (uniqueDiffOn_Icc hab _ ht))
  have hpde := hu.2.1 _ hmem
  rw [hdtime, zero_add] at hpde
  change (f - Au hτ hD B d) z = 0
  rw [Aa.sub_apply, Au, _root_.add_apply, Aa.add_apply,
    hdt, zero_add, hsp, hf]
  exact sub_eq_zero.mpr hpde.symm
end OMA.Av
end Mj
section M8
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
abbrev Qi {n : ℕ} (U : Set (U2 n)) (τ : ℝ) :=
  Aa (1 / 2 : ℝ≥0) (Bf (Ah U) τ) ℝ
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
lemma Hn
    (hτ : 0 < τ) (hD : UniqueDiffOn ℝ (closure (Ah U)))
    (d : Bp (Ah U) hτ) {B C : Al (Ah U) τ}
    {f g : Qi U τ}
    (h : f - Au hτ hD B d ∈ A8 (Ah U) hτ)
    (hfields : ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 →
      z.1.1.space ∈ frontier (Ah U) →
      (∀ i j, C.1 i j z = B.1 i j z) ∧ (∀ i, C.2.1 i z = B.2.1 i z) ∧
        C.2.2 z = B.2.2 z ∧ g z = f z) :
    g - Au hτ hD C d ∈ A8 (Ah U) hτ := by
  obtain ⟨v, rfl⟩ := (Dc (Ah U) hτ).toSubmodule.mkQ_surjective d
  rw [Fb] at h ⊢
  intro x
  let s : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  let z := Jn ⟨x.1, frontier_subset_closure x.2⟩ s
  obtain ⟨ha, hb, hc, hf⟩ := hfields z rfl x.2
  have H := h x
  change (f - Au hτ hD B (Submodule.Quotient.mk v)) z = 0 at H
  change (g - Au hτ hD C (Submodule.Quotient.mk v)) z = 0
  simpa only [Aa.sub_apply, Et, ha, hb, hc, hf] using H
set_option maxHeartbeats 1400000 in
lemma Df
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [ProperSpace R]
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hD : UniqueDiffOn ℝ (closure (Ah U)))
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : U5 U)
    (hQ : (Ah U).Nonempty) (hl : a ≤ l) (hr : l + τ ≤ b)
    (D : B5 P U) (m : ℕ) {κ : R × ℝ → P} {θ : R × ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hθ : ContDiff ℝ ∞ θ)
    (htime : ∀ p, MapsTo (fun s => θ (p, s)) (Icc 0 τ) (Icc a b) ∧
      MapsTo (fun s => θ (p, s)) (Ioo 0 τ) (Ioo a b))
    (hfix : ∀ p, (fun s => κ (p, s)) =ᶠ[𝓝 (0 : ℝ)] 0 ∧
      (fun s => θ (p, s)) =ᶠ[𝓝 (0 : ℝ)] fun s => l + s)
    (hzeroκ : ∀ s, κ (0, s) = 0) (hzeroθ : ∀ s, θ (0, s) = l + s)
    {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A (A1 U a b))
    (ha : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.a i j) (A1 U a b))
    (hb : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.b i) (A1 U a b))
    (hc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) A.c (A1 U a b))
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) F (A1 U a b))
    (B₀ : Al (Ah U) τ)
    (hInv : (Ay hτ hD B₀).IsInvertible)
    (hB₀ : Ba B₀ (Bm l A))
    (d : Bp (Ah U) hτ)
    (hd : ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Ah U) →
        Bk hτ d z = u.value (Cf l (An z))) :
    let Φ (q : P × U2 n) := (D.toHomeomorph q).2
    let Ψ (q : P × U2 n) := (D.toHomeomorph.symm q).2
    let M (p : R) := D7 Φ (fun s => κ (p, s)) (fun s => θ (p, s))
    let E (p : R) := Bi Φ Ψ A (fun s => κ (p, s)) (fun s => θ (p, s))
    let G (p : R) (z : U2 n × ℝ) := deriv (fun s => θ (p, s)) z.2 * F (M p z)
    let S := (univ : Set R) ×ˢ A1 U 0 τ
    (∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).a i j q.2) S) ∧
    (∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).b i q.2) S) ∧
    ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).c q.2) S ∧
    ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => G q.1 q.2) S ∧
    ∃ (B : R → Al (Ah U) τ) (g : R → Qi U τ)
        (v : R → Bp (Ah U) hτ),
      ContDiffAt ℝ (m : ℕ∞ω) B 0 ∧ ContDiffAt ℝ (m : ℕ∞ω) g 0 ∧
      ContDiffAt ℝ (m : ℕ∞ω) v 0 ∧ (∀ p, Ba (B p) (E p)) ∧
      (∀ p z, g p z = G p (An z)) ∧
      ∀ᶠ p in 𝓝 (0 : R), Au hτ hD (B p) (v p) = g p ∧
        ∀ z, Bk hτ (v p) z = u.value (M p (An z)) := by
  let Φ (q : P × U2 n) := (D.toHomeomorph q).2
  let Ψ (q : P × U2 n) := (D.toHomeomorph.symm q).2
  let M (p : R) := D7 Φ (fun s => κ (p, s)) (fun s => θ (p, s))
  let E (p : R) := Bi Φ Ψ A (fun s => κ (p, s)) (fun s => θ (p, s))
  let G (p : R) (z : U2 n × ℝ) := deriv (fun s => θ (p, s)) z.2 * F (M p z)
  let Z := A1 U 0 τ
  let S := (univ : Set R) ×ˢ Z
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.comp D.smooth
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_snd.comp D.smooth_inv
  have hΦ₀ (x : U2 n) : Φ (0, x) = x := congrArg Prod.snd (D.at_zero x)
  have hΨ₀ (x : U2 n) : Ψ (0, x) = x := by
    exact congrArg Prod.snd (D.toHomeomorph.symm_apply_eq.mpr (D.at_zero x).symm)
  let e := Fy D.toHomeomorph D.parameter
  have hleft (p : P) (x : U2 n) : Ψ (p, Φ (p, x)) = x := (e p).symm_apply_apply x
  have hright (p : P) (x : U2 n) : Φ (p, Ψ (p, x)) = x := (e p).apply_symm_apply x
  have hmap : MapsTo (fun q : R × (U2 n × ℝ) => M q.1 q.2) S (A1 U a b) := by
    intro q hq
    exact ⟨(D.Pk (κ (q.1, q.2.2)) q.2.1).mpr hq.2.1,
      (htime q.1).1 hq.2.2⟩
  have hmapC : ContDiff ℝ ∞ (fun q : R × (U2 n × ℝ) => M q.1 q.2) := by
    let r (q : R × (U2 n × ℝ)) : R × ℝ := (q.1, q.2.2)
    have h : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact (hΦ.comp ((hκ.comp h).prodMk (contDiff_fst.comp contDiff_snd))).prodMk (hθ.comp h)
  obtain ⟨ha', hb', hc'⟩ := Is hΦ hΨ hκ hθ hmap ha hb hc
  obtain ⟨B, hB, hBc⟩ := Hh
    isOpen_univ hU hUb hS hτ hτ₁ m ha' (fun i => (hb' i).neg) hc'.neg
  have hBc' (p : R) : Ba (B p) (E p) := hB p (mem_univ p)
  have hG : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω)
      (fun q : R × (U2 n × ℝ) => G q.1 q.2) S := by
    have hle : ((m + 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ((Fw hθ).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).of_le hle |>.contDiffOn |>.mul ?_
    exact hF.comp (hmapC.of_le hle).contDiffOn hmap
  obtain ⟨g, hg, hgc⟩ := F1
    isOpen_univ hU hUb hS hτ hτ₁ m hG
  have hgp (p : R) (z : Bf (Ah U) τ) : g p z = G p (An z) :=
    hg p (mem_univ p) z
  have hfixdata (p : R) (t : ℝ) (hk : (fun s => κ (p, s)) =ᶠ[𝓝 t] 0)
      (ht : (fun s => θ (p, s)) =ᶠ[𝓝 t] fun s => l + s) (x : U2 n) :
      (∀ i j, (E p).a i j (x, t) = A.a i j (x, l + t)) ∧
      (∀ i, (E p).b i (x, t) = A.b i (x, l + t)) ∧ (E p).c (x, t) = A.c (x, l + t) ∧
      G p (x, t) = F (x, l + t) := by
    obtain ⟨h1, h2, h3⟩ := Fe hΨ A hΦ₀ hΨ₀ hk ht x
    refine ⟨h1, h2, h3, ?_⟩
    have ht' := ht.deriv_eq.trans (((hasDerivAt_id t).const_add l).deriv)
    have hk' : κ (p, t) = 0 := hk.eq_of_nhds
    change deriv (fun s => θ (p, s)) t * F (Φ (κ (p, t), x), θ (p, t)) = _
    rw [ht', hk', hΦ₀, ht.eq_of_nhds, one_mul]
  have hbase (z : U2 n × ℝ) := hfixdata 0 z.2
    (Eventually.of_forall hzeroκ) (Eventually.of_forall hzeroθ) z.1
  have hB0 : B 0 = B₀ := by
    apply Ba.unique (A := Bm l A) _ hB₀
    intro z
    obtain ⟨h1, h2, h3, _⟩ := hbase (An z)
    exact ⟨fun i j => ((hBc' 0 z).1 i j).trans (h1 i j),
      fun i => ((hBc' 0 z).2.1 i).trans (congrArg Neg.neg (h2 i)),
      (hBc' 0 z).2.2.trans (congrArg Neg.neg h3)⟩
  have hup : U6 (E 0) Z := by
    obtain ⟨c, hc, hh⟩ := hpar
    refine ⟨c, hc, fun z hz v => ?_⟩
    have H := hh _ (Cu hl hr hz) v
    simpa only [Cf, (hbase z).1] using H
  have hnear := G9
    (hUb.isCompact_closure.prod isCompact_Icc) hup (fun i j => (ha' i j).continuousOn)
  have hsym' (p : R) : ∀ i j, (E p).a i j = (E p).a j i := by
    intro i j
    funext z
    exact congrArg (_ * ·) (congrFun
      (It Φ Ψ A hsym (κ (p, z.2)) i j) (z.1, θ (p, z.2)))
  have hcorner₀ : g 0 - Au hτ hD B₀ d ∈
      A8 (Ah U) hτ := by
    have heq : D.point l (0 : P) = Cf l := by
      funext z
      exact Prod.ext (hΦ₀ z.1) rfl
    exact Ig hτ hD hU hl hr D 0 hu B₀ d (g 0)
      (D.Pf l A ▸ hB₀)
      (fun z => by rw [heq, hgp]; exact (hbase (An z)).2.2.2)
      (fun i j => (ha i j).continuousOn) (fun i => (hb i).continuousOn) hc.continuousOn
      (by rw [D.Pf]; exact
        ⟨fun i j => (ha i j).continuousOn.comp (H0 l).continuous.continuousOn
          (Cu hl hr),
         fun i => (hb i).continuousOn.comp (H0 l).continuous.continuousOn
           (Cu hl hr),
         hc.continuousOn.comp (H0 l).continuous.continuousOn
           (Cu hl hr)⟩) (by rw [heq]; exact hd)
  have hcorner (p : R) : g p - Au hτ hD (B p) d ∈
      A8 (Ah U) hτ := by
    apply Hn hτ hD d hcorner₀
    intro z hz _
    have hs : (An z).2 = 0 := hz
    obtain ⟨h1, h2, h3, h4⟩ := hfixdata p 0 (hfix p).1 (hfix p).2 (An z).1
    rw [← hs] at h1 h2 h3 h4
    exact ⟨fun i j => ((hBc' p z).1 i j).trans ((h1 i j).trans ((hB₀ z).1 i j).symm),
      fun i => ((hBc' p z).2.1 i).trans ((congrArg Neg.neg (h2 i)).trans ((hB₀ z).2.1 i).symm),
      (hBc' p z).2.2.trans ((congrArg Neg.neg h3).trans (hB₀ z).2.2.symm),
      (hgp p z).trans (h4.trans ((hgp 0 z).trans (hbase (An z)).2.2.2).symm)⟩
  have htrace (p : R) (z : Bf (Ah U) τ)
      (hz : (Bg z.1 : ℝ) = 0 ∨ z.1.1.space ∈ frontier (Ah U)) :
      Bk hτ d z = u.value (M p (An z)) := by
    rw [hd z hz]
    rcases hz with hz | hz
    · have hs : (An z).2 = 0 := hz
      have hk := (hfix p).1.eq_of_nhds
      have ht := (hfix p).2.eq_of_nhds
      change κ (p, 0) = 0 at hk
      change θ (p, 0) = l + 0 at ht
      simp only [M, D7, Cf, hs, hk, ht, hΦ₀]
    · have hx := (Dg z).mpr hz
      have hmem := (C5 z).2
      exact (hu.2.2.1 _ hx _ ((Cu hl hr (C5 z)).2)).trans
        (hu.2.2.1 _ ((D.Lg _ _).mpr hx) _ ((htime p).1 hmem)).symm
  have hpde (p : R) :
      let w := u.value ∘ M p
      ContinuousOn w Z ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ, ContDiffAt ℝ 2 (fun y => w (y, t)) x) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ (fun r => w (x, r)) t) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 τ,
        deriv (fun r => w (x, r)) t + Ao (E p) t (fun y => w (y, t)) x = G p (x, t)) := by
    let w := u.value ∘ M p
    have hM : ContDiff ℝ ∞ (M p) := hmapC.comp (contDiff_const.prodMk contDiff_id)
    have hκ' : ContDiff ℝ ∞ (fun s => κ (p, s)) := hκ.comp (contDiff_const.prodMk contDiff_id)
    have hθ' : ContDiff ℝ ∞ (fun s => θ (p, s)) := hθ.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hu.1.value_holder.continuousOn.comp hM.continuous.continuousOn
      (fun z hz => hmap (show (p, z) ∈ S from ⟨mem_univ _, hz⟩)), ?_, ?_, ?_⟩
    · intro x hx t ht
      let φ (z : U2 n) := Φ (κ (p, t), z)
      have hφ : ContDiff ℝ 2 φ := (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      change ContDiffAt ℝ 2 ((fun y => u.value (y, θ (p, t))) ∘ φ) x
      exact (hu.1.D1 hU ((D.mem_domain _ _).mpr hx)
        (Ioo_subset_Icc_self ((htime p).2 ht))).comp x hφ.contDiffAt
    · intro x hx t ht
      have H : DifferentiableAt ℝ w (x, t) :=
        (hu.1.Ee.Pg hU ((D.mem_domain _ _).mpr hx)
          ((htime p).2 ht)).differentiableAt.comp (x, t) (hM.differentiable (by simp) _)
      exact H.comp t (differentiableAt_const x |>.prodMk differentiableAt_id)
    · intro x hx t ht
      exact hu.Qu hU hΦ hΨ hleft hright hκ' hθ'
        ((D.mem_domain _ _).mpr hx) ((htime p).2 ht)
  obtain ⟨v, hv, he⟩ := Hi hτ hU hUb hQ hD m
    (A := E) (F := G) (u := fun p => u.value ∘ M p) (initial := fun _ => d)
    (hBc 0 (mem_univ _)) (hgc 0 (mem_univ _)) contDiffAt_const (hB0.symm ▸ hInv)
    (Eventually.of_forall hcorner) (by
      filter_upwards [hnear] with p hp
      have hcont := (hc'.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hz => ⟨mem_univ p, hz⟩)).continuousOn
      exact ⟨hsym' p, hp, hcont, hBc' p, hgp p⟩) (Eventually.of_forall fun p => by
      obtain ⟨h1, h2, h3, h4⟩ := hpde p
      exact ⟨h1, h2, h3, h4, htrace p⟩)
  exact ⟨ha', hb', hc', hG, B, g, v, hBc 0 (mem_univ _), hgc 0 (mem_univ _), hv, hBc', hgp, he⟩
set_option maxHeartbeats 1200000 in
lemma Pb [ProperSpace P]
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hD : UniqueDiffOn ℝ (closure (Ah U)))
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : U5 U)
    (hQ : (Ah U).Nonempty) (hl : a ≤ l) (hr : l + τ ≤ b)
    (D : B5 P U) (m : ℕ)
    {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A (A1 U a b))
    (ha : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.a i j) (A1 U a b))
    (hb : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.b i) (A1 U a b))
    (hc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) A.c (A1 U a b))
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) F (A1 U a b))
    (B₀ : Al (Ah U) τ)
    (hInv : (Ay hτ hD B₀).IsInvertible)
    (hB₀ : Ba B₀ (Bm l A))
    (d : Bp (Ah U) hτ)
    (hd : ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Ah U) →
        Bk hτ d z = u.value (Cf l (An z)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 τ) :
    let R := P × ℝ
    let S := (univ : Set R) ×ˢ A1 U 0 τ
    ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ t₀ ∈ I ∧ I ⊆ Ioo 0 τ ∧
      ∃ (E : R → U4 n) (G W : R → U3 n)
          (B : R → Al (Ah U) τ) (g : R → Qi U τ)
          (v : R → Bp (Ah U) hτ),
        (∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).a i j q.2) S) ∧
        (∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).b i q.2) S) ∧
        ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => (E q.1).c q.2) S ∧
        ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun q : R × (U2 n × ℝ) => G q.1 q.2) S ∧
        ContDiffAt ℝ (m : ℕ∞ω) B 0 ∧ ContDiffAt ℝ (m : ℕ∞ω) g 0 ∧ ContDiffAt ℝ (m : ℕ∞ω) v 0 ∧
        (∀ p, Ba (B p) (E p)) ∧ (∀ p z, g p z = G p (An z)) ∧
        E 0 = Bm l A ∧
        (∀ᶠ p in 𝓝 (0 : R), Au hτ hD (B p) (v p) = g p ∧
          ∀ z, Bk hτ (v p) z = W p (An z)) ∧
        ∀ᶠ p in 𝓝 (0 : R), ∀ z : U2 n × ℝ, z.2 ∈ I →
          W p z = u.value (D.space p.1 z.1, l + z.2 + p.2) := by
  obtain ⟨χ, r, hr', hχ, hχ₀, _, hχt, hshift⟩ := Qn ht₀
  let ρ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr', half_lt_self hr'⟩
  let σ (s : ℝ) := s * ρ s
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul ρ.contDiff
  have hσid : σ =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hr')] with s hs
    change s * ρ s = s
    rw [ρ.one_of_mem_closedBall hs, mul_one]
  have hσbound (s : ℝ) : |σ s| ≤ r := by
    by_cases h : ρ s = 0
    · simpa [σ, h] using hr'.le
    have H : s ∈ Function.support (ρ : ℝ → ℝ) := h
    rw [ρ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at H
    rw [show σ s = s * ρ s from rfl, abs_mul, abs_of_nonneg ρ.nonneg]
    exact (mul_le_mul_of_nonneg_left ρ.le_one (abs_nonneg s)).trans (by simpa using H.le)
  let κ (q : (P × ℝ) × ℝ) := χ q.2 • q.1.1
  let θ (q : (P × ℝ) × ℝ) := l + (q.2 + σ q.1.2 * χ q.2)
  have hκ : ContDiff ℝ ∞ κ := (hχ.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (contDiff_snd.add
    ((hσ.comp (contDiff_snd.comp contDiff_fst)).mul (hχ.comp contDiff_snd)))
  have htime (p : P × ℝ) : MapsTo (fun s => θ (p, s)) (Icc 0 τ) (Icc a b) ∧
      MapsTo (fun s => θ (p, s)) (Ioo 0 τ) (Ioo a b) := by
    obtain ⟨hclosed, hopen⟩ := hshift (σ p.2) (hσbound p.2)
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨H₁, H₂⟩ := hclosed hs
      exact ⟨hl.trans (le_add_of_nonneg_right H₁), (add_le_add_right H₂ l).trans hr⟩
    · obtain ⟨H₁, H₂⟩ := hopen hs
      exact ⟨hl.trans_lt (lt_add_of_pos_right l H₁), (add_lt_add_right H₂ l).trans_le hr⟩
  have hfix (p : P × ℝ) : (fun s => κ (p, s)) =ᶠ[𝓝 (0 : ℝ)] 0 ∧
      (fun s => θ (p, s)) =ᶠ[𝓝 (0 : ℝ)] fun s => l + s := by
    constructor <;> filter_upwards [hχ₀] with s hs
    · change χ s • p.1 = 0
      change χ s = 0 at hs
      rw [hs, zero_smul]
    · change l + (s + σ p.2 * χ s) = l + s
      change χ s = 0 at hs
      simp only [hs, mul_zero, add_zero]
  have hzeroκ (s : ℝ) : κ (0, s) = 0 := by simp [κ]
  have hzeroθ (s : ℝ) : θ (0, s) = l + s := by simp [θ, σ]
  obtain ⟨ha', hb', hc', hG', B, g, v, hB, hgc, hv, hAgree, hg, he⟩ :=
    Df hτ hτ₁ hD hU hUb hS hQ hl hr D m
      hκ hθ htime hfix hzeroκ hzeroθ hu hsym hpar ha hb hc hF B₀ hInv hB₀ d hd
  let Φ (q : P × U2 n) := (D.toHomeomorph q).2
  let Ψ (q : P × U2 n) := (D.toHomeomorph.symm q).2
  let M (p : P × ℝ) := D7 Φ (fun s => κ (p, s)) (fun s => θ (p, s))
  let E (p : P × ℝ) := Bi Φ Ψ A (fun s => κ (p, s)) (fun s => θ (p, s))
  let G (p : P × ℝ) (z : U2 n × ℝ) := deriv (fun s => θ (p, s)) z.2 * F (M p z)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_snd.comp D.smooth_inv
  have hΦ₀ (x : U2 n) : Φ (0, x) = x := congrArg Prod.snd (D.at_zero x)
  have hΨ₀ (x : U2 n) : Ψ (0, x) = x := by
    exact congrArg Prod.snd (D.toHomeomorph.symm_apply_eq.mpr (D.at_zero x).symm)
  have hE₀ : E 0 = Bm l A := by
    have H (z : U2 n × ℝ) : (∀ i j, (E 0).a i j z = A.a i j (Cf l z)) ∧
        (∀ i, (E 0).b i z = A.b i (Cf l z)) ∧ (E 0).c z = A.c (Cf l z) :=
      Fe hΨ A hΦ₀ hΨ₀
      (Eventually.of_forall hzeroκ : (fun s => κ (0, s)) =ᶠ[𝓝 z.2] 0)
      (Eventually.of_forall hzeroθ) z.1
    cases he : E 0 with
    | mk aa bb cc =>
      rw [he] at H
      change Coefficients.mk aa bb cc = Coefficients.mk _ _ _
      congr 1
      · exact funext fun i => funext fun j => funext fun z => (H z).1 i j
      · exact funext fun i => funext fun z => (H z).2.1 i
      · exact funext fun z => (H z).2.2
  have hχt' : {t : ℝ | χ t = 1 ∧ t ∈ Ioo 0 τ} ∈ 𝓝 t₀ := by
    filter_upwards [hχt, isOpen_Ioo.mem_nhds ht₀] with t h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨η, hη, hη'⟩ := Metric.mem_nhds_iff.mp hχt'
  have hσp : (fun p : P × ℝ => σ p.2) =ᶠ[𝓝 (0 : P × ℝ)] Prod.snd :=
    hσid.comp_tendsto (continuous_snd.continuousAt :
      Tendsto Prod.snd (𝓝 (0 : P × ℝ)) (𝓝 (0 : ℝ)))
  refine ⟨Metric.ball t₀ η, Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hη,
    fun t ht => (hη' ht).2, E, G, (fun p => u.value ∘ M p), B, g, v,
    ha', hb', hc', hG', hB, hgc, hv, hAgree, hg, hE₀, he, ?_⟩
  filter_upwards [hσp] with p hp
  intro z hz
  have ht : χ z.2 = 1 := (hη' hz).1
  change σ p.2 = p.2 at hp
  change u.value (D.space (χ z.2 • p.1) z.1, l + (z.2 + σ p.2 * χ z.2)) = _
  rw [ht, hp, mul_one, one_smul, ← add_assoc]
end OMA.Av
end M8
section Io
open Set Filter
open scoped ContDiff Topology
namespace OMA.Av
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
lemma Fs {v : E → Y} {p : E} {m : ℕ}
    (hv : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) v p) (d : E) (ds : Fin m → E) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m v (p + t • d) ds)
      (iteratedFDeriv ℝ (m + 1) v p (Fin.cons d ds)) 0 := by
  have hm : (1 : ℕ∞ω) + m ≤ ((m + 1 : ℕ) : ℕ∞ω) := by
    rw [add_comm, Nat.cast_add, Nat.cast_one]
  have hd := (hv.iteratedFDeriv_right (i := m) hm).differentiableAt one_ne_zero
  have hD := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) Y ds).differentiableAt
    (x := iteratedFDeriv ℝ m v p)).comp p hd
  have hL : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have hp : p + (0 : ℝ) • d = p := by simp
  have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hp.symm
  have he := hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons d ds)
  simp only [Fin.cons_zero, Fin.tail_cons] at he
  exact he.symm ▸ h
lemma Dt {v : E → Y} {m : ℕ}
    (hv : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) v 0) (d : E) (ds : Fin m → E)
    {W : ℝ → E → Y}
    (hW : ∀ᶠ t in 𝓝 (0 : ℝ), W t =ᶠ[𝓝 (0 : E)] fun p => v (t • d + p)) :
    HasDerivAt (fun t => iteratedFDeriv ℝ m (W t) 0 ds)
      (iteratedFDeriv ℝ (m + 1) v 0 (Fin.cons d ds)) 0 := by
  have h := Fs hv d ds
  apply h.congr_of_eventuallyEq
  filter_upwards [hW] with t ht
  have he := (ht.iteratedFDeriv ℝ m).eq_of_nhds
  rw [he, iteratedFDeriv_comp_add_left, zero_add, add_zero]
end OMA.Av
end Io
section K3
open Set Filter Function
open scoped ContDiff Topology
namespace OMA.Av
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def D3 (d : ι → E) : (w : List ι) → Fin w.length → E
  | [] => fun i => Fin.elim0 i
  | i :: w => Fin.cons (d i) (D3 d w)
def Ag {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : ι → E) (w : List ι) (f : E → Y) (p : E) : Y :=
  iteratedFDeriv ℝ w.length f p (D3 d w)
lemma Dr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : ι → E) (f : E → Y) (p : E) : Ag d [] f p = f p := by
  exact iteratedFDeriv_zero_apply ..
lemma B2 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : ι → E) (i : ι) (w : List ι) {f : E → Y} {p : E}
    (hf : ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω) f p) :
    HasDerivAt (fun t : ℝ => Ag d w f (p + t • d i))
      (Ag d (i :: w) f p) 0 :=
  Fs hf (d i) (D3 d w)
def A4 : List ι → List (List ι × List ι)
  | [] => []
  | i :: w => ([i], w) :: (A4 w).flatMap
      (fun p => [(i :: p.1, p.2), (p.1, i :: p.2)])
lemma C7 {w : List ι} {s : List ι × List ι}
    (hs : s ∈ A4 w) :
    0 < s.1.length ∧ s.2.length < w.length ∧ s.1.length + s.2.length = w.length := by
  induction w generalizing s with
  | nil => simp [A4] at hs
  | cons i w ih =>
    simp only [A4, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hs
    rcases hs with he | ⟨p, hp, he | he⟩
    · subst s
      simp [Nat.add_comm]
    · subst s
      have H := ih hp
      simp only [List.length_cons]
      omega
    · subst s
      have H := ih hp
      simp only [List.length_cons]
      omega
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma P0 {J : Type*} {t : ℝ} (L : List J)
    {f : J → ℝ → Z} {v : J → Z} (hf : ∀ i ∈ L, HasDerivAt (f i) (v i) t) :
    HasDerivAt (fun r => (L.map (fun i => f i r)).sum) (L.map v).sum t := by
  induction L with
  | nil => exact hasDerivAt_const t 0
  | cons i L ih =>
    exact (hf i (List.mem_cons_self ..)).add (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))
set_option maxHeartbeats 1000000 in
lemma Nb (B : X →L[ℝ] Y →L[ℝ] Z)
    (d : ι → E) (w : List ι) {A : E → X} {u : E → Y} {p : E}
    (hA : ContDiffAt ℝ (w.length : ℕ∞ω) A p) (hu : ContDiffAt ℝ (w.length : ℕ∞ω) u p) :
    Ag d w (fun q => B (A q) (u q)) p =
      B (A p) (Ag d w u p) +
      ((A4 w).map fun s =>
        B (Ag d s.1 A p) (Ag d s.2 u p)).sum := by
  induction w generalizing p with
  | nil => simp only [Dr, A4, List.map_nil,
      List.sum_nil, add_zero]
  | cons i w ih =>
    let q (t : ℝ) := p + t • d i
    have hq : Tendsto q (𝓝 (0 : ℝ)) (𝓝 p) := by
      have h : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [q, zero_smul, add_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto
    have hn : ((i :: w).length : ℕ∞ω) ≠ ∞ := by
      exact_mod_cast (ENat.natCast_ne_top (i :: w).length)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
        ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω) A (q t) ∧
        ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω) u (q t) :=
      hq.eventually ((hA.eventually hn).and (hu.eventually hn))
    have hcast {j : ℕ} (hj : j ≤ w.length) :
        ((j + 1 : ℕ) : ℕ∞ω) ≤ ((i :: w).length : ℕ∞ω) := by
      exact_mod_cast Nat.succ_le_succ hj
    have hlow : (w.length : ℕ∞ω) ≤ ((w.length + 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast Nat.le_succ _
    have heq : (fun t => Ag d w (fun q => B (A q) (u q)) (q t)) =ᶠ[𝓝 0]
        (fun t => B (A (q t)) (Ag d w u (q t)) +
          ((A4 w).map fun s =>
            B (Ag d s.1 A (q t)) (Ag d s.2 u (q t))).sum) :=
      hnear.mono fun t ht => ih (ht.1.of_le hlow) (ht.2.of_le hlow)
    have hleft := B2 d i w
      ((B.contDiff.contDiffAt.comp p hA).clm_apply hu)
    have ha0 : HasDerivAt (fun t => A (q t)) (Ag d [i] A p) 0 := by
      simpa only [Dr] using
        B2 d i [] (hA.of_le (hcast (Nat.zero_le _)))
    have hu0 := B2 d i w hu
    have hmain := (B.hasFDerivAt.comp_hasDerivAt 0 ha0).clm_apply hu0
    have hrest := P0 (A4 w)
      (f := fun s t => B (Ag d s.1 A (q t)) (Ag d s.2 u (q t)))
      (v := fun s => B (Ag d (i :: s.1) A p) (Ag d s.2 u p) +
        B (Ag d s.1 A p) (Ag d (i :: s.2) u p)) (t := 0)
      (fun s hs => by
        obtain ⟨_, hlt, hsum⟩ := C7 hs
        have hda := B2 d i s.1 (hA.of_le (hcast (by omega)))
        have hdu := B2 d i s.2 (hu.of_le (hcast hlt.le))
        simpa only [Function.comp_def, q, zero_smul, add_zero] using
          (B.hasFDerivAt.comp_hasDerivAt 0 hda).clm_apply hdu)
    have H := (hleft.congr_of_eventuallyEq heq.symm).unique (hmain.add hrest)
    let f (s : List ι × List ι) :=
      B (Ag d s.1 A p) (Ag d s.2 u p)
    have hsum (L : List (List ι × List ι)) :
        ((L.flatMap fun s => [(i :: s.1, s.2), (s.1, i :: s.2)]).map f).sum =
        (L.map fun s => f (i :: s.1, s.2) + f (s.1, i :: s.2)).sum := by
      induction L with
      | nil => rfl
      | cons s L ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
    change Ag d (i :: w) (fun q => B (A q) (u q)) p =
      B (A p) (Ag d (i :: w) u p) + ((A4 (i :: w)).map f).sum
    rw [A4, List.map_cons, List.sum_cons, hsum]
    simp only [Function.comp_def, q, zero_smul, add_zero] at H
    rw [H]
    dsimp only [f]
    abel
end OMA.Av
end K3
section I5
open Set Filter Function
open scoped ContDiff Topology
namespace OMA.Av
variable {ι P X Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma ContinuousLinearMap.Eu (L : Y →L[ℝ] Z)
    (d : ι → P) (w : List ι) {f : P → Y} {p : P}
    (hf : ContDiffAt ℝ (w.length : ℕ∞ω) f p) :
    L (Ag d w f p) = Ag d w (L ∘ f) p := by
  rw [Ag, Ag, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl
lemma De (d : ι → P) (w : List ι) {f g : P → Y} {p : P}
    (h : f =ᶠ[𝓝 p] g) :
    Ag d w f p = Ag d w g p :=
  congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => P) Y =>
    F (D3 d w)) (h.iteratedFDeriv ℝ w.length).eq_of_nhds
lemma Gl (d : ι → P) (w : List ι)
    {S : Set X} (hS : UniqueDiffOn ℝ S) {f : P × X → Y} (m : ℕ)
    (hf : ContDiffOn ℝ ((m + w.length : ℕ) : ℕ∞ω) f ((univ : Set P) ×ˢ S)) :
    ∃ g : P × X → Y, ContDiffOn ℝ (m : ℕ∞ω) g ((univ : Set P) ×ˢ S) ∧
      ∀ p z, z ∈ S → g (p, z) = Ag d w (fun q => f (q, z)) p := by
  induction w generalizing m with
  | nil =>
    refine ⟨f, ?_, fun p z _ => (Dr d (fun q => f (q, z)) p).symm⟩
    simpa only [List.length_nil, add_zero] using hf
  | cons i w ih =>
    let Q := (univ : Set P) ×ˢ S
    have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_univ.prod hS
    have he : m + 1 + w.length = m + (i :: w).length := by simp only [List.length_cons]; omega
    obtain ⟨g, hg, hval⟩ := ih (m + 1) (he.symm ▸ hf)
    let g' (q : P × X) := fderivWithin ℝ g Q q (d i, 0)
    have hs : (m : ℕ∞ω) + 1 ≤ ((m + 1 : ℕ) : ℕ∞ω) := by rw [Nat.cast_add, Nat.cast_one]
    refine ⟨g', (hg.fderivWithin hQ hs).clm_apply contDiffOn_const, ?_⟩
    intro p z hz
    let v : P × X := (d i, 0)
    let k (t : ℝ) := (p + t • d i, z)
    have hk : HasDerivAt k v 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const (d i)).const_add p).prodMk
        (hasDerivAt_const (0 : ℝ) z)
      simpa only [k, v, id_eq, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_zero] using
          HasFDerivAt.hasDerivAt (x := (0 : ℝ)) h
    have hp : (p, z) ∈ Q := ⟨mem_univ _, hz⟩
    have hle : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
    have H := ((hg.differentiableOn (ne_zero_of_lt (zero_lt_one.trans_le hle))) (p, z) hp).hasFDerivWithinAt
    have H' : HasDerivAt (fun t => g (k t)) (g' (p, z)) 0 :=
      H.comp_hasDerivAt_of_eq 0 hk (Eventually.of_forall fun _ => ⟨mem_univ _, hz⟩)
        (by simp only [k, zero_smul, add_zero])
    have hf' : ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω) (fun q => f (q, z)) p := by
      have hr : ((w.length + 1 : ℕ) : ℕ∞ω) ≤ ((m + (i :: w).length : ℕ) : ℕ∞ω) := by
        exact_mod_cast Nat.le_add_left ((i :: w).length) m
      exact (contDiffOn_univ.mp ((hf.of_le hr).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun q _ => ⟨mem_univ q, hz⟩))).contDiffAt
    have Hd := B2 d i w hf'
    have Hsame : (fun t => g (k t)) = fun t : ℝ =>
        Ag d w (fun q => f (q, z)) (p + t • d i) :=
      funext fun t => hval (p + t • d i) z hz
    rw [Hsame] at H'
    exact H'.unique Hd
lemma Bs
    (d : ι → P) (w : List ι) {S : Set X} (hS : UniqueDiffOn ℝ S) {f : P × X → Y} (m : ℕ)
    (hf : ContDiffOn ℝ ((m + w.length : ℕ) : ℕ∞ω) f ((univ : Set P) ×ˢ S)) (p : P) :
    ContDiffOn ℝ (m : ℕ∞ω) (fun z => Ag d w (fun q => f (q, z)) p) S := by
  obtain ⟨g, hg, he⟩ := Gl d w hS m hf
  exact (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ hz => ⟨mem_univ p, hz⟩)).congr (fun z hz => (he p z hz).symm)
end OMA.Av
end I5
section Lt
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
def Bz (U : Set (U2 n)) (a b : ℝ) (r : ℕ∞ω) (A : U4 n) : Prop :=
  (∀ i j, ContDiffOn ℝ r (A.a i j) (A1 U a b)) ∧
  (∀ i, ContDiffOn ℝ r (A.b i) (A1 U a b)) ∧ ContDiffOn ℝ r A.c (A1 U a b)
end OMA.Av
end Lt
section H7
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*}
def Cc (d : ι → P) (w : List ι)
    (A : P → U4 n) : U4 n where
  a i j z := Ag d w (fun p => (A p).a i j z) 0
  b i z := Ag d w (fun p => (A p).b i z) 0
  c z := Ag d w (fun p => (A p).c z) 0
lemma Od (d : ι → P) (A : P → U4 n) :
    Cc d [] A = A 0 := by
  cases h : A 0
  simp only [Cc, Dr, h]
set_option maxHeartbeats 800000 in
lemma Ht
    (d : ι → P) (w : List ι)
    {B : P → Al (Aj U) τ} {A : P → U4 n}
    (hBc : ContDiffAt ℝ (w.length : ℕ∞ω) B 0)
    (hB : ∀ p, Ba (B p) (A p)) :
    Ba (Ag d w B 0) (Cc d w A) := by
  let H := Qi U τ
  let C := Al (Aj U) τ
  let p₁ : C →L[ℝ] (Fin n → Fin n → H) := ContinuousLinearMap.fst ℝ _ _
  let p₂ : C →L[ℝ] ((Fin n → H) × H) := ContinuousLinearMap.snd ℝ _ _
  let drift : C →L[ℝ] (Fin n → H) := (ContinuousLinearMap.fst ℝ _ _).comp p₂
  let reaction : C →L[ℝ] H := (ContinuousLinearMap.snd ℝ _ _).comp p₂
  intro z
  let ev : H →L[ℝ] ℝ := Aa.evalCLM z
  have he {f : P → ℝ} (L : C →L[ℝ] ℝ) (h : ∀ p, L (B p) = f p) :
      L (Ag d w B 0) = Ag d w f 0 :=
    (ContinuousLinearMap.Eu L d w hBc).trans
      (De d w (Eventually.of_forall h))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    let pᵢ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → H) i
    let pⱼ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => H) j
    let L := ev.comp (pⱼ.comp (pᵢ.comp p₁))
    exact he L (fun p => (hB p z).1 i j)
  · intro i
    let pᵢ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => H) i
    let L := -(ev.comp (pᵢ.comp drift))
    have H := he L (fun p => by
      change -((B p).2.1 i z) = (A p).b i (An z)
      rw [(hB p z).2.1 i, neg_neg])
    change -((Ag d w B 0).2.1 i z) = _ at H
    simpa only [neg_neg, Cc] using congrArg Neg.neg H
  · let L := -(ev.comp reaction)
    have H := he L (fun p => by
      change -((B p).2.2 z) = (A p).c (An z)
      rw [(hB p z).2.2, neg_neg])
    change -((Ag d w B 0).2.2 z) = _ at H
    simpa only [neg_neg, Cc] using congrArg Neg.neg H
lemma Jb (d : ι → P) (w : List ι)
    {G : P → Qi U τ} {F : P → U3 n}
    (hGc : ContDiffAt ℝ (w.length : ℕ∞ω) G 0)
    (hG : ∀ p z, G p z = F p (An z)) (z : Bf (Aj U) τ) :
    Ag d w G 0 z =
      Ag d w (fun p => F p (An z)) 0 := by
  let e : Qi U τ →L[ℝ] ℝ := Aa.evalCLM z
  exact (ContinuousLinearMap.Eu e d w hGc).trans
    (De d w (Eventually.of_forall (fun p => hG p z)))
end OMA.Av
end H7
section Jc
open Set Filter Function
open scoped ContDiff Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)}
lemma O5 (i : Fin n) (p q : U2 n) :
    A2 i (p + q) = A2 i p + A2 i q := by
  ext k
  simp only [A2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma I4 (i : Fin n) (s : ℝ) (p : U2 n) :
    A2 i (s • p) = s • A2 i p := by
  ext k
  simp only [A2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma Ny {i j : Fin n} (hj : j ≠ i) :
    A2 i (Pi.single j (1 : ℝ)) = Pi.single j 1 := by
  rw [A2, Pi.single_eq_of_ne (Ne.symm hj), zero_smul, sub_zero]
lemma Ln (D : B5 (U2 n) U)
    (e : OpenPartialHomeomorph (U2 n) (U2 n))
    (i : Fin n) {j : Fin n} (hj : j ≠ i) {c y : U2 n} {r ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p z, z ∈ e.source → D.space p z ∈ e.source)
    (htrans : ∀ p z, p ∈ Metric.closedBall 0 1 → z ∈ e.source →
      e z ∈ Metric.closedBall c r →
      e (D.space p z) = e z + ε • A2 i p)
    (hy : y ∈ e.target) (hyr : y ∈ Metric.ball c r) (hycl : e.symm y ∈ closure U) :
    let d := ε⁻¹ • (Pi.single j 1 : U2 n)
    let q (t : ℝ) := y + t • (Pi.single j 1 : U2 n)
    ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ e.target ∧ q t ∈ Metric.ball c r ∧ e.symm (q t) ∈ closure U ∧
      ∀ᶠ p in 𝓝 (0 : U2 n),
        D.space p (e.symm (q t)) = D.space (t • d + p) (e.symm y) := by
  dsimp only
  let d := ε⁻¹ • (Pi.single j 1 : U2 n)
  let q (t : ℝ) := y + t • (Pi.single j 1 : U2 n)
  have hd : ε • A2 i d = Pi.single j 1 := by
    dsimp only [d]
    rw [I4, Ny hj, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul]
  have hd' (t : ℝ) : ε • A2 i (t • d) = t • (Pi.single j 1 : U2 n) := by
    rw [I4, smul_comm ε t, hd]
  have hq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hq₀ : q 0 = y := by simp [q]
  have hqT : Tendsto q (𝓝 (0 : ℝ)) (𝓝 y) := hq₀ ▸ hq.continuousAt.tendsto
  have hdC : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
  have hdT : Tendsto (fun t : ℝ => t • d) (𝓝 (0 : ℝ)) (𝓝 (0 : U2 n)) := by
    simpa only [zero_smul] using (hdC.continuousAt (x := (0 : ℝ))).tendsto
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), t • d ∈ Metric.ball (0 : U2 n) 1 :=
    hdT.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hqT.eventually (e.open_target.mem_nhds hy),
    hqT.eventually (Metric.isOpen_ball.mem_nhds hyr), hball] with t ht₁ ht₂ ht₃
  have hsrc₀ := e.map_target hy
  have hsrc_t := e.map_target ht₁
  have he₀ := e.right_inv hy
  have he_t := e.right_inv ht₁
  have hr₀ : e (e.symm y) ∈ Metric.closedBall c r :=
    he₀.symm ▸ Metric.ball_subset_closedBall hyr
  have hr_t : e (e.symm (q t)) ∈ Metric.closedBall c r :=
    he_t.symm ▸ Metric.ball_subset_closedBall ht₂
  have hval : e.symm (q t) = D.space (t • d) (e.symm y) := by
    apply e.injOn hsrc_t (hsrc _ _ hsrc₀)
    rw [he_t, htrans _ _ (Metric.ball_subset_closedBall ht₃) hsrc₀ hr₀, he₀, hd']
  refine ⟨ht₁, ht₂, hval.symm ▸ (D.Pk _ _).mpr hycl, ?_⟩
  have hpT : Tendsto (fun p : U2 n => t • d + p) (𝓝 0) (𝓝 (t • d)) := by
    have h : Continuous (fun p : U2 n => t • d + p) := continuous_const.add continuous_id
    simpa only [add_zero] using (h.continuousAt (x := (0 : U2 n))).tendsto
  filter_upwards [Metric.closedBall_mem_nhds (0 : U2 n) zero_lt_one,
    hpT.eventually (Metric.isOpen_ball.mem_nhds ht₃)] with p hp hp'
  apply e.injOn (hsrc _ _ hsrc_t) (hsrc _ _ hsrc₀)
  rw [htrans _ _ hp hsrc_t hr_t, htrans _ _ (Metric.ball_subset_closedBall hp') hsrc₀ hr₀,
    he_t, he₀, O5, smul_add, hd', add_assoc]
end OMA.Av
end Jc
section Ip
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {τ : ℝ}
variable {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
set_option maxHeartbeats 800000 in
lemma H4 (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Ah U)))
    {B : P → Al (Ah U) τ} {g : P → Qi U τ}
    {v : P → Bp (Ah U) hτ} (d : ι → P) (w : List ι)
    (hB : ContDiffAt ℝ (w.length : ℕ∞ω) B 0) (hv : ContDiffAt ℝ (w.length : ℕ∞ω) v 0)
    (he : ∀ᶠ p in 𝓝 (0 : P), Au hτ hD (B p) (v p) = g p) :
    Au hτ hD (B 0) (Ag d w v 0) +
      ((A4 w).map (fun s => Cg hτ hD
        (Ag d s.1 B 0) (Ag d s.2 v 0))).sum =
      Ag d w g 0 := by
  letI : NormedAddCommGroup (Bp (Ah U) hτ) := inferInstance
  letI : NormedSpace ℝ (Bp (Ah U) hτ) := inferInstance
  letI : NormedAddCommGroup (Bp (Ah U) hτ →L[ℝ] Qi U τ) := inferInstance
  letI : NormedSpace ℝ (Bp (Ah U) hτ →L[ℝ] Qi U τ) := inferInstance
  let T := L9 hτ hD
  let L := Cg hτ hD (Q := Ah U)
  let X (p : P) := T (v p)
  let Y (p : P) := L (B p) (v p)
  have hX : ContDiffAt ℝ (w.length : ℕ∞ω) X 0 := T.contDiff.contDiffAt.comp 0 hv
  have hY : ContDiffAt ℝ (w.length : ℕ∞ω) Y 0 := by
    have H : ContDiffAt ℝ (w.length : ℕ∞ω) (fun p => L (B p)) 0 := L.contDiff.contDiffAt.comp 0 hB
    exact H.clm_apply hv
  have hE : (fun p => X p + Y p) =ᶠ[𝓝 0] g := he
  have h := De d w hE
  have hx : Ag d w X 0 = T (Ag d w v 0) :=
    (ContinuousLinearMap.Eu T d w hv).symm
  have hy := Nb L d w hB hv
  change Ag d w Y 0 = _ at hy
  unfold Ag at h ⊢ hx hy
  rw [fun_iteratedFDeriv_add_apply hX hY, add_apply, hx, hy] at h
  exact (add_assoc _ _ _).trans h
set_option maxHeartbeats 1200000 in
lemma Mt (hτ : 0 < τ)
    (hD : UniqueDiffOn ℝ (closure (Ah U))) (m : ℕ) (d : ι → P)
    {E : P → U4 n} {F W : P → U3 n}
    {B : P → Al (Ah U) τ} {g : P → Qi U τ}
    {v : P → Bp (Ah U) hτ}
    (hBc : ContDiffAt ℝ (m : ℕ∞ω) B 0) (hgc : ContDiffAt ℝ (m : ℕ∞ω) g 0)
    (hvc : ContDiffAt ℝ (m : ℕ∞ω) v 0) (hB : ∀ p, Ba (B p) (E p))
    (hg : ∀ p z, g p z = F p (An z))
    (he : ∀ᶠ p in 𝓝 (0 : P), Au hτ hD (B p) (v p) = g p ∧
      ∀ z, Bk hτ (v p) z = W p (An z)) :
    ∃ J : List ι → Am n, (∀ w V, (J w).Regular V 0 τ) ∧
      (∀ w, w.length ≤ m → ∀ z ∈ closure U ×ˢ Icc 0 τ,
        (J w).value z = Ag d w (fun p => W p z) 0) ∧
      ∀ w, w.length ≤ m → ∀ z ∈ closure U ×ˢ Icc 0 τ,
        (J w).time z + (J w).spatial (E 0) z =
          Ag d w (fun p => F p z) 0 -
            Eg J ((A4 w).map
              (fun s => (Cc d s.1 E, s.2))) z := by
  let V (w : List ι) := Ag d w v 0
  choose J hJ hJf using fun w : List ι => Fh hτ hD (V w)
  have liftPoint (z : U2 n × ℝ) (hz : z ∈ closure U ×ˢ Icc 0 τ) :
      ∃ q : Bf (Ah U) τ, An q = z :=
    ⟨G1 ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩, (D6 _ _).trans (Prod.eta z)⟩
  have hle (w : List ι) (hw : w.length ≤ m) : (w.length : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hw
  refine ⟨J, hJ, ?_, ?_⟩
  · intro w hw z hz
    obtain ⟨q, rfl⟩ := liftPoint z hz
    rw [(hJf w q).1]
    let L := (Aa.evalCLM q).comp (Bk hτ)
    exact (ContinuousLinearMap.Eu L d w (hvc.of_le (hle w hw))).trans
      (De d w (he.mono fun p hp => hp.2 q))
  · intro w hw z hz
    obtain ⟨q, rfl⟩ := liftPoint z hz
    have H := H4 hτ hD d w
      (hBc.of_le (hle w hw)) (hvc.of_le (hle w hw)) (he.mono fun _ hp => hp.1)
    have Hq := congrArg (fun r : Qi U τ => r q) H
    have hmain : Au hτ hD (B 0) (V w) q =
        (J w).time (An q) + (J w).spatial (E 0) (An q) := by
      rw [Au, _root_.add_apply, Aa.add_apply]
      exact congrArg₂ (· + ·) (hJf w q).2.1.symm
        (Do hτ hD (hB 0) (V w) (J w) (hJ w univ)
          (fun y => ⟨(hJf w y).1, (hJf w y).2.2⟩) q)
    have hsum : (((A4 w).map (fun s => Cg hτ hD
          (Ag d s.1 B 0) (V s.2))).sum : Qi U τ) q =
        Eg J ((A4 w).map
          (fun s => (Cc d s.1 E, s.2))) (An q) := by
      change (Aa.evalCLM q) _ = _
      rw [map_list_sum]
      simp only [Eg, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      obtain ⟨_, _, hsum⟩ := C7 hs
      have hA := Ht d s.1 (hBc.of_le (hle s.1 (by omega))) hB
      exact Do hτ hD hA (V s.2) (J s.2) (hJ s.2 univ)
        (fun y => ⟨(hJf s.2 y).1, (hJf s.2 y).2.2⟩) q
    have hg' := Jb d w (hgc.of_le (hle w hw)) hg q
    change (Au hτ hD (B 0) (V w) + _) q = _ at Hq
    rw [Aa.add_apply, hmain, hsum, hg'] at Hq
    exact eq_sub_iff_add_eq.mpr Hq
def B1 (ε : ℝ) : Option (Fin n) → U2 n × ℝ
  | none => (0, 1)
  | some j => (ε⁻¹ • Pi.single j 1, 0)
set_option maxHeartbeats 800000 in
lemma Am.Regular.Pe {J : Am n}
    (hJ : J.Regular U 0 τ) (D : B5 (U2 n) U) {l ε t : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hIτ : I ⊆ Ioo 0 τ) (ht : t ∈ I)
    {x : U2 n} (hx : x ∈ closure U) (w : List (Option (Fin n))) {u : U3 n}
    (hcd : ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω)
      (fun p : U2 n × ℝ => u (D.space p.1 x, l + t + p.2)) 0)
    (hval : ∀ s ∈ I, J.value (x, s) = Ag (B1 ε) w
      (fun p : U2 n × ℝ => u (D.space p.1 x, l + s + p.2)) 0) :
    J.time (x, t) = Ag (B1 ε) (none :: w)
      (fun p : U2 n × ℝ => u (D.space p.1 x, l + t + p.2)) 0 := by
  let d : Option (Fin n) → U2 n × ℝ := B1 ε
  let f (p : U2 n × ℝ) := u (D.space p.1 x, l + t + p.2)
  let W (s : ℝ) (p : U2 n × ℝ) := u (D.space p.1 x, l + (t + s) + p.2)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), W s =ᶠ[𝓝 (0 : U2 n × ℝ)] fun p => f (s • d none + p) :=
    Eventually.of_forall fun s => Eventually.of_forall fun p => by
      simp only [W, f, d, B1, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add, smul_eq_mul, mul_one]
      congr 2
      ring
  have h := Dt hcd (d none) (D3 d w) he
  change HasDerivAt (fun s => Ag d w (W s) 0)
    (Ag d (none :: w) f 0) 0 at h
  have hshift : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
  have hT : Tendsto (fun s : ℝ => t + s) (𝓝 (0 : ℝ)) (𝓝 t) := by
    simpa only [add_zero] using hshift.continuousAt.tendsto
  have hloc : (fun s => J.value (x, t + s)) =ᶠ[𝓝 0] fun s => Ag d w (W s) 0 :=
    (hT.eventually (hI.mem_nhds ht)).mono (fun s hs => hval (t + s) hs)
  have hj := hJ.Gp hx (hIτ ht)
  have hj' : HasDerivAt (fun s => J.value (x, t + s)) (J.time (x, t)) 0 := by
    have H : HasDerivAt (fun s => J.value (x, s)) (J.time (x, t)) (t + 0) := by
      simpa only [add_zero] using hj
    simpa only [Function.comp_def, mul_one] using H.comp 0 hshift
  exact hj'.unique (h.congr_of_eventuallyEq hloc)
set_option maxHeartbeats 800000 in
lemma Am.Regular.Nq {J : Am n}
    (hJ : J.Regular U 0 τ) (D : B5 (U2 n) U)
    (e : OpenPartialHomeomorph (U2 n) (U2 n)) (he : ContDiffOn ℝ ∞ e.symm e.target)
    (i : Fin n) {j : Fin n} (hj : j ≠ i) {c y : U2 n} {r ε l t : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p z, z ∈ e.source → D.space p z ∈ e.source)
    (htrans : ∀ p z, p ∈ Metric.closedBall 0 1 → z ∈ e.source →
      e z ∈ Metric.closedBall c r → e (D.space p z) = e z + ε • A2 i p)
    (hy : y ∈ e.target) (hyr : y ∈ Metric.ball c r) (hycl : e.symm y ∈ closure U)
    (ht : t ∈ Icc 0 τ) (w : List (Option (Fin n))) {u : U3 n}
    (hcd : ContDiffAt ℝ ((w.length + 1 : ℕ) : ℕ∞ω)
      (fun p : U2 n × ℝ => u (D.space p.1 (e.symm y), l + t + p.2)) 0)
    (hval : ∀ x ∈ closure U, J.value (x, t) = Ag (B1 ε) w
      (fun p : U2 n × ℝ => u (D.space p.1 x, l + t + p.2)) 0) :
    J.gradient (e.symm y, t) (fderiv ℝ e.symm y (Pi.single j 1)) =
      Ag (B1 ε) (some j :: w)
        (fun p : U2 n × ℝ => u (D.space p.1 (e.symm y), l + t + p.2)) 0 := by
  let d : Option (Fin n) → U2 n × ℝ := B1 ε
  let q (s : ℝ) := y + s • (Pi.single j 1 : U2 n)
  let f (p : U2 n × ℝ) := u (D.space p.1 (e.symm y), l + t + p.2)
  let W (s : ℝ) (p : U2 n × ℝ) := u (D.space p.1 (e.symm (q s)), l + t + p.2)
  have H := Ln D e i hj hε hsrc htrans hy hyr hycl
  have hfT : Tendsto (@Prod.fst (U2 n) ℝ) (𝓝 (0 : U2 n × ℝ)) (𝓝 (0 : U2 n)) :=
    continuous_fst.continuousAt
  have hW : ∀ᶠ s in 𝓝 (0 : ℝ), W s =ᶠ[𝓝 (0 : U2 n × ℝ)] fun p => f (s • d (some j) + p) := by
    filter_upwards [H] with s hs
    filter_upwards [hfT.eventually hs.2.2.2] with p hp
    simp only [W, f, d, B1, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add]
    exact congrArg (fun x => u (x, l + t + p.2)) hp
  have h := Dt hcd (d (some j)) (D3 d w) hW
  change HasDerivAt (fun s => Ag d w (W s) 0)
    (Ag d (some j :: w) f 0) 0 at h
  have hloc : (fun s => J.value (e.symm (q s), t)) =ᶠ[𝓝 0] fun s => Ag d w (W s) 0 :=
    H.mono (fun s hs => hval (e.symm (q s)) hs.2.2.1)
  have hq : HasDerivAt q (Pi.single j 1) 0 := by
    simpa only [q, id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y)
  have hq₀ : q 0 = y := by simp [q]
  have heD := (((he y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hD : HasDerivAt (fun s => e.symm (q s)) (fderiv ℝ e.symm y (Pi.single j 1)) 0 :=
    heD.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hx : ∀ᶠ s in 𝓝 (0 : ℝ), e.symm (q s) ∈ closure U := H.mono (fun _ hs => hs.2.2.1)
  have hDx := (hJ.dx (e.symm y, t) ⟨hycl, ht⟩).comp_hasDerivAt_of_eq 0 hD hx (congrArg e.symm hq₀).symm
  exact hDx.unique (h.congr_of_eventuallyEq hloc)
end OMA.Av
end Ip
section M7
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b l τ : ℝ}
set_option maxHeartbeats 2300000 in
lemma Ir
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : U5 U)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hl : a ≤ l) (hr : l + τ ≤ b)
    (hQ : (Ah U).Nonempty) (hD : UniqueDiffOn ℝ (closure (Ah U)))
    (D : B5 (U2 n) U) (e : OpenPartialHomeomorph (U2 n) (U2 n))
    {x : U2 n} {r ε : ℝ} (K : Iz U e x r)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (i : Fin n) (hε : 0 < ε)
    (hsrc : ∀ p z, z ∈ e.source → D.space p z ∈ e.source)
    (htrans : ∀ p z, p ∈ Metric.closedBall 0 1 → z ∈ e.source →
      e z ∈ Metric.closedBall (e x) r → e (D.space p z) = e z + ε • A2 i p)
    (m : ℕ) {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A (A1 U a b))
    (hA : Bz U a b ((m + 1 : ℕ) : ℕ∞ω) A)
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) F (A1 U a b))
    (B₀ : Al (Ah U) τ)
    (hInv : (Ay hτ hD B₀).IsInvertible)
    (hB₀ : Ba B₀ (Bm l A))
    (d₀ : Bp (Ah U) hτ)
    (hd₀ : ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Ah U) →
        Bk hτ d₀ z = u.value (Cf l (An z)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 τ) :
    ∃ I : Set ℝ, IsOpen I ∧ t₀ ∈ I ∧
      ContDiffOn ℝ (m : ℕ∞ω) (fun z => u.value (K.toPhysical z.1, l + z.2))
        (closure K.domain ×ˢ I) := by
  obtain ⟨I, hI, hIc, htI, hIτ, E, G, W, B, g, v, ha, hb, hc, hg, hBc, hgc, hv, hB, hG, hE, heq, hW⟩ :=
    Pb hτ hτ₁ hD hU hUb hS hQ hl hr D m hu hsym hpar
      hA.1 hA.2.1 hA.2.2 hF B₀ hInv hB₀ d₀ hd₀ ht₀
  let d : Option (Fin n) → U2 n × ℝ := B1 ε
  obtain ⟨J, hJ, hJv, hJe⟩ := Mt hτ hD m d hBc hgc hv hB hG heq
  let V := K.domain
  let φ := K.toPhysical
  let ψ := K.fromPhysical
  let liftPoint (z : U2 n × ℝ) := (φ z.1, z.2)
  let chart := Cl φ ψ
  let J' (w : List (Option (Fin n))) := (J w).G5 (closure V) φ
  let C (w : List (Option (Fin n))) := Cc d w E
  let R (w : List (Option (Fin n))) (z : U2 n × ℝ) := Ag d w (fun p => G p z) 0
  let L (w : List (Option (Fin n))) := (A4 w).map (fun s => (chart (C s.1), s.2))
  have hDU := (Lh hU hS).prod (uniqueDiffOn_Icc hτ)
  have hDV := K.uniqueDiff_closure.prod hI.uniqueDiffOn
  have hI' : I ⊆ Icc 0 τ := hIτ.trans Ioo_subset_Icc_self
  have hmap : MapsTo liftPoint (A1 V 0 τ) (A1 U 0 τ) :=
    fun _ hz => ⟨K.mapsTo_closure hz.1, hz.2⟩
  have hmapI : MapsTo liftPoint (closure V ×ˢ I) (closure U ×ˢ I) :=
    fun _ hz => ⟨K.mapsTo_closure hz.1, hz.2⟩
  have hCd : ContDiff ℝ ∞ liftPoint := (K.smooth_toPhysical.comp contDiff_fst).prodMk contDiff_snd
  have hJ' (w : List (Option (Fin n))) : (J' w).Aq V 0 τ :=
    (hJ w U).Ee.G5 K.smooth_toPhysical.contDiffOn
      K.uniqueDiff_closure K.mapsTo_closure
  have hcoef (w : List (Option (Fin n))) (k : ℕ) (hk : k + w.length ≤ m + 1) :
      Bz U 0 τ (k : ℕ∞ω) (C w) := by
    have hle : ((k + w.length : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast hk
    exact ⟨fun i j => Bs d w hDU k ((ha i j).of_le hle) 0,
      fun i => Bs d w hDU k ((hb i).of_le hle) 0,
      Bs d w hDU k (hc.of_le hle) 0⟩
  have hbase : C [] = E 0 := Od d E
  have hA₀ : Bz U 0 τ (m : ℕ∞ω) (E 0) := by
    rw [← hbase]
    exact hcoef [] m (by simp)
  have hchart {k : ℕ} {A' : U4 n}
      (h : Bz U 0 τ (k : ℕ∞ω) A') :
      Bz V 0 τ (k : ℕ∞ω) (chart A') :=
    F0 K.smooth_toPhysical K.smooth_fromPhysical K.mapsTo_closure
      h.1 h.2.1 h.2.2
  have hsmooth {k : ℕ} {f : U3 n} (h : ContDiffOn ℝ (k : ℕ∞ω) f (A1 V 0 τ)) :
      Af (closure V) I k f :=
    .Pv K.uniqueDiff_closure hDV (h.mono (Set.prod_mono Subset.rfl hI'))
  have hpar₀ : U6 (E 0) (A1 U 0 τ) := by
    obtain ⟨c, hc', H⟩ := hpar
    rw [hE]
    exact ⟨c, hc', fun z hz ξ => H _ (Cu hl hr hz) ξ⟩
  have hnormal : ∀ z ∈ closure V ×ˢ I, (chart (E 0)).a i i z ≠ 0 := by
    intro z hz
    exact (J2 K.smooth_toPhysical K.smooth_fromPhysical hpar₀
      (hmap ⟨hz.1, hI' hz.2⟩) (K.left_inv _ hz.1) i).ne'
  have htransport {A' : U4 n} (h : Bz U 0 τ (0 : ℕ∞ω) A')
      (w : List (Option (Fin n))) :
      EqOn ((J' w).spatial (chart A')) (fun z => (J w).spatial A' (liftPoint z)) (A1 V 0 τ) :=
    (hJ w U).Ee.Pw hU K.isOpen_domain K.uniqueDiff_closure
      K.smooth_toPhysical K.smooth_fromPhysical K.mapsTo_closure K.mapsTo_domain
      (fun y hy => (K.left_inv y (subset_closure hy)).eq_of_nhds)
      (fun y hy => K.right_inv y (subset_closure hy)) h.1 h.2.1 h.2.2
  have hAsp : Bz U 0 τ (0 : ℕ∞ω) (E 0) := by
    rw [← hbase]
    exact hcoef [] 0 (by simp)
  have hval (w : List (Option (Fin n))) (hw : w.length ≤ m) (z : U2 n × ℝ) (hz : z ∈ closure U ×ˢ I) :
      (J w).value z = Ag d w (fun p : U2 n × ℝ =>
        u.value (D.space p.1 z.1, l + z.2 + p.2)) 0 :=
    (hJv w hw z ⟨hz.1, hI' hz.2⟩).trans (De d w (hW.mono fun p hp => hp z hz.2))
  have horbit {z : U2 n × ℝ} (hz : z ∈ closure U ×ˢ I) :
      ContDiffAt ℝ (m : ℕ∞ω) (fun p : U2 n × ℝ => u.value (D.space p.1 z.1, l + z.2 + p.2)) 0 := by
    let q := G1 (⟨z.1, hz.1⟩ : closure U) (⟨z.2, hI' hz.2⟩ : Icc (0 : ℝ) τ)
    let T := (Aa.evalCLM q).comp (Bk hτ)
    refine (T.contDiff.contDiffAt.comp 0 hv).congr_of_eventuallyEq ?_
    filter_upwards [heq, hW] with p hp hp'
    have hq : An q = z := (D6 _ _).trans (Prod.eta z)
    have H := hp.2 q
    rw [hq, hp' z hz.2] at H
    exact H.symm
  have htime (w : List (Option (Fin n))) (hw : w.length + 1 ≤ m)
      (z : U2 n × ℝ) (hz : z ∈ closure U ×ˢ I) : (J (none :: w)).value z = (J w).time z := by
    have H := (hJ w U).Pe D hI hIτ hz.2 hz.1 w (ε := ε)
      ((horbit hz).of_le (by exact_mod_cast hw))
      (fun s hs => hval w (by omega) (z.1, s) ⟨hz.1, hs⟩)
    exact (hval (none :: w) (by simpa using hw) z hz).trans H.symm
  have hsystem : ∀ k w, k + w.length ≤ m → Af (closure V) I k (J' w).value := by
    refine Hf K.isOpen_domain K.uniqueDiff_closure hI'
      (u := J') (G := fun w => R w ∘ liftPoint) List.length L i hnormal
      (fun i j => hsmooth ((hchart hA₀).1 i j)) (fun i => hsmooth ((hchart hA₀).2.1 i))
      (hsmooth (hchart hA₀).2.2) ?_ ?_ (fun w _ => hJ' w) ?_ ?_
    · intro w hw
      have hk : (((m - w.length) + w.length : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by
        exact_mod_cast (show (m - w.length) + w.length ≤ m + 1 by omega)
      have H := Bs d w hDU (m - w.length) (hg.of_le hk) 0
      exact hsmooth (H.comp (hCd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hmap)
    · intro w hw p hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, hlt, hsum⟩ := C7 hs
      have H := hchart (hcoef s.1 (m - w.length) (by omega))
      exact ⟨hlt, fun i j => hsmooth (H.1 i j), fun i => hsmooth (H.2.1 i), hsmooth H.2.2⟩
    · intro w hw z hz
      have hz' : z ∈ A1 V 0 τ := ⟨hz.1, hI' hz.2⟩
      have hsum : Eg J' (L w) z =
          Eg J ((A4 w).map (fun s => (C s.1, s.2))) (liftPoint z) := by
        simp only [Eg, L, List.map_map]
        congr 1
        apply List.map_congr_left
        intro s hs
        obtain ⟨_, _, H⟩ := C7 hs
        exact htransport (hcoef s.1 0 (by omega)) s.2 hz'
      change (J w).time (liftPoint z) + (J' w).spatial (chart (E 0)) z = R w (liftPoint z) - _
      rw [htransport hAsp w hz', hsum]
      exact hJe w hw _ (hmap hz')
    · intro w hw
      refine ⟨⟨none :: w, by simp, fun z hz => htime w hw _ (hmapI hz)⟩, ?_⟩
      intro j hj
      refine ⟨some j :: w, by simp, ?_⟩
      intro z hz
      let y := z.1
      let t := z.2
      have hφe := K.germ_toPhysical y hz.1
      have hyEq : φ y = e.symm y := hφe.eq_of_nhds
      have hycl : e.symm y ∈ closure U := hyEq ▸ K.mapsTo_closure hz.1
      have hcd := horbit (z := (e.symm y, t)) ⟨hycl, hz.2⟩
      have H := (hJ w U).Nq D e he i hj hε hsrc htrans
        (K.target_mem hz.1) (K.ball_mem hz.1) hycl (hI' hz.2) w
        (hcd.of_le (by exact_mod_cast hw))
        (fun y hy => hval w (by omega) (y, t) ⟨hy, hz.2⟩)
      change (J (some j :: w)).value (φ y, t) =
        (J w).gradient (φ y, t) (fderivWithin ℝ φ (closure V) y (Pi.single j 1))
      rw [fderivWithin_eq_fderiv (K.uniqueDiff_closure _ hz.1)
        (K.smooth_toPhysical.differentiable (by simp) _), hφe.fderiv_eq (𝕜 := ℝ), hyEq]
      exact (hval (some j :: w) (by simpa using hw) (e.symm y, t) ⟨hycl, hz.2⟩).trans H.symm
  let row (j : ℕ) : List (Option (Fin n)) := List.replicate j none
  have hrow (j : ℕ) : none :: row j = row (j + 1) := (List.replicate_succ (a := none)).symm
  obtain ⟨Y, hY, hYc, hYx⟩ := Ha
    (u := fun j => (J' (row j)).value) (fun k j hj => hsystem k (row j) (by simpa [row] using hj))
  have hcd : ContDiffOn ℝ (m : ℕ∞ω) (J' []).value (closure V ×ˢ I) := by
    rw [show ([] : List (Option (Fin n))) = row 0 from rfl, ← hY 0]
    refine Mo K.isOpen_domain hI hIc hDV hYc hYx ?_
    intro j hj z hz
    rw [hY j, hY (j + 1)]
    have hz' : z ∈ A1 V 0 τ := ⟨hz.1, hI' hz.2⟩
    have H := (hJ' (row j)).dt z hz'
    have hnext := htime (row j) (by simpa [row] using hj) _ (hmapI hz)
    rw [hrow] at hnext
    change (J' (row (j + 1))).value z = (J' (row j)).time z at hnext
    rw [← hnext] at H
    have hi := hIτ hz.2
    exact H.hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  refine ⟨I, hI, htI, hcd.congr ?_⟩
  intro z hz
  have H := hval [] (by simp) _ (hmapI hz)
  have hzero : D.space 0 (φ z.1) = φ z.1 := congrArg Prod.snd (D.at_zero _)
  change u.value (φ z.1, l + z.2) = (J []).value (φ z.1, z.2)
  simpa only [Dr, Prod.fst_zero, Prod.snd_zero, hzero, liftPoint, add_zero] using H.symm
end OMA.Av
end M7
section Jw
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b l τ σ : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
lemma Og {δ : ℝ} (hδ : 0 < δ) (R : ℝ → Prop) (ha : R a)
    (hstep : ∀ x ∈ Icc a b, ∀ t, 0 < t → t ≤ δ → x + t ≤ b → R x → R (x + t)) :
    ∀ c ∈ Icc a b, R c := by
  intro c hc
  rcases hc.1.eq_or_lt with rfl | hac
  · exact ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - a) / δ)
  have hNpos : 0 < (N : ℝ) := (div_pos (sub_pos.mpr hac) hδ).trans hN
  let t := (c - a) / (N : ℝ)
  have ht : 0 < t := div_pos (sub_pos.mpr hac) hNpos
  have htN : (N : ℝ) * t = c - a := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hNpos.ne'
  have htδ : t ≤ δ := (div_le_iff₀ hNpos).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hN).le)
  have hbound (j : ℕ) (hj : j ≤ N) : a + j * t ≤ c := by
    have h := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ N by exact_mod_cast hj) ht.le
    linarith
  have H (j : ℕ) : j ≤ N → R (a + j * t) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      intro hj
      have hj' : j ≤ N := (Nat.le_succ j).trans hj
      have hnext : a + (j + 1 : ℕ) * t = (a + j * t) + t := by
        simp only [Nat.cast_succ]
        ring
      rw [hnext]
      exact hstep (a + j * t) ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le),
        (hbound _ hj').trans hc.2⟩ t ht htδ
        (hnext ▸ hbound _ hj |>.trans hc.2) (ih hj')
  have heq : a + N * t = c := by linarith
  exact heq ▸ H N le_rfl
end OMA.Av
end Jw
section Ml
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b : ℝ}
set_option maxHeartbeats 1200000 in
lemma Pa
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : U5 U)
    (hQ : (Ah U).Nonempty) (hD : UniqueDiffOn ℝ (closure (Ah U)))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A (A1 U a b))
    (ha : ∀ i j, ContDiffOn ℝ 1 (A.a i j) (A1 U a b))
    (hb : ∀ i, ContDiffOn ℝ 1 (A.b i) (A1 U a b))
    (hc : ContDiffOn ℝ 1 A.c (A1 U a b)) (hF : ContDiffOn ℝ 1 F (A1 U a b))
    (hinv : ∀ {l r : ℝ}, a ≤ l → r ≤ b → ∀ (hlr : l < r), r - l ≤ δ →
      ∃ B : Al (Ah U) (r - l),
        (Ay (sub_pos.mpr hlr) hD B).IsInvertible ∧
        Ba B (Bm l A)) :
    ∀ l ∈ Icc a b, ∀ (τ : ℝ) (hτ : 0 < τ), l + τ ≤ b →
      ∃ d : Bp (Ah U) hτ,
        ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 ∨
          z.1.1.space ∈ frontier (Ah U) →
          Bk hτ d z = u.value (Cf l (An z)) := by
  let R (l : ℝ) : Prop := ∀ (τ : ℝ) (hτ : 0 < τ), l + τ ≤ b →
    ∃ d : Bp (Ah U) hτ,
      ∀ z : Bf (Ah U) τ, (Bg z.1 : ℝ) = 0 ∨
        z.1.1.space ∈ frontier (Ah U) →
        Bk hτ d z = u.value (Cf l (An z))
  change ∀ l ∈ Icc a b, R l
  apply Og hδ R
  · intro τ hτ hr
    refine ⟨0, fun z hz => ?_⟩
    rw [map_zero, Aa.zero_apply]
    rcases hz with ht | hx
    · change (An z).2 = 0 at ht
      change 0 = u.value ((An z).1, a + (An z).2)
      rw [ht, add_zero]
      exact (hu.2.2.2 _ (C5 z).1).symm
    · exact (hu.2.2.1 _ ((Dg z).mpr hx) _
        (Cu le_rfl hr (C5 z)).2).symm
  · intro l hl τ hτ hsize hr hind σ hσ hright
    obtain ⟨d, hd⟩ := hind τ hτ hr
    have H : ∃ B₀ : Al (Ah U) τ,
        (Ay hτ hD B₀).IsInvertible ∧
        Ba B₀ (Bm l A) := by
      generalize heq : l + τ = r at hr
      have het : τ = r - l := by linarith
      subst τ
      exact hinv hl.1 hr (sub_pos.mp hτ) hsize
    obtain ⟨B₀, hInv, hB₀⟩ := H
    let D : B5 ℝ U :=
      ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, contDiff_id, contDiff_id⟩
    let κ (_ : ℝ × ℝ) : ℝ := 0
    let θ (q : ℝ × ℝ) := l + q.2
    have hθ : ContDiff ℝ ∞ θ := contDiff_const.add contDiff_snd
    have htime (p : ℝ) : MapsTo (fun s => θ (p, s)) (Icc 0 τ) (Icc a b) ∧
        MapsTo (fun s => θ (p, s)) (Ioo 0 τ) (Ioo a b) := by
      refine ⟨fun s hs => ⟨hl.1.trans (le_add_of_nonneg_right hs.1), (add_le_add_right hs.2 l).trans hr⟩,
        fun s hs => ⟨hl.1.trans_lt (lt_add_of_pos_right l hs.1), (add_lt_add_right hs.2 l).trans_le hr⟩⟩
    have hfix (p : ℝ) : (fun s => κ (p, s)) =ᶠ[𝓝 (0 : ℝ)] 0 ∧
        (fun s => θ (p, s)) =ᶠ[𝓝 (0 : ℝ)] fun s => l + s := ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
    obtain ⟨_, _, _, _, B, g, v, _, _, _, _, _, he⟩ :=
      Df hτ (hsize.trans hδ₁) hD hU hUb hS hQ
        hl.1 hr D 0 (κ := κ) (θ := θ) contDiff_const hθ htime hfix (fun _ => rfl) (fun _ => rfl)
        hu hsym hpar (by simpa using ha) (by simpa using hb) (by simpa using hc) (by simpa using hF)
        B₀ hInv hB₀ d hd
    let t : Icc (0 : ℝ) τ := ⟨τ, right_mem_Icc.mpr hτ.le⟩
    refine ⟨O3 hτ hσ t (v 0), fun z hz => ?_⟩
    let z' := Jn (⟨z.1.1.space, z.2⟩ : closure (Ah U)) t
    rw [Q9, he.self_of_nhds.2 z']
    change u.value ((An z).1, l + τ) = u.value ((An z).1, l + τ + (An z).2)
    rcases hz with ht | hx
    · change (An z).2 = 0 at ht
      rw [ht, add_zero]
    · have hx' := (Dg z).mpr hx
      have hl' : a ≤ l + τ := hl.1.trans (le_add_of_nonneg_right hτ.le)
      exact (hu.2.2.1 _ hx' _ ⟨hl', hr⟩).trans
        (hu.2.2.1 _ hx' _ (Cu hl' hright (C5 z)).2).symm
end OMA.Av
end Ml
section Mk
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b : ℝ}
lemma Iz.Ly
    {e : OpenPartialHomeomorph (U2 n) (U2 n)} {x : U2 n} {r : ℝ}
    (K : Iz U e x r) {l t : ℝ} (hx : x ∈ closure U) (ht : t ∈ Ioo a b)
    {I : Set ℝ} (hI : IsOpen I) (ht' : t - l ∈ I) {m : ℕ} {f : U3 n}
    (h : ContDiffOn ℝ (m : ℕ∞ω) (fun z => f (K.toPhysical z.1, l + z.2))
      (closure K.domain ×ˢ I)) :
    ContDiffWithinAt ℝ (m : ℕ∞ω) f (closure U ×ˢ Ioo a b) (x, t) := by
  let Q := closure U ×ˢ Ioo a b
  let V := closure K.domain ×ˢ I
  let g (z : U2 n × ℝ) := (K.fromPhysical z.1, z.2 - l)
  have hz : (x, t) ∈ Q := ⟨hx, ht⟩
  have hg : ContDiff ℝ (m : ℕ∞ω) g :=
    ((K.smooth_fromPhysical.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hxT : Tendsto (Prod.fst : U2 n × ℝ → U2 n) (𝓝[Q] (x, t)) (𝓝 x) :=
    (continuous_fst.continuousAt (x := (x, t))).tendsto.mono_left nhdsWithin_le_nhds
  have hxQ : Tendsto (Prod.fst : U2 n × ℝ → U2 n) (𝓝[Q] (x, t)) (𝓝[closure U] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxT,
      (show ∀ᶠ z in 𝓝[Q] (x, t), z ∈ Q from self_mem_nhdsWithin).mono fun _ hz => hz.1⟩
  have htT : Tendsto (fun z : U2 n × ℝ => z.2 - l) (𝓝[Q] (x, t)) (𝓝 (t - l)) :=
    ((continuous_snd.sub continuous_const).continuousAt (x := (x, t))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmap : g ⁻¹' V ∈ 𝓝[Q] (x, t) := by
    filter_upwards [hxQ.eventually K.near_mapsTo, htT.eventually (hI.mem_nhds ht')] with z hx' ht''
    exact ⟨hx', ht''⟩
  have hzV : (x, t) ∈ g ⁻¹' V := mem_of_mem_nhdsWithin hz hmap
  have H := (h _ hzV).comp_of_preimage_mem_nhdsWithin (x, t) hg.contDiffAt.contDiffWithinAt hmap
  apply H.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [hxT.eventually K.near_inv] with z hzi
  change f (z.1, z.2) = f (K.toPhysical (K.fromPhysical z.1), l + (z.2 - l))
  rw [show K.toPhysical (K.fromPhysical z.1) = z.1 from hzi]
  rw [add_comm l, sub_add_cancel]
end OMA.Av
end Mk
section Pl
open Set Filter Function As As.PDE Ad Ac
open Km.Analysis.PDE.Ce
open scoped ContDiff NNReal
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ}
lemma Ds {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℝ} {f : U2 n × ℝ → Y} {K M : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r, ∀ w ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ)))
    (hM : ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r, ‖f z‖ ≤ M) :
    ∃ φ : Aa (1 / 2 : ℝ≥0) (Bc (E := U2 n) 0 (r - l)) Y,
      ∀ (x : U2 n) (t : Icc (0 : ℝ) (r - l)), φ (Ai x t) = f (x, l + t) := by
  let g (p : Bc (E := U2 n) 0 (r - l)) : Y := f (p.1.space, l + p.1.time)
  have hmem (p : Bc (E := U2 n) 0 (r - l)) :
      (p.1.space, l + p.1.time) ∈ (univ : Set (U2 n)) ×ˢ Icc l r := by
    have h : p.1.time ∈ Icc 0 (r - l) := p.2
    exact ⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩
  let C : ℝ≥0 := ⟨K * 2, by positivity⟩
  have hgh : HolderWith C (1 / 2 : ℝ≥0) g := by
    intro p q
    have h := hf _ (hmem p) _ (hmem q)
    change dist (g p) (g q) ≤ K * (dist p.1.space q.1.space ^ (1 / 2 : ℝ) +
      dist (l + p.1.time) (l + q.1.time) ^ (1 / 4 : ℝ)) at h
    rw [dist_add_left] at h
    let D := dist p q
    have hd : D = dist p.1.space q.1.space + dist p.1.time q.1.time ^ (1 / 2 : ℝ) := by
      change dist p q = _
      rw [Subtype.dist_eq, Ad.dist_eq]
      simp only [Real.dist_eq, Real.sqrt_eq_rpow]
    have hsD : dist p.1.space q.1.space ^ (1 / 2 : ℝ) ≤ D ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow dist_nonneg
        (by rw [hd]; exact le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)) (by norm_num)
    have htD : dist p.1.time q.1.time ^ (1 / 4 : ℝ) ≤ D ^ (1 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul dist_nonneg]
      exact Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _)
        (by rw [hd]; exact le_add_of_nonneg_left dist_nonneg) (by norm_num)
    have H : dist (g p) (g q) ≤ (C : ℝ) * D ^ (1 / 2 : ℝ) := h.trans (by
      change _ ≤ (K * 2) * D ^ (1 / 2 : ℝ)
      rw [mul_assoc, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hsD htD) hK)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [D, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using H)
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  let gB := BoundedContinuousFunction.ofNormedAddCommGroup g (hgh.continuous hα) M
    (fun p => hM _ (hmem p))
  exact ⟨Aa.Ar gB hgh.memHolder, fun x t => rfl⟩
lemma Oq {l r : ℝ} (hlr : l < r)
    {w θ : U3 n} {g : U2 n × ℝ → U2 n →L[ℝ] ℝ}
    {h : U2 n × ℝ → U2 n →L[ℝ] U2 n →L[ℝ] ℝ}
    (hw : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      ∀ z' ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      dist (w z) (w z') ≤ K * (dist z.1 z'.1 ^ (1 / 2 : ℝ) + dist z.2 z'.2 ^ (1 / 4 : ℝ)))
    (hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      ∀ z' ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      dist (g z) (g z') ≤ K * (dist z.1 z'.1 ^ (1 / 2 : ℝ) + dist z.2 z'.2 ^ (1 / 4 : ℝ)))
    (hh : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      ∀ z' ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      dist (h z) (h z') ≤ K * (dist z.1 z'.1 ^ (1 / 2 : ℝ) + dist z.2 z'.2 ^ (1 / 4 : ℝ)))
    (hθ : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      ∀ z' ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      dist (θ z) (θ z') ≤ K * (dist z.1 z'.1 ^ (1 / 2 : ℝ) + dist z.2 z'.2 ^ (1 / 4 : ℝ)))
    (hθb : ∃ K : ℝ, ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r, |θ z| ≤ K)
    (hz : ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
      HasFDerivWithinAt (fun x => w (x, z.2)) (g z) univ z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) univ z.1 ∧
      HasDerivWithinAt (fun t => w (z.1, t)) (θ z) (Icc l r) z.2)
    (hinit : ∀ x, w (x, l) = 0) :
    ∃ u : Ac (1 / 2 : ℝ≥0) (U2 n) ℝ (sub_pos.mpr hlr),
      ∀ (x : U2 n) (t : Icc (0 : ℝ) (r - l)),
        u (Ai x t) = w (x, l + t) ∧ Ak u (Ai x t) = g (x, l + t) ∧
        Ae u (Ai x t) = h (x, l + t) ∧
        A0 u (Ai x t) = θ (x, l + t) := by
  have hτ : 0 < r - l := sub_pos.mpr hlr
  have hl0 (x : U2 n) : (x, l) ∈ (univ : Set (U2 n)) ×ˢ Icc l r :=
    ⟨mem_univ _, left_mem_Icc.mpr hlr.le⟩
  have hg0 (x : U2 n) : g (x, l) = 0 := by
    have h1 := hasFDerivWithinAt_univ.mp (hz (x, l) (hl0 x)).1
    have h2 : HasFDerivAt (fun y : U2 n => w (y, l)) (0 : U2 n →L[ℝ] ℝ) x := by
      simpa only [hinit] using hasFDerivAt_const (0 : ℝ) x
    exact h1.unique h2
  have hh0 (x : U2 n) : h (x, l) = 0 := by
    have h1 := hasFDerivWithinAt_univ.mp (hz (x, l) (hl0 x)).2.1
    have h2 : HasFDerivAt (fun y : U2 n => g (y, l)) (0 : U2 n →L[ℝ] U2 n →L[ℝ] ℝ) x := by
      simpa only [hg0] using hasFDerivAt_const (0 : U2 n →L[ℝ] ℝ) x
    exact h1.unique h2
  have bound {Y : Type} [NormedAddCommGroup Y] {f : U2 n × ℝ → Y}
      (hf : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
        ∀ z' ∈ (univ : Set (U2 n)) ×ˢ Icc l r,
        dist (f z) (f z') ≤ K * (dist z.1 z'.1 ^ (1 / 2 : ℝ) + dist z.2 z'.2 ^ (1 / 4 : ℝ)))
      (h0 : ∀ x, f (x, l) = 0) : ∃ M : ℝ, ∀ z ∈ (univ : Set (U2 n)) ×ˢ Icc l r, ‖f z‖ ≤ M := by
    obtain ⟨K, hK, hf⟩ := hf
    refine ⟨K * (r - l) ^ (1 / 4 : ℝ), fun z hz' => ?_⟩
    have H := hf z hz' (z.1, l) (hl0 z.1)
    simp only [h0, dist_zero_right, dist_self] at H
    rw [Real.zero_rpow (by norm_num), zero_add] at H
    refine H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ (by norm_num)) hK)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz'.2.1)]
    linarith [hz'.2.2]
  obtain ⟨Mw, hMw⟩ := bound (f := w) hw hinit
  obtain ⟨Mg, hMg⟩ := bound (f := g) hg hg0
  obtain ⟨Mh, hMh⟩ := bound (f := h) hh hh0
  obtain ⟨Mθ, hMθ⟩ := hθb
  obtain ⟨Kw, hKw, hw⟩ := hw
  obtain ⟨Kg, hKg, hg⟩ := hg
  obtain ⟨Kh, hKh, hh⟩ := hh
  obtain ⟨Kθ, hKθ, hθ⟩ := hθ
  obtain ⟨φw, hφw⟩ := Ds hKw hw hMw
  obtain ⟨φg, hφg⟩ := Ds hKg hg hMg
  obtain ⟨φh, hφh⟩ := Ds hKh hh hMh
  obtain ⟨φθ, hφθ⟩ := Ds hKθ hθ
    (fun z hz' => by simpa only [Real.norm_eq_abs] using hMθ z hz')
  have hin (t : Icc (0 : ℝ) (r - l)) (x : U2 n) :
      (x, l + (t : ℝ)) ∈ (univ : Set (U2 n)) ×ˢ Icc l r :=
    ⟨mem_univ _, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hx (t : Icc (0 : ℝ) (r - l)) (x : U2 n) :
      HasFDerivAt (fun y => φw.toBoundedContinuousFunction (Ai y t))
        (φg.toBoundedContinuousFunction (Ai x t)) x := by
    have H := hasFDerivWithinAt_univ.mp (hz (x, l + t) (hin t x)).1
    simpa only [Aa.toBoundedContinuousFunction_apply, hφw, hφg] using H
  have hxx (t : Icc (0 : ℝ) (r - l)) (x : U2 n) :
      HasFDerivAt (fun y => φg.toBoundedContinuousFunction (Ai y t)) (φh (Ai x t)) x := by
    have H := hasFDerivWithinAt_univ.mp (hz (x, l + t) (hin t x)).2.1
    simpa only [Aa.toBoundedContinuousFunction_apply, hφg, hφh] using H
  have ht (x : U2 n) (t : Icc (0 : ℝ) (r - l)) :
      HasDerivWithinAt (At hτ.le φw.toBoundedContinuousFunction x) (φθ (Ai x t))
        (Icc 0 (r - l)) t := by
    have H : HasDerivWithinAt (fun s => w (x, s)) (θ (x, l + t)) (Icc l r) (l + t) :=
      (hz (x, l + t) (hin t x)).2.2
    have hshift : HasDerivWithinAt (fun s : ℝ => l + s) 1 (Icc 0 (r - l)) (t : ℝ) :=
      ((hasDerivAt_id (t : ℝ)).const_add l).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => l + s) (Icc 0 (r - l)) (Icc l r) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have Hc := HasDerivWithinAt.comp (t : ℝ) H hshift hmaps
    refine HasDerivWithinAt.congr (f := fun s : ℝ => w (x, l + s)) ?_ (fun s hs => ?_) ?_
    · simpa only [Function.comp_def, mul_one, hφθ] using Hc
    · rw [A9 hτ.le _ x ⟨s, hs⟩, Aa.toBoundedContinuousFunction_apply]
      exact hφw x ⟨s, hs⟩
    · rw [A9 hτ.le _ x t, Aa.toBoundedContinuousFunction_apply]
      exact hφw x t
  refine ⟨Ac.mk φw.toBoundedContinuousFunction φg.toBoundedContinuousFunction
    φh φθ hx hxx ht, fun x t => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Ac.mk_apply, Aa.toBoundedContinuousFunction_apply]
    exact hφw x t
  · rw [Me, Aa.toBoundedContinuousFunction_apply]
    exact hφg x t
  · rw [Fk]
    exact hφh x t
  · rw [No]
    exact hφθ x t
def Gr {E : Type} [PseudoMetricSpace E] (Q : Set (U2 n × ℝ))
    (f : U2 n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
    dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))
def Kn (W U : Set (U2 n)) (a b : ℝ) (A : U4 n)
    (F v : U3 n) : Prop :=
  ∃ (τ : U3 n) (g : U2 n × ℝ → U2 n →L[ℝ] ℝ)
    (h : U2 n × ℝ → U2 n →L[ℝ] U2 n →L[ℝ] ℝ) (Q : Set (U2 n × ℝ)),
    Q = W ×ˢ Icc a b ∧ Gr Q v ∧ Gr Q g ∧ Gr Q h ∧ Gr Q τ ∧
    (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0
abbrev Qx (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev A5 (U : Set (U2 n)) : Set (Qx n) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' U
set_option maxHeartbeats 1600000 in
lemma I6
    {U : Set (U2 n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hD : UniqueDiffOn ℝ (closure (A5 U)))
    {l r : ℝ} (hlr : l < r) (A : U4 n) (hsym : ∀ i j, A.a i j = A.a j i)
    {lam Lam : ℝ} (hlam : 0 < lam)
    (aa : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Bc (E := Qx n) 0 (r - l)) ℝ)
    (bb : Fin n → Aa (1 / 2 : ℝ≥0) (Bc (E := Qx n) 0 (r - l)) ℝ)
    (cc : Aa (1 / 2 : ℝ≥0) (Bc (E := Qx n) 0 (r - l)) ℝ)
    (hell : ∀ x ∈ closure (A5 U), ∀ t : Icc (0 : ℝ) (r - l),
      Dl lam Lam (Matrix.of fun i j => aa i j (Ai x t)))
    (hA : ∀ x ∈ closure (A5 U), ∀ (t : Icc (0 : ℝ) (r - l)) (i j : Fin n),
      aa i j (Ai x t) = A.a i j (EuclideanSpace.equiv (Fin n) ℝ x, l + t))
    (hB : ∀ x ∈ closure (A5 U), ∀ (t : Icc (0 : ℝ) (r - l)) (i : Fin n),
      bb i (Ai x t) = A.b i (EuclideanSpace.equiv (Fin n) ℝ x, l + t))
    (hC : ∀ x ∈ closure (A5 U), ∀ t : Icc (0 : ℝ) (r - l),
      cc (Ai x t) = A.c (EuclideanSpace.equiv (Fin n) ℝ x, l + t))
    (hsolve : ∀ G : U3 n, Gr (closure U ×ˢ Icc l r) G →
      (∀ x ∈ frontier U, G (x, l) = 0) → ∃ w, Kn univ U l r A G w) :
    (Bv (sub_pos.mpr hlr) hD aa (fun i => -bb i) (-cc)).IsInvertible := by
  have hτ : 0 < r - l := sub_pos.mpr hlr
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hQne : (A5 U).Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    refine ⟨e.symm x, ?_⟩
    change e (e.symm x) ∈ U
    rwa [e.apply_symm_apply]
  have hecl (x : Qx n) : x ∈ closure (A5 U) ↔ e x ∈ closure U := by
    change x ∈ closure (e.toHomeomorph ⁻¹' U) ↔ _
    rw [← e.toHomeomorph.preimage_closure]
    rfl
  have hefr (x : Qx n) : x ∈ frontier (A5 U) ↔ e x ∈ frontier U := by
    change x ∈ frontier (e.toHomeomorph ⁻¹' U) ↔ _
    rw [← e.toHomeomorph.preimage_frontier]
    rfl
  have hQo : IsOpen (A5 U) := hU.preimage e.continuous
  have hQb : Bornology.IsBounded (A5 U) := by
    have h : A5 U = e.symm '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ U
        rwa [e.apply_symm_apply]
    rw [h]
    exact e.symm.lipschitz.isBounded_image hUb
  have hclipr (t : Icc (0 : ℝ) (r - l)) : l + (t : ℝ) ∈ Icc l r :=
    ⟨le_add_of_nonneg_right t.2.1, by linarith [t.2.2]⟩
  refine Nc (sub_pos.mpr hlr) hD aa (fun i => -bb i) (-cc)
    (Oe (sub_pos.mpr hlr) hQo hQb hD aa (fun i => -bb i) (-cc) hlam hell) ?_
  apply N5 hQne hD aa (fun i => -bb i) (-cc)
  intro f hf
  let eS : U2 n →L[ℝ] Qx n := e.symm.toContinuousLinearMap
  let f' : Aa (1 / 2 : ℝ≥0) (Bc (E := U2 n) 0 (r - l)) ℝ :=
    Aa.B7 _ (Ca eS.lipschitz) f
  let G : U3 n := fun z => At hτ.le f' z.1 (z.2 - l)
  have hGval (y : U2 n) (t : Icc (0 : ℝ) (r - l)) :
      G (y, l + t) = f (Ai (e.symm y) t) := by
    change At hτ.le f' y (l + t - l) = _
    rw [add_sub_cancel_left, A9, Aa.E4,
      Be]
    rfl
  have hG : Gr (closure U ×ˢ Icc l r) G := by
    obtain ⟨K, hK0, hKf⟩ := Cp hτ.le f' U
    refine ⟨K, hK0, fun z hz w hw => ?_⟩
    have hz' : (z.1, z.2 - l) ∈ closure U ×ˢ Icc 0 (r - l) :=
      ⟨hz.1, sub_nonneg.mpr hz.2.1, sub_le_sub_right hz.2.2 _⟩
    have hw' : (w.1, w.2 - l) ∈ closure U ×ˢ Icc 0 (r - l) :=
      ⟨hw.1, sub_nonneg.mpr hw.2.1, sub_le_sub_right hw.2.2 _⟩
    have H := hKf _ hz' _ hw'
    change dist (G z) (G w) ≤
      K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist (z.2 - l) (w.2 - l) ^ (1 / 4 : ℝ)) at H
    simpa only [dist_sub_right] using H
  have hG0 (y : U2 n) (hy : y ∈ frontier U) : G (y, l) = 0 := by
    have h0 := hGval y ⟨0, left_mem_Icc.mpr hτ.le⟩
    rw [show l + ((⟨0, left_mem_Icc.mpr hτ.le⟩ : Icc (0 : ℝ) (r - l)) : ℝ) = l from add_zero l] at h0
    rw [h0]
    exact hf (e.symm y) ((hefr _).mpr (by rwa [e.apply_symm_apply]))
  obtain ⟨w, θ, g, h, _, rfl, hw, hg, hh, hθ, hθb, hz, hlat, hinit⟩ := hsolve G hG hG0
  obtain ⟨uP, hfield⟩ := Oq hlr hw hg hh hθ hθb
    (fun z hz' => ⟨(hz z hz').1, (hz z hz').2.1, (hz z hz').2.2.1⟩)
    (fun x => hinit x (mem_univ x))
  let u : Ac (1 / 2 : ℝ≥0) (Qx n) ℝ (sub_pos.mpr hlr) :=
    E3 (1 / 2 : ℝ≥0) ℝ (sub_pos.mpr hlr) e.toContinuousLinearMap uP
  have hval (y : Qx n) (t : Icc (0 : ℝ) (r - l)) : u (Ai y t) = w (e y, l + t) := by
    rw [Ol, Be]
    exact (hfield (e y) t).1
  have hE (i : Fin n) : e.toContinuousLinearMap (EuclideanSpace.single i 1) = Pi.single i 1 :=
    rfl
  have hgrad (y : Qx n) (t : Icc (0 : ℝ) (r - l)) (i : Fin n) :
      Ak u (Ai y t) (EuclideanSpace.single i 1) =
        g (e y, l + t) (Pi.single i 1) := by
    rw [Fx, Be, ContinuousLinearMap.comp_apply, hE]
    exact congrArg (fun L : U2 n →L[ℝ] ℝ => L (Pi.single i 1)) (hfield (e y) t).2.1
  have hhess (y : Qx n) (t : Icc (0 : ℝ) (r - l)) (i j : Fin n) :
      Ae u (Ai y t) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = h (e y, l + t) (Pi.single i 1) (Pi.single j 1) := by
    rw [Ec, Be]
    change Ae uP (Ai (e y) t)
      (e.toContinuousLinearMap (EuclideanSpace.single i 1))
      (e.toContinuousLinearMap (EuclideanSpace.single j 1)) = _
    rw [hE, hE]
    exact congrArg (fun L : U2 n →L[ℝ] U2 n →L[ℝ] ℝ => L (Pi.single i 1) (Pi.single j 1))
      (hfield (e y) t).2.2.1
  have htime (y : Qx n) (t : Icc (0 : ℝ) (r - l)) :
      A0 u (Ai y t) = θ (e y, l + t) := by
    rw [Hp, Be]
    exact (hfield (e y) t).2.2.2
  refine ⟨u, Fa.mpr ⟨fun y => ?_, fun y hy t => ?_⟩, fun p => ?_⟩
  · have h0 := hval y ⟨0, left_mem_Icc.mpr hτ.le⟩
    rw [show l + ((⟨0, left_mem_Icc.mpr hτ.le⟩ : Icc (0 : ℝ) (r - l)) : ℝ) = l from add_zero l] at h0
    exact h0.trans (hinit _ (mem_univ _))
  · exact (hval y t).trans (hlat _ ((hefr y).mp hy) _ (hclipr t))
  · let x := p.1.1.space
    let t := Bg p.1
    have hx : x ∈ closure (A5 U) := p.2
    have hP := (hz (e x, l + t) ⟨mem_univ _, hclipr t⟩).2.2.2 ((hecl x).mp hx)
    have hfx : f (Ai x t) = G (e x, l + t) := by
      rw [hGval, e.symm_apply_apply]
    have hswap :
        (∑ i, ∑ j, A.a i j (e x, l + t) * h (e x, l + t) (Pi.single i 1) (Pi.single j 1)) =
        (∑ i, ∑ j, A.a i j (e x, l + t) * h (e x, l + t) (Pi.single j 1) (Pi.single i 1)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    rw [← A3 p.1, By]
    change A0 u (Ai x t) -
      ((∑ i, ∑ j, aa i j (Ai x t) * Ae u (Ai x t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, (-bb i) (Ai x t) * Ak u (Ai x t) (EuclideanSpace.single i 1)) +
      (-cc) (Ai x t) * u (Ai x t)) = f (Ai x t)
    have hA' (i j : Fin n) : aa i j (Ai x t) = A.a i j (e x, l + t) := hA x hx t i j
    have hB' (i : Fin n) : bb i (Ai x t) = A.b i (e x, l + t) := hB x hx t i
    have hC' : cc (Ai x t) = A.c (e x, l + t) := hC x hx t
    simp only [htime, hhess, hgrad, hval, hA', hB', hC', Aa.neg_apply,
      hswap, hfx, neg_mul, Finset.sum_neg_distrib]
    linarith only [hP]
set_option maxHeartbeats 1600000 in
lemma Eb
    {U : Set (U2 n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    (hD : UniqueDiffOn ℝ (closure (A5 U)))
    {a b : ℝ} (hab : a < b) (A : U4 n)
    (hpar : U6 A (closure U ×ˢ Icc a b))
    (hsym : ∀ i j, A.a i j = A.a j i) (ha : ∀ i j, Bd U a b (A.a i j))
    (hb : ∀ i, Bd U a b (A.b i)) (hc : Bd U a b A.c)
    (hshort : ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : U3 n, Gr (closure U ×ˢ Icc l s) G →
      (∀ x ∈ frontier U, G (x, l) = 0) → ∃ w, Kn univ U l s A G w) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {l r : ℝ}, a ≤ l → r ≤ b → ∀ (hlr : l < r), r - l ≤ δ →
        ∃ B : Al (A5 U) (r - l),
          (Ay (sub_pos.mpr hlr) hD B).IsInvertible ∧
          ∀ z : Bf (A5 U) (r - l),
            let p := ((An z).1, l + (An z).2)
            (∀ i j, B.1 i j z = A.a i j p) ∧ (∀ i, B.2.1 i z = -A.b i p) ∧ B.2.2 z = -A.c p := by
  obtain ⟨δ₀, hδ₀, hs⟩ := hshort
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hecl (x : Qx n) : x ∈ closure (A5 U) ↔ e x ∈ closure U := by
    change x ∈ closure (e.toHomeomorph ⁻¹' U) ↔ _
    rw [← e.toHomeomorph.preimage_closure]
    rfl
  have hK : IsCompact (closure U ×ˢ Icc a b) := hUb.isCompact_closure.prod isCompact_Icc
  obtain ⟨lam, Lam, hlam, hLam, hEll⟩ :=
    Op hK hpar hsym (fun i j => (ha i j).continuousOn)
  have extend {G : U3 n} (hG : Bd U a b G) :=
    let ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
    K8 hUne hab.le hG
      (le_max_left 0 C) (fun z hz => (hC z hz).trans (le_max_right 0 C))
  choose Ma hMa extA using fun i j => extend (ha i j)
  choose Mb hMb extB using fun i => extend (hb i)
  obtain ⟨Mc, hMc, extC⟩ := extend hc
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, ?_⟩
  intro l r hl hr hlr hsize
  have hτ : 0 < r - l := sub_pos.mpr hlr
  choose aa haa EA using fun i j => extA i j l (r - l) hτ
  choose bb hbb EB using fun i => extB i l (r - l) hτ
  obtain ⟨cc, hcc, EC⟩ := extC l (r - l) hτ
  have hclip (t : Icc (0 : ℝ) (r - l)) : l + (t : ℝ) ∈ Icc a b :=
    ⟨hl.trans (le_add_of_nonneg_right t.2.1), (show l + (t : ℝ) ≤ r by linarith [t.2.2]).trans hr⟩
  have hA (x : Qx n) (hx : x ∈ closure (A5 U)) (t : Icc (0 : ℝ) (r - l))
      (i j : Fin n) : aa i j (Ai x t) = A.a i j (e x, l + t) := by
    simpa only [projIcc_of_mem hab.le (hclip t)] using EA i j x hx t
  have hB (x : Qx n) (hx : x ∈ closure (A5 U)) (t : Icc (0 : ℝ) (r - l))
      (i : Fin n) : bb i (Ai x t) = A.b i (e x, l + t) := by
    simpa only [projIcc_of_mem hab.le (hclip t)] using EB i x hx t
  have hC (x : Qx n) (hx : x ∈ closure (A5 U)) (t : Icc (0 : ℝ) (r - l)) :
      cc (Ai x t) = A.c (e x, l + t) := by
    simpa only [projIcc_of_mem hab.le (hclip t)] using EC x hx t
  have hell (x : Qx n) (hx : x ∈ closure (A5 U)) (t : Icc (0 : ℝ) (r - l)) :
      Dl lam Lam (Matrix.of fun i j => aa i j (Ai x t)) := by
    have hp := hEll (e x, l + t) ⟨(hecl x).mp hx, hclip t⟩
    have heq : (Matrix.of fun i j => aa i j (Ai x t)) =
        Matrix.of fun i j => A.a i j (e x, l + t) := by
      ext i j
      exact hA x hx t i j
    rw [heq, Nj]
    exact ⟨hlam, hLam, hp⟩
  refine ⟨(fun i j => C9 (aa i j), fun i => C9 (-bb i), C9 (-cc)), ?_, ?_⟩
  · rw [G7 (sub_pos.mpr hlr) hD aa (fun i => -bb i) (-cc)]
    exact I6 hU hUb hUne hD hlr A hsym hlam aa bb cc hell
      hA hB hC (hs l r hl hlr hr (hsize.trans (min_le_left _ _)))
  · intro z
    have hx : z.1.1.space ∈ closure (A5 U) := z.2
    have hz : z.1 = Ai z.1.1.space (Bg z.1) := (A3 z.1).symm
    have hpoint : ((An z).1, l + (An z).2) =
        (e z.1.1.space, l + ((Bg z.1 : Icc (0 : ℝ) (r - l)) : ℝ)) := rfl
    dsimp only
    rw [hpoint]
    refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
    · change C9 (aa i j) z = _
      rw [Ep, hz]
      exact hA _ hx _ i j
    · change C9 (-bb i) z = _
      rw [Ep, hz, Aa.neg_apply]
      exact congrArg Neg.neg (hB _ hx _ i)
    · change C9 (-cc) z = _
      rw [Ep, hz, Aa.neg_apply]
      exact congrArg Neg.neg (hC _ hx _)
end OMA.Av
end Pl
section Sy
open Set Filter Function As As.PDE Ad
open scoped ContDiff NNReal Topology
namespace OMA.Av
open OMA.S_mo_455308
variable {n : ℕ} {U : Set (U2 n)} {a b : ℝ}
set_option maxHeartbeats 1300000 in
lemma O8
    (hn : 0 < n) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hS : U5 U)
    (m : ℕ) {A : U4 n} {F : U3 n} {u : Am n}
    (hu : u.Gs U a b A F) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A (A1 U a b))
    (hA : Bz U a b ((m + 1 : ℕ) : ℕ∞ω) A)
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) F (A1 U a b))
    (hshort : ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : U3 n, Gr (closure U ×ˢ Icc l s) G →
      (∀ x ∈ frontier U, G (x, l) = 0) → ∃ w, Kn univ U l s A G w) :
    ContDiffOn ℝ (m : ℕ∞ω) u.value (closure U ×ˢ Ioo a b) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hab := ht.1.trans ht.2
  have hUne := closure_nonempty_iff.mp ⟨x, hx⟩
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hD : UniqueDiffOn ℝ (closure (Ah U)) := by
    change UniqueDiffOn ℝ (closure (E.toHomeomorph ⁻¹' U))
    rw [← E.toHomeomorph.preimage_closure U]
    exact E.uniqueDiffOn_preimage_iff.mpr (Lh hU hS)
  have hQ : (Ah U).Nonempty := by
    obtain ⟨y, hy⟩ := hUne
    refine ⟨E.symm y, ?_⟩
    change E (E.symm y) ∈ U
    rwa [E.apply_symm_apply]
  have hm : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
  have holder {g : U3 n} (hg : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) g (A1 U a b)) :
      Bd U a b g := .Pv hU hUb hS (hg.of_le hm)
  obtain ⟨δ, hδ, hδ₁, hinv⟩ := Eb
    hU hUb hUne hD hab A hpar hsym (fun i j => holder (hA.1 i j))
    (fun i => holder (hA.2.1 i)) (holder hA.2.2) hshort
  have htrace := Pa hU hUb hS hQ hD hδ hδ₁ hu hsym hpar
    (fun i j => (hA.1 i j).of_le hm) (fun i => (hA.2.1 i).of_le hm) (hA.2.2.of_le hm) (hF.of_le hm) hinv
  let ρ := min (δ / 2) (min (t - a) (b - t))
  have hρ : 0 < ρ := lt_min (half_pos hδ) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hρδ : ρ ≤ δ / 2 := min_le_left _ _
  have hρa : ρ ≤ t - a := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ b - t := (min_le_right _ _).trans (min_le_right _ _)
  let l := t - ρ
  let r := t + ρ
  have hl : a ≤ l := by dsimp only [l]; linarith
  have hr : r ≤ b := by dsimp only [r]; linarith
  have hlr : l < r := by dsimp only [l, r]; linarith
  have hsize : r - l ≤ δ := by dsimp only [l, r]; linarith
  have ht' : t - l ∈ Ioo 0 (r - l) := by constructor <;> dsimp only [l, r] <;> linarith
  have hright : l + (r - l) ≤ b := by linarith
  obtain ⟨B₀, hInv, hB₀⟩ := hinv hl hr hlr hsize
  have hτ := sub_pos.mpr hlr
  obtain ⟨d, hd⟩ := htrace l ⟨hl, hlr.le.trans hr⟩ (r - l) hτ hright
  obtain ⟨e, i, hxe, he, he', hside⟩ := Pp hn hU hS hx
  obtain ⟨r', ε, E', hr', hε, hE', hE'Inv, hE'p, hE'₀, hE'U, hsrc, htrans⟩ :=
    Ji e i hxe he he' hside
  let D : B5 (U2 n) U := ⟨E', hE'p, hE'₀, hE'U, hE', hE'Inv⟩
  obtain ⟨K⟩ := Pq hx hxe i he he' hside (half_pos hr')
  obtain ⟨I, hI, htI, h⟩ := Ir hU hUb hS hτ
    (hsize.trans hδ₁) hl hright hQ hD D e K he' i hε hsrc htrans m hu hsym hpar hA hF B₀ hInv hB₀ d hd ht'
  exact K.Ly hx ht hI htI h
lemma Ur (n : ℕ) (hn : 0 < n)
    (H : ∀ {E : Type} [PseudoMetricSpace E], Set (U2 n × ℝ) → (U2 n × ℝ → E) → Prop)
    (hH : ∀ (E : Type) [PseudoMetricSpace E] (Q : Set (U2 n × ℝ)) (f : U2 n × ℝ → E),
      H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
        dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ)))
    (S : Set (U2 n) → Set (U2 n) → ℝ → ℝ → U4 n → U3 n → U3 n → Prop)
    (hS : ∀ W U a b A F v, S W U a b A F v ↔ ∃ (τ : U3 n) (g : U2 n × ℝ → U2 n →L[ℝ] ℝ)
      (h : U2 n × ℝ → U2 n →L[ℝ] U2 n →L[ℝ] ℝ) (Q : Set (U2 n × ℝ)),
      Q = W ×ˢ Icc a b ∧ H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧ (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
      (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
        HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
        HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
        (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
          (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0)
    (U : Set (U2 n)) (a b : ℝ) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hB : U5 U) (m : ℕ) (r : ℕ∞ω) (A : U4 n) (F v : U3 n)
    (Q : Set (U2 n × ℝ)) (hr : r = ((m + 1 : ℕ) : ℕ∞ω)) (hQ : Q = closure U ×ˢ Icc a b)
    (hv : S (closure U) U a b A F v) (hsym : ∀ i j, A.a i j = A.a j i)
    (hpar : U6 A Q)
    (ha : ∀ i j, ContDiffOn ℝ r (A.a i j) Q) (hb : ∀ i, ContDiffOn ℝ r (A.b i) Q)
    (hc : ContDiffOn ℝ r A.c Q) (hF : ContDiffOn ℝ r F Q)
    (hshort : ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : U3 n, H (closure U ×ˢ Icc l s) G → (∀ x ∈ frontier U, G (x, l) = 0) →
      ∃ w, S univ U l s A G w) :
    ContDiffOn ℝ (m : ℕ∞ω) v (closure U ×ˢ Ioo a b) := by
  subst hr hQ
  have hH' : ∀ {E : Type} [PseudoMetricSpace E] (Q : Set (U2 n × ℝ)) (f : U2 n × ℝ → E),
      H Q f ↔ Gr Q f := fun Q f => hH _ Q f
  have hS' : ∀ W U a b A F v, S W U a b A F v ↔ Kn W U a b A F v := by
    intro W U a b A F v
    rw [hS]
    simp only [Kn, hH']
  obtain ⟨τ, g, h, Q, rfl, h1, h2, h3, h4, -, hz, hbd, hinit⟩ := (hS' _ _ _ _ _ _ _).mp hv
  have hu : (⟨v, g, h, τ⟩ : Am n).Gs U a b A F :=
    ⟨⟨h1, h2, h3, h4, fun z hz' => (hz z hz').1, fun z hz' => (hz z hz').2.1,
      fun z hz' => (hz z hz').2.2.1⟩,
      fun z hz' => (hz z hz').2.2.2 (show z ∈ closure U ×ˢ Icc a b from hz').1, hbd, hinit⟩
  refine O8 hn hU hUb hB m hu hsym hpar (And.intro ha (And.intro hb hc)) hF ?_
  obtain ⟨δ, hδ, hs⟩ := hshort
  refine ⟨δ, hδ, fun l s hl hls hsb hsz G hG hG0 => ?_⟩
  obtain ⟨w, hw⟩ := hs l s hl hls hsb hsz G ((hH' _ _).mpr hG) hG0
  exact ⟨w, (hS' _ _ _ _ _ _ _).mp hw⟩
end OMA.Av
end Sy
end
theorem OMA.solution : OMA.R_mo_455308_R2.H2 := OMA.Av.Ur
