import OMAReductions.R_mo_455308_R2_H1_R1
-- Step R2.H1.R1.H1 of mo-455308: the frozen heat inverse (constant coefficients on the whole space, Duhamel potential)
-- Credit: @magician-blue
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Sqrt.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Pow/Real.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/IteratedFDeriv/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Pow/Bounds.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Normed.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Two.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Iterated.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Trace.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Normed/Operator/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Bilinear.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/CompSpatial.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/ToQuadraticForm.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Operator.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ParabolicEllipticSchauder/CauchyProblem/FrozenSolver.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/ContDiff/Integrable.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Convolution/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/ContDiff/Convolution.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/InnerProductSpace/Laplacian/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/Bounds.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/ApproximateIdentity.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/Deriv/RescaledProfile.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/GaussianDecay.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/Derivatives.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/HeatEquation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/ParametricIntegral/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Integrals/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Integral/IntervalIntegral/PowerBounds.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/DuhamelPotential/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/DuhamelPotential/Gradient.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/CauchyPotential.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/DuhamelPotential/HeatEquation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/DuhamelPotential/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/DuhamelPotential/Basic.lean
namespace OMA.Mo455308
end OMA.Mo455308
noncomputable section
section ImportedTaucetiAnalysisPdeParabolicSpacetimeBasic
section
noncomputable section
open Set Metric
open scoped NNReal
namespace TauCeti
abbrev ParabolicTime : Type := Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)
abbrev ParabolicSpaceTime (E : Type*) : Type _ := WithLp 1 (E × ParabolicTime)
namespace ParabolicSpaceTime
variable {E : Type*}
def ofCoords (x : E) (t : ℝ) : ParabolicSpaceTime E :=
  WithLp.toLp 1 (x, Snowflaking.toSnowflaking t)
def space (p : ParabolicSpaceTime E) : E := p.fst
def time (p : ParabolicSpaceTime E) : ℝ := p.snd.ofSnowflaking
@[simp]
theorem space_ofCoords (x : E) (t : ℝ) : (ofCoords x t).space = x := (rfl)
@[simp]
theorem time_ofCoords (x : E) (t : ℝ) : (ofCoords x t).time = t := (rfl)
@[simp]
theorem ofCoords_space_time (p : ParabolicSpaceTime E) : ofCoords p.space p.time = p := (rfl)
def slab (a b : ℝ) : Set (ParabolicSpaceTime E) := time ⁻¹' Icc a b
@[simp]
theorem mem_slab {a b : ℝ} {p : ParabolicSpaceTime E} : p ∈ slab a b ↔ p.time ∈ Icc a b :=
  Iff.rfl
def slabMk {a b : ℝ} (x : E) (t : Icc a b) : slab (E := E) a b :=
  ⟨ofCoords x t, t.2⟩
@[simp]
theorem space_slabMk {a b : ℝ} (x : E) (t : Icc a b) :
    (slabMk x t : ParabolicSpaceTime E).space = x :=
  (rfl)
@[simp]
theorem time_slabMk {a b : ℝ} (x : E) (t : Icc a b) :
    (slabMk x t : ParabolicSpaceTime E).time = t :=
  (rfl)
def slabTime {a b : ℝ} (p : slab (E := E) a b) : Icc a b :=
  ⟨(p : ParabolicSpaceTime E).time, p.2⟩
@[simp]
theorem coe_slabTime {a b : ℝ} (p : slab (E := E) a b) :
    (slabTime p : ℝ) = (p : ParabolicSpaceTime E).time :=
  (rfl)
@[simp]
theorem slabTime_slabMk {a b : ℝ} (x : E) (t : Icc a b) : slabTime (slabMk x t) = t :=
  (rfl)
@[simp]
theorem slabMk_space_slabTime {a b : ℝ} (p : slab (E := E) a b) :
    slabMk (p : ParabolicSpaceTime E).space (slabTime p) = p :=
  (rfl)
@[simp]
theorem inclusion_slabMk {a b a' b' : ℝ} (h : slab (E := E) a' b' ⊆ slab a b) (x : E)
    (t : Icc a' b') :
    inclusion h (slabMk x t) = slabMk x ⟨t, by simpa using h (slabMk x t).2⟩ :=
  (rfl)
def slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    slab (E := E') a b :=
  slabMk (f (p : ParabolicSpaceTime E).space) (slabTime p)
@[simp]
theorem slabSpaceMap_slabMk {E' : Type*} {a b : ℝ} (f : E → E') (x : E) (t : Icc a b) :
    slabSpaceMap f (slabMk x t) = slabMk (f x) t :=
  (rfl)
@[simp]
theorem slabTime_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    slabTime (slabSpaceMap f p) = slabTime p :=
  (rfl)
@[simp]
theorem space_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    (slabSpaceMap f p : ParabolicSpaceTime E').space = f (p : ParabolicSpaceTime E).space :=
  (rfl)
@[simp]
theorem time_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    (slabSpaceMap f p : ParabolicSpaceTime E').time = (p : ParabolicSpaceTime E).time :=
  (rfl)
@[simp]
theorem slabSpaceMap_id {a b : ℝ} : slabSpaceMap (a := a) (b := b) (id : E → E) = id :=
  (rfl)
@[simp]
theorem slabSpaceMap_slabSpaceMap {E' E'' : Type*} {a b : ℝ} (f : E' → E'') (g : E → E')
    (p : slab (E := E) a b) : slabSpaceMap f (slabSpaceMap g p) = slabSpaceMap (f ∘ g) p :=
  (rfl)
section PseudoEMetricSpace
variable [PseudoEMetricSpace E]
theorem edist_ofCoords (x y : E) (t s : ℝ) :
    edist (ofCoords x t) (ofCoords y s) = edist x y + edist t s ^ (1 / 2 : ℝ) := by
  rw [WithLp.prod_edist_eq_add (by simp)]
  simp [ofCoords, Snowflaking.edist_def]
theorem edist_slabMk {a b : ℝ} (x y : E) (t s : Icc a b) :
    edist (slabMk x t) (slabMk y s) = edist x y + edist t s ^ (1 / 2 : ℝ) :=
  edist_ofCoords x y t s
theorem edist_slabMk_same_space_rpow {a b : ℝ} (x : E) (t s : Icc a b) (α : ℝ≥0) :
    edist (slabMk x t) (slabMk x s) ^ (α : ℝ) = edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
  rw [edist_slabMk, edist_self, zero_add, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring
theorem lipschitzWith_slabSpaceMap {E' : Type*} [PseudoEMetricSpace E'] {a b : ℝ} {K : ℝ≥0}
    {f : E → E'} (hf : LipschitzWith K f) :
    LipschitzWith (max K 1) (slabSpaceMap (a := a) (b := b) f) := by
  intro p q
  rw [← slabMk_space_slabTime p, ← slabMk_space_slabTime q, slabSpaceMap_slabMk,
    slabSpaceMap_slabMk, edist_slabMk, edist_slabMk, mul_add]
  gcongr
  · exact (hf _ _).trans (mul_le_mul_left (by exact_mod_cast le_max_left K 1) _)
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast le_max_right K 1)
end PseudoEMetricSpace
section PseudoMetricSpace
variable [PseudoMetricSpace E]
theorem dist_ofCoords (x y : E) (t s : ℝ) :
    dist (ofCoords x t) (ofCoords y s) = dist x y + √|t - s| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [ofCoords, Real.sqrt_eq_rpow, Real.dist_eq]
theorem dist_eq (p q : ParabolicSpaceTime E) :
    dist p q = dist p.space q.space + √|p.time - q.time| := by
  simpa using dist_ofCoords p.space q.space p.time q.time
@[simp]
theorem dist_ofCoords_ofCoords_same_time (x y : E) (t : ℝ) :
    dist (ofCoords x t) (ofCoords y t) = dist x y := by
  simp [dist_ofCoords]
@[simp]
theorem dist_ofCoords_ofCoords_same_space (x : E) (t s : ℝ) :
    dist (ofCoords x t) (ofCoords x s) = √|t - s| := by
  simp [dist_ofCoords]
end PseudoMetricSpace
section TopologicalSpace
variable [TopologicalSpace E]
def coordsHomeomorph : ParabolicSpaceTime E ≃ₜ E × ℝ :=
  (WithLp.homeomorphProd 1 E ParabolicTime).trans
    ((Homeomorph.refl E).prodCongr Snowflaking.homeomorph)
@[simp]
theorem coordsHomeomorph_apply (p : ParabolicSpaceTime E) :
    coordsHomeomorph p = (p.space, p.time) := (rfl)
@[simp]
theorem coordsHomeomorph_symm_apply (z : E × ℝ) :
    coordsHomeomorph.symm z = ofCoords z.1 z.2 := (rfl)
theorem continuous_space : Continuous (space : ParabolicSpaceTime E → E) :=
  WithLp.continuous_fst 1 E ParabolicTime
theorem continuous_time : Continuous (time : ParabolicSpaceTime E → ℝ) :=
  Snowflaking.continuous_ofSnowflaking.comp (WithLp.continuous_snd 1 E ParabolicTime)
theorem continuous_ofCoords : Continuous fun z : E × ℝ => ofCoords z.1 z.2 :=
  coordsHomeomorph.symm.continuous
theorem continuous_slabMk {a b : ℝ} :
    Continuous fun z : E × Icc a b => slabMk (a := a) (b := b) z.1 z.2 :=
  (continuous_ofCoords.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
end TopologicalSpace
section TimeReversal
variable [PseudoEMetricSpace E]
end TimeReversal
end ParabolicSpaceTime
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicSpacetimeBasic
section ImportedTaucetiAnalysisSpecialfunctionsSqrt
section
open Filter
open scoped Topology
namespace Real
theorem sqrt_le_sqrt_add_sqrt_abs_sub (t s : ℝ) : √t ≤ √s + √|t - s| := by
  rw [sqrt_le_left (by positivity)]
  have hts := sq_sqrt (abs_nonneg (t - s))
  rcases le_total 0 s with hs | hs
  · nlinarith [sq_sqrt hs, le_abs_self (t - s), mul_nonneg (sqrt_nonneg s) (sqrt_nonneg |t - s|)]
  · rw [sqrt_eq_zero_of_nonpos hs]
    nlinarith [le_abs_self (t - s)]
theorem abs_sqrt_sub_sqrt_le (t s : ℝ) : |√t - √s| ≤ √|t - s| := by
  have h₁ := sqrt_le_sqrt_add_sqrt_abs_sub t s
  have h₂ := sqrt_le_sqrt_add_sqrt_abs_sub s t
  rw [abs_sub_comm s t] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Real
end
end ImportedTaucetiAnalysisSpecialfunctionsSqrt
section ImportedTaucetiAnalysisSpecialfunctionsPowReal
section
open Filter Topology Asymptotics
namespace Real
theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -2⁻¹ by norm_num]
  rcases le_or_gt 0 x with hx | hx
  · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
  · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
      cos_pi_div_two, mul_zero]
theorem inv_sqrt_pow_eq_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (√t)⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ ht, rpow_neg (sqrt_nonneg t), rpow_natCast, inv_pow]
@[simp]
theorem sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ 2) ^ (s / 2) = a ^ s := by
  rw [rpow_div_two_eq_sqrt s (sq_nonneg a), sqrt_sq ha]
@[simp]
theorem rpow_div_two_sq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : (a ^ (s / 2)) ^ 2 = a ^ s := by
  rw [← rpow_mul_natCast ha, Nat.cast_ofNat, div_mul_cancel₀ s two_ne_zero]
theorem rpow_le_one_add {x y : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : x ^ y ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [rpow_le_one hx h hy₀]
  · linarith [rpow_le_self_of_one_le h hy₁]
theorem mul_rpow_of_nonneg_left {a : ℝ} (ha : 0 ≤ a) (t z : ℝ) :
    (a * t) ^ z = a ^ z * t ^ z := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [zero_rpow hz]
  · rcases le_or_gt 0 t with ht | ht
    · exact mul_rpow ha.le ht
    · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg ha ht), rpow_def_of_neg ht, rpow_def_of_pos ha,
        log_mul ha.ne' ht.ne, add_mul, exp_add]
      ring
end Real
namespace TauCeti
end TauCeti
end
end ImportedTaucetiAnalysisSpecialfunctionsPowReal
section ImportedTaucetiTopologyMetricspaceHolder
section
open Set Filter Topology
open scoped NNReal ENNReal
lemma ENNReal.iInf_rpow_of_nonneg {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r)
    (f : ι → ℝ≥0∞) : (⨅ i, f i) ^ r = ⨅ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact (ENNReal.orderIsoRpow r hr).map_iInf f
variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
  {C r : ℝ≥0} {f : X → Y} {s : Set X}
theorem HolderOnWith.of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)
theorem HolderOnWith.of_dist_lt_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K D δ r : ℝ≥0} {f : X → Y} {s : Set X} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) :
    HolderOnWith (K + D * δ ^ (-(r : ℝ))) r f s := by
  have hδ' : (0 : ℝ) < δ := hδ
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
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
theorem HolderOnWith.of_le_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  refine HolderOnWith.of_dist_lt_of_dist_le hδ (fun x hx y hy h => ?_) hD
  push_cast
  calc dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ) := hf x hx y hy h
    _ = K * dist x y ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hγβ') γ.coe_nonneg,
        sub_add_cancel]
    _ ≤ K * (δ : ℝ) ^ ((β : ℝ) - γ) * dist x y ^ (γ : ℝ) := by gcongr
namespace TauCeti
end TauCeti
theorem le_mul_edist_rpow_iff {X : Type*} [MetricSpace X] {r : ℝ≥0} {a C : ℝ≥0∞}
    {x y : X} (hxy : x ≠ y) :
    a ≤ C * edist x y ^ (r : ℝ) ↔ a / edist x y ^ (r : ℝ) ≤ C :=
  (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.2 hxy) (edist_ne_top x y)).ne'
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).symm
theorem eHolderNorm_le_iff {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} {C : ℝ≥0∞} :
    eHolderNorm r f ≤ C ↔ ∀ x y, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ) := by
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rw [le_mul_edist_rpow_iff hxy]
    exact (le_iInf₂ fun c hc => ENNReal.div_le_of_le_mul (hc x y)).trans h
  · intro h
    rcases eq_or_ne C ∞ with rfl | hC
    · exact le_top
    lift C to ℝ≥0 using hC
    exact HolderWith.eHolderNorm_le h
theorem edist_le_eHolderNorm_mul {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] (r : ℝ≥0)
    (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eHolderNorm r f * edist x y ^ (r : ℝ) :=
  eHolderNorm_le_iff.1 le_rfl x y
theorem MemHolder.eHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    eHolderNorm (α * β) (f ∘ g) ≤ eHolderNorm α f * eHolderNorm β g ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have : Nonempty {D // HolderWith D β g} := ⟨⟨D, hD⟩⟩
  conv_rhs => rw [eHolderNorm, eHolderNorm, iInf_subtype', iInf_subtype',
    ENNReal.iInf_rpow_of_nonneg α.coe_nonneg]
  refine ENNReal.le_iInf_mul_iInf ⟨⟨C, hC⟩, ENNReal.coe_ne_top⟩
    ⟨⟨D, hD⟩, ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.coe_ne_top⟩
    fun C D ↦ ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul]
  exact (C.2.comp D.2).eHolderNorm_le
theorem MemHolder.nnHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    nnHolderNorm (α * β) (f ∘ g) ≤ nnHolderNorm α f * nnHolderNorm β g ^ (α : ℝ) := by
  have hf' : (nnHolderNorm α f : ℝ≥0∞) = eHolderNorm α f :=
    ENNReal.coe_toNNReal hf.eHolderNorm_ne_top
  have hg' : (nnHolderNorm β g : ℝ≥0∞) = eHolderNorm β g :=
    ENNReal.coe_toNNReal hg.eHolderNorm_ne_top
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, hf', hg']
  exact coe_nnHolderNorm_le_eHolderNorm.trans (hf.eHolderNorm_comp_le hg)
theorem nnHolderNorm_smul {X Y 𝕜 : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedRing 𝕜]
    [Module 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  rw [nnHolderNorm, nnHolderNorm, eHolderNorm_smul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
namespace TauCeti
end TauCeti
end
end ImportedTaucetiTopologyMetricspaceHolder
section ImportedTaucetiAnalysisCalculusIteratedfderivBasic
section
open scoped NNReal Topology
namespace TauCeti
section CurryFin2
variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
noncomputable def continuousMultilinearCurryFin2 :
    (E [×2]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E →L[𝕜] F :=
  (continuousMultilinearCurryRightEquiv' 𝕜 1 E F).trans
    (continuousMultilinearCurryFin1 𝕜 E (E →L[𝕜] F))
@[simp]
theorem continuousMultilinearCurryFin2_apply (f : E [×2]→L[𝕜] F) (x y : E) :
    continuousMultilinearCurryFin2 𝕜 E F f x y = f ![x, y] := by
  simp [continuousMultilinearCurryFin2]
@[simp]
theorem continuousMultilinearCurryFin2_symm_apply
    (g : E →L[𝕜] E →L[𝕜] F) (m : Fin 2 → E) :
    (continuousMultilinearCurryFin2 𝕜 E F).symm g m = g (m 0) (m 1) := by
  simp [continuousMultilinearCurryFin2, Fin.init]
end CurryFin2
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
@[simp]
theorem continuousMultilinearCurryFin1_iteratedFDeriv_one (f : E → F) (x : E) :
    continuousMultilinearCurryFin1 𝕜 E F (iteratedFDeriv 𝕜 1 f x) = fderiv 𝕜 f x := by
  (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
  simp [iteratedFDeriv_one_apply]
theorem continuousMultilinearCurryFin2_iteratedFDeriv_two (f : E → F) (x : E) :
    continuousMultilinearCurryFin2 𝕜 E F (iteratedFDeriv 𝕜 2 f x) =
      fderiv 𝕜 (fderiv 𝕜 f) x := by
  (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; ext w) | (ext v : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro w; try ext) | ext v w)
  simp only [continuousMultilinearCurryFin2_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (i m : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m f) x‖ = ‖iteratedFDeriv 𝕜 (i + m) f x‖ := by
  induction m generalizing i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      Nat.add_zero]
  | succ m ih =>
    have h : iteratedFDeriv 𝕜 (m + 1) f =
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm ∘
          fderiv 𝕜 (iteratedFDeriv 𝕜 m f) :=
      iteratedFDeriv_succ_eq_comp_left
    have he := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := 𝕜) (E := E)
      (F := E →L[𝕜] E [×m]→L[𝕜] F) (G := E [×m + 1]→L[𝕜] F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm
      (fderiv 𝕜 (iteratedFDeriv 𝕜 m f)) x i
    rw [← h] at he
    rw [he, norm_iteratedFDeriv_fderiv, ih, Nat.add_right_comm, Nat.add_assoc]
end TauCeti
end
end ImportedTaucetiAnalysisCalculusIteratedfderivBasic
section ImportedTaucetiAnalysisSpecialfunctionsPowBounds
section
namespace Real
theorem rpow_le_two_mul_rpow_of_le_two_mul {r h p : ℝ} (hr : 0 ≤ r) (hrh : r ≤ 2 * h)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : r ^ p ≤ 2 * h ^ p := by
  have hh : 0 ≤ h := by linarith
  calc r ^ p ≤ (2 * h) ^ p := by gcongr
    _ = 2 ^ p * h ^ p := mul_rpow (by norm_num) hh
    _ ≤ 2 * h ^ p := by
        gcongr
        exact (rpow_le_rpow_of_exponent_le (by norm_num) hp₁).trans (rpow_one 2).le
end Real
namespace TauCeti
open Real in
theorem norm_sub_le_three_mul_rpow_of_le_sub {V : Type*} [SeminormedAddCommGroup V] {x y : V}
    {c β t t' : ℝ} (hc : 0 ≤ c) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht' : 0 ≤ t')
    (hsmall : t' ≤ t - t') (h₁ : ‖x‖ ≤ c * t ^ β) (h₂ : ‖y‖ ≤ c * t' ^ β) :
    ‖x - y‖ ≤ 3 * c * (t - t') ^ β := by
  have h₃ : t ^ β ≤ 2 * (t - t') ^ β :=
    rpow_le_two_mul_rpow_of_le_two_mul (by linarith) (by linarith) hβ₀ hβ₁
  have h₄ : t' ^ β ≤ (t - t') ^ β := rpow_le_rpow ht' hsmall hβ₀
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ c * t ^ β + c * t' ^ β := add_le_add h₁ h₂
    _ ≤ c * (2 * (t - t') ^ β) + c * (t - t') ^ β := by gcongr
    _ = 3 * c * (t - t') ^ β := by ring
end TauCeti
end
end ImportedTaucetiAnalysisSpecialfunctionsPowBounds
section ImportedTaucetiAnalysisHolderInterpolation
section
open Set
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace HolderOnWith
theorem norm_image_sub_sub_le_of_hasFDerivWithinAt {s : Set E} {g : E → F}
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
theorem norm_apply_le_of_hasFDerivWithinAt {s : Set E} {g : E → F} {g' : E → E →L[ℝ] F}
    {H α : ℝ≥0} (hH : HolderOnWith H α g' s) (hg : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y)
    {x w : E} (hxw : segment ℝ x (x + w) ⊆ s) :
    ‖g' x w‖ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
  have hT := hH.norm_image_sub_sub_le_of_hasFDerivWithinAt hg hxw
  calc ‖g' x w‖ = ‖(g (x + w) - g x) - (g (x + w) - g x - g' x w)‖ := by abel_nf
    _ ≤ ‖g (x + w) - g x‖ + ‖g (x + w) - g x - g' x w‖ := norm_sub_le _ _
    _ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
      linarith [norm_sub_le (g (x + w)) (g x)]
end HolderOnWith
namespace HolderWith
theorem norm_le_of_hasFDerivAt {g : E → F} {g' : E → E →L[ℝ] F} {H α : ℝ≥0}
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
  have hD := (hH.holderOnWith univ).norm_apply_le_of_hasFDerivWithinAt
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
namespace TauCeti
theorem holderOnWith_Icc_of_hasFDerivAt_of_hasDerivWithinAt {u : E → ℝ → F}
    {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
    {a b : ℝ} {C₂ Cₜ α : ℝ≥0}
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hC₂ : ∀ y, HolderOnWith C₂ (α / 2) (u'' y) (Icc a b))
    (hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ α (uₜ · t)) (x : E) :
    HolderOnWith (C₂ + Cₜ) ((1 + α) / 2) (u' x) (Icc a b) := by
  refine HolderOnWith.of_dist_le fun t ht s hs => ?_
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
    HolderOnWith.of_dist_le fun y _ z _ => by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => ((hu'' t ht y).sub (hu'' s hs y)).hasFDerivWithinAt) (fun y _ => hK y)
        convex_univ (mem_univ z) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  set w := h • v with hw_def
  have hw : ‖w‖ = h := by rw [hw_def, norm_smul, hv, Real.norm_of_nonneg hh.le, mul_one]
  have hT := hlip.norm_image_sub_sub_le_of_hasFDerivWithinAt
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
end TauCeti
end
end ImportedTaucetiAnalysisHolderInterpolation
section ImportedTaucetiAnalysisHolderBasic
section
noncomputable section
namespace TauCeti
open scoped NNReal BoundedContinuousFunction
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y]
def holderNorm (α : ℝ≥0) (f : X →ᵇ Y) : ℝ := ‖f‖ + nnHolderNorm α (f : X → Y)
theorem holderNorm_def (α : ℝ≥0) (f : X →ᵇ Y) :
    holderNorm α f = ‖f‖ + nnHolderNorm α (f : X → Y) := by
  rfl
@[simp]
theorem holderNorm_zero (α : ℝ≥0) : holderNorm α (0 : X →ᵇ Y) = 0 := by
  simp [holderNorm_def]
theorem holderNorm_nonneg {α : ℝ≥0} (f : X →ᵇ Y) : 0 ≤ holderNorm α f :=
  add_nonneg (norm_nonneg f) NNReal.zero_le_coe
theorem norm_le_holderNorm {α : ℝ≥0} (f : X →ᵇ Y) :
    ‖f‖ ≤ holderNorm α f :=
  le_add_of_nonneg_right NNReal.zero_le_coe
theorem nnHolderNorm_le_holderNorm {α : ℝ≥0} (f : X →ᵇ Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ holderNorm α f :=
  le_add_of_nonneg_left (norm_nonneg f)
theorem holderNorm_add_le {α : ℝ≥0} (f g : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) (hg : MemHolder α (g : X → Y)) :
    holderNorm α (f + g) ≤ holderNorm α f + holderNorm α g := by
  simp only [holderNorm_def, FunLike.coe_add]
  calc
    ‖f + g‖ + (nnHolderNorm α ((f : X → Y) + (g : X → Y)) : ℝ) ≤
        (‖f‖ + ‖g‖) + (nnHolderNorm α (f : X → Y) + nnHolderNorm α (g : X → Y)) :=
      add_le_add (norm_add_le _ _) (by exact_mod_cast hf.nnHolderNorm_add_le hg)
    _ = (‖f‖ + (nnHolderNorm α (f : X → Y) : ℝ)) +
          (‖g‖ + (nnHolderNorm α (g : X → Y) : ℝ)) := add_add_add_comm _ _ _ _
@[simp]
theorem holderNorm_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {α : ℝ≥0} (c : 𝕜) (f : X →ᵇ Y) :
    holderNorm α (c • f) = ‖c‖ * holderNorm α f := by
  have hsup : ‖c • f‖ = ‖c‖ * ‖f‖ := by
    simp only [BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.smul_apply, norm_smul,
      ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
  have hcoe : (⇑(c • f) : X → Y) = c • (f : X → Y) := rfl
  simp only [holderNorm_def, hsup, hcoe, nnHolderNorm_smul, NNReal.coe_mul,
    coe_nnnorm, mul_add]
variable (𝕜 : Type*) [SeminormedRing 𝕜] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y]
def holderSubmodule (α : ℝ≥0) : Submodule 𝕜 (X →ᵇ Y) where
  carrier := {f | MemHolder α (f : X → Y)}
  zero_mem' := memHolder_zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => hf.smul
variable {𝕜}
@[simp]
theorem mem_holderSubmodule_iff {α : ℝ≥0} (f : X →ᵇ Y) :
    f ∈ holderSubmodule 𝕜 α ↔ MemHolder α (f : X → Y) := Iff.rfl
namespace holderSubmodule
variable {α : ℝ≥0}
end holderSubmodule
end TauCeti
end
end
end ImportedTaucetiAnalysisHolderBasic
section ImportedTaucetiAnalysisHolderNormed
section
noncomputable section
namespace TauCeti
open Filter Topology
open scoped NNReal BoundedContinuousFunction
universe u v
variable (α : ℝ≥0) (X : Type u) (Y : Type v) [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
structure HolderSpace where
  toHolderSubmodule : holderSubmodule (X := X) (Y := Y) ℝ α
namespace HolderSpace
variable {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
instance : CoeFun (HolderSpace α X Y) fun _ ↦ X → Y := ⟨fun f ↦ f.1.1⟩
def toBoundedContinuousFunction (f : HolderSpace α X Y) : X →ᵇ Y := f.1.1
def ofBoundedContinuousFunction (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    HolderSpace α X Y :=
  ⟨⟨f, (mem_holderSubmodule_iff f).mpr hf⟩⟩
@[simp]
theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) :
    (ofBoundedContinuousFunction f hf).toBoundedContinuousFunction = f := (rfl)
@[simp]
theorem toBoundedContinuousFunction_apply (f : HolderSpace α X Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := (rfl)
@[simp]
theorem coe_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    (f.toBoundedContinuousFunction : X → Y) = f :=
  (rfl)
@[simp]
theorem ofBoundedContinuousFunction_apply (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y))
    (x : X) : ofBoundedContinuousFunction f hf x = f x := (rfl)
theorem continuous (f : HolderSpace α X Y) : Continuous (f : X → Y) := by
  simpa using f.toBoundedContinuousFunction.continuous
theorem memHolder (f : HolderSpace α X Y) :
    MemHolder α (f.toBoundedContinuousFunction : X → Y) :=
  (mem_holderSubmodule_iff f.toHolderSubmodule.1).mp f.toHolderSubmodule.2
@[simp]
theorem ofBoundedContinuousFunction_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    ofBoundedContinuousFunction f.toBoundedContinuousFunction f.memHolder = f :=
  (rfl)
theorem ext {f g : HolderSpace α X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      congr 1
      apply Subtype.ext
      (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
      exact h x
instance : Zero (HolderSpace α X Y) := ⟨⟨0⟩⟩
instance : Add (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
instance : Neg (HolderSpace α X Y) := ⟨fun f ↦ ⟨-f.1⟩⟩
instance : Sub (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
instance : SMul ℝ (HolderSpace α X Y) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
instance : SMul ℕ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
instance : SMul ℤ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
@[simp] theorem toBoundedContinuousFunction_zero :
    (0 : HolderSpace α X Y).toBoundedContinuousFunction = 0 := (rfl)
@[simp] theorem toBoundedContinuousFunction_add (f g : HolderSpace α X Y) :
    (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction := (rfl)
@[simp] theorem toBoundedContinuousFunction_neg (f : HolderSpace α X Y) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := (rfl)
@[simp] theorem toBoundedContinuousFunction_sub (f g : HolderSpace α X Y) :
    (f - g).toBoundedContinuousFunction = f.toBoundedContinuousFunction -
      g.toBoundedContinuousFunction := (rfl)
@[simp] theorem toBoundedContinuousFunction_smul (c : ℝ) (f : HolderSpace α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := (rfl)
@[simp] theorem toBoundedContinuousFunction_nsmul (n : ℕ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp] theorem toBoundedContinuousFunction_zsmul (n : ℤ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp]
theorem zero_apply (x : X) : (0 : HolderSpace α X Y) x = 0 := (rfl)
@[simp]
theorem add_apply (f g : HolderSpace α X Y) (x : X) : (f + g) x = f x + g x := (rfl)
@[simp]
theorem sub_apply (f g : HolderSpace α X Y) (x : X) : (f - g) x = f x - g x := (rfl)
@[simp]
theorem smul_apply (c : ℝ) (f : HolderSpace α X Y) (x : X) : (c • f) x = c • f x := (rfl)
@[simp]
theorem neg_apply (f : HolderSpace α X Y) (x : X) : (-f) x = -f x := (rfl)
@[simp]
theorem nsmul_apply (n : ℕ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)
@[simp]
theorem zsmul_apply (n : ℤ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)
theorem holderWith (f : HolderSpace α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) := by
  simpa only [coe_toBoundedContinuousFunction] using f.memHolder.holderWith
theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : HolderSpace α X Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
instance : AddCommGroup (HolderSpace α X Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_zero
    toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun f n ↦ toBoundedContinuousFunction_nsmul n f)
    (fun f n ↦ toBoundedContinuousFunction_zsmul n f)
instance : Module ℝ (HolderSpace α X Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := toBoundedContinuousFunction_zero
       map_add' := toBoundedContinuousFunction_add } : HolderSpace α X Y →+ (X →ᵇ Y))
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul
instance instNorm : Norm (HolderSpace α X Y) where
  norm f := holderNorm α f.toBoundedContinuousFunction
theorem norm_eq_holderNorm (f : HolderSpace α X Y) :
    ‖f‖ = holderNorm α f.toBoundedContinuousFunction := (rfl)
theorem norm_def (f : HolderSpace α X Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) := by
  rw [norm_eq_holderNorm, holderNorm_def]
instance instNormedAddCommGroup : NormedAddCommGroup (HolderSpace α X Y) :=
  let core : NormedSpace.Core ℝ (HolderSpace α X Y) :=
    { norm_nonneg := fun f ↦ by
        rw [norm_eq_holderNorm]
        exact holderNorm_nonneg f.toBoundedContinuousFunction
      norm_smul := fun c f ↦ by
        rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul]
        exact holderNorm_smul c f.toBoundedContinuousFunction
      norm_triangle := fun f g ↦ by
        rw [norm_eq_holderNorm, norm_eq_holderNorm, norm_eq_holderNorm,
          toBoundedContinuousFunction_add]
        exact holderNorm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction
          f.memHolder g.memHolder
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          apply ext
          intro x
          apply norm_eq_zero.mp
          exact le_antisymm
            ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
              ((norm_le_holderNorm f.toBoundedContinuousFunction).trans_eq
                ((norm_eq_holderNorm f).symm.trans hf)))
            (norm_nonneg (f x))
        · rintro rfl
          rw [norm_eq_holderNorm, toBoundedContinuousFunction_zero]
          exact holderNorm_zero α }
  NormedAddCommGroup.ofCore core
instance instNormedSpace : NormedSpace ℝ (HolderSpace α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul]
      exact (holderNorm_smul c f.toBoundedContinuousFunction).le }
theorem norm_toBoundedContinuousFunction_le (f : HolderSpace α X Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  norm_le_holderNorm f.toBoundedContinuousFunction
def toBoundedContinuousFunctionCLM : HolderSpace α X Y →L[ℝ] (X →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := toBoundedContinuousFunction_add
      map_smul' := toBoundedContinuousFunction_smul } 1 fun f ↦ by
        rw [one_mul]
        exact norm_toBoundedContinuousFunction_le f
@[simp]
theorem toBoundedContinuousFunctionCLM_apply (f : HolderSpace α X Y) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := (rfl)
def evalCLM (x : X) : HolderSpace α X Y →L[ℝ] Y :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM
theorem evalCLM_def (x : X) : evalCLM (α := α) (Y := Y) x =
    (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM := (rfl)
@[simp]
theorem evalCLM_apply (x : X) (f : HolderSpace α X Y) : evalCLM x f = f x := by
  simp [evalCLM_def]
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → HolderSpace α X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [evalCLM_apply] using map_sum (evalCLM (α := α) (Y := Y) x) f s
theorem norm_apply_le (f : HolderSpace α X Y) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  simpa using (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    f.norm_toBoundedContinuousFunction_le
theorem norm_le_of_norm_le_of_holderWith {f : HolderSpace α X Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (hK : HolderWith K α f) : ‖f‖ ≤ M + K := by
  rw [norm_def]
  gcongr
  · exact (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by simpa using hM x
  · simpa using hK.nnholderNorm_le
theorem nnHolderNorm_le (f : HolderSpace α X Y) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤ ‖f‖ :=
  nnHolderNorm_le_holderNorm f.toBoundedContinuousFunction
theorem holderWith_nnnorm (f : HolderSpace α X Y) : HolderWith ‖f‖₊ α f :=
  f.holderWith.mono f.nnHolderNorm_le
def const (c : Y) : HolderSpace α X Y :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) memHolder_const
@[simp]
theorem toBoundedContinuousFunction_const (c : Y) :
    (const (α := α) (X := X) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const X c := (rfl)
@[simp]
theorem const_apply (c : Y) (x : X) : const (α := α) c x = c := (rfl)
theorem norm_const_le (c : Y) : ‖const (α := α) (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, toBoundedContinuousFunction_const]
  have h : nnHolderNorm α ((BoundedContinuousFunction.const X c) : X → Y) = 0 :=
    nnHolderNorm_const X α c
  rw [h, NNReal.coe_zero, add_zero]
  exact BoundedContinuousFunction.norm_const_le c
@[simp]
theorem norm_const [Nonempty X] (c : Y) : ‖const (α := α) (X := X) c‖ = ‖c‖ := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ((const (α := α) c).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (const c).norm_toBoundedContinuousFunction_le
@[simp]
theorem const_zero : const (α := α) (X := X) (0 : Y) = 0 :=
  HolderSpace.ext fun _ => rfl
@[simp]
theorem const_add (c d : Y) :
    const (α := α) (X := X) (c + d) = const c + const d := by
  apply toBoundedContinuousFunction_injective
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp
@[simp]
theorem const_smul (c : ℝ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  apply toBoundedContinuousFunction_injective
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp
section compLipschitz
variable {X' : Type*} [MetricSpace X'] {K : ℝ≥0}
def compLipschitzL (g : X' → X) (hg : LipschitzWith K g) :
    HolderSpace α X Y →L[ℝ] HolderSpace α X' Y :=
  LinearMap.mkContinuous
    { toFun f := ofBoundedContinuousFunction
        (f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩) (by
          have h := f.memHolder.holderWith.comp (holderWith_one.2 hg)
          rw [mul_one] at h
          simpa only [BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk] using
            h.memHolder)
      map_add' f₁ f₂ := HolderSpace.ext fun _ => rfl
      map_smul' c f := HolderSpace.ext fun _ => rfl }
    (max 1 ((K : ℝ) ^ (α : ℝ))) fun f ↦ by
      have h₁ := BoundedContinuousFunction.norm_compContinuous_le
        f.toBoundedContinuousFunction ⟨g, hg.continuous⟩
      have h₂ : (nnHolderNorm α ((f : X → Y) ∘ g) : ℝ) ≤
          nnHolderNorm α (f : X → Y) * (K : ℝ) ^ (α : ℝ) := by
        have h := f.holderWith.memHolder.nnHolderNorm_comp_le hg.holderWith.memHolder
        rw [mul_one] at h
        exact_mod_cast h.trans (by gcongr; exact hg.holderWith.nnholderNorm_le)
      have hM₁ : (1 : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_left _ _
      have hMK : (K : ℝ) ^ (α : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_right _ _
      have hH : (0 : ℝ) ≤ nnHolderNorm α (f : X → Y) := NNReal.coe_nonneg _
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, norm_def f,
        toBoundedContinuousFunction_ofBoundedContinuousFunction,
        BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
        coe_toBoundedContinuousFunction]
      nlinarith [norm_nonneg f.toBoundedContinuousFunction]
variable {g : X' → X}
@[simp]
theorem compLipschitzL_apply (hg : LipschitzWith K g) (f : HolderSpace α X Y) (x : X') :
    compLipschitzL g hg f x = f (g x) := (rfl)
@[simp]
theorem compLipschitzL_id (hg : LipschitzWith K (id : X → X)) :
    compLipschitzL (α := α) (Y := Y) id hg = ContinuousLinearMap.id ℝ (HolderSpace α X Y) := by
  exact ContinuousLinearMap.ext fun _ => HolderSpace.ext fun _ => rfl
@[simp]
theorem toBoundedContinuousFunction_compLipschitzL (hg : LipschitzWith K g)
    (f : HolderSpace α X Y) : (compLipschitzL g hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩ := (rfl)
theorem norm_compLipschitzL_le (hg : LipschitzWith K g) :
    ‖compLipschitzL (α := α) (Y := Y) g hg‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left zero_le_one) _
end compLipschitz
section compLeft
variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
end compLeft
end HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisHolderNormed
section ImportedTaucetiAnalysisPdeParabolicSpacetimeHolder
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
namespace TauCeti.ParabolicSpaceTime
variable {E F : Type*} {a b : ℝ}
variable [PseudoEMetricSpace F]
def spaceEHolderNorm [PseudoEMetricSpace E] (α : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ t : Icc a b, eHolderNorm α fun x => v (slabMk x t)
def timeEHolderNorm (γ : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ x : E, eHolderNorm γ fun t : Icc a b => v (slabMk x t)
theorem spaceEHolderNorm_le_iff [MetricSpace E] {α : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    spaceEHolderNorm α v ≤ C ↔ ∀ (t : Icc a b) (x y : E),
      edist (v (slabMk x t)) (v (slabMk y t)) ≤ C * edist x y ^ (α : ℝ) := by
  simp only [spaceEHolderNorm, iSup_le_iff, eHolderNorm_le_iff]
theorem holderWith_of_holderOnWith_slab [PseudoEMetricSpace E] {f : ℝ → E → F} {H α : ℝ≥0}
    {s : ℝ} (hpar : HolderOnWith H α (fun p : ParabolicSpaceTime E => f p.time p.space)
      (slab a b)) (hs : s ∈ Icc a b) : HolderWith H α (f s) := by
  intro y z
  simpa [edist_ofCoords] using hpar (ofCoords y s) (by simpa using hs) (ofCoords z s)
    (by simpa using hs)
theorem timeEHolderNorm_le_iff {γ : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    timeEHolderNorm γ v ≤ C ↔ ∀ (x : E) (t s : Icc a b),
      edist (v (slabMk x t)) (v (slabMk x s)) ≤ C * edist t s ^ (γ : ℝ) := by
  simp only [timeEHolderNorm, iSup_le_iff, eHolderNorm_le_iff]
variable [MetricSpace E]
theorem spaceEHolderNorm_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    spaceEHolderNorm α v ≤ eHolderNorm α v := by
  refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
  simpa [edist_slabMk] using edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk y t)
theorem timeEHolderNorm_div_two_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    timeEHolderNorm (α / 2) v ≤ eHolderNorm α v := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  rw [← edist_slabMk_same_space_rpow x t s]
  exact edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk x s)
theorem eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm (α : ℝ≥0)
    (v : slab (E := E) a b → F) :
    eHolderNorm α v ≤ spaceEHolderNorm α v + timeEHolderNorm (α / 2) v := by
  refine eHolderNorm_le_iff.2 fun p q => ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
  have hspace : edist x y ^ (α : ℝ) ≤ edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
    rw [edist_slabMk]
    gcongr
    exact le_self_add
  have htime : edist t s ^ ((α / 2 : ℝ≥0) : ℝ) ≤ edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
    rw [← edist_slabMk_same_space_rpow x t s, edist_slabMk, edist_slabMk, edist_self, zero_add]
    gcongr
    exact le_add_self
  calc edist (v (slabMk x t)) (v (slabMk y s))
      ≤ edist (v (slabMk x t)) (v (slabMk y t)) + edist (v (slabMk y t)) (v (slabMk y s)) :=
        edist_triangle _ _ _
    _ ≤ spaceEHolderNorm α v * edist x y ^ (α : ℝ) +
        timeEHolderNorm (α / 2) v * edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
        gcongr
        · exact spaceEHolderNorm_le_iff.1 le_rfl t x y
        · exact timeEHolderNorm_le_iff.1 le_rfl y t s
    _ ≤ (spaceEHolderNorm α v + timeEHolderNorm (α / 2) v) *
        edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
        rw [add_mul]
        gcongr
end TauCeti.ParabolicSpaceTime
namespace TauCeti.ParabolicSpaceTime
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {u : E → ℝ → F}
  {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
theorem timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    timeEHolderNorm ((1 + α) / 2)
        (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      timeEHolderNorm (α / 2)
          (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) +
        spaceEHolderNorm α
          (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) := by
  set C₂ := timeEHolderNorm (α / 2)
    (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p))
  set Cₜ := spaceEHolderNorm α
    (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p))
  rcases eq_or_ne C₂ ∞ with h₂ | h₂
  · simp [h₂]
  rcases eq_or_ne Cₜ ∞ with hₜ | hₜ
  · simp [hₜ]
  have hC₂ : ∀ y, HolderOnWith C₂.toNNReal (α / 2) (u'' y) (Icc a b) := fun y t ht s hs => by
    simpa [ENNReal.coe_toNNReal h₂] using timeEHolderNorm_le_iff.1 (le_refl C₂) y ⟨t, ht⟩ ⟨s, hs⟩
  have hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ.toNNReal α (uₜ · t) := fun t ht y z => by
    simpa [ENNReal.coe_toNNReal hₜ] using spaceEHolderNorm_le_iff.1 (le_refl Cₜ) ⟨t, ht⟩ y z
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  have := holderOnWith_Icc_of_hasFDerivAt_of_hasDerivWithinAt hu' hu'' huₜ hC₂ hCₜ x t t.2 s s.2
  simpa [ENNReal.coe_toNNReal h₂, ENNReal.coe_toNNReal hₜ, Subtype.edist_eq] using this
theorem timeEHolderNorm_le_eHolderNorm_add_eHolderNorm (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    timeEHolderNorm ((1 + α) / 2)
        (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      eHolderNorm α
          (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) +
        eHolderNorm α
          (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) :=
  (timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm α hu' hu'' huₜ).trans
    (add_le_add (timeEHolderNorm_div_two_le_eHolderNorm α _) (spaceEHolderNorm_le_eHolderNorm α _))
end TauCeti.ParabolicSpaceTime
namespace TauCeti.HolderSpace
variable {α : ℝ≥0} {E Y : Type*} [MetricSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a b : ℝ}
open ParabolicSpaceTime
end TauCeti.HolderSpace
end
end
end ImportedTaucetiAnalysisPdeParabolicSpacetimeHolder
section ImportedTaucetiAnalysisPdeParabolicHolderTwo
section
noncomputable section
namespace TauCeti
open Set Filter Topology ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction
variable (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
namespace ParabolicC2HolderSpace
variable (E F) (a b : ℝ)
local instance : NormedAddCommGroup (slab (E := E) a b →ᵇ F) := inferInstance
local instance : NormedAddCommGroup (slab (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (slab (E := E) a b →ᵇ F) := inferInstance
local instance : NormedSpace ℝ (slab (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ
    (HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (HolderSpace α (slab (E := E) a b) F) := inferInstance
private abbrev Jet := WithLp 1
  (WithLp 1 ((slab (E := E) a b →ᵇ F) × (slab (E := E) a b →ᵇ (E →L[ℝ] F))) ×
    WithLp 1 (HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
      HolderSpace α (slab (E := E) a b) F))
variable {α E F a b}
private def valueJetL : Jet α E F a b →L[ℝ] (slab (E := E) a b →ᵇ F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
private def spatialJetL : Jet α E F a b →L[ℝ] (slab (E := E) a b →ᵇ (E →L[ℝ] F)) :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
private def secondJetL : Jet α E F a b →L[ℝ]
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
private def timeJetL : Jet α E F a b →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
def timeExtension (hab : a ≤ b) (f : slab (E := E) a b → F) (x : E) (t : ℝ) : F :=
  f (slabMk x (projIcc a b hab t))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem timeExtension_def (hab : a ≤ b) (f : slab (E := E) a b → F) (x : E) :
    timeExtension hab f x = fun t ↦ f (slabMk x (projIcc a b hab t)) := (rfl)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp]
theorem timeExtension_add (hab : a ≤ b) (f g : slab (E := E) a b → F) :
    timeExtension hab (f + g) = timeExtension hab f + timeExtension hab g := by
  funext x t
  simp only [timeExtension_def, Pi.add_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem timeExtension_smul (hab : a ≤ b) (c : ℝ) (f : slab (E := E) a b → F) :
    timeExtension hab (c • f) = c • timeExtension hab f := by
  funext x t
  simp only [timeExtension_def, Pi.smul_apply]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_timeExtension (hab : a ≤ b) {f : slab (E := E) a b → F}
    (hf : Continuous f) : Continuous (fun p : ℝ × E => timeExtension hab f p.2 p.1) := by
  simpa only [timeExtension_def, Function.comp_def] using hf.comp (continuous_slabMk.comp
    (continuous_snd.prodMk ((continuous_projIcc (h := hab)).comp continuous_fst)))
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem norm_timeExtension_le (hab : a ≤ b) (f : slab (E := E) a b →ᵇ F)
    (s : ℝ) (x : E) : ‖timeExtension hab f x s‖ ≤ ‖f‖ := by
  rw [timeExtension_def]
  exact f.norm_coe_le_norm _
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem holderWith_timeExtension (hab : a ≤ b) {C : ℝ≥0} {f : slab (E := E) a b → F}
    (hf : HolderWith C α f) (s : ℝ) :
    HolderWith C α (fun x => timeExtension hab f x s) := by
  intro x y
  simpa only [timeExtension_def, edist_slabMk, edist_self,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), add_zero] using
    hf (slabMk x (projIcc a b hab s)) (slabMk y (projIcc a b hab s))
omit [NormedSpace ℝ E] in
theorem holderWith_timeExtension_holderSpace (hab : a ≤ b)
    (f : HolderSpace α (slab (E := E) a b) F) (s : ℝ) :
    HolderWith ‖f‖₊ α (fun x => timeExtension hab f x s) := by
  apply holderWith_timeExtension hab
  simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
    f.memHolder.holderWith.mono f.nnHolderNorm_le
omit [NormedSpace ℝ E] in
theorem norm_timeExtension_holderSpace_le (hab : a ≤ b)
    (f : HolderSpace α (slab (E := E) a b) F) (s : ℝ) (x : E) :
    ‖timeExtension hab f x s‖ ≤ ‖f‖ := by
  simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
    (norm_timeExtension_le hab f.toBoundedContinuousFunction s x).trans
      f.norm_toBoundedContinuousFunction_le
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
theorem timeExtension_of_mem (hab : a ≤ b) (f : slab (E := E) a b → F)
    (x : E) (t : Icc a b) : timeExtension hab f x t = f (slabMk x t) := by
  simp [timeExtension, projIcc_of_mem hab t.2]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem timeExtension_space_slabTime (hab : a ≤ b) (f : slab (E := E) a b → F) :
    (fun p : slab (E := E) a b ↦
      timeExtension hab f (p : ParabolicSpaceTime E).space (slabTime p)) = f :=
  funext fun p ↦ by rw [timeExtension_of_mem, slabMk_space_slabTime]
variable (α E F) in
def _root_.TauCeti.ParabolicC2HolderSpace (hab : a < b) : Type _ :=
  let Jet := WithLp 1
    (WithLp 1 ((slab (E := E) a b →ᵇ F) × (slab (E := E) a b →ᵇ (E →L[ℝ] F))) ×
      WithLp 1 (HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
        HolderSpace α (slab (E := E) a b) F))
  let valueJetL : Jet →L[ℝ] (slab (E := E) a b →ᵇ F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let spatialJetL : Jet →L[ℝ] (slab (E := E) a b →ᵇ (E →L[ℝ] F)) :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let secondJetL : Jet →L[ℝ]
      HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let timeJetL : Jet →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let IsJetGraph (J : Jet) : Prop :=
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ valueJetL J (slabMk y t))
      (spatialJetL J (slabMk x t)) x) ∧
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ spatialJetL J (slabMk y t))
      (secondJetL J (slabMk x t)) x) ∧
    ∀ (x : E) (t : Icc a b), HasDerivWithinAt (timeExtension hab.le (valueJetL J) x)
      (timeJetL J (slabMk x t)) (Icc a b) t
  let graph : Submodule ℝ Jet :=
    { carrier := {J | IsJetGraph J}
      zero_mem' := by
        constructor
        · intro t x
          simpa [valueJetL, spatialJetL] using hasFDerivAt_const (x := x) (c := (0 : F))
        constructor
        · intro t x
          simpa [spatialJetL, secondJetL] using
            hasFDerivAt_const (x := x) (c := (0 : E →L[ℝ] F))
        · intro x t
          simpa [valueJetL, timeJetL, timeExtension_def] using
            (hasDerivWithinAt_const (x := (t : ℝ)) (s := Icc a b) (c := (0 : F)))
      add_mem' := by
        rintro J K ⟨hJ, hJ', hJt⟩ ⟨hK, hK', hKt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_add, BoundedContinuousFunction.add_apply, Pi.add_def] using
            (hJ t x).add (hK t x)
        · simpa only [map_add, BoundedContinuousFunction.add_apply,
            HolderSpace.add_apply, Pi.add_def] using
            (hJ' t x).add (hK' t x)
        · simpa only [map_add, timeExtension_def, BoundedContinuousFunction.add_apply,
            HolderSpace.add_apply, Pi.add_def] using (hJt x t).add (hKt x t)
      smul_mem' := by
        rintro c J ⟨hJ, hJ', hJt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply, Pi.smul_def] using
            (hJ t x).const_smul c
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply,
            HolderSpace.smul_apply, Pi.smul_def] using
            (hJ' t x).const_smul c
        · simpa only [map_smul, timeExtension_def, BoundedContinuousFunction.smul_apply,
            HolderSpace.smul_apply, Pi.smul_def] using (hJt x t).const_smul c }
  graph
variable {hab : a < b}
instance : NormedAddCommGroup (ParabolicC2HolderSpace α E F hab) := by
  unfold ParabolicC2HolderSpace
  infer_instance
instance : NormedSpace ℝ (ParabolicC2HolderSpace α E F hab) := by
  unfold ParabolicC2HolderSpace
  infer_instance
private def toJetL : ParabolicC2HolderSpace α E F hab →L[ℝ] Jet α E F a b :=
  (by unfold ParabolicC2HolderSpace; exact Submodule.subtypeL _)
def valueL : ParabolicC2HolderSpace α E F hab →L[ℝ] (slab (E := E) a b →ᵇ F) :=
  valueJetL.comp toJetL
def spatialFDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    (slab (E := E) a b →ᵇ (E →L[ℝ] F)) := spatialJetL.comp toJetL
def spatialSecondFDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) := secondJetL.comp toJetL
def timeDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    HolderSpace α (slab (E := E) a b) F := timeJetL.comp toJetL
instance : CoeFun (ParabolicC2HolderSpace α E F hab) fun _ ↦ slab (E := E) a b → F :=
  ⟨fun f ↦ valueL f⟩
@[simp]
theorem valueL_apply (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    valueL f p = f p := (rfl)
theorem add_apply (f g : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (f + g) p = f p + g p := by
  simpa only [valueL_apply, BoundedContinuousFunction.add_apply] using
    congrArg (fun g : slab (E := E) a b →ᵇ F ↦ g p) (valueL.map_add f g)
theorem smul_apply (c : ℝ) (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (c • f) p = c • f p := by
  simpa only [valueL_apply, BoundedContinuousFunction.smul_apply] using
    congrArg (fun g : slab (E := E) a b →ᵇ F ↦ g p) (valueL.map_smul c f)
theorem hasSpatialFDerivAt (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ f (slabMk y t)) (spatialFDerivL f (slabMk x t)) x := f.2.1 t x
theorem hasSpatialSecondFDerivAt (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) : HasFDerivAt (fun y ↦ spatialFDerivL f (slabMk y t))
      (spatialSecondFDerivL f (slabMk x t)) x := f.2.2.1 t x
theorem hasTimeDerivWithinAt (f : ParabolicC2HolderSpace α E F hab) (x : E) (t : Icc a b) :
    HasDerivWithinAt (timeExtension hab.le f x) (timeDerivL f (slabMk x t)) (Icc a b) t :=
  f.2.2.2 x t
@[simp]
theorem fderiv_eq (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fun y ↦ f (slabMk y t)) x = spatialFDerivL f (slabMk x t) :=
  (f.hasSpatialFDerivAt t x).fderiv
@[simp]
theorem fderiv_spatialFDeriv_eq (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) : fderiv ℝ (fun y ↦ spatialFDerivL f (slabMk y t)) x =
      spatialSecondFDerivL f (slabMk x t) := (f.hasSpatialSecondFDerivAt t x).fderiv
@[simp]
theorem fderiv_fderiv_eq (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ f (slabMk y t)) x = spatialSecondFDerivL f (slabMk x t) := by
  have hx : fderiv ℝ (fun y ↦ f (slabMk y t)) =
      fun y ↦ spatialFDerivL f (slabMk y t) := funext (f.fderiv_eq t)
  rw [hx, f.fderiv_spatialFDeriv_eq]
@[simp]
theorem derivWithin_eq (f : ParabolicC2HolderSpace α E F hab) (x : E) (t : Icc a b) :
    derivWithin (timeExtension hab.le f x) (Icc a b) t = timeDerivL f (slabMk x t) :=
  (f.hasTimeDerivWithinAt x t).derivWithin (uniqueDiffOn_Icc hab t t.2)
section Locality
variable {f g : ParabolicC2HolderSpace α E F hab} {U : Set (slab (E := E) a b)}
end Locality
def mk (u : slab (E := E) a b →ᵇ F) (ux : slab (E := E) a b →ᵇ (E →L[ℝ] F))
    (uxx : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F))
    (ut : HolderSpace α (slab (E := E) a b) F)
    (hx : ∀ t x, HasFDerivAt (fun y ↦ u (slabMk y t)) (ux (slabMk x t)) x)
    (hxx : ∀ t x, HasFDerivAt (fun y ↦ ux (slabMk y t)) (uxx (slabMk x t)) x)
    (ht : ∀ x (t : Icc a b), HasDerivWithinAt (timeExtension hab.le u x)
      (ut (slabMk x t)) (Icc a b) t) : ParabolicC2HolderSpace α E F hab :=
  ⟨WithLp.toLp 1 (WithLp.toLp 1 (u, ux), WithLp.toLp 1 (uxx, ut)), hx, hxx, ht⟩
@[simp]
theorem valueL_mk (u ux uxx ut hx hxx ht) :
    valueL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = u := (rfl)
theorem mk_apply (u ux uxx ut hx hxx ht) (p : slab (E := E) a b) :
    mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht p = u p := by
  rw [← valueL_apply, valueL_mk]
@[simp]
theorem spatialFDerivL_mk (u ux uxx ut hx hxx ht) :
    spatialFDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ux :=
  (rfl)
@[simp]
theorem spatialSecondFDerivL_mk (u ux uxx ut hx hxx ht) :
    spatialSecondFDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) =
      uxx := (rfl)
@[simp]
theorem timeDerivL_mk (u ux uxx ut hx hxx ht) :
    timeDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ut := (rfl)
theorem ext {f g : ParabolicC2HolderSpace α E F hab} (h : ∀ p, f p = g p) : f = g := by
  have hv : valueL f = valueL g := DFunLike.ext _ _ h
  have hx : spatialFDerivL f = spatialFDerivL g := by
    apply DFunLike.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [← f.fderiv_eq, ← g.fderiv_eq]
    exact congrArg (fun q : E → F ↦ fderiv ℝ q x) (funext fun y ↦ h (slabMk y t))
  have hxx : spatialSecondFDerivL f = spatialSecondFDerivL g := by
    apply HolderSpace.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [← f.fderiv_spatialFDeriv_eq, ← g.fderiv_spatialFDeriv_eq, hx]
  have ht : timeDerivL f = timeDerivL g := by
    apply HolderSpace.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [← f.derivWithin_eq, ← g.derivWithin_eq]
    congr 1
    exact funext fun s ↦ h _
  apply Subtype.ext
  exact congrArg (WithLp.toLp 1) (Prod.ext
    (congrArg (WithLp.toLp 1) (Prod.ext hv hx))
    (congrArg (WithLp.toLp 1) (Prod.ext hxx ht)))
private theorem norm_toJet (f : ParabolicC2HolderSpace α E F hab) :
    ‖toJetL f‖ = ‖f‖ := Submodule.norm_coe f
theorem norm_eq (f : ParabolicC2HolderSpace α E F hab) :
    ‖f‖ = ‖valueL f‖ + ‖spatialFDerivL f‖ +
      (‖spatialSecondFDerivL f‖ + ‖timeDerivL f‖) := by
  rw [← norm_toJet f]
  simp only [WithLp.prod_norm_eq_add (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by norm_num),
    Real.rpow_one, ENNReal.toReal_one, one_div_one]
  rfl
theorem norm_def (f : ParabolicC2HolderSpace α E F hab) :
    ‖f‖ = ‖valueL f‖ + ‖spatialFDerivL f‖ +
      (‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _)) +
      (‖(timeDerivL f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)) := by
  rw [norm_eq, HolderSpace.norm_def, HolderSpace.norm_def]
  ring
theorem norm_valueL_le (f : ParabolicC2HolderSpace α E F hab) : ‖valueL f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (spatialFDerivL f), norm_nonneg (spatialSecondFDerivL f),
    norm_nonneg (timeDerivL f)]
theorem norm_spatialSecondFDerivL_le (f : ParabolicC2HolderSpace α E F hab) :
    ‖spatialSecondFDerivL f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (valueL f), norm_nonneg (spatialFDerivL f), norm_nonneg (timeDerivL f)]
theorem norm_timeDerivL_le (f : ParabolicC2HolderSpace α E F hab) :
    ‖timeDerivL f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (valueL f), norm_nonneg (spatialFDerivL f),
    norm_nonneg (spatialSecondFDerivL f)]
theorem iteratedFDeriv_two_apply (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y ↦ f (slabMk y t)) x v =
      spatialSecondFDerivL f (slabMk x t) (v 0) (v 1) := by
  rw [_root_.iteratedFDeriv_two_apply, f.fderiv_fderiv_eq]
theorem norm_iteratedFDeriv_two (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f (slabMk y t)) x‖ =
      ‖spatialSecondFDerivL f (slabMk x t)‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, f.fderiv_fderiv_eq]
end ParabolicC2HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderTwo
section ImportedTaucetiAnalysisPdeParabolicSpacetimeInterpolation
section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace TauCeti.ParabolicSpaceTime
variable {E F : Type*} {a b : ℝ}
theorem timeEHolderNorm_le_of_timeEHolderNorm_le [PseudoMetricSpace F]
    {v : slab (E := E) a b → F} {β γ K D δ : ℝ≥0} (h : timeEHolderNorm β v ≤ K)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hγ : γ ≤ β) (hδ : 0 < δ) :
    timeEHolderNorm γ v ≤ ↑(K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) := by
  refine timeEHolderNorm_le_iff.2 fun x => ?_
  have hx : HolderOnWith K β (fun t => v (slabMk x t)) univ :=
    fun t _ s _ => timeEHolderNorm_le_iff.1 h x t s
  exact fun t s => HolderOnWith.of_le_of_dist_le (fun _ ht _ hs _ => hx.dist_le ht hs)
    (fun _ _ _ _ => hD _ _) hγ hδ t (mem_univ t) s (mem_univ s)
theorem eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le [MetricSpace E]
    [PseudoMetricSpace F] {v : slab (E := E) a b → F} {α β₁ β₂ K₁ K₂ D δ₁ δ₂ : ℝ≥0}
    (h₁ : spaceEHolderNorm β₁ v ≤ K₁) (h₂ : timeEHolderNorm β₂ v ≤ K₂)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hα₁ : α ≤ β₁) (hα₂ : α / 2 ≤ β₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    eHolderNorm α v ≤ ↑(K₁ * δ₁ ^ ((β₁ : ℝ) - α) + D * δ₁ ^ (-(α : ℝ)) +
      (K₂ * δ₂ ^ ((β₂ : ℝ) - (α / 2 : ℝ≥0)) + D * δ₂ ^ (-((α / 2 : ℝ≥0) : ℝ)))) := by
  refine (eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α v).trans ?_
  rw [ENNReal.coe_add]
  gcongr
  · refine spaceEHolderNorm_le_iff.2 fun t => ?_
    have ht : HolderOnWith K₁ β₁ (fun x => v (slabMk x t)) univ :=
      fun x _ y _ => spaceEHolderNorm_le_iff.1 h₁ t x y
    exact fun x y => HolderOnWith.of_le_of_dist_le (fun _ hx _ hy _ => ht.dist_le hx hy)
      (fun _ _ _ _ => hD _ _) hα₁ hδ₁ x (mem_univ x) y (mem_univ y)
  · exact timeEHolderNorm_le_of_timeEHolderNorm_le h₂ hD hα₂ hδ₂
private theorem dist_le_two_mul_of_norm_le [SeminormedAddCommGroup F] {w : E → ℝ → F} {C : ℝ≥0}
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w y t‖ ≤ C) (p q : slab (E := E) a b) :
    dist (w (p : ParabolicSpaceTime E).space (slabTime p))
      (w (q : ParabolicSpaceTime E).space (slabTime q)) ≤ ((2 * C : ℝ≥0) : ℝ) := by
  have := add_le_add (hC (p : ParabolicSpaceTime E).space _ (slabTime p).2)
    (hC (q : ParabolicSpaceTime E).space _ (slabTime q).2)
  push_cast
  linarith [dist_le_norm_add_norm (w (p : ParabolicSpaceTime E).space (slabTime p))
    (w (q : ParabolicSpaceTime E).space (slabTime q))]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem timeEHolderNorm_one_le_of_hasDerivWithinAt {w wₜ : E → ℝ → F} {C : ℝ≥0}
    (hw : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (w y) (wₜ y t) (Icc a b) t)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖wₜ y t‖ ≤ C) :
    timeEHolderNorm 1
        (fun p : slab (E := E) a b => w (p : ParabolicSpaceTime E).space (slabTime p)) ≤ C := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  have hlip := ((convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hw x)
    fun t ht => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC x t ht).to_restrict
  simpa only [space_slabMk, slabTime_slabMk, Set.domRestrict_apply] using holderWith_one.2 hlip t s
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem spaceEHolderNorm_one_le_of_hasFDerivAt {w : E → ℝ → F} {w' : E → ℝ → E →L[ℝ] F}
    {C : ℝ≥0} (hw : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (w · t) (w' y t) y)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w' y t‖ ≤ C) :
    spaceEHolderNorm 1
        (fun p : slab (E := E) a b => w (p : ParabolicSpaceTime E).space (slabTime p)) ≤ C := by
  refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
  have hlip := lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z _ => (hw t t.2 z).hasFDerivWithinAt)
    fun z _ => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC z t t.2)
  simpa only [space_slabMk, slabTime_slabMk] using holderWith_one.2 hlip x y
private theorem absorption_constant_le {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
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
theorem eHolderNorm_add_eHolderNorm_le {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hα : α ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hM₀ : ∀ y, ∀ t ∈ Icc a b, ‖u y t‖ ≤ M₀) (hM₂ : ∀ y, ∀ t ∈ Icc a b, ‖u'' y t‖ ≤ M₂)
    (hMₜ : ∀ y, ∀ t ∈ Icc a b, ‖uₜ y t‖ ≤ Mₜ)
    (hH₂ : eHolderNorm α
      (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) ≤ H₂)
    (hHₜ : eHolderNorm α
      (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) ≤ Hₜ) :
    eHolderNorm α (fun p : slab (E := E) a b => u (p : ParabolicSpaceTime E).space (slabTime p)) +
        eHolderNorm α
          (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀) := by
  have hS₂ := spaceEHolderNorm_one_le_of_hasFDerivAt hu'' hM₂
  set M₁ : ℝ≥0 := 2 * M₀ / ε + M₂ * ε with hM₁_def
  have hM₁ : ∀ y, ∀ t ∈ Icc a b, ‖u' y t‖ ≤ M₁ := fun y t ht => by
    have hlip : HolderWith M₂ 1 fun x => u' x t := fun x z => by
      simpa only [space_slabMk, slabTime_slabMk] using spaceEHolderNorm_le_iff.1 hS₂ ⟨t, ht⟩ x z
    simpa [hM₁_def] using hlip.norm_le_of_hasFDerivAt (hu' t ht) (fun z => hM₀ z t ht)
      (NNReal.coe_pos.2 hε) y
  have hK : timeEHolderNorm ((1 + α) / 2)
      (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (timeEHolderNorm_le_eHolderNorm_add_eHolderNorm α hu' hu'' huₜ).trans
      (add_le_add hH₂ hHₜ)
  have hα₂ : α / 2 ≤ 1 := (half_le_self α.coe_nonneg).trans hα
  have hα₂' : α / 2 ≤ (1 + α) / 2 := by gcongr; exact le_add_self
  have hε₂ : 0 < ε ^ 2 := by positivity
  have hU := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le
    (spaceEHolderNorm_one_le_of_hasFDerivAt hu' hM₁)
    (timeEHolderNorm_one_le_of_hasDerivWithinAt huₜ hMₜ) (dist_le_two_mul_of_norm_le hM₀) hα
    hα₂ hε hε₂
  have hU' := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le hS₂ hK
    (dist_le_two_mul_of_norm_le hM₁) hα hα₂' hε hε₂
  refine (add_le_add hU hU').trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact absorption_constant_le hε hε₁
end TauCeti.ParabolicSpaceTime
end
end
end ImportedTaucetiAnalysisPdeParabolicSpacetimeInterpolation
section ImportedTaucetiAnalysisPdeParabolicHolderInterpolation
section
noncomputable section
namespace TauCeti
open Set ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction
namespace ParabolicC2HolderSpace
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
theorem norm_spatialFDerivL_le (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) :
    ‖spatialFDerivL f‖ ≤
      2 * ‖valueL f‖ / ε + ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ * ε := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hlip : HolderWith ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊ 1
      fun y ↦ spatialFDerivL f (slabMk y t) := by
    refine holderWith_one.2 (lipschitzWith_of_nnnorm_fderiv_le
      (fun y ↦ (f.hasSpatialSecondFDerivAt t y).differentiableAt) fun y ↦ ?_)
    rw [f.fderiv_spatialFDeriv_eq, ← HolderSpace.toBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.nnnorm_coe_le_nnnorm _ _
  simpa using hlip.norm_le_of_hasFDerivAt (f.hasSpatialFDerivAt t)
    (fun y ↦ (valueL f).norm_coe_le_norm (slabMk y t)) hε x
private theorem eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    eHolderNorm α (valueL f : slab (E := E) a b → F) +
        eHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) *
          (‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊ +
            ‖(timeDerivL f).toBoundedContinuousFunction‖₊ +
            nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) +
            nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)) +
        14 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖₊) := by
  have hx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ timeExtension hab.le f z t)
        (timeExtension hab.le (spatialFDerivL f) y t) y := by
    intro t ht y
    simpa [timeExtension_def, projIcc_of_mem hab.le ht] using f.hasSpatialFDerivAt ⟨t, ht⟩ y
  have hxx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ timeExtension hab.le (spatialFDerivL f) z t)
        (timeExtension hab.le (spatialSecondFDerivL f) y t) y := by
    intro t ht y
    simpa [timeExtension_def, projIcc_of_mem hab.le ht] using
      f.hasSpatialSecondFDerivAt ⟨t, ht⟩ y
  have ht : ∀ y, ∀ t ∈ Icc a b,
      HasDerivWithinAt (timeExtension hab.le f y)
        (timeExtension hab.le (timeDerivL f) y t) (Icc a b) t := by
    intro y t ht
    simpa [timeExtension_def, projIcc_of_mem hab.le ht] using f.hasTimeDerivWithinAt y ⟨t, ht⟩
  have h := ParabolicSpaceTime.eHolderNorm_add_eHolderNorm_le hα hε hε₁ hx hxx ht
    (M₀ := ‖valueL f‖₊) (M₂ := ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊)
    (Mₜ := ‖(timeDerivL f).toBoundedContinuousFunction‖₊)
    (H₂ := nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _))
    (Hₜ := nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _))
    (fun y t _ ↦ by
      rw [timeExtension_def, coe_nnnorm]
      exact (valueL f).norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (spatialSecondFDerivL f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (timeDerivL f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (by
      rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
        (spatialSecondFDerivL f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
    (by
      rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
        (timeDerivL f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
  rwa [timeExtension_space_slabTime, timeExtension_space_slabTime] at h
theorem memHolder_valueL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    MemHolder α (valueL f : slab (E := E) a b → F) := by
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_self_add.trans h).trans_lt ENNReal.coe_lt_top)
theorem memHolder_spatialFDerivL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    MemHolder α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F) := by
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_add_self.trans h).trans_lt ENNReal.coe_lt_top)
private theorem norm_valueL_add_nnHolderNorm_add_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖valueL f‖ + nnHolderNorm α (valueL f : slab (E := E) a b → F) +
        (‖spatialFDerivL f‖ +
          nnHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F)) ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖ := by
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε := NNReal.coe_pos.1 hε
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f hε' hε₁
  rw [← (memHolder_valueL hα f).coe_nnHolderNorm_eq_eHolderNorm,
    ← (memHolder_spatialFDerivL hα f).coe_nnHolderNorm_eq_eHolderNorm, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h
  push_cast at h
  have hN : ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ +
      ‖(timeDerivL f).toBoundedContinuousFunction‖ +
      nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) +
      nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _) ≤ ‖f‖ := by
    rw [norm_def]
    linarith [norm_nonneg (valueL f), norm_nonneg (spatialFDerivL f)]
  have hM₂ : ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ ≤ ‖f‖ :=
    le_trans (by linarith [NNReal.coe_nonneg (nnHolderNorm α
      ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (timeDerivL f).toBoundedContinuousFunction]) hN
  have hD := f.norm_spatialFDerivL_le hε
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  have hpow₁ : (ε : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε₁' (by linarith [α.coe_nonneg] :
      1 - (α : ℝ) ≤ 1)
  have hpow₂ : (ε : ℝ)⁻¹ ≤ ε ^ (-(1 + (α : ℝ))) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁'
      (by linarith [α.coe_nonneg] : -(1 + (α : ℝ)) ≤ -1)
  have hpow₃ : (1 : ℝ) ≤ ε ^ (-(1 + (α : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁' (by linarith [α.coe_nonneg])
  have hM₀ := norm_nonneg (valueL f)
  have hf := norm_nonneg f
  have hP : (0 : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by positivity
  have hdiv : 2 * ‖valueL f‖ / ε = 2 * (ε : ℝ)⁻¹ * ‖valueL f‖ := by ring
  rw [hdiv] at hD
  nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 6 * ε ^ (1 - (α : ℝ))),
    mul_le_mul_of_nonneg_right hpow₂ hM₀, mul_le_mul_of_nonneg_right hpow₃ hM₀,
    mul_le_mul hpow₁ hM₂ (norm_nonneg _) hP]
def valueHolderL (hα : α ≤ 1) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction (valueL f) (memHolder_valueL hα f)
      map_add' f g := HolderSpace.ext fun p ↦ by simp [HolderSpace.add_apply]
      map_smul' c f := HolderSpace.ext fun p ↦ by simp [HolderSpace.smul_apply] }
    24 fun f ↦ by
      have h := norm_valueL_add_nnHolderNorm_add_le hα f one_pos le_rfl
      have hD := add_nonneg (norm_nonneg (spatialFDerivL f)) (NNReal.coe_nonneg
        (nnHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F)))
      have hv := norm_valueL_le f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      simp only [Real.one_rpow] at h
      linarith
def spatialFDerivHolderL (hα : α ≤ 1) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] HolderSpace α (slab (E := E) a b) (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction (spatialFDerivL f)
        (memHolder_spatialFDerivL hα f)
      map_add' f g := HolderSpace.ext fun p ↦ by simp [HolderSpace.add_apply]
      map_smul' c f := HolderSpace.ext fun p ↦ by simp [HolderSpace.smul_apply] }
    24 fun f ↦ by
      have h := norm_valueL_add_nnHolderNorm_add_le hα f one_pos le_rfl
      have hV := add_nonneg (norm_nonneg (valueL f)) (NNReal.coe_nonneg
        (nnHolderNorm α (valueL f : slab (E := E) a b → F)))
      have hv := norm_valueL_le f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      simp only [Real.one_rpow] at h
      linarith
@[simp]
theorem toBoundedContinuousFunction_valueHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (valueHolderL hα f).toBoundedContinuousFunction = valueL f := by
  simp [valueHolderL]
@[simp]
theorem valueHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : valueHolderL hα f p = f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply, toBoundedContinuousFunction_valueHolderL,
    valueL_apply]
@[simp]
theorem toBoundedContinuousFunction_spatialFDerivHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (spatialFDerivHolderL hα f).toBoundedContinuousFunction = spatialFDerivL f := by
  simp [spatialFDerivHolderL]
@[simp]
theorem spatialFDerivHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : spatialFDerivHolderL hα f p = spatialFDerivL f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_spatialFDerivHolderL]
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖valueHolderL hα f‖ + ‖spatialFDerivHolderL hα f‖ ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖ := by
  rw [HolderSpace.norm_def, HolderSpace.norm_def, toBoundedContinuousFunction_valueHolderL,
    toBoundedContinuousFunction_spatialFDerivHolderL, add_assoc]
  exact (add_assoc _ _ _).symm.trans_le (norm_valueL_add_nnHolderNorm_add_le hα f hε hε₁)
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    ‖valueHolderL hα f‖ + ‖spatialFDerivHolderL hα f‖ ≤ 24 * ‖f‖ := by
  have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα f one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at h
  linarith [norm_valueL_le f]
theorem norm_valueHolderL_le_mul (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    ‖valueHolderL hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα f)
theorem norm_spatialFDerivHolderL_le_mul (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    ‖spatialFDerivHolderL hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans
    (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα f)
end ParabolicC2HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderInterpolation
section ImportedTaucetiAnalysisHolderIterated
section
noncomputable section
namespace TauCeti
open scoped NNReal BoundedContinuousFunction
universe u v
variable (k : ℕ) (α : ℝ≥0) (E : Type u) (F : Type v)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance CkHolderSpace.instNormedAddCommGroupBoundedContinuousFunction (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance
def CkHolderSpace : Type _ :=
  let field (i : Fin (k + 1)) :
      WithLp 1 ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
        HolderSpace α E (E [×k]→L[ℝ] F)) →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
    Fin.lastCases (motive := fun i : Fin (k + 1) ↦ WithLp 1
        ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
          HolderSpace α E (E [×k]→L[ℝ] F)) →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
      (HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
      (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i
  let graph : Submodule ℝ (WithLp 1 ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) ×
      HolderSpace α E (E [×k]→L[ℝ] F))) :=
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
namespace CkHolderSpace
variable {k α E F}
variable (k α E F) in
private abbrev Jet := WithLp 1
  ((PiLp 1 fun i : Fin k ↦ E →ᵇ (E [×i]→L[ℝ] F)) × HolderSpace α E (E [×k]→L[ℝ] F))
private def fieldL (i : Fin (k + 1)) : Jet k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
  Fin.lastCases (motive := fun i : Fin (k + 1) ↦ Jet k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
    (HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i
private theorem fieldL_castSucc (j : Fin k) (J : Jet k α E F) :
    fieldL j.castSucc J = J.ofLp.1 j :=
  congrArg (· J) (Fin.lastCases_castSucc (motive := fun i : Fin (k + 1) ↦
    Jet k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F))) j)
private theorem fieldL_last (J : Jet k α E F) :
    fieldL (Fin.last k) J = J.ofLp.2.toBoundedContinuousFunction :=
  (congrArg (· J) (Fin.lastCases_last (motive := fun i : Fin (k + 1) ↦
    Jet k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)))
    (last := HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (cast := fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)))).trans (by simp)
variable (E F) in
private def curryLeftL (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [×j]→L[ℝ] F) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).toContinuousLinearEquiv
private theorem curryLeftL_apply (j : ℕ) (g : E [×j + 1]→L[ℝ] F) :
    curryLeftL E F j g = g.curryLeft := by
  (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; ext v) | (ext x : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext) | ext x v)
  simp [curryLeftL]
private def IsJetGraph (J : Jet k α E F) : Prop :=
  ∀ (j : Fin k) (x : E), HasFDerivAt (fieldL j.castSucc J : E → E [×j]→L[ℝ] F)
    (curryLeftL E F j (fieldL j.succ J x)) x
private def equivSubtype : CkHolderSpace k α E F ≃ {J : Jet k α E F // IsJetGraph J} :=
  Equiv.refl _
private def toJet (f : CkHolderSpace k α E F) : Jet k α E F := (equivSubtype f).1
private def mk (J : Jet k α E F) (hJ : IsJetGraph J) : CkHolderSpace k α E F :=
  equivSubtype.symm ⟨J, hJ⟩
private theorem toJet_injective : Function.Injective (toJet (k := k) (α := α) (E := E) (F := F)) :=
  fun _ _ h ↦ equivSubtype.injective (Subtype.ext h)
private theorem toJet_mk (J : Jet k α E F) (hJ) : toJet (mk J hJ) = J := by
  rw [toJet, mk, Equiv.apply_symm_apply]
private theorem hasFDerivAt_fieldL (f : CkHolderSpace k α E F) (j : Fin k) (x : E) :
    HasFDerivAt (fieldL j.castSucc (toJet f) : E → E [×j]→L[ℝ] F)
      (curryLeftL E F j (fieldL j.succ (toJet f) x)) x :=
  (equivSubtype f).2 j x
instance instNormedAddCommGroup : NormedAddCommGroup (CkHolderSpace k α E F) := by
  unfold CkHolderSpace
  infer_instance
instance instNormedSpace : NormedSpace ℝ (CkHolderSpace k α E F) := by
  unfold CkHolderSpace
  infer_instance
private def toJetL : CkHolderSpace k α E F →L[ℝ] Jet k α E F := by
  unfold CkHolderSpace
  exact Submodule.subtypeL _
private theorem toJetL_apply (f : CkHolderSpace k α E F) : toJetL f = toJet f :=
  rfl
def iteratedFDeriv (f : CkHolderSpace k α E F) (i : Fin (k + 1)) : E →ᵇ (E [×i]→L[ℝ] F) :=
  fieldL i (toJet f)
def toFun (f : CkHolderSpace k α E F) (x : E) : F :=
  (f.iteratedFDeriv ⟨0, k.succ_pos⟩ x).curry0
private def series (f : CkHolderSpace k α E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m ↦ if h : m < k + 1 then f.iteratedFDeriv ⟨m, h⟩ x else 0
private theorem series_of_lt (f : CkHolderSpace k α E F) (x : E) {m : ℕ} (h : m < k + 1) :
    series f x m = f.iteratedFDeriv ⟨m, h⟩ x := by
  simp [series, h]
private theorem hasFTaylorSeriesUpTo (f : CkHolderSpace k α E F) :
    HasFTaylorSeriesUpTo k f.toFun (series f) where
  zero_eq x := by
    rw [series_of_lt f x k.succ_pos, toFun]
  fderiv m hm x := by
    have hmk : m < k := by exact_mod_cast hm
    have hfun : (fun y ↦ series f y m) = (fieldL (⟨m, hmk⟩ : Fin k).castSucc (toJet f) : _) :=
      funext fun y ↦ series_of_lt f y (by omega)
    rw [hfun, series_of_lt f x (by omega), ← curryLeftL_apply]
    exact hasFDerivAt_fieldL f ⟨m, hmk⟩ x
  cont m hm := by
    have hmk : m < k + 1 := by
      have : m ≤ k := by exact_mod_cast hm
      omega
    have hfun : (fun y ↦ series f y m) = (f.iteratedFDeriv ⟨m, hmk⟩ : _) :=
      funext fun y ↦ series_of_lt f y hmk
    rw [hfun]
    exact (f.iteratedFDeriv ⟨m, hmk⟩).continuous
private theorem iteratedFDeriv_toFun (f : CkHolderSpace k α E F) (i : Fin (k + 1)) (x : E) :
    _root_.iteratedFDeriv ℝ i f.toFun x = f.iteratedFDeriv i x := by
  rw [← (hasFTaylorSeriesUpTo f).eq_iteratedFDeriv (by exact_mod_cast i.is_le) x,
    series_of_lt f x i.2]
theorem toFun_injective : Function.Injective (toFun (k := k) (α := α) (E := E) (F := F)) := by
  intro f g hfg
  have hfield : ∀ i, f.iteratedFDeriv i = g.iteratedFDeriv i := fun i ↦ by
    ext1 x
    rw [← iteratedFDeriv_toFun, ← iteratedFDeriv_toFun, hfg]
  apply toJet_injective
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · apply WithLp.ofLp_injective 1
    funext j
    have := hfield j.castSucc
    rwa [iteratedFDeriv, iteratedFDeriv, fieldL_castSucc, fieldL_castSucc] at this
  · apply HolderSpace.ext
    intro x
    have := DFunLike.congr_fun (hfield (Fin.last k)) x
    rwa [iteratedFDeriv, iteratedFDeriv, fieldL_last, fieldL_last,
      HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply] at this
instance instFunLike : FunLike (CkHolderSpace k α E F) E F where
  coe := toFun
  coe_injective := toFun_injective
@[simp]
theorem toFun_eq_coe (f : CkHolderSpace k α E F) : f.toFun = ⇑f :=
  (rfl)
theorem ext {f g : CkHolderSpace k α E F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
def iteratedFDerivL (i : Fin (k + 1)) :
    CkHolderSpace k α E F →L[ℝ] (E →ᵇ (E [×i]→L[ℝ] F)) :=
  (fieldL i).comp toJetL
@[simp]
theorem iteratedFDerivL_apply (i : Fin (k + 1)) (f : CkHolderSpace k α E F) :
    iteratedFDerivL i f = f.iteratedFDeriv i := by
  rw [iteratedFDerivL, ContinuousLinearMap.comp_apply, toJetL_apply, iteratedFDeriv]
@[simp]
theorem iteratedFDeriv_zero (i : Fin (k + 1)) :
    (0 : CkHolderSpace k α E F).iteratedFDeriv i = 0 := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL (α := α) (E := E) (F := F) i).map_zero
@[simp]
theorem iteratedFDeriv_add (f g : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    (f + g).iteratedFDeriv i = f.iteratedFDeriv i + g.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_add f g
@[simp]
theorem iteratedFDeriv_smul (c : ℝ) (f : CkHolderSpace k α E F) (i : Fin (k + 1)) :
    (c • f).iteratedFDeriv i = c • f.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_smul c f
@[simp]
theorem coe_zero : ⇑(0 : CkHolderSpace k α E F) = 0 := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_zero, Pi.zero_apply,
    FunLike.coe_zero]
  simp
@[simp]
theorem coe_add (f g : CkHolderSpace k α E F) : ⇑(f + g) = f + g := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_add, Pi.add_apply,
    BoundedContinuousFunction.add_apply]
  simp
@[simp]
theorem coe_smul (c : ℝ) (f : CkHolderSpace k α E F) : ⇑(c • f) = c • ⇑f := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_smul, Pi.smul_apply,
    BoundedContinuousFunction.smul_apply]
  simp
private def bcfOf {G : Type*} [NormedAddCommGroup G] (g : E → G) (hg : Continuous g)
    (hbdd : ∃ C, ∀ x, ‖g x‖ ≤ C) : E →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup g hg hbdd.choose hbdd.choose_spec
private def jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : Jet k α E F :=
  WithLp.toLp 1
    (WithLp.toLp 1 fun j : Fin k ↦ bcfOf (_root_.iteratedFDeriv ℝ j f)
        (hf.continuous_iteratedFDeriv (by exact_mod_cast j.2.le)) (hbdd j j.2.le),
      HolderSpace.ofBoundedContinuousFunction
        (bcfOf (_root_.iteratedFDeriv ℝ k f) (hf.continuous_iteratedFDeriv le_rfl)
          (hbdd k le_rfl)) hholder)
private theorem fieldL_jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) (i : Fin (k + 1)) (x : E) :
    fieldL i (jetOf f hf hbdd hholder) x = _root_.iteratedFDeriv ℝ i f x := by
  induction i using Fin.lastCases with
  | last =>
    rw [fieldL_last]
    simp [jetOf, bcfOf]
  | cast j =>
    rw [fieldL_castSucc]
    simp [jetOf, bcfOf]
private theorem isJetGraph_jetOf (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    IsJetGraph (jetOf f hf hbdd hholder) := fun j x ↦ by
  have hfun : (fieldL j.castSucc (jetOf f hf hbdd hholder) : E → E [×j]→L[ℝ] F) =
      _root_.iteratedFDeriv ℝ j f :=
    funext (fieldL_jetOf f hf hbdd hholder j.castSucc)
  have h := (hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast j.2) x).hasFDerivAt
  rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
  rw [hfun, fieldL_jetOf]
  exact h
def ofContDiff (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) : CkHolderSpace k α E F :=
  mk (jetOf f hf hbdd hholder) (isJetGraph_jetOf f hf hbdd hholder)
@[simp]
theorem coe_ofContDiff (f : E → F) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder α (_root_.iteratedFDeriv ℝ k f)) :
    ⇑(ofContDiff f hf hbdd hholder) = f := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  rw [← toFun_eq_coe, toFun, iteratedFDeriv, ofContDiff, toJet_mk, fieldL_jetOf,
    iteratedFDeriv_zero_eq_comp]
  simp
end CkHolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisHolderIterated
section ImportedTaucetiAnalysisPdeParabolicHolderTrace
section
noncomputable section
namespace TauCeti.ParabolicC2HolderSpace
open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
theorem contDiff_spatialSlice (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) :
    ContDiff ℝ 2 (fun x ↦ f (slabMk x t)) := by
  have hx : _root_.fderiv ℝ (fun x ↦ f (slabMk x t)) =
      fun x ↦ spatialFDerivL f (slabMk x t) := funext (f.fderiv_eq t)
  have hxx : _root_.fderiv ℝ (_root_.fderiv ℝ fun x ↦ f (slabMk x t)) =
      fun x ↦ spatialSecondFDerivL f (slabMk x t) :=
    funext (f.fderiv_fderiv_eq t)
  have hc : Continuous (fun x : E ↦ slabMk x t) :=
    continuous_slabMk.comp (continuous_id.prodMk continuous_const)
  rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (f.hasSpatialFDerivAt t x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_fderiv, hxx, hx]
  exact ⟨fun x ↦ (f.hasSpatialSecondFDerivAt t x).differentiableAt,
    (spatialSecondFDerivL f).continuous.comp hc⟩
theorem holderWith_iteratedFDeriv_two_spatialSlice
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) :
    HolderWith (nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _))
      α (iteratedFDeriv ℝ 2 (fun x ↦ f (slabMk x t))) := by
  have hh : HolderWith
      (nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _))
      α (fun x : E ↦ spatialSecondFDerivL f (slabMk x t)) := by
    intro x y
    simpa [edist_slabMk] using
      (spatialSecondFDerivL f).memHolder.holderWith (slabMk x t) (slabMk y t)
  have he : (fun x ↦ (continuousMultilinearCurryFin2 ℝ E F).symm
      (spatialSecondFDerivL f (slabMk x t))) =
      iteratedFDeriv ℝ 2 (fun x ↦ f (slabMk x t)) := by
    funext x
    ext v
    rw [continuousMultilinearCurryFin2_symm_apply, f.iteratedFDeriv_two_apply]
  simpa [Function.comp_def, he] using
    (continuousMultilinearCurryFin2 ℝ E F).symm.isometry.lipschitz.holderWith.comp hh
private theorem norm_iteratedFDeriv_zero_spatialSlice_le
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 0 (fun y ↦ f (slabMk y t)) x‖ ≤ ‖valueL f‖ := by
  simpa using (valueL f).norm_coe_le_norm (slabMk x t)
private theorem norm_iteratedFDeriv_one_spatialSlice_le
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y ↦ f (slabMk y t)) x‖ ≤ ‖spatialFDerivL f‖ := by
  simpa using (spatialFDerivL f).norm_coe_le_norm (slabMk x t)
private theorem norm_iteratedFDeriv_two_spatialSlice_le
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ f (slabMk y t)) x‖ ≤
      ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ := by
  simpa [f.norm_iteratedFDeriv_two t x] using
    (spatialSecondFDerivL f).toBoundedContinuousFunction.norm_coe_le_norm (slabMk x t)
private theorem bounded_iteratedFDeriv_spatialSlice
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) :
    ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ f (slabMk y t)) x‖ ≤ C := by
  intro i hi
  interval_cases i
  · exact ⟨_, norm_iteratedFDeriv_zero_spatialSlice_le f t⟩
  · exact ⟨_, norm_iteratedFDeriv_one_spatialSlice_le f t⟩
  · exact ⟨_, norm_iteratedFDeriv_two_spatialSlice_le f t⟩
def spatialTrace (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) :
    CkHolderSpace 2 α E F :=
  CkHolderSpace.ofContDiff (fun x ↦ f (slabMk x t)) (f.contDiff_spatialSlice t)
    (bounded_iteratedFDeriv_spatialSlice f t)
    (f.holderWith_iteratedFDeriv_two_spatialSlice t).memHolder
@[simp]
theorem spatialTrace_apply (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    f.spatialTrace t x = f (slabMk x t) := by
  simp [spatialTrace]
section TimeReversal
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end TimeReversal
end TauCeti.ParabolicC2HolderSpace
namespace TauCeti.ParabolicC1HolderSpace
open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
section TimeReversal
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end TimeReversal
end TauCeti.ParabolicC1HolderSpace
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderTrace
section ImportedTaucetiAnalysisNormedOperatorHolder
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
theorem holderOnWith_comp₂ (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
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
theorem holderWith_comp₂ (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
    {α Kf Kg Mf Mg : ℝ≥0} {f : X → E} {g : X → F}
    (hf : HolderWith Kf α f) (hg : HolderWith Kg α g)
    (hfnorm : ∀ x, ‖f x‖ ≤ Mf) (hgnorm : ∀ x, ‖g x‖ ≤ Mg) :
    HolderWith (‖B‖₊ * (Mf * Kg + Mg * Kf)) α (fun x ↦ B (f x) (g x)) :=
  holderOnWith_univ.mp (B.holderOnWith_comp₂ (hf.holderOnWith univ)
    (hg.holderOnWith univ) (fun x _ ↦ hfnorm x) (fun x _ ↦ hgnorm x))
end ContinuousLinearMap
namespace HolderWith
variable {𝕜 X G : Type*} [NontriviallyNormedField 𝕜] [PseudoEMetricSpace X]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
theorem norm_smulRight_sub_le {ι Y : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [PseudoMetricSpace Y]
    {H α : ℝ≥0} {g : Y → G} (hg : HolderWith H α g) (L : ContinuousMultilinearMap 𝕜 E 𝕜)
    (x y : Y) : ‖L.smulRight (g x - g y)‖ ≤ H * (‖L‖ * dist x y ^ (α : ℝ)) := by
  rw [ContinuousMultilinearMap.norm_smulRight, mul_left_comm, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hg.dist_le x y) (norm_nonneg _)
end HolderWith
end
end ImportedTaucetiAnalysisNormedOperatorHolder
section ImportedTaucetiAnalysisHolderBilinear
section
noncomputable section
open scoped NNReal BoundedContinuousFunction
open TauCeti
namespace ContinuousLinearMap
variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0}
private def holderBilinear (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) : HolderSpace α X G :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ B (f x) (g x))
      ((B.continuous.comp f.continuous).clm_apply g.continuous)
      (‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
      (fun x ↦ (B.le_opNorm₂ _ _).trans (by
        gcongr
        · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
        · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)))
    (by
      simpa using (B.holderWith_comp₂
        (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
        f.memHolder.holderWith g.memHolder.holderWith
        f.toBoundedContinuousFunction.norm_coe_le_norm
        g.toBoundedContinuousFunction.norm_coe_le_norm).memHolder)
private theorem holderBilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) (x : X) :
    holderBilinear B f g x = B (f x) (g x) := by
  simp [holderBilinear]
private theorem norm_holderBilinear_le (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) :
    ‖holderBilinear B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  have hholder := B.holderWith_comp₂
    (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
    f.memHolder.holderWith g.memHolder.holderWith
    f.toBoundedContinuousFunction.norm_coe_le_norm
    g.toBoundedContinuousFunction.norm_coe_le_norm
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith
    (M := ‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
    (by positivity) (fun x ↦ ?_)
    (by rw [funext (holderBilinear_apply B f g)]; simpa using hholder)).trans ?_
  · rw [holderBilinear_apply]
    exact (B.le_opNorm₂ _ _).trans (by
      gcongr
      · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
      · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)
  · simp only [HolderSpace.norm_def, NNReal.coe_mul, NNReal.coe_add, coe_nnnorm,
      HolderSpace.coe_toBoundedContinuousFunction]
    nlinarith [mul_nonneg (norm_nonneg B)
      (mul_nonneg (NNReal.coe_nonneg (nnHolderNorm α (f : X → E)))
        (NNReal.coe_nonneg (nnHolderNorm α (g : X → F))))]
private def holderBilinearLinear (B : E →L[ℝ] F →L[ℝ] G) :
    HolderSpace α X E →ₗ[ℝ] HolderSpace α X F →ₗ[ℝ] HolderSpace α X G :=
  LinearMap.mk₂ ℝ (holderBilinear B)
    (fun f₁ f₂ g ↦ HolderSpace.ext fun x ↦ by
      simp [holderBilinear_apply])
    (fun c f g ↦ HolderSpace.ext fun x ↦ by
      simp [holderBilinear_apply])
    (fun f g₁ g₂ ↦ HolderSpace.ext fun x ↦ by
      simp [holderBilinear_apply])
    (fun c f g ↦ HolderSpace.ext fun x ↦ by
      simp [holderBilinear_apply])
def compHolder₂ (B : E →L[ℝ] F →L[ℝ] G) :
    HolderSpace α X E →L[ℝ] HolderSpace α X F →L[ℝ] HolderSpace α X G :=
  (holderBilinearLinear B).mkContinuous₂ ‖B‖ (norm_holderBilinear_le B)
@[simp]
theorem compHolder₂_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) (x : X) :
    B.compHolder₂ f g x = B (f x) (g x) := by
  simp [compHolder₂, holderBilinearLinear, holderBilinear_apply]
theorem norm_compHolder₂_le (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.compHolder₂ (α := α) (X := X)‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _
theorem norm_compHolder₂_apply_le (B : E →L[ℝ] F →L[ℝ] G) (f : HolderSpace α X E)
    (g : HolderSpace α X F) : ‖B.compHolder₂ f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
  (B.compHolder₂.le_opNorm₂ f g).trans (by gcongr; exact B.norm_compHolder₂_le)
theorem norm_id_compHolder₂_apply_le (f : HolderSpace α X (F →L[ℝ] G)) (g : HolderSpace α X F) :
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] G)).compHolder₂ f g‖ ≤ ‖f‖ * ‖g‖ :=
  (norm_compHolder₂_apply_le _ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg f) ContinuousLinearMap.norm_id_le) (norm_nonneg g))
@[simp]
theorem norm_compHolder₂ [Nonempty X] (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.compHolder₂ (α := α) (X := X)‖ = ‖B‖ := by
  refine le_antisymm B.norm_compHolder₂_le
    (B.opNorm_le_bound₂ (norm_nonneg (B.compHolder₂ (α := α) (X := X))) ?_)
  intro e f
  obtain ⟨x⟩ := ‹Nonempty X›
  calc
    ‖B e f‖ = ‖B.compHolder₂ (HolderSpace.const (α := α) (X := X) e)
        (HolderSpace.const f) x‖ := by
      simp
    _ ≤ ‖B.compHolder₂ (HolderSpace.const (α := α) e) (HolderSpace.const f)‖ := by
      let h := B.compHolder₂ (HolderSpace.const (α := α) (X := X) e) (HolderSpace.const f)
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (h.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          h.norm_toBoundedContinuousFunction_le
    _ ≤ _ := by
      simpa only [HolderSpace.norm_const] using (B.compHolder₂ (α := α) (X := X)).le_opNorm₂
        (HolderSpace.const e) (HolderSpace.const f)
@[simp]
theorem compHolder₂_flip (B : E →L[ℝ] F →L[ℝ] G) :
    B.flip.compHolder₂ (α := α) (X := X) = B.compHolder₂.flip := by
  ext f g : 2
  apply HolderSpace.ext
  intro x
  simp
@[simp]
theorem compHolder₂_const (B : E →L[ℝ] F →L[ℝ] G) (e : E) (f : F) :
    B.compHolder₂ (HolderSpace.const (α := α) (X := X) e) (HolderSpace.const f) =
      HolderSpace.const (B e f) := by
  apply HolderSpace.ext
  intro x
  simp
section ExtendByZero
variable {s : Set X}
end ExtendByZero
end ContinuousLinearMap
end
end
end ImportedTaucetiAnalysisHolderBilinear
section ImportedTaucetiAnalysisPdeParabolicHolderCompspatial
section
noncomputable section
namespace TauCeti
open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction
namespace ParabolicC2HolderSpace
variable {α : ℝ≥0} {E E' E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
private local instance hessNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance hessNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private local instance hessNormedAddCommGroup' :
    NormedAddCommGroup (E' →L[ℝ] E' →L[ℝ] F) := inferInstance
private local instance hessNormedSpace' : NormedSpace ℝ (E' →L[ℝ] E' →L[ℝ] F) := inferInstance
private def compSpatial (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab) :
    ParabolicC2HolderSpace α E F hab :=
  mk ((valueL u).compContinuous ⟨_, (lipschitzWith_slabSpaceMap e.lipschitz).continuous⟩)
    ((e.precomp F).compLeftContinuousBounded _
      ((spatialFDerivL u).compContinuous
        ⟨_, (lipschitzWith_slabSpaceMap e.lipschitz).continuous⟩))
    ((ContinuousLinearMap.id ℝ _).compHolder₂
      (HolderSpace.const
        (ContinuousLinearMap.postcomp E (e.precomp F) ∘L e.precomp (E' →L[ℝ] F)))
      (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap e.lipschitz)
        (spatialSecondFDerivL u)))
    (HolderSpace.compLipschitzL _ (lipschitzWith_slabSpaceMap e.lipschitz) (timeDerivL u))
    (fun t x ↦ by
      simpa [Function.comp_def] using (u.hasSpatialFDerivAt t (e x)).comp x e.hasFDerivAt)
    (fun t x ↦ by
      simpa [Function.comp_def] using (e.precomp F).hasFDerivAt.comp x
        ((u.hasSpatialSecondFDerivAt t (e x)).comp x e.hasFDerivAt))
    (fun x t ↦ by
      simpa [timeExtension_def] using u.hasTimeDerivWithinAt (e x) t)
private theorem compSpatial_apply (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) : compSpatial e u p = u (slabSpaceMap e p) := by
  simp [compSpatial]
private theorem norm_compLipschitzL_slabSpaceMap_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (e : E →L[ℝ] E') (f : HolderSpace α (slab (E := E') a b) G) :
    ‖HolderSpace.compLipschitzL _
        (lipschitzWith_slabSpaceMap (a := a) (b := b) e.lipschitz) f‖ ≤
      max ‖e‖ 1 ^ (α : ℝ) * ‖f‖ := by
  have hMα : 1 ≤ max ‖e‖ 1 ^ (α : ℝ) := Real.one_le_rpow (le_max_right _ _) (by positivity)
  have hK : max 1 (((max ‖e‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) = max ‖e‖ 1 ^ (α : ℝ) := by
    simpa using max_eq_right hMα
  have h := (HolderSpace.compLipschitzL _ _).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le
      (lipschitzWith_slabSpaceMap (a := a) (b := b) e.lipschitz)) f
  rwa [hK] at h
private theorem norm_compSpatial_le (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab) :
    ‖compSpatial e u‖ ≤ max ‖e‖ 1 ^ 2 * max ‖e‖ 1 ^ (α : ℝ) * ‖u‖ := by
  set M := max ‖e‖ 1
  have hM : 1 ≤ M := le_max_right _ _
  have hMα : 1 ≤ M ^ (α : ℝ) := Real.one_le_rpow hM (by positivity)
  have h₀ : ‖valueL (compSpatial e u)‖ ≤ ‖valueL u‖ := by
    rw [compSpatial, valueL_mk]
    exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have h₁ : ‖spatialFDerivL (compSpatial e u)‖ ≤ ‖e‖ * ‖spatialFDerivL u‖ := by
    rw [compSpatial, spatialFDerivL_mk]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [ContinuousLinearMap.compLeftContinuousBounded_apply, ContinuousLinearMap.precomp_apply]
    calc ‖(spatialFDerivL u (slabSpaceMap e p)).comp e‖
        ≤ ‖spatialFDerivL u (slabSpaceMap e p)‖ * ‖e‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖spatialFDerivL u‖ * ‖e‖ := by gcongr; exact (spatialFDerivL u).norm_coe_le_norm _
      _ = ‖e‖ * ‖spatialFDerivL u‖ := mul_comm _ _
  have h₂ : ‖spatialSecondFDerivL (compSpatial e u)‖ ≤
      ‖e‖ ^ 2 * (M ^ (α : ℝ) * ‖spatialSecondFDerivL u‖) := by
    rw [compSpatial, spatialSecondFDerivL_mk]
    refine (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans ?_
    gcongr
    · refine (HolderSpace.norm_const_le _).trans <|
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
        ContinuousLinearMap.precomp_apply]
      calc ‖H (e v) (e w)‖ ≤ ‖H‖ * ‖e v‖ * ‖e w‖ := H.le_opNorm₂ _ _
        _ ≤ ‖H‖ * (‖e‖ * ‖v‖) * (‖e‖ * ‖w‖) := by gcongr <;> exact e.le_opNorm _
        _ = ‖e‖ ^ 2 * ‖H‖ * ‖v‖ * ‖w‖ := by ring
    · exact norm_compLipschitzL_slabSpaceMap_le e _
  have h₃ : ‖timeDerivL (compSpatial e u)‖ ≤ M ^ (α : ℝ) * ‖timeDerivL u‖ := by
    rw [compSpatial, timeDerivL_mk]
    exact norm_compLipschitzL_slabSpaceMap_le e _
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
  linarith [mul_le_mul_of_nonneg_right hB₀ (norm_nonneg (valueL u)),
    mul_le_mul_of_nonneg_right hB₁ (norm_nonneg (spatialFDerivL u)),
    mul_le_mul_of_nonneg_right hB₂ (norm_nonneg (spatialSecondFDerivL u)),
    mul_le_mul_of_nonneg_right hB₃ (norm_nonneg (timeDerivL u))]
variable (α F hab) in
def compSpatialL (e : E →L[ℝ] E') :
    ParabolicC2HolderSpace α E' F hab →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  LinearMap.mkContinuous
    { toFun := compSpatial e
      map_add' u v := by apply ParabolicC2HolderSpace.ext; intro p; simp only [compSpatial_apply, add_apply]
      map_smul' c u := by apply ParabolicC2HolderSpace.ext; intro p; simp only [compSpatial_apply, smul_apply, RingHom.id_apply] }
    (max ‖e‖ 1 ^ 2 * max ‖e‖ 1 ^ (α : ℝ)) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_compSpatial_le e u
private theorem compSpatialL_eq_compSpatial (e : E →L[ℝ] E')
    (u : ParabolicC2HolderSpace α E' F hab) : compSpatialL α F hab e u = compSpatial e u :=
  (rfl)
@[simp]
theorem compSpatialL_apply (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) : compSpatialL α F hab e u p = u (slabSpaceMap e p) := by
  rw [compSpatialL_eq_compSpatial, compSpatial_apply]
@[simp]
theorem spatialFDerivL_compSpatialL (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) :
    spatialFDerivL (compSpatialL α F hab e u) p = (spatialFDerivL u (slabSpaceMap e p)).comp e := by
  rw [compSpatialL_eq_compSpatial, compSpatial, spatialFDerivL_mk]
  simp
@[simp]
theorem spatialSecondFDerivL_compSpatialL (e : E →L[ℝ] E')
    (u : ParabolicC2HolderSpace α E' F hab) (p : slab (E := E) a b) :
    spatialSecondFDerivL (compSpatialL α F hab e u) p =
      (spatialSecondFDerivL u (slabSpaceMap e p)).bilinearComp e e := by
  rw [compSpatialL_eq_compSpatial, compSpatial, spatialSecondFDerivL_mk]
  ext v w
  simp
@[simp]
theorem timeDerivL_compSpatialL (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) :
    timeDerivL (compSpatialL α F hab e u) p = timeDerivL u (slabSpaceMap e p) := by
  rw [compSpatialL_eq_compSpatial, compSpatial, timeDerivL_mk, HolderSpace.compLipschitzL_apply]
variable (α F hab) in
theorem norm_compSpatialL_le (e : E →L[ℝ] E') :
    ‖compSpatialL α F hab e‖ ≤ max ‖e‖ 1 ^ 2 * max ‖e‖ 1 ^ (α : ℝ) :=
  have h₀ : 0 ≤ max ‖e‖ 1 := le_max_of_le_right zero_le_one
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (pow_nonneg h₀ 2) (Real.rpow_nonneg h₀ _))
    fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_compSpatial_le e u
variable (α F hab) in
theorem norm_compSpatialL_le_of_norm_le {e : E →L[ℝ] E'} {K : ℝ} (hK : 1 ≤ K) (he : ‖e‖ ≤ K) :
    ‖compSpatialL α F hab e‖ ≤ K ^ 2 * K ^ (α : ℝ) := by
  exact (norm_compSpatialL_le α F hab e).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (max_le he hK) 2)
      (Real.rpow_le_rpow (by positivity) (max_le he hK) (by positivity))
      (by positivity) (by positivity))
@[simp]
theorem compSpatialL_id (u : ParabolicC2HolderSpace α E F hab) :
    compSpatialL α F hab (ContinuousLinearMap.id ℝ E) u = u := by
  apply ParabolicC2HolderSpace.ext
  intro p
  simp
end ParabolicC2HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderCompspatial
section ImportedTaucetiLinearalgebraMatrixToquadraticform
section
open QuadraticMap
namespace Matrix
variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
theorem toQuadraticForm'_apply (A : Matrix ι ι R) (x : ι → R) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
@[simp]
theorem toQuadraticForm'_smul (c : R) (A : Matrix ι ι R) :
    (c • A).toQuadraticForm' = c • A.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm']
@[simp]
theorem toQuadraticForm'_add (A B : Matrix ι ι R) :
    (A + B).toQuadraticForm' = A.toQuadraticForm' + B.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_add]
@[simp]
theorem toQuadraticForm'_transpose (A : Matrix ι ι R) :
    (Aᵀ).toQuadraticForm' = A.toQuadraticForm' := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  rw [toQuadraticForm'_apply, toQuadraticForm'_apply, dotProduct_transpose_mulVec]
@[simp]
theorem toQuadraticForm'_neg (A : Matrix ι ι R) :
    (-A).toQuadraticForm' = -A.toQuadraticForm' := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp [toQuadraticForm'_apply, neg_mulVec]
end Matrix
end
end ImportedTaucetiLinearalgebraMatrixToquadraticform
section ImportedMo455308Frozengeometry
section
open scoped NNReal Matrix MatrixOrder
open Matrix
noncomputable section
namespace TauCeti.PDE
abbrev Eₙ (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem exists_frozen_spatial_equiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {lam Lam : ℝ}
    (hlam : 0 < lam)
    (hlo : ∀ x : Eₙ n, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x.ofLp)
    (hhi : ∀ x : Eₙ n, A.toQuadraticForm' x.ofLp ≤ Lam * ‖x‖ ^ 2) :
    ∃ S : Eₙ n ≃L[ℝ] Eₙ n,
      ‖S.toContinuousLinearMap‖ ≤ max 1 (Real.sqrt Lam) ∧
      ‖S.symm.toContinuousLinearMap‖ ≤ max 1 (Real.sqrt lam)⁻¹ ∧
      ∀ H : Eₙ n →L[ℝ] Eₙ n →L[ℝ] ℝ, (∀ x y, H x y = H y x) →
        (∑ i, H (S (EuclideanSpace.single i 1)) (S (EuclideanSpace.single i 1))) =
          ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let J := (2 : ℝ)⁻¹ • (A + Aᵀ)
  have hJq (x : Fin n → ℝ) : J.toQuadraticForm' x = A.toQuadraticForm' x := by
    dsimp only [J]
    rw [Matrix.toQuadraticForm'_smul, Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_transpose]
    simp only [QuadraticMap.smul_apply, QuadraticMap.add_apply, smul_eq_mul]
    ring
  have hJh : J.IsHermitian := by
    change Jᴴ = J
    (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; ext j) | (ext i : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext) | ext i j)
    simp [J, Matrix.conjTranspose_apply, add_comm]
  have hJps : J.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hJh fun x => by
    have H := hlo (WithLp.toLp 2 x)
    rw [star_trivial, ← Matrix.toQuadraticForm'_apply, hJq]
    exact (mul_nonneg hlam.le (sq_nonneg _)).trans H
  let R := CFC.sqrt J
  have hRt : Rᵀ = R := by
    have hh := (CFC.sqrt_nonneg J).posSemidef.1
    change Rᴴ = R at hh
    (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; ext j) | (ext i : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext) | ext i j)
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh i) j
  have hR2 : R * R = J := by simpa [R, pow_two] using CFC.sq_sqrt J hJps.nonneg
  let L : Eₙ n →ₗ[ℝ] Eₙ n := R.toEuclideanLin
  have hnorm (x : Eₙ n) : ‖L x‖ ^ 2 = A.toQuadraticForm' x.ofLp := by
    dsimp only [L]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, star_trivial]
    calc
      (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = (x.ofLp ᵥ* R) ⬝ᵥ (R *ᵥ x.ofLp) := by
        rw [← Matrix.mulVec_transpose, hRt]
      _ = x.ofLp ⬝ᵥ (R *ᵥ (R *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, hR2, ← Matrix.toQuadraticForm'_apply, hJq]
  have hL : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => ?_) bot_le)
    have hxL : L x = 0 := LinearMap.mem_ker.mp hx
    have H := (hlo x).trans_eq (hnorm x).symm
    rw [hxL, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at H
    have hsq : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right H hlam
    have hxzero : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
    simp [hxzero]
  let S := (LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv
  have hS (x : Eₙ n) : S x = L x := rfl
  have hSupper (x : Eₙ n) : ‖S x‖ ≤ max 1 (Real.sqrt Lam) * ‖x‖ := by
    have h₁ : 0 ≤ max 1 (Real.sqrt Lam) := by positivity
    have h₂ : Lam ≤ (max 1 (Real.sqrt Lam)) ^ 2 := by
      rcases le_or_gt 0 Lam with hLam | hLam
      · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg Lam) (le_max_right 1 (Real.sqrt Lam)) 2
        rwa [Real.sq_sqrt hLam] at hh
      · exact hLam.le.trans (sq_nonneg _)
    have H := (hnorm x).trans_le ((hhi x).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
    rw [hS]
    nlinarith only [H, norm_nonneg (L x), mul_nonneg h₁ (norm_nonneg x)]
  have hSlower (x : Eₙ n) : Real.sqrt lam * ‖x‖ ≤ ‖S x‖ := by
    have H := (hlo x).trans_eq (hnorm x).symm
    rw [hS]
    nlinarith only [H, Real.sq_sqrt hlam.le, norm_nonneg (L x),
      mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg x)]
  refine ⟨S, ContinuousLinearMap.opNorm_le_bound _ (by positivity) hSupper,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_, ?_⟩
  · intro x
    have H := hSlower (S.symm x)
    rw [S.apply_symm_apply] at H
    have H' : ‖S.symm x‖ ≤ ‖x‖ / Real.sqrt lam :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hlam)).mpr ((mul_comm _ _).trans_le H)
    rw [div_eq_inv_mul] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro H hH
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    have hSe (k : Fin n) : S (e k) = ∑ i, R i k • e i := by
      have he := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (S (e k))
      symm
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      simp [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, hS, L,
        Matrix.toEuclideanLin_apply, Matrix.mulVec_single]
    change (∑ i, H (S (e i)) (S (e i))) = _
    calc
      _ = ∑ k, ∑ i, ∑ j, (R i k * R j k) * H (e i) (e j) := by
        simp only [hSe, map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ j, (∑ k, R i k * R j k) * H (e i) (e j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, J i j * H (e i) (e j) := by
        have hR (i j : Fin n) : (∑ k, R i k * R j k) = J i j := by
          rw [← hR2, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ => by
            rw [show R j k = R k j from congrFun (congrFun hRt k) j]
        simp_rw [hR]
      _ = _ := by
        change (∑ i, ∑ j, ((2 : ℝ)⁻¹ * (A i j + A j i)) * H (e i) (e j)) =
          ∑ i, ∑ j, A i j * H (e i) (e j)
        have hswap : (∑ i, ∑ j, A j i * H (e i) (e j)) = ∑ i, ∑ j, A i j * H (e i) (e j) := by
          rw [Finset.sum_comm]
          simp_rw [hH (e _) (e _)]
        calc
          _ = (2 : ℝ)⁻¹ * ((∑ i, ∑ j, A i j * H (e i) (e j)) + (∑ i, ∑ j, A j i * H (e i) (e j))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [hswap]; ring
end TauCeti.PDE
end
end
end ImportedMo455308Frozengeometry
section ImportedTaucetiAnalysisPdeParabolicHolderOperator
section
noncomputable section
namespace TauCeti.ParabolicC2HolderSpace
open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
section General
def spatialOperatorL (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)) :
    ParabolicC2HolderSpace α E F ht →L[ℝ] HolderSpace α (slab (E := E) t₀ t₁) F :=
  (ContinuousLinearMap.id ℝ _).compHolder₂ A ∘L spatialSecondFDerivL +
    (ContinuousLinearMap.id ℝ _).compHolder₂ B ∘L spatialFDerivHolderL hα +
    (ContinuousLinearMap.id ℝ _).compHolder₂ C ∘L valueHolderL hα
def parabolicOperatorL (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)) :
    ParabolicC2HolderSpace α E F ht →L[ℝ] HolderSpace α (slab (E := E) t₀ t₁) F :=
  timeDerivL - spatialOperatorL hα A B C
variable (hα : α ≤ 1)
  {A A' : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F)}
  {B B' : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F)}
  {C C' : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)}
@[simp]
theorem spatialOperatorL_apply (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    spatialOperatorL hα A B C u p =
      A p (spatialSecondFDerivL u p) + B p (spatialFDerivL u p) + C p (u p) := by
  simp [spatialOperatorL]
@[simp]
theorem parabolicOperatorL_apply (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    parabolicOperatorL hα A B C u p =
      timeDerivL u p - (A p (spatialSecondFDerivL u p) + B p (spatialFDerivL u p) +
        C p (u p)) := by
  simp [parabolicOperatorL]
end General
section Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
def euclideanSecondOrderCoeff
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁)
      ((EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (a i j)
    (HolderSpace.const ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))))
def euclideanFirstOrderCoeff (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ((EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (b i)
    (HolderSpace.const (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)))
omit [DecidableEq ι] in
def euclideanZerothOrderCoeff (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ℝ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ c (HolderSpace.const (ContinuousLinearMap.id ℝ ℝ))
@[simp]
theorem euclideanSecondOrderCoeff_apply
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    euclideanSecondOrderCoeff a p H =
      ∑ i, ∑ j, a i j p * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [euclideanSecondOrderCoeff]
@[simp]
theorem euclideanFirstOrderCoeff_apply
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (v : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    euclideanFirstOrderCoeff b p v = ∑ i, b i p * v (EuclideanSpace.single i 1) := by
  simp [euclideanFirstOrderCoeff]
omit [DecidableEq ι] in
@[simp]
theorem euclideanZerothOrderCoeff_apply
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (y : ℝ) :
    euclideanZerothOrderCoeff c p y = c p * y := by
  simp [euclideanZerothOrderCoeff]
@[simp]
theorem euclideanSecondOrderCoeff_sub
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanSecondOrderCoeff (a - a') =
      euclideanSecondOrderCoeff a - euclideanSecondOrderCoeff a' :=
  HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun H ↦ by
    simp [HolderSpace.sub_apply, sub_mul, Finset.sum_sub_distrib]
@[simp]
theorem euclideanFirstOrderCoeff_sub
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanFirstOrderCoeff (b - b') =
      euclideanFirstOrderCoeff b - euclideanFirstOrderCoeff b' :=
  HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [HolderSpace.sub_apply, sub_mul, Finset.sum_sub_distrib]
omit [DecidableEq ι] in
@[simp]
theorem euclideanZerothOrderCoeff_sub
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanZerothOrderCoeff (c - c') =
      euclideanZerothOrderCoeff c - euclideanZerothOrderCoeff c' :=
  HolderSpace.ext fun p ↦ ContinuousLinearMap.ext fun y ↦ by
    simp [HolderSpace.sub_apply, sub_mul]
def euclideanParabolicOperatorL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
  parabolicOperatorL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
    (euclideanZerothOrderCoeff c)
variable (hα : α ≤ 1) {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
@[simp]
theorem euclideanParabolicOperatorL_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    euclideanParabolicOperatorL hα a b c u p = timeDerivL u p -
      (∑ i, ∑ j, a i j p * spatialSecondFDerivL u p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i p * spatialFDerivL u p (EuclideanSpace.single i 1) +
        c p * u p) := by
  simp [euclideanParabolicOperatorL]
open Laplacian in
theorem euclideanParabolicOperatorL_one_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    euclideanParabolicOperatorL hα (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u p =
      timeDerivL u p - Δ (fun y ↦ u (slabMk y (slabTime p)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).space := by
  rw [euclideanParabolicOperatorL_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [u.iteratedFDeriv_two_apply, slabMk_space_slabTime]
  simp [Matrix.one_apply]
end Euclidean
end TauCeti.ParabolicC2HolderSpace
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderOperator
section ImportedPaperlibAnalysisParabolicellipticschauderCauchyproblemFrozensolver
section
open Set
open scoped NNReal
namespace TauCeti.PDE
open ParabolicSpaceTime ParabolicC2HolderSpace
def FrozenCauchySolver (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : Prop :=
  ∀ {lam Lam : ℝ}, 0 < lam →
    ∃ C > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        (∀ ξ : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        ∀ f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            euclideanParabolicOperatorL hα (fun i j => HolderSpace.const (A i j)) 0 0 w = f ∧
            ‖w‖ ≤ C * ‖f‖
end TauCeti.PDE
end
end ImportedPaperlibAnalysisParabolicellipticschauderCauchyproblemFrozensolver
section ImportedMo455308Frozenfromheat
section
noncomputable section
open Set
open NNReal
open scoped NNReal
namespace TauCeti.PDE
open ParabolicSpaceTime ParabolicC2HolderSpace
set_option maxHeartbeats 1500000 in
def UnitMatrixHeatSolver (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : Prop :=
  ∃ C > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
    ∀ f : HolderSpace α (slab (E := Eₙ n) 0 τ) ℝ,
      ∃ v : ParabolicC2HolderSpace α (Eₙ n) ℝ hτ,
        (∀ x, v (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        euclideanParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0 0 v = f ∧
        ‖v‖ ≤ C * ‖f‖
set_option maxHeartbeats 1500000 in
theorem frozenCauchySolver_of_unitMatrixHeatSolver {n : ℕ} {α : ℝ≥0} {hα : α ≤ 1}
    (hsolve : UnitMatrixHeatSolver n α hα) : FrozenCauchySolver n α hα := by
  intro lam Lam hlam
  obtain ⟨C, hC, hheat⟩ := hsolve
  let K := max 1 (max (Real.sqrt Lam) (Real.sqrt lam)⁻¹)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(K ^ 2 * K ^ (α : ℝ)) * C * K ^ (α : ℝ), by positivity, ?_⟩
  intro τ hτ hτ₁ A hlo hhi f
  obtain ⟨S, hS, hSi, htrace⟩ := exists_frozen_spatial_equiv A hlam hlo hhi
  have hS' : ‖S.toContinuousLinearMap‖ ≤ K :=
    hS.trans (max_le hK ((le_max_left _ _).trans (le_max_right _ _)))
  have hSi' : ‖S.symm.toContinuousLinearMap‖ ≤ K :=
    hSi.trans (max_le hK ((le_max_right _ _).trans (le_max_right _ _)))
  let J := HolderSpace.compLipschitzL (α := α) (Y := ℝ) _
    (lipschitzWith_slabSpaceMap (a := 0) (b := τ) S.toContinuousLinearMap.lipschitz)
  have hJ : ‖J‖ ≤ K ^ (α : ℝ) := by
    refine (HolderSpace.norm_compLipschitzL_le _).trans (max_le (Real.one_le_rpow hK (by positivity)) ?_)
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [NNReal.coe_max, coe_nnnorm, NNReal.coe_one]
    exact max_le hS' hK
  obtain ⟨v, hv₀, hvP, hvnorm⟩ := hheat hτ hτ₁ (J f)
  let R := compSpatialL α ℝ hτ S.symm.toContinuousLinearMap
  let w := R v
  have hR : ‖R‖ ≤ K ^ 2 * K ^ (α : ℝ) := norm_compSpatialL_le_of_norm_le α ℝ hτ hK hSi'
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x
    simpa only [w, R, compSpatialL_apply, slabSpaceMap_slabMk, ContinuousLinearEquiv.coe_coe]
      using hv₀ (S.symm x)
  · apply HolderSpace.ext
    intro p
    rw [← slabMk_space_slabTime p]
    generalize (p : ParabolicSpaceTime (Eₙ n)).space = x
    generalize slabTime p = t
    have hsym : ∀ a b, spatialSecondFDerivL w (slabMk x t) a b =
        spatialSecondFDerivL w (slabMk x t) b a :=
      fun a b ↦ by
        simpa [w.fderiv_fderiv_eq t x] using
          ((w.contDiff_spatialSlice t).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a b
    have hAtrace :
        (∑ i, ∑ j, A i j * spatialSecondFDerivL w (slabMk x t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        ∑ i, spatialSecondFDerivL v (slabMk (S.symm x) t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [← htrace _ hsym]
      simp only [w, R, spatialSecondFDerivL_compSpatialL, ContinuousLinearMap.bilinearComp_apply,
        slabSpaceMap_slabMk, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    have hp := congrArg (fun F : HolderSpace α (slab (E := Eₙ n) 0 τ) ℝ ↦
      F (slabMk (S.symm x) t)) hvP
    change euclideanParabolicOperatorL hα
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0 0 v
      (slabMk (S.symm x) t) = J f (slabMk (S.symm x) t) at hp
    rw [euclideanParabolicOperatorL_apply] at hp ⊢
    simp only [Pi.zero_apply, HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, HolderSpace.const_apply] at hp ⊢
    rw [hAtrace]
    simp only [w, R, timeDerivL_compSpatialL, slabSpaceMap_slabMk, ContinuousLinearEquiv.coe_coe]
    simpa [J, HolderSpace.compLipschitzL_apply, Matrix.one_apply] using hp
  · have hJf := (J.le_opNorm f).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
    have hw := R.le_of_opNorm_le hR v
    rw [ParabolicC2HolderSpace.norm_eq] at hw ⊢
    change ‖valueL (R v)‖ + ‖spatialFDerivL (R v)‖ +
      (‖spatialSecondFDerivL (R v)‖ + ‖timeDerivL (R v)‖) ≤ _
    exact hw.trans (calc
      _ ≤ (K ^ 2 * K ^ (α : ℝ)) * (C * ‖J f‖) :=
        mul_le_mul_of_nonneg_left hvnorm (by positivity)
      _ ≤ (K ^ 2 * K ^ (α : ℝ)) * (C * (K ^ (α : ℝ) * ‖f‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hJf hC.le
      _ = _ := by ring)
end TauCeti.PDE
end
end
end ImportedMo455308Frozenfromheat
section ImportedTaucetiAnalysisCalculusContdiffIntegrable
section
open MeasureTheory
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {N : ℕ∞} {f : E → F}
theorem ContDiff.iteratedFDeriv_dominated (hf : ContDiff 𝕜 N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : E → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv 𝕜 n f (z + h)‖ ≤ φ z) {n : ℕ} (hn : (n + 1 : ℕ) ≤ N) :
    ContDiff 𝕜 1 (iteratedFDeriv 𝕜 n f) ∧ Integrable (iteratedFDeriv 𝕜 n f) μ ∧
      ∃ φ : E → ℝ, Integrable φ μ ∧
        ∀ z h, ‖h‖ ≤ 1 → ‖fderiv 𝕜 (iteratedFDeriv 𝕜 n f) (z + h)‖ ≤ φ z := by
  have hn' : (n : ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
  obtain ⟨φ₀, hφ₀, hfφ₀⟩ := hfφ n hn'
  obtain ⟨φ₁, hφ₁, hfφ₁⟩ := hfφ (n + 1) hn
  have hfn : ContDiff 𝕜 1 (iteratedFDeriv 𝕜 n f) :=
    hf.iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast hn)
  refine ⟨hfn, hφ₀.mono' hfn.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_),
    φ₁, hφ₁, fun z h hh => ?_⟩
  · simpa using hfφ₀ z 0 (by simp)
  · rw [norm_fderiv_iteratedFDeriv]
    exact hfφ₁ z h hh
end
end ImportedTaucetiAnalysisCalculusContdiffIntegrable
section ImportedTaucetiAnalysisConvolutionBasic
section
open MeasureTheory
open scoped Convolution ENNReal
namespace MeasureTheory
variable {G E E' F : Type*} {f : G → E} {g : G → E'} {M : ℝ}
section NotCompleteSpace
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Sub G] [MeasurableSpace G] {μ : Measure G} {L : E →L[𝕜] E' →L[𝕜] F}
theorem convolution_eq_zero_of_not_completeSpace (hF : ¬ CompleteSpace F) :
    f ⋆[L, μ] g = 0 :=
  funext fun x => by simp [convolution_def, integral_of_not_completeSpace hF]
end NotCompleteSpace
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd G] [MeasurableNeg G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)
theorem convolutionExists_of_ae_norm_le_of_integrable (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : Integrable g μ) : ConvolutionExists f g L μ := fun x => by
  simpa only [ConvolutionExistsAt, Function.comp_def] using
    L.integrable_of_bilin_of_bdd_left M hf hfM (hg.comp_sub_left x)
theorem convolutionExists_of_integrable_of_ae_norm_le (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) : ConvolutionExists f g L μ :=
  fun x => by
    have hsub := (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
    simpa only [ConvolutionExistsAt, Function.comp_def] using
      L.integrable_of_bilin_of_bdd_right M hf (hg.comp_quasiMeasurePreserving hsub) (hsub.ae hgM)
end MeasureTheory
end
end ImportedTaucetiAnalysisConvolutionBasic
section ImportedTaucetiAnalysisCalculusContdiffConvolution
section
noncomputable section
namespace MeasureTheory
open ContinuousLinearMap Filter Metric Set
open scoped Convolution Topology
variable {G E E' F : Type*} {f : G → E} {g : G → E'} {φ : G → ℝ} {M : ℝ}
section
variable [SeminormedAddCommGroup G] [SeminormedAddGroup E]
  [SeminormedAddGroup E'] [Norm F] (L : E → E' → F)
private theorem norm_convolution_integrand_le {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ a b, ‖L a b‖ ≤ C * ‖a‖ * ‖b‖) (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖g (z + h)‖ ≤ φ z)
    {x₀ x t : G} (hx : x ∈ ball x₀ 1) (ht : ‖f t‖ ≤ M) :
    ‖L (f t) (g (x - t))‖ ≤ C * M * φ (x₀ - t) := by
  have hxt : x - t = (x₀ - t) + (x - x₀) := by abel
  have hφ := hgφ (x₀ - t) (x - x₀) (by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le)
  rw [hxt]
  refine (hL _ _).trans ?_
  have hM : 0 ≤ M := (norm_nonneg _).trans ht
  gcongr
end
section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [MeasurableSpace G] {μ : Measure G}
  [SeminormedAddCommGroup G] [OpensMeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
  [SecondCountableTopologyEither G E'] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (L : E →L[𝕜] E' →L[𝕜] F)
theorem continuous_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : Continuous g) (hφ : Integrable φ μ)
    (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖g (z + h)‖ ≤ φ z) : Continuous (f ⋆[L, μ] g) := by
  refine continuous_iff_continuousAt.2 fun x₀ => continuousAt_of_dominated
    (Eventually.of_forall fun x => L.aestronglyMeasurable_comp₂ hf
      (hg.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable) ?_
    ((hφ.comp_sub_left x₀).const_mul (‖L‖ * M)) (Eventually.of_forall fun t => ?_)
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [hfM] with t ht
    exact norm_convolution_integrand_le (fun a b => L a b) (norm_nonneg L) L.le_opNorm₂ hgφ hx ht
  · exact ((L (f t)).continuous.comp (hg.comp (continuous_id.sub continuous_const))).continuousAt
end
section RCLike
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[𝕜] E' →L[𝕜] F)
private theorem iteratedFDeriv_convolution_right_of_hasFDerivAt
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (hderiv : ∀ (n : ℕ), (n + 1 : ℕ) ≤ N → ∀ x,
      HasFDerivAt (𝕜 := 𝕜)
        (f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
          iteratedFDeriv 𝕜 n g)
        (convolution (𝕜 := 𝕜) f (fderiv 𝕜 (iteratedFDeriv 𝕜 n g))
          (((compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L).precompR G)
          μ x) x)
    {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv 𝕜 n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL 𝕜 (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv 𝕜 n g := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def]
    refine ((continuousMultilinearCurryFin0 𝕜 G F).symm.toContinuousLinearEquiv.integral_comp_comm
      _).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    ext m
    rfl
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hn',
      (hderiv n hn x).fderiv,
      convolution_def, convolution_def]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := 𝕜) (μ := μ)
      (E := G →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin n => G) F)
      (F := ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) => G) F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => G)
        F).symm.toContinuousLinearEquiv _).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))
    (first | ext m | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro m; try ext))
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_symm_apply, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ContinuousLinearMap.comp_apply,
      compContinuousMultilinearMapL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G] [BorelSpace G] [SFinite μ]
  [μ.IsAddLeftInvariant]
end RCLike
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace G] {μ : Measure G} {N : ℕ∞} (L : E →L[ℝ] E' →L[ℝ] F)
section
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [OpensMeasurableSpace G] [MeasurableAdd G]
  [MeasurableNeg G] [SecondCountableTopology G] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
theorem hasFDerivAt_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ 1 g) (hgi : Integrable g μ)
    (hφ : Integrable φ μ) (hgφ : ∀ z h, ‖h‖ ≤ 1 → ‖fderiv ℝ g (z + h)‖ ≤ φ z) (x₀ : G) :
    HasFDerivAt (f ⋆[L, μ] g) ((f ⋆[L.precompR G, μ] fderiv ℝ g) x₀) x₀ := by
  have hdiff : ∀ x t, HasFDerivAt (fun x => g (x - t)) (fderiv ℝ g (x - t)) x := fun x t => by
    simpa [Function.comp_def] using ((hg.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => L.aestronglyMeasurable_comp₂ hf
      (hg.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable)
    (convolutionExists_of_ae_norm_le_of_integrable L hf hfM hgi x₀)
    ((L.precompR G).aestronglyMeasurable_comp₂ hf
      ((hg.continuous_fderiv one_ne_zero).comp
        ((continuous_const (y := x₀)).sub continuous_id)).aestronglyMeasurable)
    ?_ ((hφ.comp_sub_left x₀).const_mul (‖L‖ * M))
    (Eventually.of_forall fun t x _ => (L (f t)).hasFDerivAt.comp x (hdiff x t))
  filter_upwards [hfM] with t ht x hx
  refine norm_convolution_integrand_le (fun a B => (L.precompR G) a B) (norm_nonneg L)
    (fun a B => ?_) hgφ hx ht
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg _))
theorem iteratedFDeriv_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ N g)
    (hgφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n g (z + h)‖ ≤ φ z) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) =
      f ⋆[(compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E' F).comp L, μ]
        iteratedFDeriv ℝ n g := by
  apply iteratedFDeriv_convolution_right_of_hasFDerivAt L _ hn
  intro n hn x
  obtain ⟨hgn, hgi, φ, hφ, hgφn⟩ := hg.iteratedFDeriv_dominated (μ := μ) hgφ hn
  exact hasFDerivAt_convolution_right_of_dominated _ hf hfM hgn hgi hφ hgφn x
theorem contDiff_convolution_right_of_dominated (hf : AEStronglyMeasurable f μ)
    (hfM : ∀ᵐ t ∂μ, ‖f t‖ ≤ M) (hg : ContDiff ℝ N g)
    (hgφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n g (z + h)‖ ≤ φ z) :
    ContDiff ℝ N (f ⋆[L, μ] g) := by
  refine contDiff_iff_continuous_differentiable.2 ⟨fun m hm => ?_, fun m hm x => ?_⟩
  · rw [iteratedFDeriv_convolution_right_of_dominated L hf hfM hg hgφ hm]
    obtain ⟨φ, hφ, hgφm⟩ := hgφ m hm
    exact continuous_convolution_right_of_dominated _ hf hfM
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hm)) hφ hgφm
  · rw [iteratedFDeriv_convolution_right_of_dominated L hf hfM hg hgφ hm.le]
    obtain ⟨hgn, hgi, φ, hφ, hgφn⟩ :=
      hg.iteratedFDeriv_dominated (μ := μ) hgφ (Order.add_one_le_of_lt hm)
    exact (hasFDerivAt_convolution_right_of_dominated _ hf hfM hgn hgi hφ hgφn x).differentiableAt
theorem contDiff_convolution_left_of_dominated (hf : ContDiff ℝ N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n f (z + h)‖ ≤ φ z)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) :
    ContDiff ℝ N (f ⋆[L, μ] g) := by
  rw [← convolution_flip]
  exact contDiff_convolution_right_of_dominated L.flip hg hgM hf hfφ
theorem iteratedFDeriv_convolution_left_of_dominated (hf : ContDiff ℝ N f)
    (hfφ : ∀ n : ℕ, n ≤ N → ∃ φ : G → ℝ, Integrable φ μ ∧
      ∀ z h, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n f (z + h)‖ ≤ φ z)
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ᵐ t ∂μ, ‖g t‖ ≤ M) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv ℝ n (f ⋆[L, μ] g) =
      iteratedFDeriv ℝ n f ⋆[((compContinuousMultilinearMapL ℝ (fun _ : Fin n => G) E F).comp
        L.flip).flip, μ] g := by
  rw [← convolution_flip, iteratedFDeriv_convolution_right_of_dominated L.flip hg hgM hf hfφ hn,
    ← convolution_flip]
end
end MeasureTheory
end
end
end ImportedTaucetiAnalysisCalculusContdiffConvolution
section ImportedTaucetiAnalysisInnerproductspaceLaplacianBasic
section
namespace TauCeti
open Filter InnerProductSpace Laplacian Topology
variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable def traceL : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.apply ℝ F (stdOrthonormalBasis ℝ E i)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (stdOrthonormalBasis ℝ E i))
theorem traceL_apply (H : E →L[ℝ] E →L[ℝ] F) :
    traceL H = ∑ i, H (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  simp [traceL]
theorem laplacian_eq_traceL (f : E → F) (x : E) :
    Δ f x = traceL (fderiv ℝ (fderiv ℝ f) x) := by
  simp [traceL_apply, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply]
theorem laplacian_eq_traceL_iteratedFDeriv (f : E → F) (x : E) :
    Δ f x = (∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]) (iteratedFDeriv ℝ 2 f x) := by
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
theorem norm_laplacian_le (f : E → F) (x : E) :
    ‖Δ f x‖ ≤ Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let e := stdOrthonormalBasis ℝ E
  let H := fderiv ℝ (fderiv ℝ f) x
  rw [laplacian_eq_traceL, traceL_apply]
  calc
    ‖∑ i, H (e i) (e i)‖ ≤ ∑ i, ‖H (e i) (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖H‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [e, OrthonormalBasis.norm_eq_one] using H.le_opNorm₂ (e i) (e i)
    _ = _ := by simp [H, nsmul_eq_mul]
open scoped RealInnerProductSpace
@[simp]
theorem _root_.ContDiff.laplacian_comp_norm_sq {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (x : E) :
    Δ (fun y : E => ρ (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv ρ (‖x‖ ^ 2) := by
  have hρ1 : ContDiff ℝ 1 (deriv ρ) := hρ.deriv'
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ'd : Differentiable ℝ (deriv ρ) := hρ1.differentiable one_ne_zero
  have hfst : fderiv ℝ (fun y : E => ρ (‖y‖ ^ 2)) =
      fun y => deriv ρ (‖y‖ ^ 2) • (2 • innerSL ℝ y) := by
    funext y
    exact ((hρd _).hasDerivAt.comp_hasFDerivAt y
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
  have hc : DifferentiableAt ℝ (fun y : E => deriv ρ (‖y‖ ^ 2)) x :=
    ((hρ'd _).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
      |>.differentiableAt
  have hcd : fderiv ℝ (fun y : E => deriv ρ (‖y‖ ^ 2)) x =
      deriv (deriv ρ) (‖x‖ ^ 2) • (2 • innerSL ℝ x) :=
    ((hρ'd _).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
  have hi : DifferentiableAt ℝ (fun y : E => (2 • innerSL ℝ y : E →L[ℝ] ℝ)) x :=
    (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).differentiableAt
  have hid : fderiv ℝ (fun y : E => (2 • innerSL ℝ y : E →L[ℝ] ℝ)) x =
      (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
    (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv
  set b := stdOrthonormalBasis ℝ E
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y : E => ρ (‖y‖ ^ 2)) b) x]
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (fun y : E => ρ (‖y‖ ^ 2)) x ![b i, b i] =
      4 * deriv (deriv ρ) (‖x‖ ^ 2) * ⟪x, b i⟫_ℝ ^ 2 + 2 * deriv ρ (‖x‖ ^ 2) := by
    intro i
    rw [iteratedFDeriv_two_apply, hfst, fderiv_fun_smul hc hi, hcd, hid]
    have hself : (innerSL ℝ (b i)) (b i) = (1 : ℝ) := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp [hself]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
    b.sum_sq_inner_left x]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end TauCeti
end
end ImportedTaucetiAnalysisInnerproductspaceLaplacianBasic
section ImportedTaucetiAnalysisPdeHeatkernelBasic
section
noncomputable section
namespace TauCeti
open InnerProductSpace Laplacian MeasureTheory Real
open scoped RealInnerProductSpace Convolution FourierTransform ContDiff ENNReal NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def heatKernel (t : ℝ) (x : E) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t))
theorem heatKernel_apply (t : ℝ) (x : E) :
    heatKernel t x = (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
  (rfl)
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatKernel t x := by
  rw [heatKernel_apply]
  positivity
@[simp]
theorem heatKernel_neg (t : ℝ) (x : E) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel_apply]
theorem heatKernel_mul_eq_mul_heatKernel_smul {t s : ℝ} (ht : 0 ≤ t) (x : E) :
    heatKernel (t * s) x = (√t)⁻¹ ^ Module.finrank ℝ E * heatKernel s ((√t)⁻¹ • x) := by
  have hnorm : ‖(√t)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / t := by
    rw [norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg t), mul_pow, inv_pow, sq_sqrt ht]
    ring
  rw [heatKernel_apply, heatKernel_apply, hnorm, inv_sqrt_pow_eq_rpow ht,
    show 4 * π * (t * s) = t * (4 * π * s) by ring, mul_rpow_of_nonneg_left ht,
    show -‖x‖ ^ 2 / (4 * (t * s)) = -(‖x‖ ^ 2 / t) / (4 * s) by ring]
  ring
theorem heatKernel_eq_mul_heatKernel_one_smul {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatKernel t x = (√t)⁻¹ ^ Module.finrank ℝ E * heatKernel 1 ((√t)⁻¹ • x) := by
  simpa only [mul_one] using heatKernel_mul_eq_mul_heatKernel_smul (s := 1) ht x
theorem contDiff_heatKernel (t : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (heatKernel t : E → ℝ) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)
section Laplacian
variable [FiniteDimensional ℝ E]
theorem laplacian_heatKernel (t : ℝ) (x : E) :
    Δ (heatKernel t : E → ℝ) x =
      (‖x‖ ^ 2 / (4 * t ^ 2) - Module.finrank ℝ E / (2 * t)) * heatKernel t x := by
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set ρ : ℝ → ℝ := fun r => c * exp (-r / (4 * t))
  have hρ : ∀ r, HasDerivAt ρ (-(4 * t)⁻¹ * ρ r) r := fun r => by
    refine ((((hasDerivAt_id r).neg.div_const (4 * t)).exp).const_mul c).congr_deriv ?_
    simp only [ρ, Pi.neg_apply, id_eq]
    ring
  have hdρ : deriv ρ = fun r => -(4 * t)⁻¹ * ρ r := funext fun r => (hρ r).deriv
  have hddρ : deriv (deriv ρ) = fun r => (4 * t)⁻¹ ^ 2 * ρ r := by
    rw [hdρ]
    funext r
    rw [((hρ r).const_mul (-(4 * t)⁻¹)).deriv]
    ring
  have hK : heatKernel t = fun y : E => ρ (‖y‖ ^ 2) := funext fun y => heatKernel_apply t y
  have hρc : ContDiff ℝ 2 ρ := contDiff_const.mul ((contDiff_id.neg.div_const _).exp)
  rw [hK, hρc.laplacian_comp_norm_sq, hddρ, hdρ]
  ring
theorem hasDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatKernel s x) (Δ (heatKernel t : E → ℝ) x) t := by
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have h4πt : 0 < 4 * π * t := by positivity
  have hpow : HasDerivAt (fun s : ℝ => (4 * π * s) ^ p)
      (4 * π * p * (4 * π * t) ^ p / (4 * π * t)) t := by
    refine (((hasDerivAt_id t).const_mul (4 * π)).rpow_const (p := p)
      (Or.inl h4πt.ne')).congr_deriv ?_
    rw [id, rpow_sub_one h4πt.ne']
    ring
  have hexp : HasDerivAt (fun s : ℝ => exp (-‖x‖ ^ 2 / (4 * s)))
      (exp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2))) t := by
    have hfun : (fun s : ℝ => exp (-‖x‖ ^ 2 / (4 * s))) =
        fun s => exp (-‖x‖ ^ 2 / 4 * s⁻¹) := funext fun s => by ring_nf
    rw [hfun]
    refine ((hasDerivAt_inv ht.ne').const_mul (-‖x‖ ^ 2 / 4)).exp.congr_deriv ?_
    field_simp
  have hK : (fun s => heatKernel s x) = fun s => (4 * π * s) ^ p * exp (-‖x‖ ^ 2 / (4 * s)) :=
    funext fun s => heatKernel_apply s x
  rw [hK]
  refine (hpow.mul hexp).congr_deriv ?_
  rw [laplacian_heatKernel, heatKernel_apply]
  field_simp
  simp only [p, neg_div]
  ring
end Laplacian
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
@[simp]
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x : E, heatKernel t x = 1 := by
  have h4t : 0 < 4 * t := by positivity
  have hexp : ∀ x : E, -‖x‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖x‖ ^ 2 := fun x => by ring
  simp_rw [heatKernel_apply, hexp, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.2 h4t), div_inv_eq_mul, neg_div,
    rpow_neg (by positivity : 0 ≤ 4 * π * t)]
  rw [show π * (4 * t) = 4 * π * t by ring, inv_mul_cancel₀ (by positivity)]
theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t : E → ℝ) :=
  Integrable.of_integral_ne_zero (by simp [integral_heatKernel ht])
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelBasic
section ImportedTaucetiAnalysisPdeHeatkernelBounds
section
noncomputable section
namespace TauCeti
open MeasureTheory Module Real
open scoped Nat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem rpow_heatKernel_const_eq (n : ℕ) (t : ℝ) :
    (4 * π * t) ^ (-(n : ℝ) / 2) = 2 ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
  rw [show 4 * π * (2 * t) = 2 * (4 * π * t) by ring, mul_rpow_of_nonneg_left two_pos.le,
    ← mul_assoc, ← rpow_add two_pos]
  simp [neg_div]
theorem heatKernel_le_mul_heatKernel {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (x : E) :
    heatKernel s x ≤ (s' / s) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel s' x := by
  have hs' : 0 < s' := hs.trans_le hss'
  have hc : (4 * π * s) ^ (-(finrank ℝ E : ℝ) / 2) =
      (s' / s) ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * s') ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [show 4 * π * s' = s' / s * (4 * π * s) by field_simp,
      mul_rpow (x := s' / s) (y := 4 * π * s) (by positivity) (by positivity), ← mul_assoc,
      ← rpow_add (by positivity)]
    simp [neg_div]
  have hexp : -‖x‖ ^ 2 / (4 * s) ≤ -‖x‖ ^ 2 / (4 * s') := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  rw [heatKernel_apply, heatKernel_apply, hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) (by positivity))
    (by positivity)
theorem heatKernel_eq_mul_heatKernel_two_mul {t : ℝ} (x : E) :
    heatKernel t x =
      2 ^ ((finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) * heatKernel (2 * t) x := by
  rw [heatKernel_apply, heatKernel_apply, rpow_heatKernel_const_eq (finrank ℝ E) t,
    show -‖x‖ ^ 2 / (4 * t) = -‖x‖ ^ 2 / (8 * t) + -‖x‖ ^ 2 / (4 * (2 * t)) by field_simp; ring,
    exp_add]
  ring
theorem heatKernel_add_le {t : ℝ} (ht : 0 < t) (z h : E) :
    heatKernel t (z + h) ≤
      2 ^ ((finrank ℝ E : ℝ) / 2) * exp (‖h‖ ^ 2 / (4 * t)) * heatKernel (2 * t) z := by
  have hz : ‖z‖ ^ 2 ≤ 2 * ‖z + h‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    have htriangle : ‖z‖ ≤ ‖z + h‖ + ‖h‖ := by
      simpa using norm_sub_le (z + h) h
    nlinarith only [pow_le_pow_left₀ (norm_nonneg z) htriangle 2,
      sq_nonneg (‖z + h‖ - ‖h‖)]
  have hexp : -‖z + h‖ ^ 2 / (4 * t) ≤ ‖h‖ ^ 2 / (4 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) := by
    have : ‖h‖ ^ 2 / (4 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) - -‖z + h‖ ^ 2 / (4 * t) =
        (2 * ‖z + h‖ ^ 2 + 2 * ‖h‖ ^ 2 - ‖z‖ ^ 2) / (8 * t) := by
      field_simp
      ring
    exact sub_nonneg.1 (this ▸ div_nonneg (by linarith) (by positivity))
  rw [heatKernel_apply, heatKernel_apply, rpow_heatKernel_const_eq (finrank ℝ E) t]
  calc (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) *
        exp (-‖z + h‖ ^ 2 / (4 * t))
      ≤ 2 ^ ((finrank ℝ E : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2) *
        (exp (‖h‖ ^ 2 / (4 * t)) * exp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by
        rw [← exp_add]
        gcongr
    _ = _ := by ring
theorem exists_one_add_norm_pow_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∃ C > 0, ∀ x : E, (1 + ‖x‖) ^ m * heatKernel t x ≤ C * heatKernel (2 * t) x := by
  refine ⟨2 ^ ((finrank ℝ E : ℝ) / 2) * (m ! * exp (1 + 2 * t)), by positivity, fun x => ?_⟩
  set r := ‖x‖
  have hpow : (1 + r) ^ m ≤ m ! * exp (1 + r) := by
    have := pow_div_factorial_le_exp (1 + r) (by positivity) m
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hquad : 1 + r + -r ^ 2 / (8 * t) ≤ 1 + 2 * t := by
    have : 1 + 2 * t - (1 + r + -r ^ 2 / (8 * t)) = (r - 4 * t) ^ 2 / (8 * t) := by
      field_simp
      ring
    exact sub_nonneg.1 (this ▸ div_nonneg (sq_nonneg _) (by positivity))
  have hK := (heatKernel_pos (E := E) (by positivity : 0 < 2 * t) x).le
  rw [heatKernel_eq_mul_heatKernel_two_mul (t := t)]
  calc (1 + r) ^ m * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (-r ^ 2 / (8 * t)) * heatKernel (2 * t) x)
      = 2 ^ ((finrank ℝ E : ℝ) / 2) * ((1 + r) ^ m * exp (-r ^ 2 / (8 * t))) *
          heatKernel (2 * t) x := by ring
    _ ≤ 2 ^ ((finrank ℝ E : ℝ) / 2) * (m ! * exp (1 + 2 * t)) * heatKernel (2 * t) x := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hK
        calc (1 + r) ^ m * exp (-r ^ 2 / (8 * t)) ≤ m ! * exp (1 + r) * exp (-r ^ 2 / (8 * t)) := by
              gcongr
          _ = m ! * exp (1 + r + -r ^ 2 / (8 * t)) := by rw [exp_add (1 + r)]; ring
          _ ≤ m ! * exp (1 + 2 * t) := by gcongr
theorem exists_norm_rpow_mul_heatKernel_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E,
      ‖x‖ ^ α * heatKernel t x ≤ C * t ^ (α / 2) * heatKernel (2 * t) x := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) one_pos ⌈α⌉₊
  simp only [mul_one] at hC
  refine ⟨C, hC0, fun t ht x => ?_⟩
  set y : E := (√t)⁻¹ • x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hxα : ‖x‖ ^ α = t ^ (α / 2) * ‖y‖ ^ α := by
    have hx : ‖x‖ = √t * ‖y‖ := by
      rw [norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg t),
        mul_inv_cancel_left₀ (sqrt_pos.2 ht).ne']
    rw [hx, mul_rpow (sqrt_nonneg t) hy, rpow_div_two_eq_sqrt _ ht.le]
  have hyα : ‖y‖ ^ α ≤ (1 + ‖y‖) ^ ⌈α⌉₊ :=
    calc ‖y‖ ^ α ≤ (1 + ‖y‖) ^ α := rpow_le_rpow hy (by linarith) hα
      _ ≤ (1 + ‖y‖) ^ (⌈α⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)
      _ = (1 + ‖y‖) ^ ⌈α⌉₊ := rpow_natCast _ _
  rw [heatKernel_eq_mul_heatKernel_one_smul ht.le, mul_comm 2 t,
    heatKernel_mul_eq_mul_heatKernel_smul ht.le, hxα]
  calc t ^ (α / 2) * ‖y‖ ^ α * ((√t)⁻¹ ^ finrank ℝ E * heatKernel 1 y)
      = t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * (‖y‖ ^ α * heatKernel 1 y) := by ring
    _ ≤ t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * ((1 + ‖y‖) ^ ⌈α⌉₊ * heatKernel 1 y) := by
        gcongr
        exact (heatKernel_pos one_pos y).le
    _ ≤ t ^ (α / 2) * (√t)⁻¹ ^ finrank ℝ E * (C * heatKernel 2 y) :=
        mul_le_mul_of_nonneg_left (hC y) (by positivity)
    _ = C * t ^ (α / 2) * ((√t)⁻¹ ^ finrank ℝ E * heatKernel 2 y) := by ring
theorem exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le {t : ℝ} (ht : 0 < t)
    (k p : ℕ) :
    ∃ C > 0, ∀ x : E,
      (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ k (heatKernel t) x‖ ≤ C * heatKernel (2 * t) x := by
  set c : ℝ := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  set q : E → ℝ := fun x => -‖x‖ ^ 2 / (4 * t)
  have hKq : heatKernel t = c • (exp ∘ q) := funext fun x => by
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, q, c, heatKernel_apply]
  have hq : q.HasTemperateGrowth := by
    have : q = (fun _ => -(4 * t)⁻¹) * fun x : E => ‖x‖ ^ 2 :=
      funext fun x => by simp only [q, Pi.mul_apply]; ring
    rw [this]
    exact (Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E)
  obtain ⟨j, C₀, hC₀, hj⟩ := hq.norm_iteratedFDeriv_le_uniform k
  obtain ⟨C₁, hC₁₀, hC₁⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) ht (j * k + p)
  refine ⟨k ! * (1 + C₀) ^ k * C₁, by positivity, fun x => ?_⟩
  set D : ℝ := (1 + C₀) * (1 + ‖x‖) ^ j
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  have hcomp : ‖iteratedFDeriv ℝ k (exp ∘ q) x‖ ≤ k ! * exp (q x) * D ^ k := by
    refine norm_iteratedFDeriv_comp_le contDiff_exp hq.1 (by exact_mod_cast le_top) x
      (fun i _ => ?_) (fun i hi hik => ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
        norm_of_nonneg (exp_pos _).le]
    · exact (hj i hik x).trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity) :
        C₀ * (1 + ‖x‖) ^ j ≤ D).trans (le_self_pow₀ hD₁ (by omega)))
  rw [hKq, iteratedFDeriv_const_smul_apply ((contDiff_exp.comp hq.1).contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, norm_of_nonneg (by positivity)]
  calc (1 + ‖x‖) ^ p * (c * ‖iteratedFDeriv ℝ k (exp ∘ q) x‖)
      ≤ (1 + ‖x‖) ^ p * (c * (k ! * exp (q x) * D ^ k)) := by gcongr
    _ = k ! * (1 + C₀) ^ k * ((1 + ‖x‖) ^ (j * k + p) * heatKernel t x) := by
        rw [heatKernel_apply, pow_add, pow_mul]
        simp only [D, q, c, mul_pow]
        ring
    _ ≤ k ! * (1 + C₀) ^ k * (C₁ * heatKernel (2 * t) x) :=
        mul_le_mul_of_nonneg_left (hC₁ x) (by positivity)
    _ = k ! * (1 + C₀) ^ k * C₁ * heatKernel (2 * t) x := by ring
theorem exists_norm_iteratedFDeriv_heatKernel_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ C > 0, ∀ x : E, ‖iteratedFDeriv ℝ k (heatKernel t) x‖ ≤ C * heatKernel (2 * t) x := by
  simpa using exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) ht k 0
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_integrable_norm_iteratedFDeriv_heatKernel_add_le {t : ℝ} (ht : 0 < t) (k : ℕ)
    (R : ℝ) :
    ∃ w : E → ℝ, Integrable w ∧
      ∀ z h, ‖h‖ ≤ R → ‖iteratedFDeriv ℝ k (heatKernel t) (z + h)‖ ≤ w z := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht k
  have h2t : 0 < 2 * t := by positivity
  refine ⟨fun z => C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * (2 * t)))) *
    heatKernel (2 * (2 * t)) z, (integrable_heatKernel (by positivity)).const_mul _,
    fun z h hh => (hC (z + h)).trans ?_⟩
  calc C * heatKernel (2 * t) (z + h)
      ≤ C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (‖h‖ ^ 2 / (4 * (2 * t))) *
          heatKernel (2 * (2 * t)) z) := by gcongr; exact heatKernel_add_le h2t z h
    _ ≤ C * (2 ^ ((finrank ℝ E : ℝ) / 2) * exp (R ^ 2 / (4 * (2 * t))) *
          heatKernel (2 * (2 * t)) z) := by
        gcongr
        · exact (heatKernel_pos (by positivity) z).le
    _ = _ := by ring
theorem integrable_iteratedFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le (E := E) ht m
  exact ((integrable_heatKernel (by positivity : 0 < 2 * t)).const_mul C).mono'
    ((contDiff_heatKernel t).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable (Filter.Eventually.of_forall hC)
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelBounds
section ImportedTaucetiAnalysisPdeHeatkernelApproximateidentity
section
noncomputable section
namespace TauCeti
open Filter Metric MeasureTheory Module Real Set Topology
open scoped BoundedContinuousFunction Convolution
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem norm_heatKernel_convolution_le {t : ℝ} (ht : 0 < t) {g : E → F} {M : ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) : ‖(heatKernel t ⋆ g) x‖ ≤ M := by
  have hg : ∀ᵐ z, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae hM
  calc ‖(heatKernel t ⋆ g) x‖ ≤ ∫ z, heatKernel t z * M := by
        rw [convolution_def]
        refine norm_integral_le_of_norm_le ((integrable_heatKernel ht).mul_const M) ?_
        filter_upwards [hg] with z hz
        rw [ContinuousLinearMap.lsmul_apply, norm_smul, norm_of_nonneg (heatKernel_pos ht z).le]
        exact mul_le_mul_of_nonneg_left hz (heatKernel_pos ht z).le
    _ = M := by rw [integral_mul_const, integral_heatKernel ht, one_mul]
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelApproximateidentity
section ImportedTaucetiAnalysisCalculusDerivRescaledprofile
section
namespace TauCeti
open Real
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasDerivAt_rpow_smul_comp_rpow_smul {Ψ : E → F} (a b : ℝ) (x : E) {s : ℝ} (hs : 0 < s)
    (hΨ : DifferentiableAt ℝ Ψ (s ^ b • x)) :
    HasDerivAt (fun s : ℝ => s ^ (-a) • Ψ (s ^ b • x))
      (s ^ (-(a + 1)) • (-a • Ψ (s ^ b • x) + b • fderiv ℝ Ψ (s ^ b • x) (s ^ b • x))) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (-a)) (-a * s ^ (-a - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s ^ b • x) ((b * s ^ (b - 1)) • x) s :=
    (hasDerivAt_rpow_const (Or.inl hs.ne')).smul_const x
  have h3 : HasDerivAt (fun s : ℝ => Ψ (s ^ b • x))
      (fderiv ℝ Ψ (s ^ b • x) ((b * s ^ (b - 1)) • x)) s :=
    hΨ.hasFDerivAt.comp_hasDerivAt s h2
  have hpow : s ^ (-a) * s ^ (b - 1) = s ^ (-(a + 1)) * s ^ b := by
    rw [← rpow_add hs, ← rpow_add hs]
    ring_nf
  have hpow' : s ^ (-a - 1) = s ^ (-(a + 1)) := by ring_nf
  have hcoeff : s ^ (-a) * (b * s ^ (b - 1)) = s ^ (-(a + 1)) * b * s ^ b := by
    linear_combination b * hpow
  refine (h1.smul h3).congr_deriv ?_
  simp only [map_smul, smul_smul, smul_add, hpow', hcoeff]
  module
end TauCeti
end
end ImportedTaucetiAnalysisCalculusDerivRescaledprofile
section ImportedTaucetiAnalysisCalculusGaussiandecay
section
namespace TauCeti
open Real
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
structure GaussianDecay (c : ℝ) (Ψ : E → F) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  exists_bound : ∀ i p : ℕ, ∃ C, ∀ y,
    (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i Ψ y‖ ≤ C * exp (-c * ‖y‖ ^ 2)
namespace GaussianDecay
variable {c : ℝ}
theorem const_smul {Ψ : E → F} (hΨ : GaussianDecay c Ψ) (a : ℝ) :
    GaussianDecay c fun y => a • Ψ y := by
  refine ⟨hΨ.contDiff.const_smul a, fun i p => ?_⟩
  obtain ⟨C, hC⟩ := hΨ.exists_bound i p
  refine ⟨‖a‖ * C, fun y => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hΨ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg a)
theorem sub {Ψ Φ : E → F} (hΨ : GaussianDecay c Ψ) (hΦ : GaussianDecay c Φ) :
    GaussianDecay c fun y => Ψ y - Φ y := by
  refine ⟨hΨ.contDiff.sub hΦ.contDiff, fun i p => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hΨ.exists_bound i p
  obtain ⟨C₂, hC₂⟩ := hΦ.exists_bound i p
  refine ⟨C₁ + C₂, fun y => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (hΨ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
      (hΦ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))]
  calc (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i Ψ y - iteratedFDeriv ℝ i Φ y‖
      ≤ (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i Ψ y‖ + (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i Φ y‖ := by
        rw [← mul_add]
        gcongr
        exact norm_sub_le _ _
    _ ≤ C₁ * exp (-c * ‖y‖ ^ 2) + C₂ * exp (-c * ‖y‖ ^ 2) := add_le_add (hC₁ y) (hC₂ y)
    _ = (C₁ + C₂) * exp (-c * ‖y‖ ^ 2) := by ring
theorem fderiv_apply_self {Ψ : E → F} (hΨ : GaussianDecay c Ψ) :
    GaussianDecay c fun y => fderiv ℝ Ψ y y := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Ψ) := hΨ.contDiff.fderiv_right (by simp)
  choose C hC using hΨ.exists_bound
  refine ⟨hd.clm_apply contDiff_fun_id, fun i p =>
    ⟨∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C (l + 1) (p + 1), fun y => ?_⟩⟩
  have hid : ∀ r, ‖iteratedFDeriv ℝ r (fun z : E => z) y‖ ≤ 1 + ‖y‖ := by
    have hD : fderiv ℝ (fun z : E => z) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_fun_id
    rintro (_ | _ | r)
    · simp
    · rw [← norm_iteratedFDeriv_fderiv, hD, norm_iteratedFDeriv_zero]
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E), norm_nonneg y]
    · rw [← norm_iteratedFDeriv_fderiv, hD, iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  have hB := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (g := fun z : E => z) hd contDiff_fun_id y (n := i) (by exact_mod_cast le_top)
    ContinuousLinearMap.norm_id_le
  simp only [ContinuousLinearMap.id_apply] at hB
  calc (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ Ψ y y) y‖
      ≤ (1 + ‖y‖) ^ p * ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
          ‖iteratedFDeriv ℝ l (fderiv ℝ Ψ) y‖ * ‖iteratedFDeriv ℝ (i - l) (fun z : E => z) y‖ := by
        gcongr
    _ ≤ ∑ l ∈ Finset.range (i + 1),
          (i.choose l : ℝ) * (C (l + 1) (p + 1) * exp (-c * ‖y‖ ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        calc (1 + ‖y‖) ^ p * ((i.choose l : ℝ) * ‖iteratedFDeriv ℝ l (fderiv ℝ Ψ) y‖ *
              ‖iteratedFDeriv ℝ (i - l) (fun z : E => z) y‖)
            ≤ (1 + ‖y‖) ^ p * ((i.choose l : ℝ) * ‖iteratedFDeriv ℝ (l + 1) Ψ y‖ * (1 + ‖y‖)) := by
              rw [norm_iteratedFDeriv_fderiv]
              gcongr
              exact hid _
          _ = (i.choose l : ℝ) * ((1 + ‖y‖) ^ (p + 1) * ‖iteratedFDeriv ℝ (l + 1) Ψ y‖) := by ring
          _ ≤ (i.choose l : ℝ) * (C (l + 1) (p + 1) * exp (-c * ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hC _ _ y) (by positivity)
    _ = (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * C (l + 1) (p + 1)) *
          exp (-c * ‖y‖ ^ 2) := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
end GaussianDecay
theorem exists_gaussianDecay_iteratedDeriv_rpow_smul {c : ℝ} (j : ℕ) :
    ∀ (a : ℝ) {Ψ : E → F}, GaussianDecay c Ψ → ∃ Φ : E → F, GaussianDecay c Φ ∧
      ∀ x : E, ∀ s : ℝ, 0 < s →
        iteratedDeriv j (fun s : ℝ => s ^ (-a) • Ψ (s ^ (-1 / 2 : ℝ) • x)) s =
          s ^ (-(a + j)) • Φ (s ^ (-1 / 2 : ℝ) • x) := by
  induction j with
  | zero => exact fun a Ψ hΨ => ⟨Ψ, hΨ, fun x s _ => by simp⟩
  | succ j ih =>
    intro a Ψ hΨ
    obtain ⟨Φ, hΦ, h⟩ :=
      ih (a + 1) ((hΨ.const_smul (-a)).sub (hΨ.fderiv_apply_self.const_smul (1 / 2)))
    refine ⟨Φ, hΦ, fun x s hs => ?_⟩
    have hderiv : deriv (fun s : ℝ => s ^ (-a) • Ψ (s ^ (-1 / 2 : ℝ) • x)) =ᶠ[nhds s]
        fun s : ℝ => s ^ (-(a + 1)) • (-a • Ψ (s ^ (-1 / 2 : ℝ) • x) -
          (1 / 2 : ℝ) • fderiv ℝ Ψ (s ^ (-1 / 2 : ℝ) • x) (s ^ (-1 / 2 : ℝ) • x)) :=
      (eventually_gt_nhds hs).mono fun s' hs' =>
        ((hasDerivAt_rpow_smul_comp_rpow_smul a (-1 / 2) x hs'
          ((hΨ.contDiff.differentiable (by simp)).differentiableAt)).congr_deriv
            (by module)).deriv
    have hexp : -(a + 1 + (j : ℝ)) = -(a + ((j + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, h x s hs, hexp]
end TauCeti
end
end ImportedTaucetiAnalysisCalculusGaussiandecay
section ImportedTaucetiAnalysisPdeHeatkernelDerivatives
section
noncomputable section
namespace TauCeti
open MeasureTheory Module Real Set
open scoped ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem iteratedFDeriv_heatKernel_eq_rpow_smul {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (heatKernel t) x = t ^ (-(finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1) (t ^ (-1 / 2 : ℝ) • x) := by
  have hc : (√t)⁻¹ = t ^ (-1 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_neg ht]
    norm_num
  have hK : heatKernel t =
      fun y : E => (t ^ (-1 / 2 : ℝ)) ^ finrank ℝ E • heatKernel 1 (t ^ (-1 / 2 : ℝ) • y) :=
    funext fun y => by rw [heatKernel_eq_mul_heatKernel_one_smul ht y, hc, smul_eq_mul]
  have hsmooth : ContDiffAt ℝ m (fun y : E => heatKernel 1 (t ^ (-1 / 2 : ℝ) • y)) x :=
    ((contDiff_heatKernel 1).comp (contDiff_const_smul _)).contDiffAt
  rw [hK, iteratedFDeriv_const_smul_apply' hsmooth,
    iteratedFDeriv_comp_const_smul _ (contDiff_heatKernel 1), smul_smul, ← pow_add,
    ← rpow_natCast, ← rpow_mul ht]
  congr 2
  push_cast
  ring
section TimeDerivatives
private theorem gaussianDecay_iteratedFDeriv_heatKernel_one (m : ℕ) :
    GaussianDecay (1 / 8) (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ)) := by
  refine ⟨(contDiff_heatKernel 1 (k := ω)).iteratedFDeriv_right le_top, fun i p => ?_⟩
  obtain ⟨C, -, hC⟩ :=
    exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) one_pos (i + m) p
  refine ⟨C * (4 * π * 2) ^ (-(finrank ℝ E : ℝ) / 2), fun y => ?_⟩
  rw [norm_iteratedFDeriv_iteratedFDeriv]
  calc (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ (i + m) (heatKernel 1) y‖
      ≤ C * heatKernel (2 * 1) y := hC y
    _ = _ := by
        rw [mul_one, heatKernel_apply]
        ring_nf
theorem exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (j m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∀ x : E,
      ‖iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t‖ ≤
        C * t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  obtain ⟨Φ, hΦ, hj⟩ := exists_gaussianDecay_iteratedDeriv_rpow_smul j
    ((finrank ℝ E + m : ℝ) / 2) (gaussianDecay_iteratedFDeriv_heatKernel_one (E := E) m)
  obtain ⟨C, hC⟩ := hΦ.exists_bound 0 0
  refine ⟨C, fun t ht x => ?_⟩
  have heq : (fun s => iteratedFDeriv ℝ m (heatKernel s) x) =ᶠ[nhds t]
      fun s => s ^ (-((finrank ℝ E + m : ℝ) / 2)) •
        iteratedFDeriv ℝ m (heatKernel 1) (s ^ (-1 / 2 : ℝ) • x) :=
    (eventually_gt_nhds ht).mono fun s hs => by
      simp only [iteratedFDeriv_heatKernel_eq_rpow_smul hs.le, neg_div]
  have htwo : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
  have hexp : -(1 / 8) * ‖t ^ (-1 / 2 : ℝ) • x‖ ^ 2 = -‖x‖ ^ 2 / (8 * t) := by
    rw [norm_smul, norm_of_nonneg (by positivity), mul_pow, ← rpow_natCast, ← rpow_mul ht.le,
      htwo, rpow_neg_one]
    field_simp
  have hΦx := hC (t ^ (-1 / 2 : ℝ) • x)
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hexp] at hΦx
  have hpow :
      t ^ (-((finrank ℝ E + m : ℝ) / 2 + j)) = t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) := by
    congr 1
    ring
  rw [heq.iteratedDeriv_eq, hj x t ht, norm_smul, norm_of_nonneg (by positivity), hpow]
  calc t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * ‖Φ (t ^ (-1 / 2 : ℝ) • x)‖
      ≤ t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * (C * exp (-‖x‖ ^ 2 / (8 * t))) :=
        mul_le_mul_of_nonneg_left hΦx (by positivity)
    _ = _ := by ring
theorem differentiableAt_iteratedFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (m : ℕ) (x : E) :
    DifferentiableAt ℝ (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t := by
  have heq : (fun s => s ^ (-(finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1) (s ^ (-1 / 2 : ℝ) • x)) =ᶠ[nhds t]
        fun s => iteratedFDeriv ℝ m (heatKernel s) x :=
    (eventually_gt_nhds ht).mono fun s hs => (iteratedFDeriv_heatKernel_eq_rpow_smul hs.le m x).symm
  have hscale : DifferentiableAt ℝ (fun s : ℝ => s ^ (-1 / 2 : ℝ) • x) t :=
    (differentiableAt_id.rpow_const (Or.inl ht.ne')).smul_const x
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm
  exact (differentiableAt_id.rpow_const (Or.inl ht.ne')).smul
    (((contDiff_heatKernel (E := E) (k := ⊤) 1).differentiable_iteratedFDeriv
      (WithTop.coe_lt_top _) _).comp t hscale)
end TimeDerivatives
theorem exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤
      C * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  simpa using exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 0 m
private theorem exp_neg_norm_sq_div_eq_mul_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    exp (-‖x‖ ^ 2 / (8 * t)) = (8 * π * t) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (2 * t) x := by
  have hc : 4 * π * (2 * t) = 8 * π * t := by ring
  have he : -‖x‖ ^ 2 / (4 * (2 * t)) = -‖x‖ ^ 2 / (8 * t) := by ring
  rw [heatKernel_apply, ← mul_assoc, hc, he, neg_div (2 : ℝ),
    rpow_neg (by positivity), mul_inv_cancel₀ (by positivity), one_mul]
theorem exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (m : ℕ) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ C * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) x := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) m
  refine ⟨max C 1 * (8 * π) ^ ((finrank ℝ E : ℝ) / 2), by positivity, fun t ht x => ?_⟩
  have hexp : t ^ (-(finrank ℝ E + m : ℝ) / 2) * t ^ ((finrank ℝ E : ℝ) / 2) =
      t ^ (-(m : ℝ) / 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖
      ≤ C * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := hC t ht x
    _ ≤ max C 1 * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
        gcongr
        exact le_max_left C 1
    _ = _ := by
        rw [exp_neg_norm_sq_div_eq_mul_heatKernel ht, mul_rpow (by positivity) ht.le, ← hexp]
        ring
theorem exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α ≤
      C * t ^ ((α - m) / 2) * heatKernel (4 * t) x := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) hα
  refine ⟨C₁ * C₂ * 2 ^ (α / 2), by positivity, fun t ht x => ?_⟩
  have h4 : 2 * (2 * t) = 4 * t := by ring
  have hpow : t ^ (-(m : ℝ) / 2) * (2 * t) ^ (α / 2) = 2 ^ (α / 2) * t ^ ((α - m) / 2) := by
    rw [mul_rpow (by norm_num) ht.le, mul_left_comm, ← rpow_add ht]
    ring_nf
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α
      ≤ C₁ * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) x * ‖x‖ ^ α := by
        gcongr
        exact hC₁ t ht x
    _ = C₁ * t ^ (-(m : ℝ) / 2) * (‖x‖ ^ α * heatKernel (2 * t) x) := by ring
    _ ≤ C₁ * t ^ (-(m : ℝ) / 2) * (C₂ * (2 * t) ^ (α / 2) * heatKernel (2 * (2 * t)) x) :=
        mul_le_mul_of_nonneg_left (hC₂ (2 * t) (by positivity) x) (by positivity)
    _ = C₁ * C₂ * (t ^ (-(m : ℝ) / 2) * (2 * t) ^ (α / 2)) * heatKernel (2 * (2 * t)) x := by
        ring
    _ = _ := by rw [hpow, h4]; ring
private theorem exists_norm_iteratedFDeriv_heatKernel_sub_le (m : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ ≤
        C * a ^ (-(finrank ℝ E + m + 2 : ℝ) / 2) *
          ((8 * π * b) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (2 * b) x) * (b - a) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 1 m
  refine ⟨max C₁ 1, by positivity, fun a b ha hab x => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have _ : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have _ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hderiv : ∀ s ∈ Icc a b, ‖deriv (fun s => iteratedFDeriv ℝ m (heatKernel s) x) s‖ ≤
      max C₁ 1 * a ^ (-(finrank ℝ E + m + 2 : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * b)) := by
    rintro s ⟨has, hsb⟩
    have hs : 0 < s := ha.trans_le has
    have h := hC₁ s hs x
    rw [iteratedDeriv_one, Nat.cast_one, mul_one] at h
    refine h.trans ?_
    gcongr ?_ * ?_ * exp ?_
    · exact le_max_left _ _
    · exact rpow_le_rpow_of_nonpos ha has (by linarith)
    · rw [neg_div, neg_div, neg_le_neg_iff]
      gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (hs : s ∈ Icc a b) => differentiableAt_iteratedFDeriv_heatKernel (ha.trans_le hs.1) m x)
    hderiv
    (convex_Icc a b) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [norm_of_nonneg (sub_nonneg.2 hab), exp_neg_norm_sq_div_eq_mul_heatKernel hb] at hmvt
  exact hmvt
theorem exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ * ‖x‖ ^ α ≤
        C * (b - a) * a ^ ((α - m - 2) / 2) * heatKernel (4 * b) x := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_sub_le (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) hα
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨C₁ * C₂ * (16 * π) ^ (n / 2) * 4 ^ (α / 2), by positivity,
    fun a b ha hab hb2 x => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hmvt := hC₁ a b ha hab x
  have hpow : (8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2) ≤
      (16 * π) ^ (n / 2) * 4 ^ (α / 2) * a ^ ((n + α) / 2) := by
    calc (8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2)
        ≤ (16 * π * a) ^ (n / 2) * (4 * a) ^ (α / 2) := by
          have h₁ : 8 * π * b ≤ 16 * π * a := by nlinarith [pi_pos]
          have h₂ : 2 * b ≤ 4 * a := by linarith
          exact mul_le_mul (rpow_le_rpow (by positivity) h₁ (by positivity))
            (rpow_le_rpow (by positivity) h₂ (by positivity)) (by positivity) (by positivity)
      _ = _ := by
          rw [mul_rpow (by positivity) ha.le, mul_rpow (by norm_num) ha.le, add_div,
            rpow_add ha]
          ring
  have ha' : a ^ (-(n + m + 2) / 2) * a ^ ((n + α) / 2) = a ^ ((α - m - 2) / 2) := by
    rw [← rpow_add ha]
    congr 1
    ring
  calc ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ * ‖x‖ ^ α
      ≤ C₁ * a ^ (-(n + m + 2) / 2) *
          ((8 * π * b) ^ (n / 2) * heatKernel (2 * b) x) * (b - a) * ‖x‖ ^ α := by
        gcongr
    _ = C₁ * a ^ (-(n + m + 2) / 2) * (8 * π * b) ^ (n / 2) * (b - a) *
          (‖x‖ ^ α * heatKernel (2 * b) x) := by ring
    _ ≤ C₁ * a ^ (-(n + m + 2) / 2) * (8 * π * b) ^ (n / 2) * (b - a) *
          (C₂ * (2 * b) ^ (α / 2) * heatKernel (2 * (2 * b)) x) := by
        exact mul_le_mul_of_nonneg_left (hC₂ (2 * b) (by linarith) x)
          (mul_nonneg (by positivity) (sub_nonneg.2 hab))
    _ = C₁ * C₂ * a ^ (-(n + m + 2) / 2) *
          ((8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2)) * (b - a) * heatKernel (4 * b) x := by
        rw [show 2 * (2 * b) = 4 * b by ring]
        ring
    _ ≤ C₁ * C₂ * a ^ (-(n + m + 2) / 2) *
          ((16 * π) ^ (n / 2) * 4 ^ (α / 2) * a ^ ((n + α) / 2)) * (b - a) *
            heatKernel (4 * b) x := by
        gcongr
        exact (heatKernel_pos (by positivity) x).le
    _ = _ := by
        rw [← ha']
        ring
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem integrable_norm_iteratedFDeriv_heatKernel_mul_rpow {t : ℝ} (ht : 0 < t) (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) :
    Integrable fun x : E => ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m hα
  refine ((integrable_heatKernel (by positivity : 0 < 4 * t)).const_mul
    (C * t ^ ((α - m) / 2))).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (((contDiff_heatKernel (k := ⊤) t).continuous_iteratedFDeriv le_top).norm.mul
      (continuous_norm.rpow_const fun _ => Or.inr hα)).aestronglyMeasurable
  · rw [norm_of_nonneg (by positivity)]
    exact hC t ht x
theorem integrable_norm_rpow_mul_heatKernel {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : 0 ≤ α) :
    Integrable fun x : E => ‖x‖ ^ α * heatKernel t x := by
  refine (integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) ht 0 hα).congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_iteratedFDeriv_zero, norm_of_nonneg (heatKernel_pos ht x).le, mul_comm]
variable (E) in
def heatKernelMoment (α : ℝ≥0) : ℝ≥0 :=
  ⟨∫ y : E, ‖y‖ ^ (α : ℝ) * heatKernel 1 y,
    integral_nonneg fun y => mul_nonneg (by positivity) (heatKernel_pos one_pos y).le⟩
theorem coe_heatKernelMoment (α : ℝ≥0) :
    (heatKernelMoment E α : ℝ) = ∫ y : E, ‖y‖ ^ (α : ℝ) * heatKernel 1 y :=
  (rfl)
theorem exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t →
      ∫ x, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α ≤ C * t ^ ((α - m) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m hα
  refine ⟨C, hC0, fun t ht => ?_⟩
  have h4t : 0 < 4 * t := by positivity
  calc ∫ x, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α
      ≤ ∫ x, C * t ^ ((α - m) / 2) * heatKernel (4 * t) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_heatKernel h4t).const_mul _) (ae_of_all _ (hC t ht))
    _ = C * t ^ ((α - m) / 2) := by rw [integral_const_mul, integral_heatKernel h4t, mul_one]
theorem exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ C > 0, ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ *
        ‖x‖ ^ α ≤ C * (b - a) * a ^ ((α - m - 2) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) m hα
  refine ⟨C, hC0, fun a b ha hab hb2 => ?_⟩
  have h4b : 0 < 4 * b := by linarith
  calc ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ *
        ‖x‖ ^ α
      ≤ ∫ x, C * (b - a) * a ^ ((α - m - 2) / 2) * heatKernel (4 * b) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_heatKernel h4b).const_mul _) (ae_of_all _ (hC a b ha hab hb2))
    _ = C * (b - a) * a ^ ((α - m - 2) / 2) := by
        rw [integral_const_mul, integral_heatKernel h4b, mul_one]
theorem exists_integral_norm_iteratedFDeriv_heatKernel_le (m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ C * t ^ (-(m : ℝ) / 2) := by
  obtain ⟨C, -, hC⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m le_rfl
  exact ⟨C, fun t ht => by simpa using hC t ht⟩
@[simp]
theorem integral_iteratedFDeriv_heatKernel_eq_zero {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : m ≠ 0) :
    ∫ x : E, iteratedFDeriv ℝ m (heatKernel t) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hD := contDiff_heatKernel (E := E) t (k := ⊤)
  (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
  rw [ContinuousMultilinearMap.integral_apply (integrable_iteratedFDeriv_heatKernel ht (k + 1)),
    zero_apply]
  set h : E → ℝ := fun y => iteratedFDeriv ℝ k (heatKernel t) y (Fin.tail v)
  have hh : Differentiable ℝ h := fun y =>
    (hD.differentiable_iteratedFDeriv (WithTop.coe_lt_top _) y).continuousMultilinear_apply_const _
  have hderiv : ∀ x, iteratedFDeriv ℝ (k + 1) (heatKernel t) x v = fderiv ℝ h x (v 0) := fun x =>
    (hD.differentiable_iteratedFDeriv (WithTop.coe_lt_top _) x).iteratedFDeriv_succ_apply_left'
  have hint : ∀ m, Integrable fun x => iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x := fun m =>
    integrable_iteratedFDeriv_heatKernel ht m
  simp only [hderiv]
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := fun _ : E => (1 : ℝ))
    (g := h) (v := v 0) (by simp)
    (by simpa [← hderiv] using
      (ContinuousMultilinearMap.apply ℝ _ ℝ v).integrable_comp (hint (k + 1)))
    (by simpa using (ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.tail v)).integrable_comp (hint k))
    (fun x _ => differentiableAt_const _) (fun x _ => hh x)
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelDerivatives
section ImportedTaucetiAnalysisPdeHeatkernelHeatequation
section
noncomputable section
namespace TauCeti
open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Metric Module Real Set
open scoped Convolution ContDiff NNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {M t : ℝ}
private theorem exists_abs_laplacian_heatKernel_le (ht : 0 < t) :
    ∃ B, 0 ≤ B ∧ ∀ s, t / 2 < s → s ≤ 2 * t → ∀ y : E,
      |Δ (heatKernel s : E → ℝ) y| ≤ B * heatKernel (2 * (2 * t)) y := by
  have h2t : 0 < 2 * t := by positivity
  obtain ⟨C, hC₀, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) h2t 2
  set d : ℝ := (finrank ℝ E : ℝ)
  refine ⟨(1 / t ^ 2 + d / t) * 4 ^ (d / 2) * C, by positivity, fun s hs hs' y => ?_⟩
  have hs₀ : 0 < s := by linarith
  have hKs := heatKernel_pos hs₀ y
  have hcoef : |‖y‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| ≤ (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 := by
    have h₁ : ‖y‖ ^ 2 / (4 * s ^ 2) ≤ ‖y‖ ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have h₂ : d / (2 * s) ≤ d / t := div_le_div_of_nonneg_left (by positivity) ht (by linarith)
    have h₃ : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    have h₄ : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc ‖y‖ ^ 2 / (4 * s ^ 2) + d / (2 * s) ≤ ‖y‖ ^ 2 / t ^ 2 + d / t := add_le_add h₁ h₂
      _ ≤ (1 + ‖y‖) ^ 2 / t ^ 2 + d / t * (1 + ‖y‖) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right h₃ (by positivity))
            (le_mul_of_one_le_right (by positivity) h₄)
      _ = (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 := by ring
  have hKcomp : heatKernel s y ≤ 4 ^ (d / 2) * heatKernel (2 * t) y :=
    (heatKernel_le_mul_heatKernel hs₀ hs' y).trans <| mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) ((div_le_iff₀ hs₀).2 (by linarith)) (by positivity))
      (heatKernel_pos h2t y).le
  rw [laplacian_heatKernel, abs_mul, abs_of_pos hKs]
  calc |‖y‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| * heatKernel s y
      ≤ (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 * (4 ^ (d / 2) * heatKernel (2 * t) y) :=
        mul_le_mul hcoef hKcomp hKs.le (by positivity)
    _ = (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * ((1 + ‖y‖) ^ 2 * heatKernel (2 * t) y) := by ring
    _ ≤ (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * (C * heatKernel (2 * (2 * t)) y) :=
        mul_le_mul_of_nonneg_left (hC y) (by positivity)
    _ = (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * C * heatKernel (2 * (2 * t)) y := by ring
variable [MeasurableSpace E] [BorelSpace E]
private theorem aestronglyMeasurable_of_aestronglyMeasurable_heatKernel_smul_sub (ht : 0 < t)
    (x : E) (h : AEStronglyMeasurable fun y => heatKernel t y • g (x - y)) :
    AEStronglyMeasurable g := by
  have h1 : AEStronglyMeasurable fun y => g (x - y) := by
    have hInv : AEStronglyMeasurable (fun y : E ↦ (heatKernel t y)⁻¹) :=
      (contDiff_heatKernel (k := 0) t).continuous.measurable.inv.aestronglyMeasurable
    refine (hInv.smul h).congr ?_
    exact ae_of_all _ fun y => by
      simp [smul_smul, (heatKernel_pos ht y).ne']
  simpa [Function.comp_def] using h1.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x)
private theorem heatKernel_convolution_of_not_aestronglyMeasurable (ht : 0 < t)
    (hg : ¬AEStronglyMeasurable g) : heatKernel t ⋆ g = fun _ => 0 := by
  funext x
  rw [convolution_def]
  refine integral_non_aestronglyMeasurable fun h => hg ?_
  simp only [lsmul_apply] at h
  exact aestronglyMeasurable_of_aestronglyMeasurable_heatKernel_smul_sub ht x h
theorem contDiff_heatKernel_convolution (ht : 0 < t) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    ContDiff ℝ ∞ (heatKernel t ⋆ g) := by
  by_cases hg : AEStronglyMeasurable g
  · exact contDiff_convolution_left_of_dominated (lsmul ℝ ℝ) (contDiff_heatKernel t)
      (fun k _ => exists_integrable_norm_iteratedFDeriv_heatKernel_add_le ht k 1) hg hM
  · rw [heatKernel_convolution_of_not_aestronglyMeasurable ht hg]
    exact contDiff_const
theorem iteratedFDeriv_heatKernel_convolution (ht : 0 < t) (hg : AEStronglyMeasurable g)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (heatKernel t ⋆ g) x =
      ∫ z, (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z)) := by
  rw [iteratedFDeriv_convolution_left_of_dominated (lsmul ℝ ℝ) (N := ⊤) (contDiff_heatKernel t)
    (fun k _ => exists_integrable_norm_iteratedFDeriv_heatKernel_add_le ht k 1) hg hM le_top,
    convolution_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ext v
  simp only [flip_apply, coe_comp, Function.comp_apply, lsmul_flip_apply,
    compContinuousMultilinearMapL_apply, ContinuousMultilinearMap.smulRight_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, toSpanSingleton_apply]
private theorem integrable_smulRight_iteratedFDeriv_heatKernel (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (m : ℕ) (x : E) :
    Integrable fun z => (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z)) := by
  simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
    convolutionExists_of_integrable_of_ae_norm_le
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F)
      (integrable_iteratedFDeriv_heatKernel ht m) hg hM x
private theorem integrable_smulRight_iteratedFDeriv_heatKernel_sub (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (m : ℕ) (x : E) :
    Integrable fun z => (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z) - g x) := by
  refine ((integrable_smulRight_iteratedFDeriv_heatKernel ht hg hM m x).sub
    (((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F).flip (g x)).integrable_comp
      (integrable_iteratedFDeriv_heatKernel ht m))).congr (ae_of_all _ fun z => ?_)
  (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
  simp [smul_sub]
theorem norm_iteratedFDeriv_heatKernel_convolution_le (ht : 0 < t) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x‖ ≤
      (∫ z, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖) * M := by
  by_cases hg : AEStronglyMeasurable g
  swap
  · rw [heatKernel_convolution_of_not_aestronglyMeasurable ht hg]
    simpa using mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (hM.exists.elim fun y hy => (norm_nonneg _).trans hy)
  have hqmp := quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
  rw [iteratedFDeriv_heatKernel_convolution ht hg hM, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_iteratedFDeriv_heatKernel ht m).norm.mul_const M)
    ?_
  filter_upwards [hqmp.ae hM] with z hz
  rw [ContinuousMultilinearMap.norm_smulRight]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
theorem iteratedFDeriv_heatKernel_convolution_eq_smul_integral (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (heatKernel t ⋆ g) x = (√t)⁻¹ ^ m •
      ∫ y, (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) y).smulRight (g (x - √t • y)) := by
  have hst : 0 < √t := sqrt_pos.2 ht
  set φ : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F := fun y =>
    ((√t)⁻¹ ^ (finrank ℝ E + m)) •
      (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) y).smulRight (g (x - √t • y)) with hφ_def
  have hφ (z : E) :
      φ ((√t)⁻¹ • z) = (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z)) := by
    have hpow : t ^ (-(finrank ℝ E + m : ℝ) / 2) = (√t)⁻¹ ^ (finrank ℝ E + m) := by
      rw [inv_sqrt_pow_eq_rpow ht.le]
      push_cast
      ring_nf
    rw [iteratedFDeriv_heatKernel_eq_rpow_smul ht.le, hpow, ← inv_sqrt_eq_rpow,
      hφ_def]
    (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    simp [smul_inv_smul₀ hst.ne', mul_smul]
  have hscalar : √t ^ finrank ℝ E * (√t)⁻¹ ^ (finrank ℝ E + m) = (√t)⁻¹ ^ m := by
    simp [pow_add, hst.ne']
  rw [iteratedFDeriv_heatKernel_convolution ht hg hM, ← funext hφ,
    Measure.integral_comp_inv_smul_of_nonneg _ _ hst.le, hφ_def, integral_smul, smul_smul,
    hscalar]
theorem iteratedFDeriv_heatKernel_convolution_eq_integral_sub (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) {m : ℕ} (hm : m ≠ 0) (x : E) :
    iteratedFDeriv ℝ m (heatKernel t ⋆ g) x =
      ∫ z, (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z) - g x) := by
  by_cases hF : CompleteSpace F
  swap
  · (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    rw [convolution_eq_zero_of_not_completeSpace hF,
      ContinuousMultilinearMap.integral_apply
        (integrable_smulRight_iteratedFDeriv_heatKernel_sub ht hg hM m x) v]
    simp [integral_of_not_completeSpace hF]
  have hL : ∫ z : E, (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g x) = 0 := by
    have := ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F).flip
      (g x)).integral_comp_comm (integrable_iteratedFDeriv_heatKernel (E := E) ht m)
    simp only [flip_apply, ContinuousMultilinearMap.smulRightL_apply] at this
    rw [this, integral_iteratedFDeriv_heatKernel_eq_zero ht hm]
    (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    simp
  have hsub : ∀ z : E, (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z) - g x) =
      (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g (x - z)) -
        (iteratedFDeriv ℝ m (heatKernel t) z).smulRight (g x) := fun z => by
    (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    simp [smul_sub]
  rw [iteratedFDeriv_heatKernel_convolution ht hg hM, integral_congr_ae (ae_of_all _ hsub),
    integral_sub (integrable_smulRight_iteratedFDeriv_heatKernel ht hg hM m x), hL, sub_zero]
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F).flip
    (g x)).integrable_comp (integrable_iteratedFDeriv_heatKernel ht m)
theorem norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (ht : 0 < t)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hH : HolderWith H α g)
    {m : ℕ} (hm : m ≠ 0) (x : E) :
    ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x‖ ≤
      H * ∫ z, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) z‖ * ‖z‖ ^ (α : ℝ) := by
  by_cases hg : AEStronglyMeasurable g
  swap
  · rw [heatKernel_convolution_of_not_aestronglyMeasurable ht hg]
    simpa using mul_nonneg H.coe_nonneg (integral_nonneg fun z => by positivity)
  rw [iteratedFDeriv_heatKernel_convolution_eq_integral_sub ht hg hM hm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow ht m α.coe_nonneg).const_mul _)
    (ae_of_all _ fun z => by simpa using hH.norm_smulRight_sub_le _ (x - z) x)
theorem exists_norm_laplacian_heatKernel_convolution_le {α : ℝ≥0} :
    ∃ C ≥ 0, ∀ {g : E → F} {M τ : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) →
      HolderWith H α g → 0 < τ → ∀ x,
        ‖Δ (heatKernel τ ⋆ g) x‖ ≤ C * H * τ ^ (((α : ℝ) - 2) / 2) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 2 α.coe_nonneg
  refine ⟨finrank ℝ E * C, by positivity, fun {g M τ H} hM hH hτ x => ?_⟩
  have h₁ := norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith hτ hM hH two_ne_zero x
  have h₂ := mul_le_mul_of_nonneg_left (hC τ hτ) H.coe_nonneg
  push_cast at h₂
  have h₃ : ‖fderiv ℝ (fderiv ℝ (heatKernel τ ⋆ g)) x‖ =
      ‖iteratedFDeriv ℝ 2 (heatKernel τ ⋆ g) x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  refine (norm_laplacian_le _ x).trans ?_
  calc _ ≤ (finrank ℝ E : ℝ) * (H * (C * τ ^ (((α : ℝ) - 2) / 2))) := by
        rw [h₃]
        gcongr
        linarith
    _ = _ := by ring
theorem norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    {H α : ℝ≥0} (hH : HolderWith H α g) {m : ℕ} (hm : m ≠ 0) (x : E) :
    ‖iteratedFDeriv ℝ m (heatKernel b ⋆ g) x - iteratedFDeriv ℝ m (heatKernel a ⋆ g) x‖ ≤
      H * ∫ z, ‖iteratedFDeriv ℝ m (heatKernel b : E → ℝ) z -
        iteratedFDeriv ℝ m (heatKernel a) z‖ * ‖z‖ ^ (α : ℝ) := by
  by_cases hg : AEStronglyMeasurable g
  swap
  · rw [heatKernel_convolution_of_not_aestronglyMeasurable hb hg,
      heatKernel_convolution_of_not_aestronglyMeasurable ha hg]
    simpa using mul_nonneg H.coe_nonneg (integral_nonneg fun z => by positivity)
  have hw : Integrable fun z : E => ‖iteratedFDeriv ℝ m (heatKernel b : E → ℝ) z -
      iteratedFDeriv ℝ m (heatKernel a) z‖ * ‖z‖ ^ (α : ℝ) := by
    refine ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hb m α.coe_nonneg).add
      (integrable_norm_iteratedFDeriv_heatKernel_mul_rpow ha m α.coe_nonneg)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · exact ((((contDiff_heatKernel (k := ⊤) b).continuous_iteratedFDeriv le_top).sub
        ((contDiff_heatKernel (k := ⊤) a).continuous_iteratedFDeriv le_top)).norm.mul
          (continuous_norm.rpow_const fun _ => Or.inr α.coe_nonneg)).aestronglyMeasurable
    · rw [norm_mul, norm_norm, norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  rw [iteratedFDeriv_heatKernel_convolution_eq_integral_sub hb hg hM hm,
    iteratedFDeriv_heatKernel_convolution_eq_integral_sub ha hg hM hm,
    ← integral_sub (integrable_smulRight_iteratedFDeriv_heatKernel_sub hb hg hM m x)
      (integrable_smulRight_iteratedFDeriv_heatKernel_sub ha hg hM m x), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ fun z => ?_)
  have hsub : (iteratedFDeriv ℝ m (heatKernel b) z).smulRight (g (x - z) - g x) -
      (iteratedFDeriv ℝ m (heatKernel a) z).smulRight (g (x - z) - g x) =
        (iteratedFDeriv ℝ m (heatKernel b) z - iteratedFDeriv ℝ m (heatKernel a) z).smulRight
          (g (x - z) - g x) := by
    (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    simp [sub_smul]
  rw [hsub]
  simpa using hH.norm_smulRight_sub_le _ (x - z) x
theorem laplacian_heatKernel_convolution (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    Δ (heatKernel t ⋆ g) x = (Δ (heatKernel t : E → ℝ) ⋆ g) x := by
  by_cases hF : CompleteSpace F
  swap
  · simp [convolution_eq_zero_of_not_completeSpace hF, Pi.zero_def]
  have hD₂ := integrable_iteratedFDeriv_heatKernel (E := E) ht 2
  rw [laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_convolution_left_of_dominated
    (lsmul ℝ ℝ) (N := ⊤) (contDiff_heatKernel t)
    (fun k _ => exists_integrable_norm_iteratedFDeriv_heatKernel_add_le ht k 1) hg hM le_top,
    convolution_def, ← integral_comp_comm _
      (convolutionExists_of_integrable_of_ae_norm_le _ hD₂ hg hM x), convolution_def]
  congr 1 with y
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, lsmul_apply, Finset.sum_smul]
  simp
theorem hasDerivAt_heatKernel_convolution (ht : 0 < t) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    HasDerivAt (fun s => (heatKernel s ⋆ g) x) (Δ (heatKernel t ⋆ g) x) t := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [convolution_eq_zero_of_not_completeSpace hF, Pi.zero_def, laplacian_const]
    exact hasDerivAt_const t (0 : F)
  by_cases hg : AEStronglyMeasurable g
  swap
  · have h0 : ∀ᶠ s in nhds t, (heatKernel s ⋆ g) x = 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => by
        simp [heatKernel_convolution_of_not_aestronglyMeasurable hs hg]
    rw [heatKernel_convolution_of_not_aestronglyMeasurable ht hg, laplacian_const]
    exact (hasDerivAt_const t (0 : F)).congr_of_eventuallyEq h0
  obtain ⟨B, hB₀, hB⟩ := exists_abs_laplacian_heatKernel_le (E := E) ht
  have hg' : ∀ᵐ y, ‖g (x - y)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae hM
  have hball : ∀ s ∈ ball t (t / 2), t / 2 < s ∧ s ≤ 2 * t := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hΔ : Continuous (Δ (heatKernel t : E → ℝ)) := by
    rw [show Δ (heatKernel t : E → ℝ) = fun y => (‖y‖ ^ 2 / (4 * t ^ 2) -
      finrank ℝ E / (2 * t)) * heatKernel t y from funext (laplacian_heatKernel t)]
    exact (((continuous_norm.pow 2).div_const _).sub continuous_const).mul
      (contDiff_heatKernel t (k := 0)).continuous
  rw [laplacian_heatKernel_convolution ht hg hM x]
  simp only [convolution_def]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos ht))
    (F' := fun s y => lsmul ℝ ℝ (Δ (heatKernel s : E → ℝ) y) (g (x - y)))
    (bound := fun y => B * heatKernel (2 * (2 * t)) y * M)
    (Filter.Eventually.of_forall fun s => (contDiff_heatKernel s (k := 0)).continuous
      |>.aestronglyMeasurable.convolution_integrand_snd (lsmul ℝ ℝ) hg x)
    (convolutionExists_of_integrable_of_ae_norm_le _ (integrable_heatKernel ht) hg hM x)
    (hΔ.aestronglyMeasurable.convolution_integrand_snd (lsmul ℝ ℝ) hg x) ?_
    (((integrable_heatKernel (by positivity)).const_mul B).mul_const M) ?_).2
  · filter_upwards [hg'] with y hy s hs
    rw [lsmul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hB s (hball s hs).1 (hball s hs).2 y) hy (norm_nonneg _)
      (mul_nonneg hB₀ (heatKernel_pos (by positivity) y).le)
  · refine Filter.Eventually.of_forall fun y s hs => ?_
    simpa only [lsmul_apply] using
      (hasDerivAt_heatKernel (by linarith [(hball s hs).1]) y).smul_const (g (x - y))
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelHeatequation
section ImportedTaucetiAnalysisCalculusParametricintegralBasic
section
noncomputable section
open MeasureTheory
open scoped ContDiff Interval
universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace TauCeti
section IteratedFDeriv
variable [CompleteSpace F] {μ : Measure ℝ} {a b : ℝ} {u : ℝ → E → F}
theorem hasFDerivAt_intervalIntegral_iteratedFDeriv {m : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ (m + 1) (u s))
    (hmeas₀ : ∀ x,
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ m (u s) x) (μ.restrict (Ι a b)))
    (hmeas : ∀ x,
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x) (μ.restrict (Ι a b)))
    {bound₀ bound : ℝ → ℝ} (hb₀ : IntervalIntegrable bound₀ μ a b)
    (hb : IntervalIntegrable bound μ a b)
    (hub₀ : ∀ᵐ s ∂μ.restrict (Ι a b), ∀ x, ‖iteratedFDeriv ℝ m (u s) x‖ ≤ bound₀ s)
    (hub : ∀ᵐ s ∂μ.restrict (Ι a b), ∀ x, ‖iteratedFDeriv ℝ (m + 1) (u s) x‖ ≤ bound s)
    (x : E) :
    HasFDerivAt (fun x ↦ ∫ s in a..b, iteratedFDeriv ℝ m (u s) x ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        (∫ s in a..b, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ)) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
  have hcomm : e (∫ s in a..b, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ) =
      ∫ s in a..b, e (iteratedFDeriv ℝ (m + 1) (u s) x) ∂μ := by
    have := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := μ) (a := a) (b := b)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
      e.toLinearIsometry fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x
    exact this.symm
  rw [ae_restrict_iff' measurableSet_uIoc] at hu hub
  rw [hcomm]
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun y s ↦ e (iteratedFDeriv ℝ (m + 1) (u s) y)) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas₀) (hb₀.mono_fun' (hmeas₀ x) (hub₀.mono fun s hs ↦ hs x))
    (e.continuous.comp_aestronglyMeasurable (hmeas x)) ?_ hb ?_
  · filter_upwards [hub] with s hs hsI y _
    rw [LinearIsometryEquiv.norm_map]
    exact hs hsI y
  · filter_upwards [hu] with s hs hsI y _
    exact ((hs hsI).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
      y).hasFDerivAt
omit [CompleteSpace F] in
theorem continuous_intervalIntegral_iteratedFDeriv {k : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ k (u s))
    (hmeas : ∀ x,
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) (μ.restrict (Ι a b)))
    {bound : ℝ → ℝ} (hb : IntervalIntegrable bound μ a b)
    (hub : ∀ᵐ s ∂μ.restrict (Ι a b), ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound s) :
    Continuous fun x ↦ ∫ s in a..b, iteratedFDeriv ℝ k (u s) x ∂μ := by
  rw [ae_restrict_iff' measurableSet_uIoc] at hu hub
  refine intervalIntegral.continuous_of_dominated_interval hmeas (fun x ↦ ?_) hb ?_
  · filter_upwards [hub] with s hs hsI using hs hsI x
  · filter_upwards [hu] with s hs hsI using (hs hsI).continuous_iteratedFDeriv le_rfl
theorem iteratedFDeriv_intervalIntegral {N : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x,
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) (μ.restrict (Ι a b)))
    {bound : ℕ → ℝ → ℝ} (hb : ∀ k ≤ N, IntervalIntegrable (bound k) μ a b)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s)
    {k : ℕ} (hk : k ≤ N) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ s in a..b, u s x ∂μ) =
      fun x ↦ ∫ s in a..b, iteratedFDeriv ℝ k (u s) x ∂μ := by
  induction k with
  | zero =>
    funext x
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.intervalIntegral_comp_comm
      _).symm
  | succ k ih =>
    funext x
    have hu' : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ (k + 1) (u s) :=
      hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (by omega),
      (hasFDerivAt_intervalIntegral_iteratedFDeriv hu' (hmeas k (by omega)) (hmeas (k + 1) hk)
        (hb k (by omega)) (hb (k + 1) hk) (hub k (by omega)) (hub (k + 1) hk) x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]
theorem contDiff_intervalIntegral {N : ℕ}
    (hu : ∀ᵐ s ∂μ.restrict (Ι a b), ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x,
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) (μ.restrict (Ι a b)))
    {bound : ℕ → ℝ → ℝ} (hb : ∀ k ≤ N, IntervalIntegrable (bound k) μ a b)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ.restrict (Ι a b), ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s) :
    ContDiff ℝ N fun x ↦ ∫ s in a..b, u s x ∂μ := by
  refine contDiff_iff_continuous_differentiable.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : k ≤ N := by exact_mod_cast hk
    rw [iteratedFDeriv_intervalIntegral hu hmeas hb hub hk']
    exact continuous_intervalIntegral_iteratedFDeriv
      (hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk')) (hmeas k hk') (hb k hk') (hub k hk')
  · have hk' : k + 1 ≤ N := by exact_mod_cast Order.add_one_le_of_lt hk
    rw [iteratedFDeriv_intervalIntegral hu hmeas hb hub (by omega)]
    exact fun x ↦ (hasFDerivAt_intervalIntegral_iteratedFDeriv
      (hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk')) (hmeas k (by omega))
      (hmeas (k + 1) hk') (hb k (by omega)) (hb (k + 1) hk') (hub k (by omega)) (hub (k + 1) hk')
      x).differentiableAt
end IteratedFDeriv
end TauCeti
end
end
end ImportedTaucetiAnalysisCalculusParametricintegralBasic
section ImportedTaucetiAnalysisSpecialfunctionsIntegralsBasic
section
open scoped Nat
namespace TauCeti
theorem intervalIntegrable_sub_const_rpow {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun x => (x - c) ^ r) MeasureTheory.volume a b := by
  simpa using
    (intervalIntegral.intervalIntegrable_rpow' hr (a := a - c) (b := b - c)).comp_sub_right c
theorem integral_sub_const_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    ∫ x in a..b, (x - a) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ r), sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]
theorem intervalIntegrable_sub_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x => (b - x) ^ r) MeasureTheory.volume a b := by
  simpa using (intervalIntegral.intervalIntegrable_rpow' hr (a := b - a) (b := 0)).comp_sub_left b
theorem integral_sub_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    ∫ x in a..b, (b - x) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ r), sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]
open MeasureTheory Set in
theorem integral_sub_rpow_le_of_lt_neg_one {r a b c : ℝ} (hr : r < -1) (hc : 0 < c) :
    ∫ x in a..b - c, (b - x) ^ r ≤ c ^ (r + 1) / -(r + 1) := by
  have hr₁ : 0 < -(r + 1) := by linarith
  rcases lt_or_ge 0 (b - a) with hba | hba
  · have hval : ∫ x in a..b - c, (b - x) ^ r = (c ^ (r + 1) - (b - a) ^ (r + 1)) / -(r + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ r), sub_sub_cancel,
        integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hc hba⟩),
        div_neg, ← neg_div, neg_sub]
    rw [hval]
    gcongr
    exact sub_le_self _ (Real.rpow_nonneg hba.le _)
  ·
    have hnot : ¬ IntervalIntegrable (fun x => (b - x) ^ r) volume a (b - c) := by
      intro h
      have h1 := (h.comp_sub_left b)
      simp only [sub_sub_cancel] at h1
      have h2 : IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 c :=
        h1.mono_set (by
          rw [uIcc_of_le hc.le, uIcc_of_le (hba.trans hc.le)]
          exact Icc_subset_Icc hba le_rfl)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le,
        intervalIntegral.integrableOn_Ioo_rpow_iff hc] at h2
      linarith
    rw [intervalIntegral.integral_undef hnot]
    positivity
open MeasureTheory Real Set in
open scoped Interval in
theorem norm_integral_le_of_ae_norm_le_mul_sub_rpow {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ → G} {A h t' α : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (hht : h < t')
    (hα : α < 2) (hg : ∀ᵐ s, s ∈ Ioc 0 (t' - h) → ‖g s‖ ≤ A * h * (t' - s) ^ ((α - 4) / 2)) :
    ‖∫ s in 0..t' - h, g s‖ ≤ 2 / (2 - α) * A * h ^ (α / 2) := by
  have hcont : ContinuousOn (fun s => (t' - s) ^ ((α - 4) / 2)) [[0, t' - h]] :=
    fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      have hst : s < t' := by linarith [hs.2]
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (sub_pos.2 hst).ne')).continuousWithinAt
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hg
    (hcont.intervalIntegrable.const_mul (A * h))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hpow : h * h ^ ((α - 4) / 2 + 1) = h ^ (α / 2) := by
    rw [mul_comm, ← rpow_add_one hh.ne']
    congr 1
    ring
  calc A * h * ∫ s in 0..t' - h, (t' - s) ^ ((α - 4) / 2)
      ≤ A * h * (h ^ ((α - 4) / 2 + 1) / -((α - 4) / 2 + 1)) := by
        gcongr
        exact integral_sub_rpow_le_of_lt_neg_one (by linarith) hh
    _ = 2 / (2 - α) * A * h ^ (α / 2) := by
        rw [← hpow, show -((α - 4) / 2 + 1) = (2 - α) / 2 by ring]
        field_simp
end TauCeti
end
end ImportedTaucetiAnalysisSpecialfunctionsIntegralsBasic
section ImportedTaucetiMeasuretheoryIntegralIntervalintegralPowerbounds
section
namespace TauCeti
namespace intervalIntegral
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_integral_le_of_norm_le_mul_sub_rpow_right {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (s - a) ^ u) :
    ‖∫ s in a..b, f s‖ ≤ K * ((b - a) ^ (u + 1) / (u + 1)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    ((ae_restrict_iff' measurableSet_Ioc).mp hbound)
    ((TauCeti.intervalIntegrable_sub_const_rpow hu a a b).const_mul K)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_const_rpow hu]
theorem norm_integral_le_of_norm_le_mul_sub_rpow_left {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (b - s) ^ u) :
    ‖∫ s in a..b, f s‖ ≤ K * ((b - a) ^ (u + 1) / (u + 1)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    ((ae_restrict_iff' measurableSet_Ioc).mp hbound)
    ((TauCeti.intervalIntegrable_sub_rpow hu a b).const_mul K)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hu]
end intervalIntegral
open MeasureTheory Set Real
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_intervalIntegral_le_of_rpow_bounds {f : ℝ → F} {a b A B d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (ht : 0 ≤ t)
    (hnear : ∀ᵐ r ∂volume.restrict (Ioo 0 t), ‖f r‖ ≤ A * r ^ (a - 1))
    (hfar : ∀ᵐ r ∂volume.restrict (Ioo 0 t), ‖f r‖ ≤ B * r ^ (-b - 1)) :
    ‖∫ r in 0..t, f r‖ ≤ A / a * d ^ a + B / b * d ^ (-b) := by
  by_cases hf : IntervalIntegrable f volume 0 t
  swap
  · rw [intervalIntegral.integral_undef hf, norm_zero]
    positivity
  have hnear' : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → ‖f r‖ ≤ A * r ^ (a - 1) := by
    rwa [restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc] at hnear
  have hfar' : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → ‖f r‖ ≤ B * r ^ (-b - 1) := by
    rwa [restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc] at hfar
  have hsmall {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖∫ r in 0..s, f r‖ ≤ A / a * s ^ a := by
    have hr : -1 < a - 1 := by linarith
    have hsub : Ioc 0 s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst
    have h := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right (f := f)
      (a := 0) (b := s) (K := A) hr hs
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (hnear'.mono fun r hr hrs => by simpa using hr (hsub hrs)))
    calc ‖∫ r in 0..s, f r‖ ≤ A * ((s - 0) ^ (a - 1 + 1) / (a - 1 + 1)) := h
      _ = A / a * s ^ a := by
        rw [sub_zero, sub_add_cancel]
        ring
  by_cases htd : t ≤ d
  · exact (hsmall ht le_rfl).trans <| le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (rpow_le_rpow ht htd ha.le) (div_nonneg hA ha.le))
      (by positivity)
  · have hdt : d ≤ t := (lt_of_not_ge htd).le
    have hp : ∀ r ∈ uIcc d t, r ≠ (0 : ℝ) := by
      intro r hr
      rw [uIcc_of_le hdt] at hr
      exact (hd.trans_le hr.1).ne'
    have htail : ‖∫ r in d..t, f r‖ ≤ B / b * d ^ (-b) := by
      calc
        ‖∫ r in d..t, f r‖ ≤ ∫ r in d..t, B * r ^ (-b - 1) :=
          intervalIntegral.norm_integral_le_of_norm_le hdt
            (hfar'.mono fun r hr hrs => hr ⟨hd.trans hrs.1, hrs.2⟩)
            (((continuousOn_id.rpow_const (fun r hr => Or.inl (hp r hr))).intervalIntegrable)
              |>.const_mul B)
        _ = B / b * (d ^ (-b) - t ^ (-b)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inr ⟨by linarith, fun h => hp 0 h rfl⟩)]
          simp only [sub_add_cancel]
          field_simp
          ring
        _ ≤ B / b * d ^ (-b) := by
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg ht _))
            (div_nonneg hB hb.le)
    have hfd : IntervalIntegrable f volume 0 d := hf.mono_set (by
      rw [uIcc_of_le hd.le, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hdt)
    have hft : IntervalIntegrable f volume d t := hf.mono_set (by
      rw [uIcc_of_le hdt, uIcc_of_le ht]
      exact Icc_subset_Icc hd.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hfd hft]
    exact (norm_add_le _ _).trans (add_le_add (hsmall hd.le hdt) htail)
private theorem nonneg_of_ae_norm_le_mul {F : Type*} [NormedAddCommGroup F] {Φ : ℝ → F}
    {w : ℝ → ℝ} {t C : ℝ} (ht : 0 < t) (hw : ∀ s ∈ Ioo 0 t, 0 < w s)
    (h : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ C * w s) : 0 ≤ C := by
  have h' : ∀ᵐ _ ∂volume.restrict (Ioo 0 t), 0 ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with s hs hs'
    exact (mul_nonneg_iff_of_pos_right (hw s hs')).1 ((norm_nonneg _).trans (hs ⟨hs'.1, hs'.2.le⟩))
  have : (ae (volume.restrict (Ioo 0 t))).NeBot :=
    ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [ht]))
  exact h'.exists.elim fun _ h => h
open scoped Interval in
theorem norm_integral_le_of_ae_norm_le_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : ℝ → F} {α δ t A B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t)
    (hδ : 0 < δ)
    (hΦA : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ A * (t - s) ^ ((α - 2) / 2))
    (hΦB : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ B * (t - s) ^ ((α - 3) / 2) * δ) :
    ‖∫ s in 0..t, Φ s‖ ≤ (2 / α * A + 2 / (1 - α) * B) * δ ^ α := by
  have hA : 0 ≤ A := nonneg_of_ae_norm_le_mul (Φ := Φ) (w := fun s => (t - s) ^ ((α - 2) / 2)) ht
    (fun _ hs => rpow_pos_of_pos (sub_pos.2 hs.2) _) hΦA
  have hB : 0 ≤ B := by
    refine (mul_nonneg_iff_of_pos_right hδ).1 (nonneg_of_ae_norm_le_mul (Φ := Φ)
      (w := fun s => (t - s) ^ ((α - 3) / 2)) (C := B * δ) ht
      (fun _ hs => rpow_pos_of_pos (sub_pos.2 hs.2) _) ?_)
    filter_upwards [hΦB] with s h hs
    exact (h hs).trans_eq (by ring)
  have hrev : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      ‖Φ (t - r)‖ ≤ A * r ^ (α / 2 - 1) ∧
        ‖Φ (t - r)‖ ≤ (B * δ) * r ^ (-((1 - α) / 2) - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae
      (hΦA.and hΦB)] with r hr hrI
    have hmem : t - r ∈ Ioc 0 t := ⟨by linarith [hrI.2], by linarith [hrI.1]⟩
    have hnear := hr.1 hmem
    have hfar := hr.2 hmem
    rw [sub_sub_cancel] at hnear hfar
    constructor
    · have hexp : (α - 2) / 2 = α / 2 - 1 := by ring
      simpa only [hexp] using hnear
    · have hexp : (α - 3) / 2 = -((1 - α) / 2) - 1 := by ring
      rw [hexp] at hfar
      exact hfar.trans_eq (by ring)
  have hi := norm_intervalIntegral_le_of_rpow_bounds (by linarith : 0 < α / 2)
    (by linarith : 0 < (1 - α) / 2) hA (mul_nonneg hB hδ.le)
    (sq_pos_of_pos hδ) ht.le
    (hrev.mono fun _ h => h.1) (hrev.mono fun _ h => h.2)
  have heq : (∫ r in 0..t, Φ (t - r)) = ∫ s in 0..t, Φ s := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  rw [heq] at hi
  have hsq : (δ ^ 2) ^ (α / 2) = δ ^ α := by
    rw [← rpow_natCast_mul hδ.le]
    congr 1
    push_cast
    ring
  have hpow : (δ ^ 2) ^ (-((1 - α) / 2)) * δ = δ ^ α := by
    rw [← rpow_natCast_mul hδ.le, ← rpow_add_one hδ.ne']
    congr 1
    push_cast
    ring
  refine hi.trans_eq ?_
  rw [hsq]
  calc
    _ = 2 / α * A * δ ^ α + 2 / (1 - α) * B *
        ((δ ^ 2) ^ (-((1 - α) / 2)) * δ) := by field_simp
    _ = (2 / α * A + 2 / (1 - α) * B) * δ ^ α := by rw [hpow]; ring
open scoped Interval in
theorem norm_intervalIntegral_sub_le_of_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g₁ g₂ : ℝ → V} {c β t t' D : ℝ} (hc : 0 ≤ c) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hs₀ : 0 ≤ 2 * t' - t) (htt' : t' ≤ t) (hg₁ : IntervalIntegrable g₁ volume 0 t)
    (hg₂ : IntervalIntegrable g₂ volume 0 t')
    (hfar : ‖∫ s in 0..2 * t' - t, (g₁ s - g₂ s)‖ ≤ D)
    (h₁ : ‖∫ s in (2 * t' - t)..t, g₁ s‖ ≤ c * (2 * (t - t')) ^ β)
    (h₂ : ‖∫ s in (2 * t' - t)..t', g₂ s‖ ≤ c * (t - t') ^ β) :
    ‖(∫ s in 0..t, g₁ s) - ∫ s in 0..t', g₂ s‖ ≤ D + 3 * c * (t - t') ^ β := by
  have hmem {τ : ℝ} (hτ : 2 * t' - t ≤ τ) : 2 * t' - t ∈ [[0, τ]] := by
    rw [uIcc_of_le (hs₀.trans hτ)]
    exact ⟨hs₀, hτ⟩
  have hsplit {τ : ℝ} {g : ℝ → V} (hg : IntervalIntegrable g volume 0 τ) (hτ : 2 * t' - t ≤ τ) :
      ∫ s in 0..τ, g s = (∫ s in 0..2 * t' - t, g s) + ∫ s in (2 * t' - t)..τ, g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem hτ)))
      (hg.mono_set (uIcc_subset_uIcc (hmem hτ) right_mem_uIcc))).symm
  have hg₁' := hg₁.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem (by linarith)))
  have hg₂' := hg₂.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem (by linarith)))
  rw [hsplit hg₁ (by linarith), hsplit hg₂ (by linarith),
    show ∀ a b c d : V, a + b - (c + d) = (a - c) + b - d from fun a b c d => by abel,
    ← intervalIntegral.integral_sub hg₁' hg₂']
  have h₃ : (2 * (t - t')) ^ β ≤ 2 * (t - t') ^ β :=
    rpow_le_two_mul_rpow_of_le_two_mul (by linarith) (by linarith) hβ₀ hβ₁
  calc ‖(∫ s in 0..2 * t' - t, (g₁ s - g₂ s)) + (∫ s in (2 * t' - t)..t, g₁ s) -
        ∫ s in (2 * t' - t)..t', g₂ s‖
      ≤ ‖∫ s in 0..2 * t' - t, (g₁ s - g₂ s)‖ + ‖∫ s in (2 * t' - t)..t, g₁ s‖ +
          ‖∫ s in (2 * t' - t)..t', g₂ s‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ D + c * (2 * (t - t') ^ β) + c * (t - t') ^ β := by gcongr; exact h₁.trans (by gcongr)
    _ = D + 3 * c * (t - t') ^ β := by ring
end TauCeti
end
end ImportedTaucetiMeasuretheoryIntegralIntervalintegralPowerbounds
section ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialBasic
section
noncomputable section
namespace TauCeti
open ContinuousLinearMap MeasureTheory Module Real Set
open scoped Convolution ContDiff NNReal Interval
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
section Duhamel
variable {f : ℝ → E → F} {M t : ℝ}
def heatDuhamelPotential (f : ℝ → E → F) (t : ℝ) (x : E) : F :=
  ∫ s in 0..t, (heatKernel (t - s) ⋆ f s) x
theorem heatDuhamelPotential_def (f : ℝ → E → F) (t : ℝ) (x : E) :
    heatDuhamelPotential f t x = ∫ s in 0..t, (heatKernel (t - s) ⋆ f s) x :=
  (rfl)
theorem heatDuhamelPotential_smul (c : ℝ) (f : ℝ → E → F) (t : ℝ) (x : E) :
    heatDuhamelPotential (c • f) t x = c • heatDuhamelPotential f t x := by
  simp only [heatDuhamelPotential_def, Pi.smul_apply, convolution_smul]
  exact intervalIntegral.integral_smul c _
@[simp]
theorem heatDuhamelPotential_zero (f : ℝ → E → F) : heatDuhamelPotential f 0 = 0 := by
  funext x
  simp [heatDuhamelPotential_def]
@[simp]
theorem heatDuhamelPotential_const [CompleteSpace F] (c : F) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatDuhamelPotential (fun _ _ => c) t x = t • c := by
  rw [heatDuhamelPotential_def]
  calc (∫ s in 0..t, (heatKernel (t - s) ⋆ fun _ : E => c) x) = ∫ _ in 0..t, c := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply]
        rw [integral_smul_const, integral_heatKernel (sub_pos.2 hs.2), one_smul]
    _ = t • c := by simp
private theorem heatDuhamelPotential_eq_fun (f : ℝ → E → F) (t : ℝ) :
    heatDuhamelPotential f t = fun x => ∫ s in 0..t, (heatKernel (t - s) ⋆ f s) x :=
  funext (heatDuhamelPotential_def f t)
theorem heatDuhamelPotential_eq_zero_of_not_completeSpace (hF : ¬ CompleteSpace F)
    (f : ℝ → E → F) (t : ℝ) : heatDuhamelPotential f t = 0 := by
  funext x
  simp [heatDuhamelPotential_def, convolution_eq_zero_of_not_completeSpace hF]
omit [NormedSpace ℝ F] in
private theorem ae_mem_Ioo_and_ae_norm_le (ht : 0 ≤ t)
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) :
    ∀ᵐ s ∂volume.restrict (Ι 0 t), s ∈ Ioo 0 t ∧ ∀ᵐ y, ‖f s y‖ ≤ M := by
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hfM] with s hs hsM using ⟨hs, hsM⟩
theorem norm_heatDuhamelPotential_le (ht : 0 ≤ t)
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (x : E) :
    ‖heatDuhamelPotential f t x‖ ≤ M * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hae := ae_mem_Ioo_and_ae_norm_le ht.le hfM
  rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc] at hae
  rw [heatDuhamelPotential_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => M) ht.le ?_
    intervalIntegrable_const).trans_eq (by simp [mul_comm])
  filter_upwards [hae] with s hs hsI
  exact norm_heatKernel_convolution_le (sub_pos.2 (hs hsI).1.2) (hs hsI).2 x
theorem exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution
    (hf : StronglyMeasurable (Function.uncurry f)) (m : ℕ) (x : E) :
    ∃ Φ : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F, StronglyMeasurable Φ ∧
      ∀ s τ (B : ℝ), 0 < τ → (∀ᵐ y, ‖f s y‖ ≤ B) →
        Φ (s, τ) = iteratedFDeriv ℝ m (heatKernel τ ⋆ f s) x := by
  set Ψ : (ℝ × ℝ) × E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F := fun p =>
    (p.1.2 ^ (-(finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (p.1.2 ^ (-1 / 2 : ℝ) • p.2)).smulRight
        (f p.1.1 (x - p.2))
  have hΨ : StronglyMeasurable Ψ := by
    have h₁ : Measurable fun p : (ℝ × ℝ) × E => p.1.2 ^ (-(finrank ℝ E + m : ℝ) / 2) := by
      fun_prop
    have h₂ : Measurable fun p : (ℝ × ℝ) × E => p.1.2 ^ (-1 / 2 : ℝ) • p.2 := by fun_prop
    have h₃ : StronglyMeasurable fun p : (ℝ × ℝ) × E => f p.1.1 (x - p.2) :=
      hf.comp_measurable (g := fun p : (ℝ × ℝ) × E => (p.1.1, x - p.2)) (by fun_prop)
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F).continuous₂
      |>.comp_stronglyMeasurable ((h₁.stronglyMeasurable.smul
        (((contDiff_heatKernel 1).continuous_iteratedFDeriv le_top).comp_stronglyMeasurable
          h₂.stronglyMeasurable)).prodMk h₃)
  refine ⟨fun q => ∫ z, Ψ (q, z), hΨ.integral_prod_right', fun s τ B hτ hB => ?_⟩
  rw [iteratedFDeriv_heatKernel_convolution (g := f s) hτ
    (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable hB m x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Ψ, iteratedFDeriv_heatKernel_eq_rpow_smul hτ.le]
private theorem aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (ht : 0 < t) (m : ℕ) (x : E) :
    AEStronglyMeasurable (fun s => iteratedFDeriv ℝ m (heatKernel (t - s) ⋆ f s) x)
      (volume.restrict (Ι 0 t)) := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution hf m x
  refine (hΦ.comp_measurable (by fun_prop : Measurable fun s : ℝ => (s, t - s))
    ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM] with s hs
  exact hΦeq s (t - s) M (sub_pos.2 hs.1.2) hs.2
private theorem ae_contDiff_heatKernel_convolution
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) (N : ℕ) :
    ∀ᵐ s ∂volume.restrict (Ι 0 t), ContDiff ℝ N (heatKernel (t - s) ⋆ f s) := by
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM] with s hs
  exact (contDiff_heatKernel_convolution (sub_pos.2 hs.1.2) hs.2).of_le (by exact_mod_cast le_top)
private theorem ae_norm_iteratedFDeriv_heatKernel_convolution_le_zero
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) :
    ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x,
      ‖iteratedFDeriv ℝ 0 (heatKernel (t - s) ⋆ f s) x‖ ≤ M := by
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM] with s hs x
  rw [norm_iteratedFDeriv_zero]
  exact norm_heatKernel_convolution_le (sub_pos.2 hs.1.2) hs.2 x
private theorem exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le_one :
    ∃ C, ∀ {f : ℝ → E → F} {M t : ℝ}, (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) → 0 < t →
      ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x,
        ‖iteratedFDeriv ℝ 1 (heatKernel (t - s) ⋆ f s) x‖ ≤ C * M * (t - s) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  refine ⟨C, fun {f M t} hfM ht => ?_⟩
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM] with s hs x
  have hts : 0 < t - s := sub_pos.2 hs.1.2
  refine (norm_iteratedFDeriv_heatKernel_convolution_le hts hs.2 1 x).trans ?_
  obtain ⟨y, hy⟩ := hs.2.exists
  have hM : 0 ≤ M := (norm_nonneg _).trans hy
  have := mul_le_mul_of_nonneg_right (hC (t - s) hts) hM
  simp only [Nat.cast_one] at this
  linarith
private theorem exists_bounds_one
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) :
    ∃ bound : ℕ → ℝ → ℝ, (∀ k ≤ 1, IntervalIntegrable (bound k) volume 0 t) ∧
      ∀ k ≤ 1, ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x,
        ‖iteratedFDeriv ℝ k (heatKernel (t - s) ⋆ f s) x‖ ≤ bound k s := by
  obtain ⟨C, hC⟩ := exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le_one (E := E) (F := F)
  refine ⟨fun k s => if k = 0 then M else C * M * (t - s) ^ (-1 / 2 : ℝ), fun k hk => ?_,
    fun k hk => ?_⟩ <;> interval_cases k
  · simp
  · simpa using (intervalIntegrable_sub_rpow (by norm_num) 0 t).const_mul (C * M)
  · simpa using ae_norm_iteratedFDeriv_heatKernel_convolution_le_zero hfM ht
  · simpa using hC hfM ht
theorem intervalIntegrable_heatKernel_convolution (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) (x : E) :
    IntervalIntegrable (fun s => (heatKernel (t - s) ⋆ f s) x) volume 0 t := by
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using
      (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht 0 x)
  · filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM] with s hs
    exact norm_heatKernel_convolution_le (sub_pos.2 hs.1.2) hs.2 x
theorem heatDuhamelPotential_add {g : ℝ → E → F} {N : ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hg : StronglyMeasurable (Function.uncurry g))
    (hgN : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖g s y‖ ≤ N)
    (ht : 0 ≤ t) (x : E) :
    heatDuhamelPotential (f + g) t x =
      heatDuhamelPotential f t x + heatDuhamelPotential g t x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [heatDuhamelPotential_def, heatDuhamelPotential_def, heatDuhamelPotential_def,
    ← intervalIntegral.integral_add (intervalIntegrable_heatKernel_convolution hf hfM ht x)
      (intervalIntegrable_heatKernel_convolution hg hgN ht x)]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM,
    ae_mem_Ioo_and_ae_norm_le ht.le hgN] with s hs hs'
  exact (convolutionExists_of_integrable_of_ae_norm_le _
    (integrable_heatKernel (sub_pos.2 hs.1.2))
    (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable hs.2 x).distrib_add
      (convolutionExists_of_integrable_of_ae_norm_le _
        (integrable_heatKernel (sub_pos.2 hs'.1.2))
        (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable hs'.2 x)
private theorem exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le {α : ℝ≥0} {m : ℕ}
    (hm : m ≠ 0) :
    ∃ C ≥ 0, ∀ {f : ℝ → E → F} {M t : ℝ} {H : ℝ≥0},
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → 0 < t →
      ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x,
        ‖iteratedFDeriv ℝ m (heatKernel (t - s) ⋆ f s) x‖ ≤
          C * H * (t - s) ^ (((α : ℝ) - m) / 2) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m α.coe_nonneg
  refine ⟨C, hC₀.le, fun {f M t H} hfM hH ht => ?_⟩
  have hH' : ∀ᵐ s ∂volume.restrict (Ι 0 t), HolderWith H α (f s) := by
    rwa [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_mem_Ioo_and_ae_norm_le ht.le hfM, hH'] with s hs hsH x
  have hts : 0 < t - s := sub_pos.2 hs.1.2
  refine (norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith hts
    hs.2 hsH hm x).trans ?_
  have := mul_le_mul_of_nonneg_left (hC (t - s) hts) H.coe_nonneg
  linarith
private theorem exists_bounds_two
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) {H α : ℝ≥0}
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α) (ht : 0 < t) :
    ∃ bound : ℕ → ℝ → ℝ, (∀ k ≤ 2, IntervalIntegrable (bound k) volume 0 t) ∧
      ∀ k ≤ 2, ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x,
        ‖iteratedFDeriv ℝ k (heatKernel (t - s) ⋆ f s) x‖ ≤ bound k s := by
  obtain ⟨C₁, hC₁⟩ := exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le_one (E := E) (F := F)
  obtain ⟨C₂, -, hC₂⟩ :=
    exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le (E := E) (F := F) (α := α)
      two_ne_zero
  simp only [Nat.cast_ofNat] at hC₂
  refine ⟨fun k s => if k = 0 then M else if k = 1 then C₁ * M * (t - s) ^ (-1 / 2 : ℝ)
    else C₂ * H * (t - s) ^ (((α : ℝ) - 2) / 2), fun k hk => ?_, fun k hk => ?_⟩ <;>
    interval_cases k
  · simp
  · simpa using (intervalIntegrable_sub_rpow (by norm_num) 0 t).const_mul (C₁ * M)
  · have hα' : (0 : ℝ) < α := hα
    simpa using (intervalIntegrable_sub_rpow (by linarith) 0 t).const_mul (C₂ * H)
  · simpa using ae_norm_iteratedFDeriv_heatKernel_convolution_le_zero hfM ht
  · simpa using hC₁ hfM ht
  · simpa using hC₂ hfM hH ht
theorem intervalIntegrable_iteratedFDeriv_heatKernel_convolution_of_holderWith
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    {H α : ℝ≥0} (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α)
    (ht : 0 < t) {k : ℕ} (hk : k ≤ 2) (x : E) :
    IntervalIntegrable (fun s => iteratedFDeriv ℝ k (heatKernel (t - s) ⋆ f s) x) volume 0 t := by
  by_cases hF : CompleteSpace F
  swap
  · simp [convolution_eq_zero_of_not_completeSpace hF]
  obtain ⟨bound, hb, hub⟩ := exists_bounds_two hfM hH hα ht
  exact (hb k hk).mono_fun'
    (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht k x)
    ((hub k hk).mono fun s hs => hs x)
theorem iteratedFDeriv_heatDuhamelPotential (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) {k : ℕ} (hk : k ≤ 1) :
    iteratedFDeriv ℝ k (heatDuhamelPotential f t) =
      fun x => ∫ s in 0..t, iteratedFDeriv ℝ k (heatKernel (t - s) ⋆ f s) x := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
    funext x
    simp [convolution_eq_zero_of_not_completeSpace hF]
  obtain ⟨bound, hb, hub⟩ := exists_bounds_one hfM ht
  rw [heatDuhamelPotential_eq_fun]
  exact iteratedFDeriv_intervalIntegral (ae_contDiff_heatKernel_convolution hfM ht 1)
    (fun k _ => aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht k) hb hub hk
theorem contDiff_heatDuhamelPotential (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) (ht : 0 < t) :
    ContDiff ℝ 1 (heatDuhamelPotential f t) := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
    exact contDiff_const
  obtain ⟨bound, hb, hub⟩ := exists_bounds_one hfM ht
  rw [heatDuhamelPotential_eq_fun]
  exact contDiff_intervalIntegral (ae_contDiff_heatKernel_convolution hfM ht 1)
    (fun k _ => aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht k) hb hub
theorem iteratedFDeriv_heatDuhamelPotential_of_holderWith
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    {H α : ℝ≥0} (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α)
    (ht : 0 < t) {k : ℕ} (hk : k ≤ 2) :
    iteratedFDeriv ℝ k (heatDuhamelPotential f t) =
      fun x => ∫ s in 0..t, iteratedFDeriv ℝ k (heatKernel (t - s) ⋆ f s) x := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
    funext x
    simp [convolution_eq_zero_of_not_completeSpace hF]
  obtain ⟨bound, hb, hub⟩ := exists_bounds_two hfM hH hα ht
  rw [heatDuhamelPotential_eq_fun]
  exact iteratedFDeriv_intervalIntegral (ae_contDiff_heatKernel_convolution hfM ht 2)
    (fun k _ => aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht k) hb hub hk
theorem contDiff_heatDuhamelPotential_of_holderWith
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    {H α : ℝ≥0} (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α)
    (ht : 0 < t) :
    ContDiff ℝ 2 (heatDuhamelPotential f t) := by
  by_cases hF : CompleteSpace F
  swap
  · rw [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
    exact contDiff_const
  obtain ⟨bound, hb, hub⟩ := exists_bounds_two hfM hH hα ht
  rw [heatDuhamelPotential_eq_fun]
  exact contDiff_intervalIntegral (ae_contDiff_heatKernel_convolution hfM ht 2)
    (fun k _ => aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hf hfM ht k) hb hub
theorem exists_norm_fderiv_heatDuhamelPotential_le :
    ∃ C, ∀ {f : ℝ → E → F} {M t : ℝ}, StronglyMeasurable (Function.uncurry f) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) → 0 < t → ∀ x,
        ‖fderiv ℝ (heatDuhamelPotential f t) x‖ ≤ C * M * √t := by
  obtain ⟨C, hC⟩ := exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le_one (E := E) (F := F)
  refine ⟨2 * C, fun {f M t} hf hfM ht x => ?_⟩
  have hae := hC hfM ht
  rw [uIoc_of_le ht.le] at hae
  rw [← norm_iteratedFDeriv_one, iteratedFDeriv_heatDuhamelPotential hf hfM ht le_rfl]
  refine (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left (K := C * M)
    (by norm_num) ht.le (hae.mono fun s hs => hs x)).trans_eq ?_
  rw [sqrt_eq_rpow]
  norm_num
  ring
private theorem exists_norm_integral_iteratedFDeriv_two_heatKernel_convolution_le {α : ℝ≥0}
    (hα : 0 < α) :
    ∃ C ≥ 0, ∀ {f : ℝ → E → F} {M t : ℝ} {H : ℝ≥0},
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → ∀ a, 0 ≤ a → a ≤ t → ∀ x,
        ‖∫ s in a..t, iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s) x‖ ≤
          C * H * (t - a) ^ ((α : ℝ) / 2) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le (E := E) (F := F) (α := α)
      two_ne_zero
  simp only [Nat.cast_ofNat] at hC
  have hα' : (0 : ℝ) < α := hα
  refine ⟨2 / α * C, by positivity, fun {f M t H} hfM hH a ha hat x => ?_⟩
  rcases hat.eq_or_lt with rfl | hat
  · rw [intervalIntegral.integral_same, norm_zero]
    positivity
  have ht : 0 < t := ha.trans_lt hat
  have hae := hC hfM hH ht
  rw [uIoc_of_le ht.le] at hae
  refine (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left (K := C * H)
    (by linarith) hat.le (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha le_rfl)
      (hae.mono fun s hs => hs x))).trans_eq ?_
  have h : ((α : ℝ) - 2) / 2 + 1 = α / 2 := by ring
  rw [h]
  field_simp
theorem exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le {α : ℝ≥0} (hα : 0 < α) :
    ∃ C, ∀ {f : ℝ → E → F} {M t : ℝ} {H : ℝ≥0}, StronglyMeasurable (Function.uncurry f) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → 0 < t →
      ∀ x, ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential f t) x‖ ≤ C * H * t ^ ((α : ℝ) / 2) := by
  by_cases hF : CompleteSpace F
  swap
  · refine ⟨0, fun {f M t H} _ _ _ _ x => ?_⟩
    simp [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
  obtain ⟨C, -, hC⟩ :=
    exists_norm_integral_iteratedFDeriv_two_heatKernel_convolution_le (E := E) (F := F) hα
  refine ⟨C, fun {f M t H} hf hfM hH ht x => ?_⟩
  rw [iteratedFDeriv_heatDuhamelPotential_of_holderWith hf hfM hH hα ht le_rfl]
  simpa using hC hfM hH 0 le_rfl ht.le x
private theorem exists_ae_norm_iteratedFDeriv_two_heatKernel_convolution_sub_le {α : ℝ≥0} :
    ∃ C ≥ 0, ∀ {f : ℝ → E → F} {M t : ℝ} {H : ℝ≥0},
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → 0 < t →
      ∀ᵐ s ∂volume.restrict (Ι 0 t), ∀ x y,
        ‖iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s) x -
            iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s) y‖ ≤
          C * H * (t - s) ^ (((α : ℝ) - 3) / 2) * ‖x - y‖ := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le (E := E) (F := F) (α := α)
      (m := 3) three_ne_zero
  refine ⟨C, hC₀, fun {f M t H} hfM hH ht => ?_⟩
  filter_upwards [hC hfM hH ht, ae_contDiff_heatKernel_convolution hfM ht 3]
    with s hs hsd x y
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s)) :=
    hsd.differentiable_iteratedFDeriv (by norm_num)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => ?_)
    (mem_univ y) (mem_univ x)
  have := hs z
  rw [Nat.cast_ofNat] at this
  rwa [norm_fderiv_iteratedFDeriv]
theorem exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {f : ℝ → E → F} {M t : ℝ} {H : ℝ≥0}, StronglyMeasurable (Function.uncurry f) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → 0 < t →
      HolderWith (C * H) α (iteratedFDeriv ℝ 2 (heatDuhamelPotential f t)) := by
  by_cases hF : CompleteSpace F
  swap
  · refine ⟨0, fun {f M t H} _ _ _ _ => ?_⟩
    simp [heatDuhamelPotential_eq_zero_of_not_completeSpace hF]
  obtain ⟨C₂, hC₂₀, hC₂⟩ :=
    exists_ae_norm_iteratedFDeriv_heatKernel_convolution_le (E := E) (F := F) (α := α)
      two_ne_zero
  simp only [Nat.cast_ofNat] at hC₂
  obtain ⟨C₃, hC₃₀, hC₃⟩ :=
    exists_ae_norm_iteratedFDeriv_two_heatKernel_convolution_sub_le (E := E) (F := F) (α := α)
  have hα₀' : (0 : ℝ) < α := hα₀
  have hα₁' : (α : ℝ) < 1 := hα₁
  refine ⟨(2 / α * (2 * C₂) + 2 / (1 - α) * C₃).toNNReal, fun {f M t H} hf hfM hH ht => ?_⟩
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self, dist_self, zero_rpow hα₀'.ne']
    simp
  have hint : ∀ z, IntervalIntegrable
      (fun s => iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s) z) volume 0 t := fun z =>
    intervalIntegrable_iteratedFDeriv_heatKernel_convolution_of_holderWith hf hfM hH hα₀ ht
      le_rfl z
  have hae₂ := hC₂ hfM hH ht
  have hae₃ := hC₃ hfM hH ht
  rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc] at hae₂ hae₃
  rw [dist_eq_norm, iteratedFDeriv_heatDuhamelPotential_of_holderWith hf hfM hH hα₀ ht le_rfl,
    ← intervalIntegral.integral_sub (hint x) (hint y), dist_eq_norm]
  refine (norm_integral_le_of_ae_norm_le_rpow (A := 2 * C₂ * H) (B := C₃ * H) hα₀' hα₁' ht
    (norm_pos_iff.2 (sub_ne_zero.2 hxy)) ?_ ?_).trans_eq ?_
  · filter_upwards [hae₂] with s hs hsI
    refine (norm_sub_le _ _).trans ?_
    linarith [hs hsI x, hs hsI y]
  · filter_upwards [hae₃] with s hs hsI using hs hsI x y
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    ring
private theorem exists_ae_norm_iteratedFDeriv_two_heatKernel_convolution_sub_time_le {α : ℝ≥0} :
    ∃ C ≥ 0, ∀ {f : ℝ → E → F} {M t t' : ℝ} {H : ℝ≥0},
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → t' < t →
      ∀ᵐ s, s ∈ Ioc 0 (t' - (t - t')) → ∀ x,
        ‖iteratedFDeriv ℝ 2 (heatKernel (t - s) ⋆ f s) x -
            iteratedFDeriv ℝ 2 (heatKernel (t' - s) ⋆ f s) x‖ ≤
          C * H * (t - t') * (t' - s) ^ (((α : ℝ) - 4) / 2) := by
  obtain ⟨K, hK₀, hK⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 2 α.coe_nonneg
  refine ⟨K, hK₀.le, fun {f M t t' H} hfM hH htt' => ?_⟩
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), (∀ᵐ y, ‖f s y‖ ≤ M) ∧ HolderWith H α (f s) := by
    filter_upwards [hfM, hH] with s hsM hsH using ⟨hsM, hsH⟩
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  filter_upwards [hae] with s hs hsI x
  obtain ⟨hsM, hsH⟩ := hs ⟨hsI.1, by linarith [hsI.2]⟩
  have ha : 0 < t' - s := by linarith [hsI.2]
  refine (norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith ha (by linarith)
    hsM hsH two_ne_zero x).trans ?_
  have := mul_le_mul_of_nonneg_left
    (hK (t' - s) (t - s) ha (by linarith) (by linarith [hsI.2])) H.coe_nonneg
  have hexp : ((α : ℝ) - (2 : ℕ) - 2) / 2 = ((α : ℝ) - 4) / 2 := by
    push_cast
    ring
  rw [hexp, show t - s - (t' - s) = t - t' by ring] at this
  linarith
private theorem exists_norm_iteratedFDeriv_two_heatDuhamelPotential_sub_le {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∃ C ≥ 0, ∀ {f : ℝ → E → F} {M t t' : ℝ} {H : ℝ≥0},
      StronglyMeasurable (Function.uncurry f) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) → 0 ≤ t' → t' ≤ t → ∀ x,
        ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential f t) x -
            iteratedFDeriv ℝ 2 (heatDuhamelPotential f t') x‖ ≤
          C * H * (t - t') ^ ((α : ℝ) / 2) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ :=
    exists_norm_integral_iteratedFDeriv_two_heatKernel_convolution_le (E := E) (F := F) hα₀
  obtain ⟨K, hK₀, hK⟩ :=
    exists_ae_norm_iteratedFDeriv_two_heatKernel_convolution_sub_time_le (E := E) (F := F) (α := α)
  have hα₂' : (α : ℝ) < 2 := hα₂
  refine ⟨3 * C₁ + 2 / (2 - α) * K, by positivity,
    fun {f M t t' H} hf hfM hH ht' htt' x => ?_⟩
  rcases htt'.eq_or_lt with rfl | htt'
  · rw [sub_self, norm_zero]; positivity
  have ht : 0 < t := ht'.trans_lt htt'
  set h := t - t' with hh_def
  have hh : 0 < h := sub_pos.2 htt'
  set Φ : ℝ → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) F :=
    fun τ s => iteratedFDeriv ℝ 2 (heatKernel (τ - s) ⋆ f s) x
  have hfM' {τ : ℝ} (hτ : τ ≤ t) : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ∀ᵐ y, ‖f s y‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ) hfM
  have hH' {τ : ℝ} (hτ : τ ≤ t) : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), HolderWith H α (f s) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ) hH
  have hrep {τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
      iteratedFDeriv ℝ 2 (heatDuhamelPotential f τ) x = ∫ s in 0..τ, Φ τ s := by
    rcases hτ.eq_or_lt with rfl | hτ
    · simp [iteratedFDeriv_zero]
    exact congrFun (iteratedFDeriv_heatDuhamelPotential_of_holderWith hf (hfM' hτt) (hH' hτt)
      hα₀ hτ le_rfl) x
  have hnear {τ a : ℝ} (ha : 0 ≤ a) (haτ : a ≤ τ) (hτt : τ ≤ t) :
      ‖∫ s in a..τ, Φ τ s‖ ≤ C₁ * H * (τ - a) ^ ((α : ℝ) / 2) :=
    hC₁ (hfM' hτt) (hH' hτt) a ha haτ x
  rw [hrep (ht'.trans htt'.le) le_rfl, hrep ht' htt'.le]
  rcases le_or_gt t' h with hsmall | hbig
  ·
    have hb := norm_sub_le_three_mul_rpow_of_le_sub (x := ∫ s in 0..t, Φ t s)
      (y := ∫ s in 0..t', Φ t' s) (c := C₁ * H) (β := (α : ℝ) / 2)
      (mul_nonneg hC₁₀ H.coe_nonneg) (by positivity) (by linarith) ht' hsmall
      (by simpa using hnear le_rfl ht.le le_rfl) (by simpa using hnear le_rfl ht' htt'.le)
    have : 0 ≤ 2 / (2 - α) * K * H * h ^ ((α : ℝ) / 2) := by positivity
    linarith
  have hs₀ : 0 ≤ 2 * t' - t := by linarith
  have hint {τ : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t) : IntervalIntegrable (Φ τ) volume 0 τ :=
    intervalIntegrable_iteratedFDeriv_heatKernel_convolution_of_holderWith hf (hfM' hτt)
      (hH' hτt) hα₀ hτ le_rfl x
  have hfar : ‖∫ s in 0..2 * t' - t, (Φ t s - Φ t' s)‖ ≤
      2 / (2 - α) * K * H * h ^ ((α : ℝ) / 2) := by
    simpa only [mul_assoc, ← hh_def, show 2 * t' - t = t' - h by rw [hh_def]; ring] using
      norm_integral_le_of_ae_norm_le_mul_sub_rpow (A := K * H)
        (by positivity) hh hbig hα₂' (hK hfM hH htt' |>.mono fun s hs hsI => hs hsI x)
  have hb := norm_intervalIntegral_sub_le_of_sub_le (c := C₁ * H) (β := (α : ℝ) / 2)
    (mul_nonneg hC₁₀ H.coe_nonneg) (by positivity) (by linarith) hs₀ htt'.le (hint ht le_rfl)
    (hint (by linarith) htt'.le) hfar
    (by simpa only [show t - (2 * t' - t) = 2 * (t - t') by ring] using
      hnear hs₀ (by linarith) le_rfl)
    (by simpa only [show t' - (2 * t' - t) = t - t' by ring] using
      hnear hs₀ (by linarith) htt'.le)
  linarith
theorem exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₂ : α < 2) :
    ∃ C : ℝ≥0, ∀ {f : ℝ → E → F} {M T : ℝ} {H : ℝ≥0}, StronglyMeasurable (Function.uncurry f) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖f s y‖ ≤ M) →
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), HolderWith H α (f s)) → ∀ x,
        HolderOnWith (C * H) (α / 2)
          (fun t => iteratedFDeriv ℝ 2 (heatDuhamelPotential f t) x) (Icc 0 T) := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_sub_le (E := E) (F := F) hα₀ hα₂
  refine ⟨C.toNNReal, fun {f M T H} hf hfM hH x => ?_⟩
  have hsub {t t' : ℝ} (ht' : 0 ≤ t') (htt' : t' ≤ t) (htT : t ≤ T) :
      ‖iteratedFDeriv ℝ 2 (heatDuhamelPotential f t) x -
          iteratedFDeriv ℝ 2 (heatDuhamelPotential f t') x‖ ≤
        C * H * dist t t' ^ ((α / 2 : ℝ≥0) : ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htt'), NNReal.coe_div, NNReal.coe_ofNat]
    exact hC hf (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hfM)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hH) ht' htt' x
  refine HolderOnWith.of_dist_le fun t ht t' ht' => ?_
  rw [dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ hC₀]
  rcases le_total t' t with htt' | htt'
  · exact hsub ht'.1 htt' ht.2
  · rw [norm_sub_rev, dist_comm]
    exact hsub ht.1 htt' ht'.2
end Duhamel
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialBasic
section ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialGradient
section
noncomputable section
namespace TauCeti
open MeasureTheory Module Real Set Filter Topology
open scoped Convolution Interval
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → E → F} {M : ℝ}
private theorem continuous_integral_smulRight (hf : Continuous (Function.uncurry f))
    (hM : ∀ s y, ‖f s y‖ ≤ M) (m : ℕ) :
    Continuous fun p : ℝ × ℝ × E => ∫ y, (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) y).smulRight
      (f (p.2.1 - p.1) (p.2.2 - √p.1 • y)) := by
  have hK : Continuous (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ)) :=
    (contDiff_heatKernel (k := ⊤) 1).continuous_iteratedFDeriv le_top
  refine continuous_of_dominated
    (bound := fun y => ‖iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) y‖ * M) (fun p => ?_)
    (fun p => ae_of_all _ fun y => ?_)
    ((integrable_iteratedFDeriv_heatKernel one_pos m).norm.mul_const M) (ae_of_all _ fun y => ?_)
  · exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F).continuous₂.comp
      (hK.prodMk (hf.comp (by fun_prop :
        Continuous fun y : E => (p.2.1 - p.1, p.2.2 - √p.1 • y))))).aestronglyMeasurable
  · rw [ContinuousMultilinearMap.norm_smulRight]
    exact mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _)
  · exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => E) F
      (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) y)).continuous.comp
        (hf.comp (by fun_prop :
          Continuous fun p : ℝ × ℝ × E => (p.2.1 - p.1, p.2.2 - √p.1 • y)))
private def gradientIntegrand (f : ℝ → E → F) (p : ℝ × E) (τ : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F :=
  (Iic p.1).indicator (fun τ => (√τ)⁻¹ •
    ∫ y, (iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) y).smulRight (f (p.1 - τ) (p.2 - √τ • y))) τ
private theorem iteratedFDeriv_one_heatDuhamelPotential_eq (hf : Continuous (Function.uncurry f))
    (hM : ∀ s y, ‖f s y‖ ≤ M) {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (x : E) :
    iteratedFDeriv ℝ 1 (heatDuhamelPotential f t) x =
      ∫ τ in 0..T, gradientIntegrand f (t, x) τ := by
  have hrhs : ∫ τ in 0..T, gradientIntegrand f (t, x) τ =
      ∫ τ in 0..t, (√τ)⁻¹ • ∫ y, (iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) y).smulRight
        (f (t - τ) (x - √τ • y)) := by
    rw [intervalIntegral.integral_of_le (ht.trans htT), intervalIntegral.integral_of_le ht]
    simp only [gradientIntegrand]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.2 htT]
  rw [hrhs]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hfs (s : ℝ) : AEStronglyMeasurable (f s) :=
    (hf.comp (Continuous.prodMk_right s)).aestronglyMeasurable
  rw [congrFun (iteratedFDeriv_heatDuhamelPotential (M := M) hf.stronglyMeasurable
      (ae_of_all _ fun s => ae_of_all _ fun y => hM s y) ht le_rfl) x]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ => iteratedFDeriv ℝ 1 (heatKernel τ ⋆ f (t - τ)) x) (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  rw [hsub]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
  rw [uIoc_of_le ht.le] at hτ
  rw [iteratedFDeriv_heatKernel_convolution_eq_smul_integral hτ.1 (hfs _)
    (ae_of_all _ fun y => hM _ y), pow_one]
private theorem norm_gradientIntegrand_le (hM : ∀ s y, ‖f s y‖ ≤ M) (p : ℝ × E) (τ : ℝ) :
    ‖gradientIntegrand f p τ‖ ≤
      (√τ)⁻¹ * ((∫ y, ‖iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) y‖) * M) := by
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg τ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sqrt_nonneg τ))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((integrable_iteratedFDeriv_heatKernel one_pos 1).norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [ContinuousMultilinearMap.norm_smulRight]
  exact mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _)
private theorem continuous_integral_gradientIntegrand (hf : Continuous (Function.uncurry f))
    (hM : ∀ s y, ‖f s y‖ ≤ M) (T : ℝ) :
    Continuous fun p : ℝ × E => ∫ τ in 0..T, gradientIntegrand f p τ := by
  have hΨ := continuous_integral_smulRight hf hM 1
  have hcont (τ : ℝ) : Continuous fun p : ℝ × E => (√τ)⁻¹ • ∫ y,
      (iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) y).smulRight (f (p.1 - τ) (p.2 - √τ • y)) :=
    (hΨ.comp (by fun_prop : Continuous fun p : ℝ × E => (τ, p.1, p.2))).fun_const_smul _
  rw [continuous_iff_continuousAt]
  intro p₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun τ => (√τ)⁻¹ * ((∫ y, ‖iteratedFDeriv ℝ 1 (heatKernel 1 : E → ℝ) y‖) * M))
    (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ae_of_all _ fun τ _ => norm_gradientIntegrand_le hM p τ)
    ?_ ?_
  · exact ((continuous_sqrt.measurable.inv.stronglyMeasurable.smul
      (hΨ.comp (by fun_prop : Continuous fun τ : ℝ => (τ, p.1, p.2))).stronglyMeasurable).indicator
        measurableSet_Iic).aestronglyMeasurable
  ·
    refine IntervalIntegrable.mul_const ?_ _
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)).mono_fun'
      continuous_sqrt.measurable.inv.aestronglyMeasurable ?_
    refine ae_of_all _ fun τ ↦ ?_
    dsimp only
    rw [norm_inv, norm_of_nonneg (sqrt_nonneg τ)]
    exact (inv_sqrt_eq_rpow τ).le
  ·
    filter_upwards [Measure.ae_ne volume p₀.1] with τ hτ _
    rcases hτ.lt_or_gt with hlt | hlt
    · refine (hcont τ).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hlt)] with p hp
      exact indicator_of_mem (mem_Iic.2 hp.le) _
    · refine (continuousAt_const (y := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      exact indicator_of_notMem (notMem_Iic.2 hp) _
theorem continuousOn_fderiv_heatDuhamelPotential (hf : Continuous (Function.uncurry f))
    (hM : ∀ s y, ‖f s y‖ ≤ M) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (heatDuhamelPotential f p.1) p.2) (Ici 0 ×ˢ univ) := by
  have hcurry (g : E → F) (x : E) :
      fderiv ℝ g x = continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 g x) := by
    (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext))
    simp [continuousMultilinearCurryFin1_apply]
  rintro p₀ ⟨hp₀, -⟩
  set T := p₀.1 + 1
  have hR := ((continuousMultilinearCurryFin1 ℝ E F).continuous.comp
    (continuous_integral_gradientIntegrand hf hM T)).continuousAt (x := p₀)
  refine (hR.continuousWithinAt.congr_of_eventuallyEq ?_ ?_)
  · have hmem : Icc 0 T ×ˢ (univ : Set E) ∈ 𝓝[Ici 0 ×ˢ univ] p₀ := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, ← Ici_inter_Iic]
      exact prod_mem_prod (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))) univ_mem
    filter_upwards [hmem] with p hp
    rw [Function.comp_apply, hcurry,
      iteratedFDeriv_one_heatDuhamelPotential_eq hf hM hp.1.1 hp.1.2]
  · rw [Function.comp_apply, hcurry,
      iteratedFDeriv_one_heatDuhamelPotential_eq (T := T) hf hM hp₀ (by linarith), Prod.mk.eta]
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialGradient
section ImportedTaucetiAnalysisPdeHeatkernelCauchypotential
section
noncomputable section
namespace TauCeti
open InnerProductSpace Laplacian MeasureTheory Real ParabolicSpaceTime Set
open scoped Convolution NNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def heatCauchyPotential (g : E → F) (t : ℝ) (x : E) : F :=
  ∫ y, heatKernel 1 y • g (x - √t • y)
theorem heatCauchyPotential_def (g : E → F) (t : ℝ) (x : E) :
    heatCauchyPotential g t x = ∫ y, heatKernel 1 y • g (x - √t • y) :=
  (rfl)
theorem heatCauchyPotential_of_nonpos [CompleteSpace F] (g : E → F) {t : ℝ} (ht : t ≤ 0)
    (x : E) :
    heatCauchyPotential g t x = g x := by
  rw [heatCauchyPotential_def, sqrt_eq_zero'.2 ht]
  simp only [zero_smul, sub_zero]
  rw [integral_smul_const, integral_heatKernel one_pos, one_smul]
@[simp]
theorem heatCauchyPotential_zero [CompleteSpace F] (g : E → F) : heatCauchyPotential g 0 = g :=
  funext <| heatCauchyPotential_of_nonpos g le_rfl
theorem heatCauchyPotential_eq_convolution (g : E → F) {t : ℝ} (ht : 0 < t) (x : E) :
    heatCauchyPotential g t x = (heatKernel t ⋆ g) x := by
  have hst : 0 < √t := sqrt_pos.2 ht
  have hsub := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
    (fun y => heatKernel 1 y • g (x - √t • y)) hst.le
  simp only [smul_inv_smul₀ hst.ne'] at hsub
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply,
    heatKernel_eq_mul_heatKernel_one_smul ht.le, mul_smul]
  rw [integral_smul, hsub, smul_smul, ← mul_pow, inv_mul_cancel₀ hst.ne', one_pow, one_smul,
    heatCauchyPotential_def]
theorem norm_heatCauchyPotential_le {g : E → F} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (t : ℝ) (x : E) :
    ‖heatCauchyPotential g t x‖ ≤ M := by
  have h := norm_heatKernel_convolution_le one_pos (g := fun z => g (x + √t • z))
    (ae_of_all _ fun z => hM _) 0
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub, smul_neg,
    ← sub_eq_add_neg, ← heatCauchyPotential_def] using h
variable {g : E → F} {H α : ℝ≥0}
theorem integrable_heatKernel_one_smul_sub_smul (hg : HolderWith H α g) (hgc : Continuous g)
    (x : E) (c : ℝ) :
    Integrable fun y : E => heatKernel 1 y • g (x - c • y) := by
  have hK := integrable_heatKernel (E := E) one_pos
  have hw := integrable_norm_rpow_mul_heatKernel (E := E) one_pos α.coe_nonneg
  refine ((hK.mul_const ‖g x‖).add (hw.const_mul (H * |c| ^ (α : ℝ)))).mono'
    (((contDiff_heatKernel (k := 0) 1).continuous.smul
      (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  have hgy : ‖g (x - c • y)‖ ≤ ‖g x‖ + H * |c| ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := by
    have h := hg.dist_le (x - c • y) x
    rw [dist_eq_norm (x - c • y) x, sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_abs,
      mul_rpow (abs_nonneg c) (norm_nonneg y)] at h
    linarith [norm_sub_norm_le (g (x - c • y)) (g x), dist_eq_norm (g (x - c • y)) (g x)]
  rw [norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
  calc heatKernel 1 y * ‖g (x - c • y)‖
      ≤ heatKernel 1 y * (‖g x‖ + H * |c| ^ (α : ℝ) * ‖y‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hgy (heatKernel_pos one_pos y).le
    _ = heatKernel 1 y * ‖g x‖ + H * |c| ^ (α : ℝ) * (‖y‖ ^ (α : ℝ) * heatKernel 1 y) := by ring
private theorem norm_heatCauchyPotential_sub_le_of_le (hg : HolderWith H α g)
    (hgc : Continuous g) {t s : ℝ} {x x' : E} {A B : ℝ}
    (hAB : ∀ y, ‖g (x - √t • y) - g (x' - √s • y)‖ ≤ A + B * ‖y‖ ^ (α : ℝ)) :
    ‖heatCauchyPotential g t x - heatCauchyPotential g s x'‖ ≤ A + B * heatKernelMoment E α := by
  have hK := integrable_heatKernel (E := E) one_pos
  have hw := integrable_norm_rpow_mul_heatKernel (E := E) one_pos α.coe_nonneg
  rw [heatCauchyPotential_def, heatCauchyPotential_def,
    ← integral_sub (integrable_heatKernel_one_smul_sub_smul hg hgc x _)
      (integrable_heatKernel_one_smul_sub_smul hg hgc x' _)]
  calc ‖∫ y, (heatKernel 1 y • g (x - √t • y) - heatKernel 1 y • g (x' - √s • y))‖
      ≤ ∫ y : E, (heatKernel 1 y * A + B * (‖y‖ ^ (α : ℝ) * heatKernel 1 y)) := by
        refine norm_integral_le_of_norm_le ((hK.mul_const A).add (hw.const_mul B))
          (ae_of_all _ fun y => ?_)
        rw [← smul_sub, norm_smul, norm_of_nonneg (heatKernel_pos one_pos y).le]
        calc heatKernel 1 y * ‖g (x - √t • y) - g (x' - √s • y)‖
            ≤ heatKernel 1 y * (A + B * ‖y‖ ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left (hAB y) (heatKernel_pos one_pos y).le
          _ = heatKernel 1 y * A + B * (‖y‖ ^ (α : ℝ) * heatKernel 1 y) := by ring
    _ = A + B * heatKernelMoment E α := by
        rw [integral_add (hK.mul_const A) (hw.const_mul B), integral_mul_const,
          integral_heatKernel one_pos, one_mul, integral_const_mul,
          coe_heatKernelMoment]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
private theorem norm_sub_le_of_holderWith (hg : HolderWith H α g) (t s : ℝ) (x x' y : E) :
    ‖g (x - √t • y) - g (x' - √s • y)‖ ≤ H * ‖(x - x') - (√t - √s) • y‖ ^ (α : ℝ) := by
  have h := hg.dist_le (x - √t • y) (x' - √s • y)
  have hxy : (x - x') - (√t - √s) • y = (x - √t • y) - (x' - √s • y) := by
    rw [sub_smul]
    abel
  rwa [dist_eq_norm, dist_eq_norm, ← hxy] at h
theorem holderWith_heatCauchyPotential (hg : HolderWith H α g) (hgc : Continuous g) :
    HolderWith (H * (1 + heatKernelMoment E α)) α
      fun p : ParabolicSpaceTime E => heatCauchyPotential g p.time p.space := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun p _ q _ => ?_
  set d := dist p.space q.space + √|p.time - q.time| with hd_def
  have hd : 0 ≤ d := by positivity
  rw [dist_eq_norm, dist_eq p q, ← hd_def]
  have hAB : ∀ y, ‖g (p.space - √p.time • y) - g (q.space - √q.time • y)‖ ≤
      H * d ^ (α : ℝ) + H * d ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := fun y => by
    refine (norm_sub_le_of_holderWith hg _ _ _ _ y).trans ?_
    have hy : ‖(p.space - q.space) - (√p.time - √q.time) • y‖ ≤ d * max 1 ‖y‖ := by
      calc ‖(p.space - q.space) - (√p.time - √q.time) • y‖
          ≤ ‖p.space - q.space‖ + |√p.time - √q.time| * ‖y‖ := by
            rw [← norm_eq_abs, ← norm_smul]
            exact norm_sub_le _ _
        _ ≤ dist p.space q.space * max 1 ‖y‖ + √|p.time - q.time| * max 1 ‖y‖ := by
            rw [← dist_eq_norm]
            gcongr
            · exact le_mul_of_one_le_right dist_nonneg (le_max_left _ _)
            · exact abs_sqrt_sub_sqrt_le _ _
            · exact le_max_right _ _
        _ = d * max 1 ‖y‖ := by rw [hd_def, add_mul]
    have hmax : max 1 ‖y‖ ^ (α : ℝ) ≤ 1 + ‖y‖ ^ (α : ℝ) := by
      rcases le_total 1 ‖y‖ with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h, one_rpow]
        linarith [rpow_nonneg (norm_nonneg y) (α : ℝ)]
    calc (H : ℝ) * ‖(p.space - q.space) - (√p.time - √q.time) • y‖ ^ (α : ℝ)
        ≤ H * (d * max 1 ‖y‖) ^ (α : ℝ) := by gcongr
      _ = H * d ^ (α : ℝ) * max 1 ‖y‖ ^ (α : ℝ) := by
          rw [mul_rpow hd (by positivity), mul_assoc]
      _ ≤ H * d ^ (α : ℝ) * (1 + ‖y‖ ^ (α : ℝ)) := by gcongr
      _ = H * d ^ (α : ℝ) + H * d ^ (α : ℝ) * ‖y‖ ^ (α : ℝ) := by ring
  refine (norm_heatCauchyPotential_sub_le_of_le hg hgc hAB).trans_eq ?_
  push_cast
  ring
theorem norm_heatCauchyPotential_sub_heatCauchyPotential_le (hg : HolderWith H α g)
    (hgc : Continuous g) (t s : ℝ) (x : E) :
    ‖heatCauchyPotential g t x - heatCauchyPotential g s x‖ ≤
      H * heatKernelMoment E α * |t - s| ^ ((α : ℝ) / 2) := by
  rw [rpow_div_two_eq_sqrt _ (abs_nonneg _)]
  refine (norm_heatCauchyPotential_sub_le_of_le (A := 0)
    (B := H * √|t - s| ^ (α : ℝ)) hg hgc fun y => ?_).trans_eq (by ring)
  refine (norm_sub_le_of_holderWith hg t s x x y).trans ?_
  rw [sub_self, zero_sub, norm_neg, norm_smul, norm_eq_abs, mul_rpow (abs_nonneg _) (norm_nonneg y),
    zero_add, ← mul_assoc]
  gcongr
  exact abs_sqrt_sub_sqrt_le t s
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelCauchypotential
section ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialHeatequation
section
noncomputable section
namespace TauCeti
open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set Topology
open scoped Convolution NNReal Interval
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℝ → E → F} {M t T : ℝ} {H α : ℝ≥0}
private def laplacianSlice (f : ℝ → E → F) (x : E) (s σ : ℝ) : F :=
  if s < σ then Δ (heatKernel (σ - s) ⋆ f s) x else 0
private theorem neg_one_lt_sub_two_div_two (hα : 0 < α) : -1 < ((α : ℝ) - 2) / 2 := by
  have : (0 : ℝ) < α := hα
  linarith
private theorem hasDerivAt_heatCauchyPotential_sub {s σ : ℝ}
    (hM : ∀ᵐ y, ‖f s y‖ ≤ M) (hσ : σ ≠ s) (x : E) :
    HasDerivAt (fun σ => heatCauchyPotential (f s) (σ - s) x) (laplacianSlice f x s σ) σ := by
  rcases hσ.lt_or_gt with hσ | hσ
  · simp only [laplacianSlice, hσ.not_gt, ↓reduceIte]
    refine (hasDerivAt_const σ (f s x)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hσ] with σ' hσ'
    exact heatCauchyPotential_of_nonpos _ (by linarith) x
  · simp only [laplacianSlice, hσ, ↓reduceIte]
    refine ((hasDerivAt_heatKernel_convolution (sub_pos.2 hσ) hM x).comp_sub_const σ s
      ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hσ] with σ' hσ'
    exact heatCauchyPotential_eq_convolution _ (sub_pos.2 hσ') x
private theorem intervalIntegrable_laplacianSlice {s : ℝ}
    (hM : ∀ᵐ y, ‖f s y‖ ≤ M) (hH : HolderWith H α (f s)) (hα : 0 < α) (x : E) (a b : ℝ) :
    IntervalIntegrable (laplacianSlice f x s) volume a b := by
  obtain ⟨C, _, hC⟩ := exists_norm_laplacian_heatKernel_convolution_le (E := E) (F := F) (α := α)
  refine ((intervalIntegrable_sub_const_rpow (neg_one_lt_sub_two_div_two hα) s a b).const_mul
    (C * H)).mono_fun ?_
    (ae_of_all _ fun σ => ?_)
  · refine (stronglyMeasurable_deriv
      (fun σ => heatCauchyPotential (f s) (σ - s) x)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae ((countable_singleton s).ae_notMem volume)] with σ hσ
    exact (hasDerivAt_heatCauchyPotential_sub hM hσ x).deriv
  · simp only [laplacianSlice]
    split_ifs with h
    · exact (hC hM hH (sub_pos.2 h) x).trans (le_abs_self _)
    · rw [norm_zero]
      exact norm_nonneg _
private theorem integral_laplacianSlice {s : ℝ}
    (hM : ∀ᵐ y, ‖f s y‖ ≤ M) (hH : HolderWith H α (f s)) (hα : 0 < α) {a b : ℝ} (hab : a ≤ b)
    (x : E) :
    ∫ σ in a..b, laplacianSlice f x s σ =
      heatCauchyPotential (f s) (b - s) x - heatCauchyPotential (f s) (a - s) x := by
  have hhol : HolderOnWith (H * heatKernelMoment E α) (α / 2)
      (fun τ => heatCauchyPotential (f s) τ x) univ :=
    HolderOnWith.of_dist_le fun τ _ τ' _ => by
      simpa [dist_eq_norm, Real.dist_eq] using
        norm_heatCauchyPotential_sub_heatCauchyPotential_le hH (hH.continuous hα) τ τ' x
  have hc : Continuous fun σ => heatCauchyPotential (f s) (σ - s) x :=
    (continuousOn_univ.1 (hhol.continuousOn (by positivity))).comp (continuous_sub_right s)
  exact integral_eq_of_hasDerivAt_off_countable_of_le _ _ hab (countable_singleton s)
    hc.continuousOn (fun σ hσ => hasDerivAt_heatCauchyPotential_sub hM hσ.2 x)
    (intervalIntegrable_laplacianSlice hM hH hα x a b)
omit [CompleteSpace F] in
private theorem aestronglyMeasurable_laplacianSlice (hf : StronglyMeasurable (Function.uncurry f))
    {μ ν : Measure ℝ} (hfM : ∀ᵐ s ∂μ, ∀ᵐ y, ‖f s y‖ ≤ M) (x : E) :
    AEStronglyMeasurable (Function.uncurry (laplacianSlice f x)) (μ.prod ν) := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution hf 2 x
  have hΨ : StronglyMeasurable fun p : ℝ × ℝ => if p.1 < p.2 then
      (∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]) (Φ (p.1, p.2 - p.1)) else 0 :=
    StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((ContinuousLinearMap.continuous _).comp_stronglyMeasurable
        (hΦ.comp_measurable (by fun_prop)))
      stronglyMeasurable_const
  refine hΨ.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfM] with p hp
  simp only [Function.uncurry_def, laplacianSlice]
  split_ifs with h
  · rw [hΦeq p.1 (p.2 - p.1) M (sub_pos.2 h) hp, laplacian_eq_traceL_iteratedFDeriv]
  · rfl
private theorem integrable_laplacianSlice (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α) (x : E) :
    Integrable (Function.uncurry (laplacianSlice f x))
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_laplacian_heatKernel_convolution_le (E := E) (F := F) (α := α)
  set p : ℝ := ((α : ℝ) - 2) / 2
  have hp : -1 < p := neg_one_lt_sub_two_div_two hα
  have hp1 : 0 < p + 1 := by linarith
  have hmeas := aestronglyMeasurable_laplacianSlice (ν := volume.restrict (Ioo 0 t)) hf hfM x
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, (integrable_const (C * H * t ^ (p + 1) / (p + 1))).mono'
    hmeas.norm.integral_prod_right' ?_⟩
  · filter_upwards [hfM, hH] with s hsM hsH
    exact (intervalIntegrable_laplacianSlice hsM hsH hα x 0 t).1.mono_set
      Ioo_subset_Ioc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hfM, hH] with s hs hsM hsH
  have hint := intervalIntegrable_laplacianSlice hsM hsH hα x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h₀ : ∫ σ in 0..s, ‖laplacianSlice f x s σ‖ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun σ hσ => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hs.1.le] at hσ
    simp [laplacianSlice, not_lt.2 hσ.2]
  have hle : ∫ σ in s..t, ‖laplacianSlice f x s σ‖ ≤ ∫ σ in s..t, C * H * (σ - s) ^ p := by
    refine intervalIntegral.integral_mono_on hs.2.le (hint s t).norm
      ((intervalIntegrable_sub_const_rpow hp s s t).const_mul _) fun σ hσ => ?_
    simp only [laplacianSlice]
    split_ifs with h
    · exact hC hsM hsH (sub_pos.2 h) x
    · rw [norm_zero]
      have := rpow_nonneg (sub_nonneg.2 hσ.1) p
      positivity
  have hval : ∫ σ in s..t, C * H * (σ - s) ^ p = C * H * ((t - s) ^ (p + 1) / (p + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_sub_const_rpow hp]
  calc ∫ σ in Ioo 0 t, ‖laplacianSlice f x s σ‖
      = (∫ σ in 0..s, ‖laplacianSlice f x s σ‖) + ∫ σ in s..t, ‖laplacianSlice f x s σ‖ := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 s).norm (hint s t).norm,
          intervalIntegral.integral_of_le (hs.1.trans hs.2).le, integral_Ioc_eq_integral_Ioo]
    _ ≤ C * H * ((t - s) ^ (p + 1) / (p + 1)) := by rw [h₀, zero_add, ← hval]; exact hle
    _ ≤ C * H * t ^ (p + 1) / (p + 1) := by
        rw [mul_div_assoc]
        gcongr
        · linarith [hs.2]
        · linarith [hs.1]
theorem laplacian_heatDuhamelPotential_of_holderWith
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α) (ht : 0 < t)
    (x : E) :
    Δ (heatDuhamelPotential f t) x = ∫ s in 0..t, Δ (heatKernel (t - s) ⋆ f s) x := by
  have hint := intervalIntegrable_iteratedFDeriv_heatKernel_convolution_of_holderWith hf hfM hH
    hα ht le_rfl x
  simp only [laplacian_eq_traceL_iteratedFDeriv]
  rw [congrFun (iteratedFDeriv_heatDuhamelPotential_of_holderWith hf hfM hH hα ht le_rfl) x]
  exact (ContinuousLinearMap.intervalIntegral_comp_comm _ hint).symm
private theorem heatDuhamelPotential_eq_integral_add_integral
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α) (ht : 0 ≤ t)
    (x : E) :
    IntervalIntegrable (fun σ => Δ (heatDuhamelPotential f σ) x) volume 0 t ∧
      IntervalIntegrable (fun σ => f σ x) volume 0 t ∧
      heatDuhamelPotential f t x =
        (∫ σ in 0..t, Δ (heatDuhamelPotential f σ) x) + ∫ σ in 0..t, f σ x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hG := integrable_laplacianSlice hf hfM hH hα x
  have hΔ : ∀ σ ∈ Ioo 0 t,
      ∫ s in Ioo 0 t, laplacianSlice f x s σ = Δ (heatDuhamelPotential f σ) x := by
    intro σ hσ
    rw [laplacian_heatDuhamelPotential_of_holderWith hf
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hσ.2.le) hfM)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hσ.2.le) hH) hα hσ.1 x,
      intervalIntegral.integral_of_le hσ.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hσ.2.le) fun s hs => ?_]
    · exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp [laplacianSlice, hs.2]
    · have : ¬ s < σ := fun h => hs.2 ⟨hs.1.1, h⟩
      simp [laplacianSlice, this]
  have hslice : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ∫ σ in Ioo 0 t, laplacianSlice f x s σ = (heatKernel (t - s) ⋆ f s) x - f s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hfM, hH] with s hs hsM hsH
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      integral_laplacianSlice hsM hsH hα ht.le,
      heatCauchyPotential_eq_convolution _ (sub_pos.2 hs.2),
      heatCauchyPotential_of_nonpos _ (by linarith [hs.1])]
  have hfx : IntegrableOn (fun s => f s x) (Ioo 0 t) := by
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioo_lt_top.ne
      (hf.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [hfM, hH] with s hsM hsH
    have hd := (Measure.dense_of_ae hsM).closure_eq
    rw [(isClosed_le (hsH.continuous hα).norm continuous_const).closure_eq] at hd
    exact eq_univ_iff_forall.1 hd x
  have hconv : IntegrableOn (fun s => (heatKernel (t - s) ⋆ f s) x) (Ioo 0 t) :=
    (intervalIntegrable_heatKernel_convolution hf hfM ht x).1.mono_set Ioo_subset_Ioc_self
  have hΔint : IntegrableOn (fun σ => Δ (heatDuhamelPotential f σ) x) (Ioo 0 t) :=
    hG.integral_prod_right.congr <| (ae_restrict_mem measurableSet_Ioo).mono hΔ
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).2 hΔint,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).2 hfx, ?_⟩
  simp only [heatDuhamelPotential_def, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo]
  calc ∫ s in Ioo 0 t, (heatKernel (t - s) ⋆ f s) x
      = (∫ s in Ioo 0 t, ((heatKernel (t - s) ⋆ f s) x - f s x)) + ∫ s in Ioo 0 t, f s x := by
        rw [integral_sub hconv hfx, sub_add_cancel]
    _ = (∫ s in Ioo 0 t, ∫ σ in Ioo 0 t, laplacianSlice f x s σ) + ∫ s in Ioo 0 t, f s x := by
        rw [integral_congr_ae hslice]
    _ = (∫ σ in Ioo 0 t, ∫ s in Ioo 0 t, laplacianSlice f x s σ) + ∫ s in Ioo 0 t, f s x := by
        rw [integral_integral_swap hG]
    _ = _ := by rw [setIntegral_congr_fun measurableSet_Ioo hΔ]
theorem heatDuhamelPotential_eq_integral (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith H α (f s)) (hα : 0 < α) (ht : 0 ≤ t)
    (x : E) :
    heatDuhamelPotential f t x = ∫ σ in 0..t, (Δ (heatDuhamelPotential f σ) x + f σ x) := by
  obtain ⟨h₁, h₂, h⟩ := heatDuhamelPotential_eq_integral_add_integral hf hfM hH hα ht x
  rw [intervalIntegral.integral_add h₁ h₂, h]
omit [CompleteSpace F] in
theorem continuousOn_laplacian_heatDuhamelPotential (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 T), HolderWith H α (f s)) (hα₀ : 0 < α) (hα₂ : α < 2)
    (x : E) :
    ContinuousOn (fun σ => Δ (heatDuhamelPotential f σ) x) (Icc 0 T) := by
  obtain ⟨C, hC⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential (E := E) (F := F) hα₀ hα₂
  have h := (hC hf hfM hH x).continuousOn (by positivity)
  simp only [laplacian_eq_traceL_iteratedFDeriv]
  exact (ContinuousLinearMap.continuous _).comp_continuousOn h
theorem hasDerivWithinAt_heatDuhamelPotential (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hH : ∀ᵐ s ∂volume.restrict (Ioo 0 T), HolderWith H α (f s)) (hα₀ : 0 < α) (hα₂ : α < 2)
    (ht : t ∈ Icc 0 T) {x : E} (hfx : ContinuousWithinAt (fun s => f s x) (Icc 0 T) t) :
    HasDerivWithinAt (fun τ => heatDuhamelPotential f τ x)
      (Δ (heatDuhamelPotential f t) x + f t x) (Icc 0 T) t := by
  have hfM' {τ : ℝ} (hτ : τ ∈ Icc 0 T) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2) hfM
  have hH' {τ : ℝ} (hτ : τ ∈ Icc 0 T) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2) hH
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨h₁, h₂, -⟩ := heatDuhamelPotential_eq_integral_add_integral hf hfM hH hα₀ hT x
  have hint := h₁.add h₂
  have hmeas : StronglyMeasurableAtFilter (fun σ => Δ (heatDuhamelPotential f σ) x + f σ x)
      (𝓝[Icc 0 T] t) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hint).aestronglyMeasurable
      self_mem_nhdsWithin
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  refine (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (hint.mono_set ?_) hmeas
    ((continuousOn_laplacian_heatDuhamelPotential hf hfM hH hα₀ hα₂ x t ht).add hfx)).congr
    (fun τ hτ => heatDuhamelPotential_eq_integral hf (hfM' hτ) (hH' hτ) hα₀ hτ.1 x)
    (heatDuhamelPotential_eq_integral hf (hfM' ht) (hH' ht) hα₀ ht.1 x)
  rw [uIcc_of_le ht.1, uIcc_of_le hT]
  exact Icc_subset_Icc_right ht.2
theorem hasDerivWithinAt_heatDuhamelPotential_of_holderOnWith
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ y, ‖f s y‖ ≤ M)
    (hpar : HolderOnWith H α (fun p : ParabolicSpaceTime E => f p.time p.space)
      (ParabolicSpaceTime.slab 0 T))
    (hα₀ : 0 < α) (hα₂ : α < 2) (ht : t ∈ Icc 0 T) (x : E) :
    HasDerivWithinAt (fun τ => heatDuhamelPotential f τ x)
      (Δ (heatDuhamelPotential f t) x + f t x) (Icc 0 T) t := by
  have hH : ∀ᵐ s ∂volume.restrict (Ioo 0 T), HolderWith H α (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ParabolicSpaceTime.holderWith_of_holderOnWith_slab hpar ⟨hs.1.le, hs.2.le⟩
  have hc : Continuous fun σ : ℝ => ParabolicSpaceTime.ofCoords x σ :=
    ParabolicSpaceTime.continuous_ofCoords.comp (continuous_const.prodMk continuous_id)
  have hfx := (hpar.continuousOn hα₀).comp hc.continuousOn (s := Icc 0 T) fun σ hσ => by
    simpa using hσ
  simp only [Function.comp_def, ParabolicSpaceTime.time_ofCoords,
    ParabolicSpaceTime.space_ofCoords] at hfx
  exact hasDerivWithinAt_heatDuhamelPotential hf hfM hH hα₀ hα₂ ht (hfx t ht)
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialHeatequation
section ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialHolder
section
noncomputable section
namespace TauCeti
open MeasureTheory Set Real ParabolicSpaceTime
open scoped NNReal Convolution Interval
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E → F} {T M : ℝ} {H α : ℝ≥0}
theorem intervalIntegrable_heatDuhamelPotential_integrand
    (hf : StronglyMeasurable (Function.uncurry f))
    (hM : ∀ r ∈ Icc 0 T, ∀ y, ‖f r y‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 T) (t : ℝ) (x : E) :
    IntervalIntegrable (fun r => heatCauchyPotential (f r) (t - r) x) volume 0 s := by
  have hmeas : StronglyMeasurable (fun p : ℝ × E =>
      heatKernel 1 p.2 • f p.1 (x - √(t - p.1) • p.2)) := by
    exact (contDiff_heatKernel 1 (k := 0)).continuous.stronglyMeasurable.comp_measurable
      measurable_snd |>.smul (hf.comp_measurable
        (g := fun p : ℝ × E => (p.1, x - √(t - p.1) • p.2)) (by fun_prop))
  simp_rw [heatCauchyPotential_def]
  refine (intervalIntegrable_const (c := M)).mono_fun'
    (hmeas.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  rw [uIoc_of_le hs.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simpa only [← heatCauchyPotential_def] using
    norm_heatCauchyPotential_le (hM r ⟨hr.1.le, hr.2.trans hs.2⟩) (t - r) x
theorem heatDuhamelPotential_eq_integral_heatCauchyPotential {t : ℝ} (ht : 0 ≤ t)
    (x : E) : heatDuhamelPotential f t x =
      ∫ r in 0..t, heatCauchyPotential (f r) (t - r) x := by
  rw [heatDuhamelPotential_def]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (heatCauchyPotential_eq_convolution _ (sub_pos.2 hr.2) x).symm
private theorem norm_heatDuhamelPotential_sub_le_of_le
    (hf : StronglyMeasurable (Function.uncurry f))
    (hM : ∀ r ∈ Icc 0 T, ∀ y, ‖f r y‖ ≤ M)
    (hH : ∀ r ∈ Icc 0 T, HolderWith H α (f r)) (hα : 0 < α)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x y : E) :
    ‖heatDuhamelPotential f t x - heatDuhamelPotential f s y‖ ≤
      s * (H * (1 + heatKernelMoment E α)) *
        (dist x y + √|t - s|) ^ (α : ℝ) + M * (t - s) := by
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hit := intervalIntegrable_heatDuhamelPotential_integrand hf hM htT t x
  have his := intervalIntegrable_heatDuhamelPotential_integrand hf hM hsT t x
  have hjs := intervalIntegrable_heatDuhamelPotential_integrand hf hM hsT s y
  have hist := his.symm.trans hit
  rw [heatDuhamelPotential_eq_integral_heatCauchyPotential htT.1,
    heatDuhamelPotential_eq_integral_heatCauchyPotential hs,
    ← intervalIntegral.integral_add_adjacent_intervals his hist]
  have heq : (∫ r in 0..s, heatCauchyPotential (f r) (t - r) x) +
      (∫ r in s..t, heatCauchyPotential (f r) (t - r) x) -
      (∫ r in 0..s, heatCauchyPotential (f r) (s - r) y) =
      (∫ r in 0..s, heatCauchyPotential (f r) (t - r) x -
        heatCauchyPotential (f r) (s - r) y) +
      (∫ r in s..t, heatCauchyPotential (f r) (t - r) x) := by
    rw [intervalIntegral.integral_sub his hjs]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (intervalIntegral.norm_integral_le_of_norm_le hs (g := fun _ =>
        (H * (1 + heatKernelMoment E α)) * (dist x y + √|t - s|) ^ (α : ℝ)) ?_
        intervalIntegrable_const).trans_eq (by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring)
    filter_upwards [] with r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hsT.2⟩
    have h := (holderWith_heatCauchyPotential (hH r hrT) ((hH r hrT).continuous hα)).dist_le
      (ofCoords x (t - r)) (ofCoords y (s - r))
    simpa [ParabolicSpaceTime.dist_eq, sub_sub_sub_cancel_right, dist_eq_norm] using h
  · refine (intervalIntegral.norm_integral_le_of_norm_le hst (g := fun _ => M) ?_
        intervalIntegrable_const).trans_eq (by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring)
    filter_upwards [] with r hr
    exact norm_heatCauchyPotential_le (hM r ⟨hs.trans hr.1.le, hr.2.trans ht⟩) _ _
private theorem time_increment_le_max_mul_rpow {d δ T : ℝ} {α : ℝ≥0}
    (hd : 0 ≤ d) (hsq : δ ≤ d ^ 2) (hT : δ ≤ T) (hα₂ : α ≤ 2) :
    δ ≤ max 1 T * d ^ (α : ℝ) := by
  by_cases hd₁ : d ≤ 1
  · have hα₂' : (α : ℝ) ≤ 2 := by exact_mod_cast hα₂
    have hp : d ^ 2 ≤ d ^ (α : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hd hd₁ α.coe_nonneg hα₂'
    exact (hsq.trans hp).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hp : 1 ≤ d ^ (α : ℝ) := Real.one_le_rpow (le_of_not_ge hd₁) α.coe_nonneg
    exact (hT.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) hp)
theorem holderWith_heatDuhamelPotential (hf : StronglyMeasurable (Function.uncurry f))
    {T M : ℝ≥0} (hM : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, ‖f r y‖ ≤ M)
    (hH : ∀ r ∈ Icc (0 : ℝ) T, HolderWith H α (f r)) (hα : 0 < α) (hα₂ : α ≤ 2) :
    HolderWith (T * H * (1 + heatKernelMoment E α) + M * max 1 T) α
      (fun p : slab (E := E) 0 T =>
        heatDuhamelPotential f (p : ParabolicSpaceTime E).time
          (p : ParabolicSpaceTime E).space) := by
  have hordered (s t : Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ t) (x y : E) :
      ‖heatDuhamelPotential f t x - heatDuhamelPotential f s y‖ ≤
        (T * H * (1 + heatKernelMoment E α) + M * max 1 T : ℝ≥0) *
          (dist x y + √|(t : ℝ) - s|) ^ (α : ℝ) := by
    set d := dist x y + √|(t : ℝ) - s|
    have hd : 0 ≤ d := by positivity
    have hdiff : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
    have hsq : (t : ℝ) - s ≤ d ^ 2 := by
      have hsqrt := Real.sq_sqrt hdiff
      dsimp only [d]
      rw [abs_of_nonneg hdiff]
      nlinarith [dist_nonneg (x := x) (y := y), sqrt_nonneg ((t : ℝ) - s)]
    have htime := time_increment_le_max_mul_rpow hd hsq
      ((sub_le_self _ s.2.1).trans t.2.2) hα₂
    refine (norm_heatDuhamelPotential_sub_le_of_le hf hM hH hα s.2.1 hst t.2.2 x y).trans ?_
    push_cast at htime ⊢
    dsimp only [d] at *
    have hnonneg : (0 : ℝ) ≤ H * (1 + heatKernelMoment E α) *
        (dist x y + √|(t : ℝ) - s|) ^ (α : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right s.2.2 hnonneg,
      mul_le_mul_of_nonneg_left htime M.coe_nonneg]
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun p _ q _ => ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
  rw [dist_eq_norm, Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
  simp only [space_slabMk, time_slabMk]
  rcases le_total (s : ℝ) t with hst | hts
  · exact hordered s t hst x y
  · simpa [norm_sub_rev, dist_comm, abs_sub_comm] using hordered t s hts y x
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeHeatkernelDuhamelpotentialHolder
section ImportedTaucetiAnalysisPdeParabolicHolderDuhamelpotentialBasic
section
noncomputable section
namespace TauCeti
open MeasureTheory Set Real ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal Interval BoundedContinuousFunction
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α T : ℝ≥0}
private theorem holderWith_potential (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    HolderWith (T * ‖f‖₊ * (1 + heatKernelMoment E α) + ‖f‖₊ * max 1 T) α
      (fun p : slab (E := E) 0 T =>
        heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
          (p : ParabolicSpaceTime E).time (p : ParabolicSpaceTime E).space) :=
  holderWith_heatDuhamelPotential
    (continuous_timeExtension T.coe_nonneg f.continuous).stronglyMeasurable
    (fun s _ x => by
      simpa only [coe_nnnorm] using norm_timeExtension_holderSpace_le T.coe_nonneg f s x)
    (fun s _ => holderWith_timeExtension_holderSpace T.coe_nonneg f s) hα hα₂
private theorem norm_forcing_potential_le (f : HolderSpace α (slab (E := E) 0 T) F)
    (p : slab (E := E) 0 T) :
    ‖heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
      (p : ParabolicSpaceTime E).time
      (p : ParabolicSpaceTime E).space‖ ≤ (T : ℝ) * ‖f‖ := by
  have hp := (slabTime p).2
  rw [coe_slabTime] at hp
  exact ((norm_heatDuhamelPotential_le hp.1
    (ae_of_all _ fun s => ae_of_all _ fun x =>
      norm_timeExtension_holderSpace_le T.coe_nonneg f s x) _).trans
    (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg f))).trans_eq (mul_comm _ _)
private def potentialBCF (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) : slab (E := E) 0 T →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup _
    ((holderWith_potential hα hα₂ f).continuous hα) ((T : ℝ) * ‖f‖)
    (norm_forcing_potential_le f)
private theorem coe_potentialBCF (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ⇑(potentialBCF hα hα₂ f) = fun p : slab (E := E) 0 T =>
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time (p : ParabolicSpaceTime E).space :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _
private def potential (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) : HolderSpace α (slab (E := E) 0 T) F :=
  HolderSpace.ofBoundedContinuousFunction (potentialBCF hα hα₂ f) (by
    rw [coe_potentialBCF]
    exact (holderWith_potential hα hα₂ f).memHolder)
private theorem coe_potential (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ⇑(potential hα hα₂ f) = fun p : slab (E := E) 0 T =>
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time (p : ParabolicSpaceTime E).space := by
  funext p
  rw [potential, HolderSpace.ofBoundedContinuousFunction_apply, coe_potentialBCF]
private theorem norm_potential_le (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ‖potential hα hα₂ f‖ ≤ (T * (2 + heatKernelMoment E α) + max 1 T : ℝ≥0) * ‖f‖ := by
  have hH := (holderWith_potential hα hα₂ f).nnholderNorm_le
  have hB : ‖(potential hα hα₂ f).toBoundedContinuousFunction‖ ≤ (T : ℝ) * ‖f‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p => ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, coe_potential]
    exact norm_forcing_potential_le f p
  rw [HolderSpace.norm_def]
  have hH' : (nnHolderNorm α ((potential hα hα₂ f).toBoundedContinuousFunction : _ → _) : ℝ) ≤
      (T * ‖f‖₊ * (1 + heatKernelMoment E α) + ‖f‖₊ * max 1 T : ℝ≥0) := by
    rw [HolderSpace.coe_toBoundedContinuousFunction, coe_potential]
    exact_mod_cast hH
  push_cast at hH' ⊢
  linarith
private theorem heatDuhamelPotential_timeExtension_add (f g : slab (E := E) 0 T →ᵇ F) {t : ℝ}
    (ht : 0 ≤ t) :
    heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg (⇑f + ⇑g) x s) t =
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s) t +
        heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg g x s) t := by
  funext x
  rw [timeExtension_add]
  exact heatDuhamelPotential_add
    (f := fun s x => timeExtension T.coe_nonneg f x s)
    (g := fun s x => timeExtension T.coe_nonneg g x s)
    (continuous_timeExtension T.coe_nonneg f.continuous).stronglyMeasurable
    (ae_of_all _ fun s => ae_of_all _ fun y => norm_timeExtension_le T.coe_nonneg f s y)
    (continuous_timeExtension T.coe_nonneg g.continuous).stronglyMeasurable
    (ae_of_all _ fun s => ae_of_all _ fun y => norm_timeExtension_le T.coe_nonneg g s y) ht x
private theorem heatDuhamelPotential_timeExtension_smul (c : ℝ) (f : slab (E := E) 0 T → F)
    (t : ℝ) :
    heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg (c • f) x s) t =
      c • heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s) t := by
  funext x
  rw [timeExtension_smul]
  exact heatDuhamelPotential_smul c _ t x
def heatDuhamelPotentialHolderL (hα : 0 < α) (hα₂ : α ≤ 2) :
    HolderSpace α (slab (E := E) 0 T) F →L[ℝ] HolderSpace α (slab (E := E) 0 T) F :=
  LinearMap.mkContinuous
    { toFun := potential hα hα₂
      map_add' f g := by
        have hfg : ⇑(f + g) = ⇑f + ⇑g := funext (HolderSpace.add_apply f g)
        (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
        simp only [HolderSpace.add_apply, coe_potential, hfg]
        simpa only [HolderSpace.coe_toBoundedContinuousFunction, Pi.add_apply] using
          congrFun (heatDuhamelPotential_timeExtension_add f.toBoundedContinuousFunction
            g.toBoundedContinuousFunction (mem_slab.1 p.2).1) (p : ParabolicSpaceTime E).space
      map_smul' c f := by
        have hcf : ⇑(c • f) = c • ⇑f := funext (HolderSpace.smul_apply c f)
        (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
        simp only [HolderSpace.smul_apply, coe_potential, RingHom.id_apply, hcf]
        exact congrFun (heatDuhamelPotential_timeExtension_smul c f _) _ }
    (T * (2 + heatKernelMoment E α) + max 1 T : ℝ≥0)
    (norm_potential_le hα hα₂)
@[simp]
theorem heatDuhamelPotentialHolderL_apply (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    heatDuhamelPotentialHolderL hα hα₂ f p =
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time (p : ParabolicSpaceTime E).space := by
  exact congrFun (coe_potential hα hα₂ f) p
section Gradient
local instance : NormedAddCommGroup (slab (E := E) 0 T →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (slab (E := E) 0 T →ᵇ (E →L[ℝ] F)) := inferInstance
private theorem differentiable_potential (f : slab (E := E) 0 T →ᵇ F) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s) t) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [heatDuhamelPotential_zero]
    exact differentiable_const 0
  · exact (contDiff_heatDuhamelPotential
      (continuous_timeExtension T.coe_nonneg f.continuous).stronglyMeasurable
      (ae_of_all _ fun s => ae_of_all _ fun x => norm_timeExtension_le T.coe_nonneg f s x)
      ht).differentiable one_ne_zero
private theorem exists_nonneg_norm_fderiv_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : ℝ≥0) (f : slab (E := E) 0 T →ᵇ F) (p : slab (E := E) 0 T),
      ‖fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space‖ ≤ C * ‖f‖ * √T := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := E) (F := F)
  refine ⟨max C 0, le_max_right _ _, fun T f p => ?_⟩
  have hp := (slabTime p).2
  rw [coe_slabTime] at hp
  rcases hp.1.eq_or_lt with h | h
  · rw [← h, heatDuhamelPotential_zero, fderiv_zero, Pi.zero_apply, norm_zero]
    positivity
  · calc _ ≤ C * ‖f‖ * √(p : ParabolicSpaceTime E).time :=
          hC (f := fun s x => timeExtension T.coe_nonneg f x s)
            (continuous_timeExtension T.coe_nonneg f.continuous).stronglyMeasurable
            (ae_of_all _ fun s => ae_of_all _ fun x => norm_timeExtension_le T.coe_nonneg f s x) h _
      _ ≤ max C 0 * ‖f‖ * √(p : ParabolicSpaceTime E).time := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * ‖f‖ * √T := by
          gcongr
          exact hp.2
private def gradientConstant : ℝ :=
  Classical.choose (exists_nonneg_norm_fderiv_le (E := E) (F := F))
private theorem gradientConstant_nonneg : 0 ≤ gradientConstant (E := E) (F := F) :=
  (Classical.choose_spec (exists_nonneg_norm_fderiv_le (E := E) (F := F))).1
private theorem norm_fderiv_le (f : slab (E := E) 0 T →ᵇ F) (p : slab (E := E) 0 T) :
    ‖fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
      (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space‖ ≤
        gradientConstant (E := E) (F := F) * ‖f‖ * √T :=
  (Classical.choose_spec (exists_nonneg_norm_fderiv_le (E := E) (F := F))).2 T f p
set_option maxHeartbeats 1600000 in
private def gradient (f : slab (E := E) 0 T →ᵇ F) : slab (E := E) 0 T →ᵇ (E →L[ℝ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
      (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space)
    ((continuousOn_fderiv_heatDuhamelPotential (continuous_timeExtension T.coe_nonneg f.continuous)
      (norm_timeExtension_le T.coe_nonneg f)).comp_continuous
        ((continuous_time.comp continuous_subtype_val).prodMk
          (continuous_space.comp continuous_subtype_val))
        fun p => ⟨(mem_slab.1 p.2).1, mem_univ _⟩)
    _ (norm_fderiv_le f)
private theorem gradient_apply (f : slab (E := E) 0 T →ᵇ F) (p : slab (E := E) 0 T) :
    gradient f p = fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
      (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space :=
  (rfl)
private theorem norm_gradient_le (f : slab (E := E) 0 T →ᵇ F) :
    ‖gradient f‖ ≤ gradientConstant (E := E) (F := F) * √T * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (by
    have := gradientConstant_nonneg (E := E) (F := F)
    positivity)).2 fun p => by
      rw [gradient_apply, mul_right_comm]
      exact norm_fderiv_le f p
def heatDuhamelPotentialFDerivL :
    (slab (E := E) 0 T →ᵇ F) →L[ℝ] (slab (E := E) 0 T →ᵇ (E →L[ℝ] F)) :=
  LinearMap.mkContinuous
    { toFun := gradient
      map_add' f g := by
        have hfg : ⇑(f + g) = ⇑f + ⇑g := funext (BoundedContinuousFunction.add_apply f g)
        ext p : 1
        have hp := (mem_slab.1 p.2).1
        rw [BoundedContinuousFunction.add_apply, gradient_apply, gradient_apply, gradient_apply, hfg,
          heatDuhamelPotential_timeExtension_add f g hp,
          fderiv_add ((differentiable_potential f hp) _) ((differentiable_potential g hp) _)]
      map_smul' c f := by
        have hcf : ⇑(c • f) = c • ⇑f := funext (BoundedContinuousFunction.smul_apply c f)
        ext p : 1
        have hp := (mem_slab.1 p.2).1
        rw [RingHom.id_apply, BoundedContinuousFunction.smul_apply, gradient_apply, gradient_apply, hcf,
          heatDuhamelPotential_timeExtension_smul,
          fderiv_const_smul ((differentiable_potential f hp) _)] }
    (gradientConstant (E := E) (F := F) * √T) norm_gradient_le
@[simp]
theorem heatDuhamelPotentialFDerivL_apply (f : slab (E := E) 0 T →ᵇ F)
    (p : slab (E := E) 0 T) :
    heatDuhamelPotentialFDerivL f p =
      fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space :=
  (rfl)
theorem hasFDerivAt_heatDuhamelPotentialFDerivL (f : slab (E := E) 0 T →ᵇ F)
    (t : Icc (0 : ℝ) T) (x : E) :
    HasFDerivAt (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s) t)
      (heatDuhamelPotentialFDerivL f (slabMk x t)) x := by
  rw [heatDuhamelPotentialFDerivL_apply, space_slabMk, time_slabMk]
  exact ((differentiable_potential f t.2.1) x).hasFDerivAt
theorem hasFDerivAt_heatDuhamelPotentialHolderL (hα : 0 < α) (hα₂ : α ≤ 2)
    (f : HolderSpace α (slab (E := E) 0 T) F) (t : Icc (0 : ℝ) T) (x : E) :
    HasFDerivAt (fun y => heatDuhamelPotentialHolderL hα hα₂ f (slabMk y t))
      (heatDuhamelPotentialFDerivL f.toBoundedContinuousFunction (slabMk x t)) x := by
  have hfun : (fun y => heatDuhamelPotentialHolderL hα hα₂ f (slabMk y t)) =
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f.toBoundedContinuousFunction x s)
        t := by
    funext y
    rw [heatDuhamelPotentialHolderL_apply, space_slabMk, time_slabMk,
      HolderSpace.coe_toBoundedContinuousFunction]
  rw [hfun]
  exact hasFDerivAt_heatDuhamelPotentialFDerivL _ t x
end Gradient
section OrderTwo
open InnerProductSpace Laplacian
private abbrev forcing (f : slab (E := E) 0 T → F) : ℝ → E → F :=
  fun s x => timeExtension T.coe_nonneg f x s
private theorem stronglyMeasurable_forcing (f : HolderSpace α (slab (E := E) 0 T) F) :
    StronglyMeasurable (Function.uncurry (forcing (T := T) f)) :=
  (continuous_timeExtension T.coe_nonneg f.continuous).stronglyMeasurable
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_forcing_le (f : HolderSpace α (slab (E := E) 0 T) F) (s : ℝ) (x : E) :
    ‖forcing (T := T) f s x‖ ≤ ‖f‖ := by
  simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
    (norm_timeExtension_le T.coe_nonneg f.toBoundedContinuousFunction s x).trans
      f.norm_toBoundedContinuousFunction_le
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem holderWith_forcing (f : HolderSpace α (slab (E := E) 0 T) F) (s : ℝ) :
    HolderWith ‖f‖₊ α (forcing (T := T) f s) :=
  holderWith_timeExtension T.coe_nonneg f.holderWith_nnnorm s
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem holderOnWith_forcing (f : HolderSpace α (slab (E := E) 0 T) F) :
    HolderOnWith ‖f‖₊ α (fun p : ParabolicSpaceTime E => forcing (T := T) f p.time p.space)
      (slab 0 T) := by
  have h (r : ParabolicSpaceTime E) (hr : r ∈ slab (0 : ℝ) T) :
      forcing (T := T) f r.time r.space = f ⟨r, hr⟩ := by
    simpa only [coe_slabTime] using
      congrFun (timeExtension_space_slabTime T.coe_nonneg (f : slab (E := E) 0 T → F)) ⟨r, hr⟩
  intro p hp q hq
  dsimp only
  rw [h p hp, h q hq]
  exact f.holderWith_nnnorm ⟨p, hp⟩ ⟨q, hq⟩
private def hessian (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ (heatDuhamelPotential (forcing (T := T) f) (p : ParabolicSpaceTime E).time))
    (p : ParabolicSpaceTime E).space
private theorem hessian_slabMk (f : HolderSpace α (slab (E := E) 0 T) F) (x : E)
    (t : Icc (0 : ℝ) T) :
    hessian f (slabMk x t) = fderiv ℝ (fderiv ℝ (heatDuhamelPotential (forcing f) t)) x := by
  rw [hessian, space_slabMk, time_slabMk]
private theorem exists_hessian_bounds (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (T : ℝ≥0) (f : HolderSpace α (slab (E := E) 0 T) F),
      (∀ p, ‖hessian f p‖ ≤ C * ‖f‖ * (T : ℝ) ^ ((α : ℝ) / 2)) ∧
        HolderWith (C * ‖f‖₊) α (hessian f) := by
  obtain ⟨C₂, hC₂⟩ :=
    exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := E) (F := F) hα₀
  obtain ⟨Cs, hCs⟩ :=
    exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential (E := E) (F := F) hα₀ hα₁
  obtain ⟨Ct, hCt⟩ := exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential (E := E)
    (F := F) hα₀ (hα₁.trans one_lt_two)
  refine ⟨max C₂.toNNReal (Cs + Ct), fun T f => ⟨fun p => ?_, ?_⟩⟩
  all_goals
    have hfM {t : ℝ} : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖forcing (T := T) f s y‖ ≤ ‖f‖ :=
      ae_of_all _ fun s => ae_of_all _ fun y => norm_forcing_le f s y
    have hH {t : ℝ} : ∀ᵐ s ∂volume.restrict (Ioo 0 t), HolderWith ‖f‖₊ α (forcing (T := T) f s) :=
      ae_of_all _ fun s => holderWith_forcing f s
  ·
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [hessian_slabMk]
    rcases t.2.1.eq_or_lt with h0 | ht
    · simp only [← h0, heatDuhamelPotential_zero, fderiv_zero, Pi.zero_apply]
      rw [ContinuousLinearMap.opNorm_zero]
      positivity
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    calc _ ≤ C₂ * ‖f‖₊ * (t : ℝ) ^ ((α : ℝ) / 2) :=
          hC₂ (stronglyMeasurable_forcing f) hfM hH ht x
      _ ≤ C₂.toNNReal * ‖f‖ * (T : ℝ) ^ ((α : ℝ) / 2) := by
          rw [coe_nnnorm]
          gcongr
          · exact le_coe_toNNReal C₂
          · exact t.2.2
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  ·
    have hsp : spaceEHolderNorm α (hessian f) ≤ ((Cs * ‖f‖₊ : ℝ≥0) : ENNReal) := by
      refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
      rw [hessian_slabMk, hessian_slabMk]
      rcases t.2.1.eq_or_lt with h0 | ht
      · simp [← h0]
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.edist_map]
      exact hCs (stronglyMeasurable_forcing f) hfM hH ht x y
    have htm : timeEHolderNorm (α / 2) (hessian f) ≤ ((Ct * ‖f‖₊ : ℝ≥0) : ENNReal) := by
      refine timeEHolderNorm_le_iff.2 fun x t s => ?_
      rw [hessian_slabMk, hessian_slabMk, ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.edist_map]
      exact hCt (stronglyMeasurable_forcing f) hfM hH x t t.2 s s.2
    refine eHolderNorm_le_iff.1 ((eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α _).trans
      ((add_le_add hsp htm).trans ?_))
    rw [← ENNReal.coe_add, ← add_mul, ENNReal.coe_le_coe]
    gcongr
    exact le_max_right _ _
private def hessianConstant (hα₀ : 0 < α) (hα₁ : α < 1) : ℝ≥0 :=
  Classical.choose (exists_hessian_bounds (E := E) (F := F) hα₀ hα₁)
private theorem norm_hessian_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    ‖hessian f p‖ ≤ hessianConstant (E := E) (F := F) hα₀ hα₁ * ‖f‖ * (T : ℝ) ^ ((α : ℝ) / 2) :=
  ((Classical.choose_spec (exists_hessian_bounds (E := E) (F := F) hα₀ hα₁)) T f).1 p
private theorem holderWith_hessian (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    HolderWith (hessianConstant (E := E) (F := F) hα₀ hα₁ * ‖f‖₊) α (hessian f) :=
  ((Classical.choose_spec (exists_hessian_bounds (E := E) (F := F) hα₀ hα₁)) T f).2
private def hessianHolder (hα₀ : 0 < α) (hα₁ : α < 1) (f : HolderSpace α (slab (E := E) 0 T) F) :
    HolderSpace α (slab (E := E) 0 T) (E →L[ℝ] E →L[ℝ] F) :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (hessian f)
      ((holderWith_hessian hα₀ hα₁ f).continuous hα₀) _ (norm_hessian_le hα₀ hα₁ f))
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact (holderWith_hessian hα₀ hα₁ f).memHolder)
private theorem hessianHolder_apply (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    hessianHolder hα₀ hα₁ f p = hessian f p := by
  rw [hessianHolder, HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]
private theorem norm_hessianHolder_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ‖hessianHolder hα₀ hα₁ f‖ ≤
      hessianConstant (E := E) (F := F) hα₀ hα₁ * ((T : ℝ) ^ ((α : ℝ) / 2) + 1) * ‖f‖ := by
  have hB := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    ((holderWith_hessian hα₀ hα₁ f).continuous hα₀)
    (by have := Real.rpow_nonneg T.coe_nonneg ((α : ℝ) / 2); positivity)
    (norm_hessian_le hα₀ hα₁ f)
  have hH := (holderWith_hessian hα₀ hα₁ f).nnholderNorm_le
  rw [HolderSpace.norm_def, hessianHolder,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hH' : (nnHolderNorm α (hessian f) : ℝ) ≤ hessianConstant (E := E) (F := F) hα₀ hα₁ * ‖f‖ :=
    by exact_mod_cast hH
  linarith
private local instance hessianNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
private local instance hessianNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private def timeField (hα₀ : 0 < α) (hα₁ : α < 1) (f : HolderSpace α (slab (E := E) 0 T) F) :
    HolderSpace α (slab (E := E) 0 T) F :=
  (ContinuousLinearMap.id ℝ ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F)).compHolder₂
    (HolderSpace.const traceL) (hessianHolder hα₀ hα₁ f) + f
private theorem timeField_apply (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    timeField hα₀ hα₁ f p =
      Δ (heatDuhamelPotential (forcing f) (p : ParabolicSpaceTime E).time)
        (p : ParabolicSpaceTime E).space + f p := by
  rw [timeField, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
    HolderSpace.const_apply, ContinuousLinearMap.id_apply, hessianHolder_apply, hessian,
    ← laplacian_eq_traceL]
private theorem norm_timeField_le (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ‖timeField hα₀ hα₁ f‖ ≤ ‖traceL (E := E) (F := F)‖ * ‖hessianHolder hα₀ hα₁ f‖ + ‖f‖ :=
  (norm_add_le _ _).trans (add_le_add_left ((ContinuousLinearMap.norm_id_compHolder₂_apply_le
    _ _).trans (mul_le_mul_of_nonneg_right (HolderSpace.norm_const_le _) (norm_nonneg _))) _)
private theorem hasFDerivAt_fderiv (hα₀ : 0 < α) (f : HolderSpace α (slab (E := E) 0 T) F)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasFDerivAt (fderiv ℝ (heatDuhamelPotential (forcing (T := T) f) t))
      (fderiv ℝ (fderiv ℝ (heatDuhamelPotential (forcing f) t)) x) x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [heatDuhamelPotential_zero, fderiv_zero]
    exact hasFDerivAt_const _ x
  have h := contDiff_heatDuhamelPotential_of_holderWith (stronglyMeasurable_forcing f)
    (ae_of_all _ fun s => ae_of_all _ fun y => norm_forcing_le f s y)
    (ae_of_all _ fun s => holderWith_forcing f s) hα₀ ht
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
private def duhamelConstant (hα₀ : 0 < α) (hα₁ : α < 1) : ℝ :=
  2 + gradientConstant (E := E) (F := F) +
    2 * (‖traceL (E := E) (F := F)‖ + 1) * (hessianConstant (E := E) (F := F) hα₀ hα₁ : ℝ)
private theorem duhamelConstant_nonneg (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ duhamelConstant (E := E) (F := F) hα₀ hα₁ := by
  have := gradientConstant_nonneg (E := E) (F := F)
  unfold duhamelConstant
  positivity
variable [CompleteSpace F]
local instance : NormedAddCommGroup (slab (E := E) 0 T →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (slab (E := E) 0 T →ᵇ (E →L[ℝ] F)) := inferInstance
private def potentialTwo (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (f : HolderSpace α (slab (E := E) 0 T) F) : ParabolicC2HolderSpace α E F hT :=
  ParabolicC2HolderSpace.mk
    (heatDuhamelPotentialHolderL hα₀ (hα₁.trans one_lt_two).le f).toBoundedContinuousFunction
    (heatDuhamelPotentialFDerivL f.toBoundedContinuousFunction)
    (hessianHolder hα₀ hα₁ f) (timeField hα₀ hα₁ f)
    (fun t x => by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        hasFDerivAt_heatDuhamelPotentialHolderL hα₀ _ f t x)
    (fun t x => by
      rw [hessianHolder_apply, hessian_slabMk]
      simp only [heatDuhamelPotentialFDerivL_apply, space_slabMk, time_slabMk,
        HolderSpace.coe_toBoundedContinuousFunction]
      exact hasFDerivAt_fderiv hα₀ f t.2.1 x)
    (fun x t => by
      rw [timeField_apply, space_slabMk, time_slabMk,
        ← timeExtension_of_mem T.coe_nonneg (f : slab (E := E) 0 T → F) x t]
      refine (hasDerivWithinAt_heatDuhamelPotential_of_holderOnWith
        (stronglyMeasurable_forcing f)
        (ae_of_all _ fun s => ae_of_all _ fun y => norm_forcing_le f s y)
        (holderOnWith_forcing f) hα₀ (hα₁.trans one_lt_two) t.2 x).congr_of_mem
          (fun s hs => ?_) t.2
      rw [timeExtension_def]
      dsimp only
      rw [projIcc_of_mem hT.le hs, HolderSpace.toBoundedContinuousFunction_apply,
        heatDuhamelPotentialHolderL_apply, space_slabMk, time_slabMk])
private theorem potentialTwo_apply (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    potentialTwo hα₀ hα₁ hT f p =
      heatDuhamelPotentialHolderL hα₀ (hα₁.trans one_lt_two).le f p := by
  rw [potentialTwo, ParabolicC2HolderSpace.mk_apply, HolderSpace.toBoundedContinuousFunction_apply]
private theorem norm_potentialTwo_le (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (f : HolderSpace α (slab (E := E) 0 T) F) :
    ‖potentialTwo hα₀ hα₁ hT f‖ ≤ duhamelConstant (E := E) (F := F) hα₀ hα₁ * (1 + T) * ‖f‖ := by
  set Cg := gradientConstant (E := E) (F := F)
  set Ch : ℝ := (hessianConstant (E := E) (F := F) hα₀ hα₁ : ℝ)
  set L := ‖traceL (E := E) (F := F)‖
  have hCg : 0 ≤ Cg := gradientConstant_nonneg
  have hCh : 0 ≤ Ch := NNReal.coe_nonneg _
  have hf : 0 ≤ ‖f‖ := norm_nonneg _
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have h₀ : ‖(heatDuhamelPotentialHolderL hα₀ (hα₁.trans one_lt_two).le
      f).toBoundedContinuousFunction‖ ≤ T * ‖f‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun p => by
      rw [HolderSpace.toBoundedContinuousFunction_apply, heatDuhamelPotentialHolderL_apply]
      exact norm_forcing_potential_le f p
  have h₁ : ‖heatDuhamelPotentialFDerivL (T := T) f.toBoundedContinuousFunction‖ ≤
      Cg * √T * ‖f‖ :=
    (norm_gradient_le _).trans (by gcongr; exact f.norm_toBoundedContinuousFunction_le)
  have h₂ := norm_hessianHolder_le hα₀ hα₁ f
  have h₃ := norm_timeField_le hα₀ hα₁ f
  have hs : √T ≤ 1 + T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_one_add hT0 (by norm_num) (by norm_num)
  have hp : (T : ℝ) ^ ((α : ℝ) / 2) ≤ 1 + T :=
    Real.rpow_le_one_add hT0 (by positivity) (by linarith [show (α : ℝ) < 1 from hα₁])
  rw [ParabolicC2HolderSpace.norm_eq, potentialTwo, valueL_mk, spatialFDerivL_mk,
    spatialSecondFDerivL_mk, timeDerivL_mk, duhamelConstant]
  have hH : ‖hessianHolder hα₀ hα₁ f‖ ≤ 2 * Ch * (1 + T) * ‖f‖ := by
    refine h₂.trans ?_
    nlinarith [mul_nonneg hCh hf]
  have hg : Cg * √T * ‖f‖ ≤ Cg * (1 + T) * ‖f‖ := by gcongr
  have hTf : T * ‖f‖ ≤ (1 + T) * ‖f‖ := by gcongr; linarith
  have hf1 : ‖f‖ ≤ (1 + T) * ‖f‖ := le_mul_of_one_le_left hf (by linarith)
  have hLH : L * ‖hessianHolder hα₀ hα₁ f‖ ≤ L * (2 * Ch * (1 + T) * ‖f‖) := by gcongr
  nlinarith [h₀, h₁, h₃, hH, hg, hTf, hf1, hLH]
variable (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
def heatDuhamelPotentialL :
    HolderSpace α (slab (E := E) 0 T) F →L[ℝ] ParabolicC2HolderSpace α E F hT :=
  LinearMap.mkContinuous
    { toFun := potentialTwo hα₀ hα₁ hT
      map_add' f g := by
        (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
        rw [ParabolicC2HolderSpace.add_apply, potentialTwo_apply, potentialTwo_apply,
          potentialTwo_apply, map_add, HolderSpace.add_apply]
      map_smul' c f := by
        (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
        rw [ParabolicC2HolderSpace.smul_apply, potentialTwo_apply, potentialTwo_apply, map_smul,
          HolderSpace.smul_apply, RingHom.id_apply] }
    (duhamelConstant (E := E) (F := F) hα₀ hα₁ * (1 + T)) (norm_potentialTwo_le hα₀ hα₁ hT)
private theorem heatDuhamelPotentialL_eq_potentialTwo (f : HolderSpace α (slab (E := E) 0 T) F) :
    heatDuhamelPotentialL hα₀ hα₁ hT f = potentialTwo hα₀ hα₁ hT f :=
  (rfl)
variable {hα₀ hα₁ hT}
@[simp]
theorem heatDuhamelPotentialL_apply (f : HolderSpace α (slab (E := E) 0 T) F)
    (p : slab (E := E) 0 T) :
    heatDuhamelPotentialL hα₀ hα₁ hT f p =
      heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time (p : ParabolicSpaceTime E).space := by
  rw [heatDuhamelPotentialL_eq_potentialTwo, potentialTwo_apply,
    heatDuhamelPotentialHolderL_apply]
@[simp]
theorem spatialFDerivL_heatDuhamelPotentialL (f : HolderSpace α (slab (E := E) 0 T) F)
    (p : slab (E := E) 0 T) :
    spatialFDerivL (heatDuhamelPotentialL hα₀ hα₁ hT f) p =
      fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space := by
  rw [heatDuhamelPotentialL_eq_potentialTwo, potentialTwo, spatialFDerivL_mk,
    heatDuhamelPotentialFDerivL_apply, HolderSpace.coe_toBoundedContinuousFunction]
@[simp]
theorem spatialSecondFDerivL_heatDuhamelPotentialL (f : HolderSpace α (slab (E := E) 0 T) F)
    (p : slab (E := E) 0 T) :
    spatialSecondFDerivL (heatDuhamelPotentialL hα₀ hα₁ hT f) p =
      fderiv ℝ (fderiv ℝ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time)) (p : ParabolicSpaceTime E).space := by
  rw [heatDuhamelPotentialL_eq_potentialTwo, potentialTwo, spatialSecondFDerivL_mk,
    hessianHolder_apply, hessian]
@[simp]
theorem timeDerivL_heatDuhamelPotentialL (f : HolderSpace α (slab (E := E) 0 T) F)
    (p : slab (E := E) 0 T) :
    timeDerivL (heatDuhamelPotentialL hα₀ hα₁ hT f) p =
      Δ (heatDuhamelPotential (fun s x => timeExtension T.coe_nonneg f x s)
        (p : ParabolicSpaceTime E).time) (p : ParabolicSpaceTime E).space + f p := by
  rw [heatDuhamelPotentialL_eq_potentialTwo, potentialTwo, timeDerivL_mk, timeField_apply]
theorem timeDerivL_heatDuhamelPotentialL_eq_laplacian_add
    (f : HolderSpace α (slab (E := E) 0 T) F) (p : slab (E := E) 0 T) :
    timeDerivL (heatDuhamelPotentialL hα₀ hα₁ hT f) p =
      Δ (fun y ↦ heatDuhamelPotentialL hα₀ hα₁ hT f (slabMk y (slabTime p)))
        (p : ParabolicSpaceTime E).space + f p := by
  simp only [timeDerivL_heatDuhamelPotentialL, heatDuhamelPotentialL_apply, space_slabMk,
    time_slabMk, coe_slabTime]
@[simp]
theorem spatialTrace_heatDuhamelPotentialL_zero (f : HolderSpace α (slab (E := E) 0 T) F) :
    (heatDuhamelPotentialL hα₀ hα₁ hT f).spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by
  (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp
variable (α E F) in
theorem exists_norm_heatDuhamelPotentialL_le (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C, ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T),
      ‖heatDuhamelPotentialL (E := E) (F := F) hα₀ hα₁ hT‖ ≤ C * (1 + T) :=
  ⟨duhamelConstant (E := E) (F := F) hα₀ hα₁, fun T hT =>
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (duhamelConstant_nonneg hα₀ hα₁) (by positivity))
      fun f => by
        rw [heatDuhamelPotentialL_eq_potentialTwo]
        exact norm_potentialTwo_le hα₀ hα₁ hT f⟩
end OrderTwo
theorem ParabolicC2HolderSpace.euclideanParabolicOperatorL_heatDuhamelPotentialL
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) :
    euclideanParabolicOperatorL hα₁.le (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0
      (heatDuhamelPotentialL hα₀ hα₁ hT f) = f := by
  (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
  rw [euclideanParabolicOperatorL_one_apply, timeDerivL_heatDuhamelPotentialL_eq_laplacian_add,
    add_sub_cancel_left]
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderDuhamelpotentialBasic
section ImportedMo455308Heatinverse
section
noncomputable section
open Set
open scoped NNReal
namespace TauCeti.PDE
open ParabolicSpaceTime ParabolicC2HolderSpace
theorem unitMatrixHeatSolver_of_duhamel {n : ℕ} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) : UnitMatrixHeatSolver n α hα₁.le := by
  obtain ⟨C, hC⟩ := exists_norm_heatDuhamelPotentialL_le (E := Eₙ n) (F := ℝ) (α := α) hα₀ hα₁
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * D, by positivity, fun {τ} hτ hτ₁ f ↦ ?_⟩
  let T : ℝ≥0 := ⟨τ, hτ.le⟩
  have hT : (0 : ℝ) < (T : ℝ) := hτ
  let v := heatDuhamelPotentialL hα₀ hα₁ hT f
  have hvzero (x : Eₙ n) : v (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = 0 := by
    have htrace := spatialTrace_heatDuhamelPotentialL_zero
      (hα₀ := hα₀) (hα₁ := hα₁) (hT := hT) f
    simpa [v, spatialTrace_apply] using congrArg (fun g : CkHolderSpace 2 α (Eₙ n) ℝ ↦ g x) htrace
  have hvbound : ‖v‖ ≤ 2 * D * ‖f‖ := by
    have h := hC T hT
    have hnorm := (heatDuhamelPotentialL hα₀ hα₁ hT).le_of_opNorm_le h f
    rw [ParabolicC2HolderSpace.norm_eq] at hnorm ⊢
    change ‖valueL v‖ + ‖spatialFDerivL v‖ +
      (‖spatialSecondFDerivL v‖ + ‖timeDerivL v‖) ≤ _
    refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    calc
      C * (1 + τ) ≤ D * (1 + τ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ D * 2 := mul_le_mul_of_nonneg_left (by change 1 + τ ≤ 2; linarith) hD.le
      _ = 2 * D := mul_comm _ _
  exact ⟨v, hvzero, euclideanParabolicOperatorL_heatDuhamelPotentialL hα₀ hα₁ hT f, hvbound⟩
theorem frozenCauchySolver_of_duhamel {n : ℕ} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) : FrozenCauchySolver n α hα₁.le :=
  frozenCauchySolver_of_unitMatrixHeatSolver (unitMatrixHeatSolver_of_duhamel hα₀ hα₁)
end TauCeti.PDE
end
end
end ImportedMo455308Heatinverse
section ImportedMo455308R2Bridge
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Mo455308
def PlainB {E F : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] (τ M : ℝ)
    (f : E × ℝ → F) : Prop :=
  ∀ z w, z.2 ∈ Icc 0 τ → w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
theorem PlainB.mono {E F : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] {τ M M' : ℝ}
    {f : E × ℝ → F} (h : PlainB τ M f) (hM : M ≤ M') : PlainB τ M' f := fun z w hz hw =>
  ⟨(h z w hz hw).1.trans hM, (h z w hz hw).2.trans (mul_le_mul_of_nonneg_right hM
    (Real.rpow_nonneg (add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)) _))⟩
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem dist_slabMk' {τ : ℝ} (x y : E) (t s : Icc (0 : ℝ) τ) :
    dist (slabMk x t) (slabMk y s) = dist x y + |(t : ℝ) - s| ^ (1 / 2 : ℝ) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, space_slabMk, time_slabMk,
    time_slabMk, Real.sqrt_eq_rpow]
theorem plainB_of_holderSpace {τ : ℝ} (hτ : 0 < τ)
    (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 τ) F) :
    PlainB τ ‖f‖ (fun z : E × ℝ => timeExtension hτ.le f z.1 z.2) := by
  intro z w hz hw
  have e1 : timeExtension hτ.le f z.1 z.2 = f (slabMk z.1 ⟨z.2, hz⟩) :=
    timeExtension_of_mem hτ.le f z.1 ⟨z.2, hz⟩
  have e2 : timeExtension hτ.le f w.1 w.2 = f (slabMk w.1 ⟨w.2, hw⟩) :=
    timeExtension_of_mem hτ.le f w.1 ⟨w.2, hw⟩
  change ‖timeExtension hτ.le f z.1 z.2‖ ≤ ‖f‖ ∧
    ‖timeExtension hτ.le f z.1 z.2 - timeExtension hτ.le f w.1 w.2‖ ≤ _
  rw [e1, e2]
  refine ⟨HolderSpace.norm_apply_le _ _, ?_⟩
  have h := f.holderWith_nnnorm.dist_le (slabMk z.1 ⟨z.2, hz⟩) (slabMk w.1 ⟨w.2, hw⟩)
  rw [dist_slabMk', dist_eq_norm, coe_nnnorm] at h
  simpa using h
theorem exists_holderSpace_of_plainB {τ M : ℝ} (hτ : 0 < τ) {f : E × ℝ → F}
    (hf : PlainB τ M f) :
    ∃ g : HolderSpace (1 / 2 : ℝ≥0) (slab (E := E) 0 τ) F,
      (∀ x (t : Icc (0 : ℝ) τ), g (slabMk x t) = f (x, t)) ∧ ‖g‖ ≤ 2 * M := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf (0, 0) (0, 0) h0 h0).1
  let g₀ : slab (E := E) 0 τ → F := fun p =>
    f ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time)
  have hH : HolderWith M.toNNReal (1 / 2 : ℝ≥0) g₀ := by
    intro p q
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (hf ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time)
      ((q : ParabolicSpaceTime E).space, (q : ParabolicSpaceTime E).time)
      (mem_slab.mp p.2) (mem_slab.mp q.2)).2
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, Real.sqrt_eq_rpow, dist_eq_norm,
      Real.coe_toNNReal _ hM]
    simpa using h
  have hc : Continuous g₀ := hH.continuous (by norm_num)
  have hb : ∀ p, ‖g₀ p‖ ≤ M := fun p =>
    (hf ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time)
      ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time)
      (mem_slab.mp p.2) (mem_slab.mp p.2)).1
  let g₁ : slab (E := E) 0 τ →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup g₀ hc M hb
  refine ⟨HolderSpace.ofBoundedContinuousFunction g₁ ⟨_, hH⟩, fun x t => ?_, ?_⟩
  · change f ((slabMk x t : ParabolicSpaceTime E).space, (slabMk x t : ParabolicSpaceTime E).time) = _
    rw [space_slabMk, time_slabMk]
  · have h := HolderSpace.norm_le_of_norm_le_of_holderWith
      (f := HolderSpace.ofBoundedContinuousFunction g₁ ⟨_, hH⟩) hM hb hH
    rw [Real.coe_toNNReal _ hM] at h
    linarith
theorem exists_plain_jets {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hτ) :
    ∃ (v θ : E × ℝ → F) (g : E × ℝ → E →L[ℝ] F) (h : E × ℝ → E →L[ℝ] E →L[ℝ] F),
      PlainB τ (24 * ‖w‖) v ∧ PlainB τ (24 * ‖w‖) g ∧ PlainB τ (24 * ‖w‖) h ∧
      PlainB τ (24 * ‖w‖) θ ∧
      (∀ x (t : Icc (0 : ℝ) τ), v (x, t) = w (slabMk x t) ∧
        θ (x, t) = timeDerivL w (slabMk x t) ∧ g (x, t) = spatialFDerivL w (slabMk x t) ∧
        h (x, t) = spatialSecondFDerivL w (slabMk x t)) ∧
      ∀ x, ∀ t ∈ Icc 0 τ, HasFDerivAt (fun y => v (y, t)) (g (x, t)) x ∧
        HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
        HasDerivWithinAt (fun s => v (x, s)) (θ (x, t)) (Icc 0 τ) t := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hn := norm_nonneg w
  have hv : (⇑(valueHolderL hα w) : slab (E := E) 0 τ → F) = ⇑w :=
    funext (valueHolderL_apply hα w)
  have hg : (⇑(spatialFDerivHolderL hα w) : slab (E := E) 0 τ → E →L[ℝ] F) =
      ⇑(spatialFDerivL w) := funext (spatialFDerivHolderL_apply hα w)
  have b1 := (plainB_of_holderSpace hτ (valueHolderL hα w)).mono (norm_valueHolderL_le_mul hα w)
  have b2 := (plainB_of_holderSpace hτ (spatialFDerivHolderL hα w)).mono
    (norm_spatialFDerivHolderL_le_mul hα w)
  have b3 := (plainB_of_holderSpace hτ (spatialSecondFDerivL w)).mono
    (show ‖spatialSecondFDerivL w‖ ≤ 24 * ‖w‖ by linarith [norm_spatialSecondFDerivL_le w])
  have b4 := (plainB_of_holderSpace hτ (timeDerivL w)).mono
    (show ‖timeDerivL w‖ ≤ 24 * ‖w‖ by linarith [norm_timeDerivL_le w])
  rw [hv] at b1
  rw [hg] at b2
  refine ⟨_, _, _, _, b1, b2, b3, b4, fun x t => ⟨?_, ?_, ?_, ?_⟩, fun x t ht => ⟨?_, ?_, ?_⟩⟩
  · exact timeExtension_of_mem hτ.le _ x t
  · exact timeExtension_of_mem hτ.le _ x t
  · exact timeExtension_of_mem hτ.le _ x t
  · exact timeExtension_of_mem hτ.le _ x t
  · simpa only [timeExtension_def, projIcc_of_mem hτ.le ht] using w.hasSpatialFDerivAt ⟨t, ht⟩ x
  · simpa only [timeExtension_def, projIcc_of_mem hτ.le ht] using
      w.hasSpatialSecondFDerivAt ⟨t, ht⟩ x
  · simpa only [timeExtension_def, projIcc_of_mem hτ.le ht] using w.hasTimeDerivWithinAt x ⟨t, ht⟩
def PlainSol {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ (w θ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
    PlainB τ K w ∧ PlainB τ K g ∧ PlainB τ K h ∧ PlainB τ K θ ∧
      ∀ x, w (x, 0) = 0 ∧ ∀ t ∈ Icc 0 τ, (x ∈ frontier W → w (x, t) = 0) ∧
      HasFDerivAt (fun y => w (y, t)) (g (x, t)) x ∧
      HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
      HasDerivWithinAt (fun s => w (x, s)) (θ (x, t)) (Icc 0 τ) t ∧ (x ∈ closure W →
      θ (x, t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        h (x, t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * g (x, t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (x, t)) = f (x, t))
def PlainG {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) (l L δ : ℝ)
    (𝒜 : (EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) :
    Prop :=
  ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, PlainB τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    PlainSol W q τ f (C * M)
def BundledSol {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) {τ : ℝ}
    (hτ : 0 < τ) (f' : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (K : ℝ) : Prop :=
  ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
    (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
    (∀ x ∈ frontier W, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
    (∀ x ∈ closure W, ∀ t : Icc (0 : ℝ) τ,
      timeDerivL w (slabMk x t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (slabMk x t)) = f' (slabMk x t)) ∧
    ‖w‖ ≤ K
theorem plainSol_of_bundled {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {τ C₀ M : ℝ}
    (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (hf : PlainB τ M f)
    (hf0 : ∀ x ∈ frontier W, f (x, 0) = 0)
    (H : ∀ f' : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ x ∈ frontier W, f' (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
      BundledSol W q hτ f' (C₀ * ‖f'‖)) :
    PlainSol W q τ f (48 * C₀ * M) := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  obtain ⟨f', hf', nf⟩ := exists_holderSpace_of_plainB hτ hf
  obtain ⟨w, hw0, hwl, hwP, nw⟩ := H f' (fun x hx => (hf' x ⟨0, h0⟩).trans (hf0 x hx))
  obtain ⟨v, θ, g, h, bv, bg, bh, bθ, hid, hd⟩ := exists_plain_jets hτ w
  have hb : 24 * ‖w‖ ≤ 48 * C₀ * M := by
    have := mul_le_mul_of_nonneg_left nf hC₀
    linarith
  refine ⟨v, θ, g, h, bv.mono hb, bg.mono hb, bh.mono hb, bθ.mono hb, fun x =>
    ⟨((hid x ⟨0, h0⟩).1).trans (hw0 x), fun t ht =>
      ⟨fun hx => ((hid x ⟨t, ht⟩).1).trans (hwl x hx _),
        (hd x t ht).1, (hd x t ht).2.1, (hd x t ht).2.2, fun hx => ?_⟩⟩⟩
  have e1 : v (x, t) = w (slabMk x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).1
  have e2 : θ (x, t) = timeDerivL w (slabMk x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.1
  have e3 : g (x, t) = spatialFDerivL w (slabMk x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.2.1
  have e4 : h (x, t) = spatialSecondFDerivL w (slabMk x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.2.2
  rw [e1, e2, e3, e4]
  exact (hwP x hx ⟨t, ht⟩).trans (hf' x ⟨t, ht⟩)
theorem toQuadraticForm'_eq_sum' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    M.toQuadraticForm' ξ = ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring
theorem frozen_plain {n : ℕ} (l L : ℝ) (hl : 0 < l) (_hL : l ≤ L) :
    PlainG (univ : Set (EuclideanSpace ℝ (Fin n))) l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0)) := by
  obtain ⟨C, hC, H⟩ := @TauCeti.PDE.frozenCauchySolver_of_duhamel n (1 / 2 : ℝ≥0)
    (by norm_num) (by norm_num) l L hl
  refine ⟨48 * C, by positivity, ?_⟩
  rintro q ⟨A, hq⟩ hell τ hτ hτ1 f M hf hf0
  have hA := (hell 0 (by simp) 0 ⟨le_rfl, zero_le_one⟩).2
  simp only [hq] at hA
  refine plainSol_of_bundled hτ hC.le q f hf hf0 (fun f' _ => ?_)
  obtain ⟨w, hw0, hwP, nw⟩ := H hτ hτ1 (A : Matrix (Fin n) (Fin n) ℝ)
    (fun ξ => (hA ξ).1.trans_eq (toQuadraticForm'_eq_sum' A ξ).symm)
    (fun ξ => (toQuadraticForm'_eq_sum' A ξ).trans_le (hA ξ).2) f'
  refine ⟨w, hw0, fun x hx => absurd hx (by simp), fun x _ t => ?_, nw⟩
  rw [← hwP, euclideanParabolicOperatorL_apply]
  simp [hq, HolderSpace.const_apply, HolderSpace.zero_apply]
open TauCeti.PDE
end OMA.Mo455308
end ImportedMo455308R2Bridge
section ImportedH2Leaf
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Mo455308
open OMA.S_mo_455308
theorem h1_leaf : OMA.R_mo_455308_R2_H1_R1.H1 := by
  intro n hn B hB G hG l L hl hL
  have hB' : ∀ {F : Type} [NormedAddCommGroup F] (τ M : ℝ)
      (f : EuclideanSpace ℝ (Fin n) × ℝ → F), B τ M f ↔ PlainB τ M f := fun τ M f => hB _ τ M f
  have hG' : ∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ PlainG W l L δ 𝒜 := fun W l L δ 𝒜 =>
    (hG W l L δ 𝒜).trans (by simp only [hB']; exact Iff.rfl)
  exact (hG' _ _ _ _ _).mpr (frozen_plain l L hl hL)
end OMA.Mo455308
end ImportedH2Leaf
theorem OMA.solution : OMA.R_mo_455308_R2_H1_R1.H1 := OMA.Mo455308.h1_leaf
