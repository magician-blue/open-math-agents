import OMAReductions.R_mo_455308_R2_H1_R1
-- Step R2.H1.R1.H2 of mo-455308: the half-space model problem with zero lateral data, from the frozen heat inverse
-- Credit: @magician-blue
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Exp/Deriv.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Normed.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Two.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/EMetricSpace/Lipschitz.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Restriction.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Trace.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Normed/Operator/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Bilinear.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/CompSpatial.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/SmoothDomain.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/Matrix/ToQuadraticForm.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Order/Field/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/InnerProductSpace/Young.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/MaximumPrinciple/Parabolic/WholeSpace.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Operator.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ParabolicEllipticSchauder/CauchyProblem/FrozenSolver.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicMollifier.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/HalfSpaceCorrection.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/QSeeleyExtension.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicLocalization.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicContinuationProof/HalfSpaceExtension.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Holder/Equiv.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ParabolicEllipticSchauder/TimeShift.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicContinuationProof/HalfSpaceDirichlet.lean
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
theorem ext {p q : ParabolicSpaceTime E} (hspace : p.space = q.space)
    (htime : p.time = q.time) : p = q := by
  rw [← ofCoords_space_time p, ← ofCoords_space_time q, hspace, htime]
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
theorem slab_subset_slab {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    slab (E := E) a' b' ⊆ slab a b :=
  preimage_mono (Icc_subset_Icc ha hb)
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
theorem edist_eq (p q : ParabolicSpaceTime E) :
    edist p q = edist p.space q.space + edist p.time q.time ^ (1 / 2 : ℝ) := by
  simpa using edist_ofCoords p.space q.space p.time q.time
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
section ImportedTaucetiAnalysisSpecialfunctionsExpDeriv
section
namespace Real
theorem hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (a * y)) (a * exp (a * x)) x := by
  simpa only [mul_comm] using (hasDerivAt_const_mul a).exp
@[simp] theorem deriv_exp_mul (a x : ℝ) :
    deriv (fun y : ℝ => exp (a * y)) x = a * exp (a * x) :=
  (hasDerivAt_exp_mul a x).deriv
@[simp] theorem norm_fderiv_exp_mul (a x : ℝ) :
    ‖fderiv ℝ (fun y : ℝ => exp (a * y)) x‖ = |a| * exp (a * x) := by
  rw [← norm_deriv_eq_norm_fderiv, deriv_exp_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (exp_pos _)]
end Real
namespace TauCeti
section ExpComp
open Real Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {y : ℝ}
@[simp]
theorem differentiableAt_comp_exp_iff :
    DifferentiableAt ℝ (fun y ↦ f (exp y)) y ↔ DifferentiableAt ℝ f (exp y) := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.comp y differentiableAt_exp⟩
  have h' : DifferentiableAt ℝ (fun y ↦ f (exp y)) (log (exp y)) := by simpa using h
  refine (h'.comp (exp y) (differentiableAt_log (exp_pos y).ne')).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (exp_pos y)] with z hz
  simp [exp_log hz]
end ExpComp
end TauCeti
namespace ContinuousLinearMap
end ContinuousLinearMap
end
end ImportedTaucetiAnalysisSpecialfunctionsExpDeriv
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
theorem norm_compLipschitzL_le_one (hg : LipschitzWith 1 g) :
    ‖compLipschitzL (α := α) (Y := Y) g hg‖ ≤ 1 := by
  simpa using norm_compLipschitzL_le (α := α) (Y := Y) hg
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
theorem neg_apply (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (-f) p = -f p := by
  simpa only [valueL_apply, BoundedContinuousFunction.neg_apply] using
    congrArg (fun g : slab (E := E) a b →ᵇ F ↦ g p) (valueL.map_neg f)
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
theorem norm_timeDerivL_le_one :
    ‖timeDerivL (α := α) (E := E) (F := F) (hab := hab)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_timeDerivL_le f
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
section ImportedTaucetiTopologyEmetricspaceLipschitz
section
open Filter Set
open scoped ENNReal NNReal Topology
namespace TauCeti
end TauCeti
protected theorem LipschitzWith.inclusion {α : Type*} [PseudoEMetricSpace α] {s t : Set α}
    (h : s ⊆ t) : LipschitzWith 1 (Set.inclusion h) :=
  LipschitzWith.of_edist_le fun _ _ ↦ le_rfl
end
end ImportedTaucetiTopologyEmetricspaceLipschitz
section ImportedTaucetiAnalysisPdeParabolicHolderRestriction
section
noncomputable section
namespace TauCeti
open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
namespace ParabolicC2HolderSpace
section Restriction
variable {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
private def restrict (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace α E F hab' :=
  mk ((valueL f).compContinuous (ContinuousMap.inclusion (slab_subset_slab ha hb)))
    ((spatialFDerivL f).compContinuous (ContinuousMap.inclusion (slab_subset_slab ha hb)))
    (HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (slab_subset_slab ha hb))
      (spatialSecondFDerivL f))
    (HolderSpace.compLipschitzL _ (LipschitzWith.inclusion (slab_subset_slab ha hb))
      (timeDerivL f))
    (fun t x ↦ by
      simpa [ContinuousMap.inclusion] using
        f.hasSpatialFDerivAt (inclusion (Icc_subset_Icc ha hb) t) x)
    (fun t x ↦ by
      simpa [ContinuousMap.inclusion] using
        f.hasSpatialSecondFDerivAt (inclusion (Icc_subset_Icc ha hb) t) x)
    (fun x t ↦ by
      have h := (f.hasTimeDerivWithinAt x (inclusion (Icc_subset_Icc ha hb) t)).mono
        (Icc_subset_Icc ha hb)
      rw [HolderSpace.compLipschitzL_apply, inclusion_slabMk]
      refine h.congr_of_mem (fun s hs ↦ ?_) t.2
      simp [ContinuousMap.inclusion, timeExtension_def, projIcc_of_mem hab'.le hs,
        projIcc_of_mem hab.le (Icc_subset_Icc ha hb hs)])
private theorem restrict_apply (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') :
    restrict ha hb hab' f p = f (inclusion (slab_subset_slab ha hb) p) := by
  simp [restrict, ContinuousMap.inclusion]
private theorem norm_restrict_le (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ‖restrict ha hb hab' f‖ ≤ ‖f‖ := by
  have hH := HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := E →L[ℝ] E →L[ℝ] F)
    (X := slab (E := E) a b) (X' := slab (E := E) a' b')
    (LipschitzWith.inclusion (slab_subset_slab ha hb))
  have hT := HolderSpace.norm_compLipschitzL_le_one (α := α) (Y := F)
    (X := slab (E := E) a b) (X' := slab (E := E) a' b')
    (LipschitzWith.inclusion (slab_subset_slab ha hb))
  rw [norm_eq, norm_eq f, restrict, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
    timeDerivL_mk]
  gcongr
  · exact BoundedContinuousFunction.norm_compContinuous_le _ _
  · exact BoundedContinuousFunction.norm_compContinuous_le _ _
  · simpa using (HolderSpace.compLipschitzL _ _).le_of_opNorm_le hH (spatialSecondFDerivL f)
  · simpa using (HolderSpace.compLipschitzL _ _).le_of_opNorm_le hT (timeDerivL f)
def restrictL (hab' : a' < b') :
    ParabolicC2HolderSpace α E F hab →L[ℝ] ParabolicC2HolderSpace α E F hab' :=
  LinearMap.mkContinuous
    { toFun := restrict ha hb hab'
      map_add' f g := by apply ext; intro p; simp only [restrict_apply, add_apply]
      map_smul' c f := by apply ext; intro p; simp only [restrict_apply, smul_apply, RingHom.id_apply] }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_restrict_le ha hb hab' f
private theorem restrictL_eq_restrict (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    restrictL ha hb hab' f = restrict ha hb hab' f :=
  (rfl)
variable {ha hb} {hab' : a' < b'}
@[simp]
theorem restrictL_apply (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a' b') :
    restrictL ha hb hab' f p = f (inclusion (slab_subset_slab ha hb) p) := by
  rw [restrictL_eq_restrict, restrict_apply]
@[simp]
theorem spatialFDerivL_restrictL (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') : spatialFDerivL (restrictL ha hb hab' f) p =
      spatialFDerivL f (inclusion (slab_subset_slab ha hb) p) := by
  rw [restrictL_eq_restrict, restrict, spatialFDerivL_mk]
  simp [ContinuousMap.inclusion]
@[simp]
theorem spatialSecondFDerivL_restrictL (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') : spatialSecondFDerivL (restrictL ha hb hab' f) p =
      spatialSecondFDerivL f (inclusion (slab_subset_slab ha hb) p) := by
  rw [restrictL_eq_restrict, restrict, spatialSecondFDerivL_mk, HolderSpace.compLipschitzL_apply]
@[simp]
theorem timeDerivL_restrictL (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') : timeDerivL (restrictL ha hb hab' f) p =
      timeDerivL f (inclusion (slab_subset_slab ha hb) p) := by
  rw [restrictL_eq_restrict, restrict, timeDerivL_mk, HolderSpace.compLipschitzL_apply]
theorem norm_restrictL_apply_le (f : ParabolicC2HolderSpace α E F hab) :
    ‖restrictL ha hb hab' f‖ ≤ ‖f‖ := by
  rw [restrictL_eq_restrict]
  exact norm_restrict_le ha hb hab' f
@[simp]
theorem restrictL_self (f : ParabolicC2HolderSpace α E F hab) :
    restrictL le_rfl le_rfl hab f = f := by
  apply ext
  intro p
  simp
@[simp]
theorem restrictL_restrictL {a'' b'' : ℝ} {ha' : a' ≤ a''} {hb' : b'' ≤ b'}
    {hab'' : a'' < b''} (f : ParabolicC2HolderSpace α E F hab) :
    restrictL ha' hb' hab'' (restrictL ha hb hab' f) =
      restrictL (ha.trans ha') (hb'.trans hb) hab'' f := by
  apply ext
  intro p
  simp
end Restriction
section TimeReversal
variable {a' b' : ℝ} (T : ℝ) (ha : a' = T - b) (hb : b' = T - a)
variable {T ha hb}
end TimeReversal
end ParabolicC2HolderSpace
namespace ParabolicC1HolderSpace
section Restriction
variable {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
variable {ha hb}
end Restriction
section TimeReversal
variable {a' b' : ℝ} (T : ℝ) (ha : a' = T - b) (hb : b' = T - a)
variable {T ha hb}
end TimeReversal
end ParabolicC1HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderRestriction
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
theorem norm_lsmul_compHolder₂_const_le (f : HolderSpace α X ℝ) (c : F) :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ f (HolderSpace.const c)‖ ≤ ‖f‖ * ‖c‖ :=
  (norm_compHolder₂_apply_le _ f _).trans (mul_le_mul
    (mul_le_of_le_one_left (norm_nonneg f) ContinuousLinearMap.opNorm_lsmul_le)
    (HolderSpace.norm_const_le c) (norm_nonneg _) (norm_nonneg f))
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
section ImportedPaperlibAnalysisNonlinearparabolicregularitySmoothdomain
section
noncomputable section
namespace TauCeti.PDE
open Matrix
open scoped ContDiff Topology
section SmoothDomains
variable {n : ℕ}
section Projections
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
end Projections
end SmoothDomains
section HessianMatrix
variable {n : ℕ}
end HessianMatrix
section MatrixPartialAndParabolicity
variable {n : ℕ}
def IsUniformlyParabolicMatrix (lam₀ Lam₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2
theorem isUniformlyParabolicMatrix_iff {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyParabolicMatrix lam₀ Lam₀ A ↔
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  rw [IsUniformlyParabolicMatrix]
end MatrixPartialAndParabolicity
section ParabolicHolderAndCompatibility
variable {n : ℕ}
def parabolicDist (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2|
theorem parabolicDist_def (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z₁ z₂ = ‖z₁.1 - z₂.1‖ + Real.sqrt |z₁.2 - z₂.2| := by
  rw [parabolicDist]
theorem parabolicDist_nonneg (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 ≤ parabolicDist z₁ z₂ := by
  rw [parabolicDist_def]; positivity
@[simp]
theorem parabolicDist_self (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z z = 0 := by
  simp [parabolicDist_def]
theorem parabolicDist_comm (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist z₁ z₂ = parabolicDist z₂ z₁ := by
  rw [parabolicDist_def, parabolicDist_def, norm_sub_rev, abs_sub_comm]
end ParabolicHolderAndCompatibility
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularitySmoothdomain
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
section ImportedTaucetiAlgebraOrderFieldBasic
section
namespace TauCeti
theorem le_of_forall_mem_Ioc_mul_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a m C δ₀ : α} (hδ₀ : 0 < δ₀)
    (h : ∀ ε ∈ Set.Ioc 0 δ₀, a ≤ m + ε * C) : a ≤ m := by
  by_cases hC : 0 < C
  · by_contra! ham
    have hε := h (min δ₀ ((a - m) / (2 * C))) ⟨lt_min hδ₀ (by positivity), min_le_left _ _⟩
    have hle : min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / 2 :=
      calc min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / (2 * C) * C := by
            gcongr
            exact min_le_right _ _
        _ = (a - m) / 2 := by field_simp
    linarith
  · have hε := h δ₀ ⟨hδ₀, le_rfl⟩
    nlinarith
theorem le_of_forall_pos_mul_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a m C : α} (h : ∀ ε : α, 0 < ε → a ≤ m + ε * C) : a ≤ m :=
  le_of_forall_mem_Ioc_mul_le one_pos fun ε hε ↦ h ε hε.1
theorem sub_mul_mul_one_add_sq_neg_of_lt {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {c ε M r n : α} (hc : 1 ≤ c) (hε : 0 < ε)
    (hr : r ≤ M) (hn : M / ε < n) :
    r - ε * (c * (1 + n ^ 2)) < 0 := by
  have h2 : M < ε * n := by
    rw [← div_lt_iff₀' hε]
    linarith
  have h3 : n ≤ 1 + n ^ 2 := by
    nlinarith [sq_nonneg (n - 1)]
  have h4 : ε * (1 + n ^ 2) ≤ ε * (c * (1 + n ^ 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) hε.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]
end TauCeti
end
end ImportedTaucetiAlgebraOrderFieldBasic
section ImportedTaucetiAnalysisInnerproductspaceYoung
section
namespace TauCeti
open RCLike
open scoped InnerProductSpace
variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
theorem two_mul_re_inner_le_of_norm_le_mul_add_norm {x b : F} {β : ℝ}
    (hb : ‖b‖ ≤ β * (1 + ‖x‖)) : 2 * re ⟪x, b⟫_𝕜 ≤ 3 * β * (1 + ‖x‖ ^ 2) := by
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg b).trans hb) (by positivity)
  have h := (re_inner_le_norm (𝕜 := 𝕜) x b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg x))
  nlinarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖x‖ 1) hβ, mul_nonneg hβ (sq_nonneg ‖x‖)]
end TauCeti
end
end ImportedTaucetiAnalysisInnerproductspaceYoung
section ImportedTaucetiAnalysisPdeMaximumprincipleParabolicWholespace
section
namespace TauCeti
namespace PDE
open RealInnerProductSpace Set
open Filter Matrix Set
open scoped Topology
private theorem fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (d e : E) :
    fderiv ℝ (fun y => fderiv ℝ w y d) x e = fderiv ℝ (fderiv ℝ w) x e d := by
  have h := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply h (differentiableAt_const d)]
  simp
private theorem second_deriv_nonpos {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousAt g t) (hmax : IsLocalMax g t) : deriv (deriv g) t ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hg
  have heq : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [hmax, hmin] with s hs hs' using le_antisymm hs hs'
  simp [heq.deriv.deriv_eq] at h
private theorem locally_differentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E → F} {x : E}
    (hw : ContDiffAt ℝ 2 w x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
  (hw.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
private theorem hessian_diagonal_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (d : E) :
    fderiv ℝ (fderiv ℝ w) x d d ≤ 0 := by
  let line : ℝ → E := fun s => x + s • d
  have hline (s : ℝ) : HasDerivAt line d s := by
    simpa [line] using (((hasDerivAt_id s).smul_const d).const_add x)
  have h0 : line 0 = x := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 x) := h0 ▸ (hline 0).continuousAt
  have heq : deriv (w ∘ line) =ᶠ[𝓝 0] fun s => fderiv ℝ w (line s) d := by
    filter_upwards [ht.eventually (locally_differentiable hw)] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hmax' : IsLocalMax (w ∘ line) 0 :=
    (show IsLocalMax w (line 0) by simpa only [h0]).comp_continuous (hline 0).continuousAt
  have hc : ContinuousAt (w ∘ line) 0 := hw.continuousAt.comp_of_eq (hline 0).continuousAt h0
  have hsecond := second_deriv_nonpos hc hmax'
  rw [heq.deriv_eq] at hsecond
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y d) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hd' : HasDerivAt (fun s => fderiv ℝ w (line s) d)
      (fderiv ℝ (fun y => fderiv ℝ w y d) (line 0) d) 0 :=
    (show DifferentiableAt ℝ (fun y => fderiv ℝ w y d) (line 0) by
      simpa only [h0]).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  rw [hd'.deriv, h0, fderiv_eval hw] at hsecond
  exact hsecond
private theorem left_deriv_nonneg {g : ℝ → ℝ} {a d t : ℝ}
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
private theorem fderiv_fderiv_const_smul {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (c : 𝕜) (g : E → F) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 (c • g)) x = c • fderiv 𝕜 (fderiv 𝕜 g) x := by
  rw [fderiv_const_smul_field, fderiv_const_smul_field (𝕜 := 𝕜) (f := fderiv 𝕜 g), Pi.smul_apply]
private theorem fderiv_fderiv_norm_sq_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2)) y u v = 2 * inner ℝ u v := by
  have hsnd : fderiv ℝ (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2)) y =
      (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    rw [fderiv_norm_sq]
    exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv
  rw [hsnd]
  simp only [two_smul, _root_.add_apply]
  rw [innerSL_apply_apply]
  ring
section Spatial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem posSemidef_neg_fderiv_fderiv {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hneg : ∀ w, fderiv ℝ (fderiv ℝ f) x w w ≤ 0) :
    (Matrix.of fun i j ↦ -fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).PosSemidef := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hH (v w : EuclideanSpace ℝ ι) :
      H v w = ∑ i, ∑ j, v i * w j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v,
      ← (EuclideanSpace.basisFun ι ℝ).sum_repr w]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring)
  refine .of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; ext j) | (ext i : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext) | ext i j)
    simpa using hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
  · have h := hneg (WithLp.toLp 2 v)
    rw [hH] at h
    have : star v ⬝ᵥ ((Matrix.of fun i j ↦ -H (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) *ᵥ v) = -∑ i, ∑ j, v i * v j *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [dotProduct, mulVec, star_trivial, of_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
private theorem sum_mul_fderiv_fderiv_nonpos {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x)
    (hneg : ∀ w, fderiv ℝ (fderiv ℝ f) x w w ≤ 0) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ 0 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let M : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ -H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hM : M.PosSemidef := posSemidef_neg_fderiv_fderiv hf hneg
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hMv (i j : ι) : H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -∑ k, v k i * v k j := by
    have h := congrFun (congrFun hv i) j
    simp only [M, of_apply, Matrix.sum_apply, vecMulVec_apply, star_trivial] at h
    linarith
  have key : ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -∑ k, A.toQuadraticForm' (v k) := by
    simp only [hMv, toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    calc _ = ∑ i, ∑ k, ∑ j, A i j * -(v k i * v k j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [key, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ by simpa using hA (WithLp.toLp 2 (v k))
private theorem sum_mul_fderiv_fderiv_nonpos_of_isLocalMax {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ 0 :=
  sum_mul_fderiv_fderiv_nonpos hA hf (hessian_diagonal_nonpos hf hmax)
private theorem sum_mul_fderiv_fderiv_add_fderiv_add_smul {A : Matrix ι ι ℝ}
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (r : ℝ) (v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (f + r • g)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ (f + r • g) x v =
    (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x v) +
    r * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ g x v) := by
  have hg' : ContDiffAt ℝ 2 (r • g) x := hg.const_smul r
  have h2 : fderiv ℝ (fderiv ℝ (f + r • g)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ (r • g)) x := by
    (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; ext w) | (ext v : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro w; try ext) | ext v w)
    simpa [iteratedFDeriv_two_apply] using
      congrArg (· ![v, w]) (iteratedFDeriv_add_apply hf hg')
  rw [h2, fderiv_fderiv_const_smul, fderiv_add (hf.differentiableAt two_ne_zero)
    (hg'.differentiableAt two_ne_zero), fderiv_const_smul_field]
  simp only [_root_.add_apply, Pi.smul_apply, _root_.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h : ∑ i, ∑ j, A i j * (r * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) = ∑ i, ∑ j, r * (A i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]
  ring
private theorem sum_mul_fderiv_fderiv_add_fderiv_norm_sq {A : Matrix ι ι ℝ}
    {x v : EuclideanSpace ℝ ι} :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x v = 2 * A.trace + 2 * ⟪x, v⟫ := by
  simp only [fderiv_fderiv_norm_sq_apply]
  simp [EuclideanSpace.inner_single_left, Matrix.trace, Finset.mul_sum, mul_comm]
private theorem deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_of_eq_exp_neg_mul_mul_sub
    {A : Matrix ι ι ℝ} {u w : ℝ → EuclideanSpace ℝ ι → ℝ} {c γ M F t : ℝ} {x v : EuclideanSpace ℝ ι}
    (hw : ∀ s y, w s y = Real.exp (-(γ * s)) * u s y - (M + s * F))
    (hc : c ≤ γ) (hγt : 0 ≤ γ * t) (hMF : 0 ≤ M + t * F) (hF : 0 ≤ F)
    (hcd : ContDiffAt ℝ 2 (u t) x) (hdiff : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x v + c * u t x + F) :
    deriv (fun s ↦ w s x) t ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (w t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (w t) x v + (c - γ) * w t x := by
  set e := Real.exp (-(γ * t))
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hwt : w t = (fun _ ↦ -(M + t * F)) + e • u t := funext fun y ↦ by
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    ring
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(γ * s))) (-γ * e) t := by
    simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul γ).neg.exp
  have hderiv : deriv (fun s ↦ w s x) t = -γ * e * u t x + e * deriv (fun s ↦ u s x) t - F := by
    simp only [hw]
    rw [((hexp.fun_mul hdiff.hasDerivAt).fun_sub
      (((hasDerivAt_id' t).mul_const F).const_add M)).deriv]
    ring
  rw [hderiv, hwt, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const hcd]
  simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcγ : (c - γ) * (M + t * F) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hMF
  nlinarith [mul_le_mul_of_nonneg_left hsub he.le, mul_le_mul_of_nonneg_right he1 hF]
end Spatial
section Cylinder
variable {X : Type*} [TopologicalSpace X] {K : Set X} {T : ℝ} {u : ℝ → X → ℝ}
private theorem le_of_continuousOn_of_forall_mem_Ico_le {m : ℝ} {x : X}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K)) (hx : x ∈ K)
    (hinit : u 0 x ≤ m) (hlt : ∀ s ∈ Ico 0 T, u s x ≤ m) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → u t x ≤ m := by
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hlt t ⟨ht.1, htT⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · exact h0 ▸ hinit
  have hcw : ContinuousWithinAt (fun s ↦ u s x) (Ico 0 t) t :=
    ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hx⟩) t ht).mono
      Ico_subset_Icc_self
  exact hcw.closure_le (by rw [closure_Ico hpos.ne]; exact ht) continuousWithinAt_const hlt
end Cylinder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T Lam β γ : ℝ}
private theorem not_forall_sub_mul_exp_mul_le
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    {ε : ℝ} (hε : 0 < ε) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) {x₀ : EuclideanSpace ℝ ι}
    (hu₀ : 0 < u t₀ x₀) :
    ¬∀ s ∈ Icc 0 t₀, ∀ y, u s y - ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * s) * (1 + ‖y‖ ^ 2)) ≤
      u t₀ x₀ - ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * t₀) * (1 + ‖x₀‖ ^ 2)) := by
  intro hglob
  set K := 2 * |Lam| + 3 * |β| + 1
  set e := Real.exp (K * t₀)
  have he : 0 < e := Real.exp_pos _
  set q := ‖x₀‖
  set f : EuclideanSpace ℝ ι → ℝ := u t₀ + (-(ε * e)) • fun y ↦ ‖y‖ ^ 2
  have hf : ∀ y, f y = u t₀ y - ε * (e * (1 + ‖y‖ ^ 2)) + ε * e := fun y ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfmax : IsLocalMax f x₀ := Filter.Eventually.of_forall fun y ↦ by
    rw [hf, hf]
    linarith [hglob t₀ ⟨ht₀.1.le, le_rfl⟩ y]
  have hnormcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x₀ :=
    contDiff_norm_sq ℝ |>.contDiffAt
  have hfcd : ContDiffAt ℝ 2 f x₀ := (hcd ht₀ x₀).add (hnormcd.const_smul (-(ε * e)))
  have hLf : ∑ i, ∑ j, a t₀ x₀ i j * fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x₀ (b t₀ x₀) ≤ 0 := by
    rw [hfmax.fderiv_eq_zero, _root_.zero_apply, add_zero]
    exact sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha ht₀ x₀) hfcd hfmax
  rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd ht₀ x₀) hnormcd,
    sum_mul_fderiv_fderiv_add_fderiv_norm_sq] at hLf
  have hg := (hdiff ht₀ x₀).hasDerivAt.sub
    (((Real.hasDerivAt_exp_mul K t₀).mul_const (1 + q ^ 2)).const_mul ε)
  have htime := left_deriv_nonneg ht₀.1 hg (fun s hs ↦ hglob s hs x₀)
  have hcu : c t₀ x₀ * u t₀ x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hc ht₀ x₀) hu₀.le
  have htr' : (a t₀ x₀).trace ≤ |Lam| * (1 + q ^ 2) :=
    (htr ht₀ x₀).trans (mul_le_mul_of_nonneg_right (le_abs_self Lam) (by positivity))
  have hinner : 2 * ⟪x₀, b t₀ x₀⟫ ≤ 3 * |β| * (1 + q ^ 2) := by
    simpa using two_mul_re_inner_le_of_norm_le_mul_add_norm (𝕜 := ℝ)
      ((hb ht₀ x₀).trans (mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity)))
  have hεe : 0 < ε * e := mul_pos hε he
  have hkey := hsub ht₀ x₀
  have hpos : 0 < ε * e * (1 + q ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left htr' hεe.le, mul_le_mul_of_nonneg_left hinner hεe.le]
private theorem le_mul_exp_mul_of_deriv_le_of_nonpos
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) {ε : ℝ} (hε : 0 < ε) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T)
    (x₁ : EuclideanSpace ℝ ι) :
    u t₁ x₁ ≤ ε * (Real.exp ((2 * |Lam| + 3 * |β| + 1) * t₁) * (1 + ‖x₁‖ ^ 2)) := by
  set K := 2 * |Lam| + 3 * |β| + 1
  have hK : 0 < K := by positivity
  set w : ℝ × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ u p.1 p.2 - ε * (Real.exp (K * p.1) * (1 + ‖p.2‖ ^ 2))
  obtain ⟨Mu, hMu⟩ := hbdd
  have hsub' : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2.le
  set R := |Mu| / ε + 1
  have hout : ∀ ⦃s⦄, s ∈ Icc 0 t₁ → ∀ y, R < ‖y‖ → w (s, y) < 0 := fun s hs y hy ↦
    sub_mul_mul_one_add_sq_neg_of_lt (Real.one_le_exp (mul_nonneg hK.le hs.1)) hε
      (hMu ⟨(s, y), ⟨hsub' hs, mem_univ y⟩, rfl⟩)
      ((div_le_div_of_nonneg_right (le_abs_self _) hε.le).trans_lt ((lt_add_one _).trans hy))
  by_contra hlt
  have hw₁ : 0 < w (t₁, x₁) := by simp only [w]; linarith
  have hx₁ : x₁ ∈ Metric.closedBall 0 R := by
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact (hout ⟨ht₁.1, le_rfl⟩ x₁ (not_le.mp h)).not_gt hw₁
  have hwcont : ContinuousOn w (Icc 0 t₁ ×ˢ Metric.closedBall 0 R) :=
    ((hcont.mono (prod_mono hsub' (subset_univ _)))).sub
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
        ε * (Real.exp (K * p.1) * (1 + ‖p.2‖ ^ 2))).continuousOn |>.mono
      (prod_mono le_rfl (subset_univ _))
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, -⟩, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R)).exists_isMaxOn
      ⟨(t₁, x₁), ⟨ht₁.1, le_rfl⟩, hx₁⟩ hwcont
  have hw₀ : 0 < w (t₀, x₀) := hw₁.trans_le (hmax ⟨⟨ht₁.1, le_rfl⟩, hx₁⟩)
  have hglob : ∀ ⦃s⦄, s ∈ Icc 0 t₁ → ∀ y, w (s, y) ≤ w (t₀, x₀) := by
    intro s hs y
    by_cases hy : ‖y‖ ≤ R
    · exact hmax ⟨hs, mem_closedBall_zero_iff.mpr hy⟩
    · exact ((hout hs y (not_le.mp hy)).trans hw₀).le
  rcases ht₀.1.eq_or_lt with h0 | hpos
  · subst h0
    have : w (0, x₀) < 0 := by
      have := hinit x₀
      simp only [w, mul_zero, Real.exp_zero, one_mul]
      nlinarith [sq_nonneg ‖x₀‖]
    exact this.not_gt hw₀
  have hu₀ : 0 < u t₀ x₀ := by
    have : 0 < ε * (Real.exp (K * t₀) * (1 + ‖x₀‖ ^ 2)) := by positivity
    simp only [w] at hw₀
    linarith
  exact not_forall_sub_mul_exp_mul_le ha htr hb hc hcd hdiff hsub hε
    ⟨hpos, ht₀.2.trans_lt ht₁.2⟩ hu₀ fun s hs y ↦ hglob ⟨hs.1, hs.2.trans ht₀.2⟩ y
private theorem nonpos_of_deriv_le_of_nonpos
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ 0)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x)
    (hinit : ∀ x, u 0 x ≤ 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ 0 := by
  intro t ht x
  refine le_of_continuousOn_of_forall_mem_Ico_le hcont (mem_univ x) (hinit x) (fun s hs ↦ ?_) ht
  refine le_of_forall_pos_mul_le (C := Real.exp ((2 * |Lam| + 3 * |β| + 1) * s) * (1 + ‖x‖ ^ 2))
    fun ε hε ↦ ?_
  rw [zero_add]
  exact le_mul_exp_mul_of_deriv_le_of_nonpos ha htr hb hc hcont hbdd hcd hdiff hsub hinit hε hs x
theorem le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam * (1 + ‖x‖ ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ) {M F : ℝ} (hM : 0 ≤ M)
    (hF : 0 ≤ F)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hsub : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t ≤
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + c t x * u t x + F)
    (hinit : ∀ x, u 0 x ≤ M) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ Real.exp (γ * t) * (M + t * F) := by
  set w : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun t ↦ (fun _ ↦ -(M + t * F)) + Real.exp (-(γ * t)) • u t
  have hw : ∀ t x, w t x = Real.exp (-(γ * t)) * u t x - (M + t * F) := fun t x ↦ by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwcont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun p _ ↦ hw p.1 p.2
    exact (((by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      Real.exp (-(γ * p.1))).continuousOn.mul hcont).sub
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ M + p.1 * F).continuousOn)
  have hwbdd : BddAbove (Function.uncurry w '' Icc 0 T ×ˢ univ) := by
    obtain ⟨Mu, hMu0, hMu⟩ := hbdd.exists_ge 0
    refine ⟨Mu, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    have h1 : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have h2 : u t x ≤ Mu := hMu _ ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, hw]
    nlinarith [ht.1, mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(γ * t))).le,
      mul_le_mul_of_nonneg_right h1 hMu0]
  have hwle := nonpos_of_deriv_le_of_nonpos (u := w) (c := fun t x ↦ c t x - γ) ha htr hb
    (fun t ht x ↦ sub_nonpos.mpr (hc ht x)) hwcont hwbdd
    (fun t ht x ↦ contDiffAt_const.add ((hcd ht x).const_smul (Real.exp (-(γ * t)))))
    (fun t ht x ↦ by
      simp only [hw]
      fun_prop (disch := exact hdiff ht x))
    (fun t ht x ↦ deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_of_eq_exp_neg_mul_mul_sub hw
      (hc ht x) (mul_nonneg hγ ht.1.le) (add_nonneg hM (mul_nonneg ht.1.le hF)) hF (hcd ht x)
      (hdiff ht x) (hsub ht x))
    (fun x ↦ by simpa [hw] using hinit x)
  intro t ht x
  have h := hwle ht x
  rwa [hw, sub_nonpos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
end PDE
end TauCeti
end
end ImportedTaucetiAnalysisPdeMaximumprincipleParabolicWholespace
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
theorem parabolicOperatorL_def :
    parabolicOperatorL (ht := ht) hα A B C = timeDerivL - spatialOperatorL hα A B C := (rfl)
@[simp]
theorem parabolicOperatorL_apply (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    parabolicOperatorL hα A B C u p =
      timeDerivL u p - (A p (spatialSecondFDerivL u p) + B p (spatialFDerivL u p) +
        C p (u p)) := by
  simp [parabolicOperatorL]
theorem norm_spatialOperatorL_apply_le (u : ParabolicC2HolderSpace α E F ht) :
    ‖spatialOperatorL hα A B C u‖ ≤
      ‖A‖ * ‖spatialSecondFDerivL u‖ + ‖B‖ * ‖spatialFDerivHolderL hα u‖ +
        ‖C‖ * ‖valueHolderL hα u‖ := by
  have hA := ContinuousLinearMap.norm_id_compHolder₂_apply_le A (spatialSecondFDerivL u)
  have hB := ContinuousLinearMap.norm_id_compHolder₂_apply_le B (spatialFDerivHolderL hα u)
  have hC := ContinuousLinearMap.norm_id_compHolder₂_apply_le C (valueHolderL hα u)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)
theorem norm_spatialOperatorL_le :
    ‖spatialOperatorL (ht := ht) hα A B C‖ ≤ ‖A‖ + 24 * (‖B‖ + ‖C‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h₂ := norm_spatialSecondFDerivL_le u
  have h₁ := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα u one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at h₁
  have hv := norm_valueL_le u
  have hDu := norm_nonneg (spatialFDerivHolderL hα u)
  have hu := norm_nonneg (valueHolderL hα u)
  have hL := norm_spatialOperatorL_apply_le (A := A) (B := B) (C := C) hα u
  nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg A),
    mul_le_mul_of_nonneg_left (show ‖spatialFDerivHolderL hα u‖ ≤ 24 * ‖u‖ by linarith)
      (norm_nonneg B),
    mul_le_mul_of_nonneg_left (show ‖valueHolderL hα u‖ ≤ 24 * ‖u‖ by linarith) (norm_nonneg C)]
theorem norm_parabolicOperatorL_le :
    ‖parabolicOperatorL (ht := ht) hα A B C‖ ≤ 1 + ‖A‖ + 24 * (‖B‖ + ‖C‖) := by
  rw [parabolicOperatorL_def, add_assoc]
  exact (norm_sub_le _ _).trans (add_le_add norm_timeDerivL_le_one (norm_spatialOperatorL_le hα))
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
theorem norm_euclideanSecondOrderCoeff_le
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanSecondOrderCoeff a‖ ≤ ∑ i, ∑ j, ‖a i j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_))
  have he : ‖(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ by
      simpa using H.le_opNorm₂ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  exact (ContinuousLinearMap.norm_lsmul_compHolder₂_const_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)
theorem norm_euclideanFirstOrderCoeff_le
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanFirstOrderCoeff b‖ ≤ ∑ i, ‖b i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have he : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using v.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  exact (ContinuousLinearMap.norm_lsmul_compHolder₂_const_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)
omit [DecidableEq ι] in
theorem norm_euclideanZerothOrderCoeff_le
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanZerothOrderCoeff c‖ ≤ ‖c‖ :=
  (ContinuousLinearMap.norm_lsmul_compHolder₂_const_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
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
theorem euclideanParabolicOperatorL_def :
    euclideanParabolicOperatorL (ht := ht) hα a b c =
      parabolicOperatorL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
        (euclideanZerothOrderCoeff c) := (rfl)
@[simp]
theorem euclideanParabolicOperatorL_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    euclideanParabolicOperatorL hα a b c u p = timeDerivL u p -
      (∑ i, ∑ j, a i j p * spatialSecondFDerivL u p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i p * spatialFDerivL u p (EuclideanSpace.single i 1) +
        c p * u p) := by
  simp [euclideanParabolicOperatorL]
private theorem hasDerivAt_shift (u : ParabolicC2HolderSpace α E F ht) (x : E) {t : ℝ}
    (h : t ∈ Ioo 0 (t₁ - t₀)) :
    HasDerivAt (fun s ↦ u (slabMk x (projIcc t₀ t₁ ht.le (s + t₀))))
      (timeDerivL u (slabMk x (projIcc t₀ t₁ ht.le (t + t₀)))) t := by
  have hτ : ((projIcc t₀ t₁ ht.le (t + t₀) : Icc t₀ t₁) : ℝ) = t + t₀ :=
    congrArg Subtype.val (projIcc_of_mem ht.le ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hd := (u.hasTimeDerivWithinAt x (projIcc t₀ t₁ ht.le (t + t₀))).hasDerivAt
    (Icc_mem_nhds (by rw [hτ]; linarith [h.1]) (by rw [hτ]; linarith [h.2]))
  rw [hτ, timeExtension_def] at hd
  exact hd.comp_add_const t t₀
private theorem shift_operator_eq (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    {t : ℝ} (h : t ∈ Ioo 0 (t₁ - t₀)) (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ u (slabMk x (projIcc t₀ t₁ ht.le (s + t₀)))) t -
      (∑ i, ∑ j, (Matrix.of fun i j ↦ a i j (slabMk x (projIcc t₀ t₁ ht.le (t + t₀)))) i j *
          fderiv ℝ (fderiv ℝ fun y ↦ u (slabMk y (projIcc t₀ t₁ ht.le (t + t₀)))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ u (slabMk y (projIcc t₀ t₁ ht.le (t + t₀)))) x
          (∑ i, b i (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))) • EuclideanSpace.single i 1) +
        c (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))) *
          u (slabMk x (projIcc t₀ t₁ ht.le (t + t₀)))) =
      euclideanParabolicOperatorL hα a b c u (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))) := by
  rw [(hasDerivAt_shift u x h).deriv, u.fderiv_fderiv_eq, u.fderiv_eq,
    euclideanParabolicOperatorL_apply]
  simp only [Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
theorem le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {γ : ℝ} (hc : ∀ p, c p ≤ γ) (hγ : 0 ≤ γ) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hP : ∀ p, euclideanParabolicOperatorL hα a b c u p ≤ K)
    (hinit : ∀ x, u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) ≤ M)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    u p ≤ Real.exp (γ * (slabTime p - t₀)) * (M + (slabTime p - t₀) * K) := by
  have hcont : Continuous fun z : ℝ × EuclideanSpace ℝ ι ↦
      u (slabMk z.2 (projIcc t₀ t₁ ht.le (z.1 + t₀))) :=
    (valueL u).continuous.comp (continuous_slabMk.comp (continuous_snd.prodMk
      ((continuous_projIcc (h := ht.le)).comp (continuous_fst.add continuous_const))))
  have hbdd : Bornology.IsBounded (Set.range fun z : ℝ × EuclideanSpace ℝ ι ↦
      u (slabMk z.2 (projIcc t₀ t₁ ht.le (z.1 + t₀)))) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨‖valueL u‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa using (valueL u).norm_coe_le_norm _
  have key :=
    PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
      (u := fun t x ↦ u (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))))
      (a := fun t x ↦ Matrix.of fun i j ↦ a i j (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))))
      (b := fun t x ↦
        ∑ i, b i (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))) • EuclideanSpace.single i 1)
      (c := fun t x ↦ c (slabMk x (projIcc t₀ t₁ ht.le (t + t₀))))
      (T := t₁ - t₀) (Lam := ∑ i, ‖a i i‖) (β := ∑ i, ‖b i‖)
      (fun t _ x ξ ↦ ha _ ξ)
      (fun t _ x ↦ by
        have hx : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
        have h₀ : 0 ≤ ∑ i, ‖a i i‖ := by positivity
        calc _ ≤ ∑ i, ‖a i i‖ := Finset.sum_le_sum fun i _ ↦
                (le_abs_self _).trans (HolderSpace.norm_apply_le (a i i) _)
          _ ≤ _ := le_mul_of_one_le_right h₀ hx)
      (fun t _ x ↦ by
        have h₀ : 0 ≤ ∑ i, ‖b i‖ := by positivity
        calc _ ≤ ∑ i, ‖b i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                simpa [norm_smul] using HolderSpace.norm_apply_le (b i) _)
          _ ≤ _ := le_mul_of_one_le_right h₀ (by linarith [norm_nonneg x]))
      (fun t _ x ↦ hc _) hγ hM hK hcont.continuousOn
      (hbdd.subset (image_subset_range _ _)).bddAbove
      (fun t _ x ↦ (u.contDiff_spatialSlice _).contDiffAt)
      (fun t h x ↦ (hasDerivAt_shift u x h).differentiableAt)
      (fun t h x ↦ sub_le_iff_le_add'.1 ((shift_operator_eq hα u h x).trans_le (hP _)))
      (fun x ↦ by simpa using hinit x)
  have hp : slabTime p - t₀ ∈ Icc 0 (t₁ - t₀) :=
    ⟨by linarith [(slabTime p).2.1], by linarith [(slabTime p).2.2]⟩
  have hτ : projIcc t₀ t₁ ht.le (slabTime p - t₀ + t₀) = slabTime p := by
    rw [sub_add_cancel, projIcc_val]
  simpa only [hτ, slabMk_space_slabTime] using key hp (p : ParabolicSpaceTime _).space
theorem abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {γ : ℝ} (hc : ∀ p, c p ≤ γ) (hγ : 0 ≤ γ) {M K : ℝ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (hP : ∀ p, |euclideanParabolicOperatorL hα a b c u p| ≤ K)
    (hinit : ∀ x, |u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)| ≤ M)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) :
    |u p| ≤ Real.exp (γ * (slabTime p - t₀)) * (M + (slabTime p - t₀) * K) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hinit 0)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hP (slabMk 0 ⟨t₀, left_mem_Icc.2 ht.le⟩))
  have hge := le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le hα ha hc hγ hM hK (-u)
    (fun q ↦ by rw [map_neg, HolderSpace.neg_apply]; exact neg_le.1 (abs_le.1 (hP q)).1)
    (fun x ↦ by rw [neg_apply]; exact neg_le.1 (abs_le.1 (hinit x)).1) p
  rw [neg_apply] at hge
  exact abs_le.2 ⟨neg_le.1 hge, le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le hα ha hc
    hγ hM hK u (fun q ↦ (abs_le.1 (hP q)).2) (fun x ↦ (abs_le.1 (hinit x)).2) p⟩
theorem eq_of_euclideanParabolicOperatorL_eq
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {u v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht}
    (hP : euclideanParabolicOperatorL hα a b c u = euclideanParabolicOperatorL hα a b c v)
    (hinit : ∀ x, u (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) =
      v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)) :
    u = v := by
  apply ParabolicC2HolderSpace.ext
  intro p
  have h := abs_le_exp_mul_mul_add_mul_of_abs_euclideanParabolicOperatorL_le hα ha
    (fun q ↦ (le_abs_self _).trans (HolderSpace.norm_apply_le c q)) (norm_nonneg c)
    (b := b) (M := 0) (K := 0) (u - v)
    (fun q ↦ by simp only [map_sub, hP, sub_self, HolderSpace.zero_apply, abs_zero, le_refl])
    (fun x ↦ by simp [hinit]) p
  simpa [sub_apply, sub_eq_zero] using h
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
section ImportedPaperlibAnalysisNonlinearparabolicregularityParabolicmollifier
section
noncomputable section
namespace TauCeti.PDE
open Filter Function Metric Set Topology MeasureTheory
open scoped ContDiff NNReal Interval
variable {n : ℕ}
section FDerivGlue
theorem hasFDerivAt_of_partialDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} {df : Fin n → EuclideanSpace ℝ (Fin n) → E}
    {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hpart : ∀ i : Fin n, ∀ y ∈ U,
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1)) (df i y) 0)
    (hcont : ∀ i : Fin n, ContinuousAt (df i) x₀) :
    HasFDerivAt f (∑ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)) x₀ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    ∑ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let ε : ℝ := c / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hδ₂_ex : ∀ i : Fin n, ∃ δ > 0, ∀ y ∈ ball x₀ δ, ‖df i y - df i x₀‖ ≤ ε := fun i ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont i) ε hε_pos
    exact ⟨δ, hδ, fun y hy ↦ by rw [← dist_eq_norm]; exact (h hy).le⟩
  choose δ_f hδf_pos hδf_bd using hδ₂_ex
  let S_δ : Finset ℝ := insert δ₁ (Finset.univ.image δ_f)
  have hS_ne : S_δ.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S_δ.min' hS_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδ₁_pos
    · rcases Finset.mem_image.mp hr' with ⟨i, -, rfl⟩
      exact hδf_pos i
  have hδ_le₁ : δ ≤ δ₁ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_le_f : ∀ i : Fin n, δ ≤ δ_f i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ_pos) ?_
  intro h hh
  rw [mem_ball_zero_iff] at hh
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    x₀ + ∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0
  have hz0 : z 0 = x₀ := by simp [z]
  have hzn : z n = x₀ + h := by
    dsimp only [z]
    congr 1
    have hsum : ∑ i : Fin n, (if (i : ℕ) < n then h i • e i else 0) =
        ∑ i : Fin n, h i • e i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hsum]
    (first | ext j | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext))
    simp [e, Pi.single_apply]
  have hz_step : ∀ (k : ℕ) (hk : k < n),
      z (k + 1) = z k + h ⟨k, hk⟩ • e ⟨k, hk⟩ := fun k hk ↦ by
    dsimp only [z]
    rw [add_assoc]
    congr 1
    have hsing : h ⟨k, hk⟩ • e ⟨k, hk⟩ =
        ∑ i : Fin n, if i = ⟨k, hk⟩ then h i • e i else 0 := by simp
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (i : ℕ) < k
    · have h1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      simp [hlt, h1, hne]
    · by_cases heq : (i : ℕ) = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq; subst hfin; simp
      · have h1 : ¬ (i : ℕ) < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ heq (congrArg Fin.val h')
        simp [hlt, h1, hne]
  have hseg_ball : ∀ (k : ℕ) (hk : k < n) (s : ℝ), s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩) →
      z k + s • e ⟨k, hk⟩ ∈ ball x₀ δ := fun k hk s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    have hs_abs : |s| ≤ |h ⟨k, hk⟩| := by
      rcases le_total 0 (h ⟨k, hk⟩) with h0 | h0
      · rw [uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have hsub : z k + s • e ⟨k, hk⟩ - x₀ =
        (∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩ := by
      dsimp only [z]; abel
    rw [hsub]
    have hcoord : ∀ j : Fin n,
        |((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩) j| ≤ |h j| := by
      intro j
      have heval : ((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩) j =
          (if (j : ℕ) < k then h j else 0) + (if j = ⟨k, hk⟩ then s else 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
        congr 1
        · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro b _ hbj; split_ifs <;> simp [hbj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · simp [hj]
      rw [heval]
      by_cases hlt : (j : ℕ) < k
      · have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [hlt, hne]
      · by_cases hj : j = ⟨k, hk⟩
        · subst hj; simpa [hlt] using hs_abs
        · simp [hlt, hj]
    have hsq_le : ‖(∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩‖ ^ 2 ≤
        ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    have hnorm_le : ‖(∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩‖ ≤
        ‖h‖ := by
      nlinarith [norm_nonneg ((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) +
        s • e ⟨k, hk⟩), norm_nonneg h]
    exact hnorm_le.trans_lt hh
  have hstep_bd : ∀ (k : ℕ) (hk : k < n),
      ‖f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀‖ ≤ ε * ‖h‖ := fun k hk ↦ by
    let g : ℝ → E := fun s ↦ f (z k + s • e ⟨k, hk⟩) - s • df ⟨k, hk⟩ x₀
    have hg_diff : ∀ s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩),
        HasDerivAt g (df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀) s := fun s hs ↦ by
      have hmemU : z k + s • e ⟨k, hk⟩ ∈ U :=
        hball₁ (Metric.ball_subset_ball hδ_le₁ (hseg_ball k hk s hs))
      have h1 := hpart ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) hmemU
      have hshift : HasDerivAt (fun r : ℝ ↦ f (z k + r • e ⟨k, hk⟩))
          (df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩)) s := by
        have hcomp := h1.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
        simpa [Function.comp_def, e, add_assoc, ← add_smul] using hcomp
      have hlin : HasDerivAt (fun r : ℝ ↦ r • df ⟨k, hk⟩ x₀) (df ⟨k, hk⟩ x₀) s := by
        simpa using (hasDerivAt_id s).smul_const (df ⟨k, hk⟩ x₀)
      exact hshift.sub hlin
    have hg_bd : ∀ s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩),
        ‖df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀‖ ≤ ε := fun s hs ↦
      hδf_bd ⟨k, hk⟩ _ (Metric.ball_subset_ball (hδ_le_f ⟨k, hk⟩) (hseg_ball k hk s hs))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s ↦ df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀)
      (s := uIcc (0 : ℝ) (h ⟨k, hk⟩)) (C := ε)
      (fun s hs ↦ (hg_diff s hs).hasDerivWithinAt) hg_bd
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    have hg_sub : g (h ⟨k, hk⟩) - g 0 =
        f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀ := by
      dsimp only [g]; rw [hz_step k hk, zero_smul, add_zero, zero_smul, sub_zero]; abel
    rw [hg_sub, sub_zero, Real.norm_eq_abs] at hmvt
    have habs_le : |h ⟨k, hk⟩| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h ⟨k, hk⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left habs_le hε_pos.le)
  have htele : f (x₀ + h) - f x₀ - L h =
      ∑ k : Fin n, (f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀) := by
    have hL : L h = ∑ k : Fin n, h k • df k x₀ := by
      simp [L, ContinuousLinearMap.smulRight_apply]
    have hsum_f : ∑ k : Fin n, (f (z (k.1 + 1)) - f (z k.1)) = f (z n) - f (z 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (z (k + 1)) - f (z k)) n]
      exact Finset.sum_range_sub (fun k ↦ f (z k)) n
    rw [Finset.sum_sub_distrib, hsum_f, hzn, hz0, hL]
  rw [htele]
  calc ‖∑ k : Fin n, (f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀)‖
      ≤ ∑ k : Fin n, ‖f (z (k.1 + 1)) - f (z k.1) - h k • df k x₀‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ε * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep_bd k.1 k.2
    _ = (n : ℝ) * ε * ‖h‖ := by simp [mul_assoc]
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        dsimp only [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith
theorem hasFDerivAt_of_ne_last_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → E}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hcont_f : Continuous f) (hcont_L : ContinuousAt L x₀)
    (hfd : ∀ x, x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ 0 → HasFDerivAt f (L x) x) :
    HasFDerivAt f (L x₀) x₀ := by
  let il : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  by_cases hx0 : x₀ il ≠ 0
  · exact hfd x₀ hx0
  · have hx0 : x₀ il = 0 := not_ne_iff.mp hx0
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hL_bd⟩ := Metric.continuousAt_iff.mp hcont_L c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (half_pos hδ_pos)) ?_
    intro h hh
    rw [mem_ball_zero_iff] at hh
    let e_l : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single il 1
    have he_norm : ‖e_l‖ = 1 := by simp [e_l]
    let sgn : ℝ := if 0 ≤ h il then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have happrox : ∀ η : ℝ, 0 < η → η < δ / 4 →
        ‖f (x₀ + (sgn * η) • e_l + h) - f (x₀ + (sgn * η) • e_l) - L x₀ h‖ ≤ c * ‖h‖ := by
      intro η hη_pos hη_lt
      let xη : EuclideanSpace ℝ (Fin n) := x₀ + (sgn * η) • e_l
      let γ : ℝ → E := fun t ↦ f (xη + t • h) - t • L x₀ h
      have hγ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt γ ((L (xη + t • h) - L x₀) h) t := fun t ht ↦ by
        have hne : (xη + t • h) il ≠ 0 := by
          simp only [xη, e_l, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, mul_one, hx0, zero_add]
          dsimp only [sgn]
          split_ifs with h0
          · have : 0 ≤ t * h il := mul_nonneg ht.1 h0
            linarith
          · have hlt0 : h il < 0 := lt_of_not_ge h0
            have : t * h il ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hlt0.le
            linarith
        have h1 : HasFDerivAt f (L (xη + t • h)) (xη + t • h) := hfd _ hne
        have hpath : HasDerivAt (fun r : ℝ ↦ xη + r • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add xη
        have hcomp : HasDerivAt (fun r : ℝ ↦ f (xη + r • h)) (L (xη + t • h) h) t :=
          h1.comp_hasDerivAt t hpath
        have hlin : HasDerivAt (fun r : ℝ ↦ r • L x₀ h) (L x₀ h) t := by
          simpa using (hasDerivAt_id t).smul_const (L x₀ h)
        exact (hcomp.sub hlin).congr_deriv (by simp)
      have hγ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖(L (xη + t • h) - L x₀) h‖ ≤ c * ‖h‖ := fun t ht ↦ by
        have hball : xη + t • h ∈ ball x₀ δ := by
          rw [mem_ball, dist_eq_norm]
          have hsub : xη + t • h - x₀ = (sgn * η) • e_l + t • h := by dsimp only [xη]; abel
          rw [hsub]
          calc ‖(sgn * η) • e_l + t • h‖
              ≤ ‖(sgn * η) • e_l‖ + ‖t • h‖ := norm_add_le _ _
            _ = η + t * ‖h‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs,
                  abs_of_pos hη_pos, he_norm, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring
            _ ≤ η + 1 * ‖h‖ := by nlinarith [ht.2, norm_nonneg h]
            _ < δ := by linarith
        have hL_lt : ‖L (xη + t • h) - L x₀‖ ≤ c := by
          have := hL_bd hball; rw [dist_eq_norm] at this; exact this.le
        exact ((L (xη + t • h) - L x₀).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hL_lt (norm_nonneg h))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun t ↦ (L (xη + t • h) - L x₀) h) (s := Icc (0 : ℝ) 1) (C := c * ‖h‖)
        (fun t ht ↦ (hγ_diff t ht).hasDerivWithinAt) hγ_bd
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa [γ, xη, sub_right_comm] using hmvt
    have htend_rhs : Tendsto
        (fun η : ℝ ↦ ‖f (x₀ + (sgn * η) • e_l + h) - f (x₀ + (sgn * η) • e_l) - L x₀ h‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖f (x₀ + h) - f x₀ - L x₀ h‖) := by
      have h1 : Tendsto (fun η : ℝ ↦ x₀ + (sgn * η) • e_l) (𝓝[>] 0) (𝓝 x₀) := by
        have hcont_p : Continuous (fun η : ℝ ↦ x₀ + (sgn * η) • e_l) :=
          continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
        simpa using ((hcont_p.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      have h2 : Tendsto (fun η : ℝ ↦ x₀ + (sgn * η) • e_l + h) (𝓝[>] 0) (𝓝 (x₀ + h)) :=
        h1.add tendsto_const_nhds
      exact (((hcont_f.continuousAt.tendsto.comp h2).sub
        (hcont_f.continuousAt.tendsto.comp h1)).sub tendsto_const_nhds).norm
    refine le_of_tendsto htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 4)] with η hη
    exact happrox η hη.1 hη.2
end FDerivGlue
section Mollifier
def lastIdx (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
@[simp]
theorem lastIdx_val (hn : 0 < n) : (lastIdx hn : ℕ) = n - 1 := by simp [lastIdx]
def coordIdx (hn : 0 < n) (k : ℕ) : Fin n :=
  if h : k < n then ⟨k, h⟩ else lastIdx hn
theorem coordIdx_val_of_lt (hn : 0 < n) {k : ℕ} (hk : k < n) :
    (coordIdx hn k : ℕ) = k := by
  simp [coordIdx, hk]
def projTang (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - y (lastIdx hn) • EuclideanSpace.single (lastIdx hn) 1
@[simp]
theorem projTang_last (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    projTang hn y (lastIdx hn) = 0 := by
  simp [projTang]
theorem norm_projTang_sub_le (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖projTang hn y₁ - projTang hn y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hsq : ‖projTang hn y₁ - projTang hn y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hi : i = lastIdx hn
    · subst hi
      simp [projTang, sq_nonneg]
    · simp [projTang, Ne.symm hi]
  nlinarith [norm_nonneg (projTang hn y₁ - projTang hn y₂), norm_nonneg (y₁ - y₂)]
def IsGoodKernel (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x, x ≤ a ∨ b ≤ x → f x = 0
def dilDeriv (f : ℝ → ℝ) : ℝ → ℝ := fun u ↦ deriv (fun s ↦ s * f s) u
theorem dilDeriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (u : ℝ) :
    dilDeriv f u = f u + u * deriv f u := by
  dsimp only [dilDeriv]
  have h : HasDerivAt (fun s ↦ s * f s) (1 * f u + u * deriv f u) u :=
    (hasDerivAt_id u).mul (hf u).hasDerivAt
  simpa using h.deriv
theorem isGoodKernel_deriv {a b : ℝ} {f : ℝ → ℝ} (hf : IsGoodKernel a b f) :
    IsGoodKernel a b (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun x hx ↦ ?_⟩
  rcases hx with hle | hge
  · by_cases hlt : x < a
    · have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ hf.2 y (Or.inl hy.le)
      rw [hev.deriv_eq]; simp
    · have heq : x = a := le_antisymm hle (not_lt.mp hlt)
      subst heq
      have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf.1).2.continuous
      have htend : Tendsto (deriv f) (𝓝[<] x) (𝓝 (deriv f x)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Tendsto (deriv f) (𝓝[<] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hev : f =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦ hf.2 z (Or.inl hz.le)
          rw [hev.deriv_eq]; simp)
      exact tendsto_nhds_unique htend hzero
  · by_cases hgt : b < x
    · have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ hf.2 y (Or.inr hy.le)
      rw [hev.deriv_eq]; simp
    · have heq : x = b := le_antisymm (not_lt.mp hgt) hge
      subst heq
      have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf.1).2.continuous
      have htend : Tendsto (deriv f) (𝓝[>] x) (𝓝 (deriv f x)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Tendsto (deriv f) (𝓝[>] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hev : f =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hf.2 z (Or.inr hz.le)
          rw [hev.deriv_eq]; simp)
      exact tendsto_nhds_unique htend hzero
theorem isGoodKernel_dilDeriv {a b : ℝ} {f : ℝ → ℝ} (hf : IsGoodKernel a b f) :
    IsGoodKernel a b (dilDeriv f) := by
  have hprod : IsGoodKernel a b (fun s ↦ s * f s) :=
    ⟨contDiff_id.mul hf.1, fun x hx ↦ by dsimp only; rw [hf.2 x hx, mul_zero]⟩
  exact isGoodKernel_deriv hprod
theorem integral_deriv_eq_zero_of_good {a b c d : ℝ} {f : ℝ → ℝ}
    (hac : c ≤ a) (hbd : b ≤ d) (hf : IsGoodKernel a b f) :
    ∫ s in c..d, deriv f s = 0 := by
  have h1 := intervalIntegral.integral_deriv_eq_sub
    (a := c) (b := d) (f := f)
    (fun x _ ↦ (hf.1.differentiable (by simp) x))
    ((contDiff_infty_iff_deriv.mp hf.1).2.continuous.intervalIntegrable c d)
  rw [h1, hf.2 d (Or.inr hbd), hf.2 c (Or.inl hac), sub_self]
theorem integral_dilDeriv_eq_zero_of_good {a b c d : ℝ} {f : ℝ → ℝ}
    (hac : c ≤ a) (hbd : b ≤ d) (hf : IsGoodKernel a b f) :
    ∫ s in c..d, dilDeriv f s = 0 :=
  integral_deriv_eq_zero_of_good hac hbd ⟨contDiff_id.mul hf.1,
    fun x hx ↦ by dsimp only; rw [hf.2 x hx, mul_zero]⟩
private lemma integral_eq_of_eq_zero_outside {a b c d : ℝ} {f : ℝ → ℝ}
    (hca : c ≤ a) (_hab : a ≤ b) (hbd : b ≤ d) (hf : Continuous f)
    (hzero : ∀ x, x ≤ a ∨ b ≤ x → f x = 0) :
    ∫ x in c..d, f x = ∫ x in a..b, f x := by
  have hleft : ∫ x in c..a, f x = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦
      hzero x (Or.inl (by rw [uIcc_of_le hca] at hx; exact hx.2))).trans
      intervalIntegral.integral_zero
  have hright : ∫ x in b..d, f x = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦
      hzero x (Or.inr (by rw [uIcc_of_le hbd] at hx; exact hx.1))).trans
      intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable c a)
    (hf.intervalIntegrable a d),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
    (hf.intervalIntegrable b d), hleft, hright, zero_add, add_zero]
private lemma hasDerivAt_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ}
    {x₀ a b : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 x₀)
    (hF₁ : ContinuousOn (uncurry F) (u ×ˢ [[a, b]]))
    (hF₂ : ∀ s ∈ [[a, b]], ∀ x ∈ u, HasDerivAt (fun r ↦ F r s) (F' x s) x)
    (hF₃ : ContinuousOn (uncurry F') (u ×ˢ [[a, b]])) :
    HasDerivAt (fun x ↦ ∫ s in a..b, F x s) (∫ s in a..b, F' x₀ s) x₀ := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu
  let I : Set ℝ := Icc (x₀ - δ / 2) (x₀ + δ / 2)
  have hI_sub : I ⊆ u := fun x hx ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hI_nhds : I ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hcomp : IsCompact (I ×ˢ [[a, b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hF₃.mono (Set.prod_mono hI_sub subset_rfl))
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := a) (b := b) (μ := volume) (x₀ := x₀) (s := I) (F := F) (F' := F')
    (bound := fun _ ↦ max M 0) hI_nhds
    (Filter.eventually_of_mem hI_nhds fun x hx ↦
      ((hF₁.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hI_sub hx, hs⟩)).aestronglyMeasurable measurableSet_uIcc).mono_set
          uIoc_subset_uIcc)
    (ContinuousOn.intervalIntegrable (hF₁.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hI_sub ⟨by linarith, by linarith⟩, hs⟩)))
    (((hF₃.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hI_sub ⟨by linarith, by linarith⟩, hs⟩)).aestronglyMeasurable
        measurableSet_uIcc).mono_set uIoc_subset_uIcc)
    (Filter.Eventually.of_forall fun s hs x hx ↦
      (hM (x, s) ⟨hx, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs x hx ↦ hF₂ s (uIoc_subset_uIcc hs) x (hI_sub hx))
  exact hres.2
private def bump01 (x : ℝ) : ℝ :=
  Real.smoothTransition (6 * x - 1) * Real.smoothTransition (5 - 6 * x)
private lemma contDiff_bump01 : ContDiff ℝ ∞ bump01 :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
private lemma bump01_nonneg (x : ℝ) : 0 ≤ bump01 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private lemma bump01_zero_outside {x : ℝ} (hx : x ≤ 1 / 6 ∨ 5 / 6 ≤ x) : bump01 x = 0 := by
  dsimp only [bump01]
  rcases hx with hle | hge
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h0 : Real.smoothTransition (5 - 6 * x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0, mul_zero]
private lemma bump01_one_on {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) : bump01 x = 1 := by
  dsimp only [bump01]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), mul_one]
private def bumpMass : ℝ := ∫ x in (0 : ℝ)..1, bump01 x
private lemma bumpMass_pos : 0 < bumpMass := by
  have hc : Continuous bump01 := contDiff_bump01.continuous
  have h1 : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 3), bump01 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ bump01_nonneg x
  have h2 : (1 / 3 : ℝ) = ∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x := by
    have hcongr : ∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x = ∫ _x in (1 / 3 : ℝ)..(2 / 3), (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦
        bump01_one_on (by rwa [uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at hx)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have h3 : (0 : ℝ) ≤ ∫ x in (2 / 3 : ℝ)..1, bump01 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ bump01_nonneg x
  have hsplit : bumpMass = (∫ x in (0 : ℝ)..(1 / 3), bump01 x) +
      (∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x) + (∫ x in (2 / 3 : ℝ)..1, bump01 x) := by
    dsimp only [bumpMass]
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 3))
      (hc.intervalIntegrable (1 / 3) (2 / 3)),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 / 3))
      (hc.intervalIntegrable (2 / 3) 1)]
  linarith
def timeKernel (τ : ℝ) : ℝ := bump01 τ / bumpMass
theorem isGoodKernel_timeKernel : IsGoodKernel (1 / 6) (5 / 6) timeKernel :=
  ⟨contDiff_bump01.div_const _, fun x hx ↦ by simp [timeKernel, bump01_zero_outside hx]⟩
@[simp]
theorem integral_timeKernel : ∫ τ in (0 : ℝ)..1, timeKernel τ = 1 := by
  dsimp only [timeKernel]
  rw [intervalIntegral.integral_div]
  exact div_self bumpMass_pos.ne'
def spaceKernel (s : ℝ) : ℝ := timeKernel ((s + 1) / 2) / 2
theorem isGoodKernel_spaceKernel : IsGoodKernel (-2 / 3) (2 / 3) spaceKernel := by
  refine ⟨(isGoodKernel_timeKernel.1.comp ((contDiff_id.add contDiff_const).div_const 2)).div_const
    2, fun x hx ↦ ?_⟩
  dsimp only [spaceKernel]
  rw [isGoodKernel_timeKernel.2 ((x + 1) / 2)
    (by rcases hx with h | h <;> [left; right] <;> linarith),
    zero_div]
@[simp]
theorem integral_spaceKernel : ∫ s in (-1 : ℝ)..1, spaceKernel s = 1 := by
  dsimp only [spaceKernel]
  rw [intervalIntegral.integral_div]
  have hcomp : ∫ s in (-1 : ℝ)..1, timeKernel ((s + 1) / 2) =
      2 * ∫ τ in (0 : ℝ)..1, timeKernel τ := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := timeKernel) (a := -1) (b := 1)
      (c := (1 / 2 : ℝ)) (d := 1 / 2) (by norm_num)
    have hsimp : (fun x : ℝ ↦ timeKernel ((x + 1) / 2)) =
        fun x : ℝ ↦ timeKernel ((1 / 2 : ℝ) * x + 1 / 2) := by (first | ext x | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro x; try ext)); congr 1; ring
    rw [hsimp, h1]
    norm_num
  rw [hcomp, integral_timeKernel]; norm_num
def radCutoff (r : ℝ) : ℝ := Real.smoothTransition (2 - 2 * r)
theorem contDiff_radCutoff : ContDiff ℝ ∞ radCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem radCutoff_one {r : ℝ} (hr : r ≤ 1 / 2) : radCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem radCutoff_zero {r : ℝ} (hr : 1 ≤ r) : radCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
def mollifyAux (hn : 0 < n) :
    ℕ → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → ℝ →
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, _, σ, r, G, y, t => ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ)
  | k + 1, κ, σ, r, G, y, t =>
      ∫ s in (-1 : ℝ)..1,
        κ k s * mollifyAux hn k κ σ r G (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t
theorem mollifyAux_continuous (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (∀ j < k, Continuous (κ j)) → Continuous σ → Continuous (uncurry G) →
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        mollifyAux hn k κ σ q.1 G q.2.1 q.2.2)
  | 0, _, σ, G, _, hσ, hG => by
      have hmap : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          (p.1.2.1, p.1.2.2 - p.1.1 ^ 2 * p.2)) := by fun_prop
      have hjoint : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          σ p.2 * G p.1.2.1 (p.1.2.2 - p.1.1 ^ 2 * p.2)) :=
        (hσ.comp continuous_snd).mul (hG.comp hmap)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  | k + 1, κ, σ, G, hκ, hσ, hG => by
      have hih := mollifyAux_continuous hn k κ σ G
        (fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)) hσ hG
      have hmap : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          (p.1.1, p.1.2.1 - (p.1.1 * p.2) • EuclideanSpace.single (coordIdx hn k) 1,
            p.1.2.2)) := by fun_prop
      have hjoint : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          κ k p.2 * mollifyAux hn k κ σ p.1.1 G
            (p.1.2.1 - (p.1.1 * p.2) • EuclideanSpace.single (coordIdx hn k) 1) p.1.2.2) :=
        ((hκ k (Nat.lt_succ_self k)).comp continuous_snd).mul (hih.comp hmap)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
theorem mollifyAux_const (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r (fun _ _ ↦ c) y t =
        ((∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range k, ∫ s in (-1 : ℝ)..1, κ j s) * c
  | 0, _, σ, _, c, _, _ => by
      simp only [mollifyAux, Finset.range_zero, Finset.prod_empty, mul_one,
        intervalIntegral.integral_mul_const]
  | k + 1, κ, σ, r, c, y, t => by
      simp only [mollifyAux]
      simp_rw [mollifyAux_const hn k κ σ r c]
      rw [intervalIntegral.integral_mul_const, Finset.prod_range_succ]
      ring
theorem mollifyAux_sub (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ)
      (G₁ G₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ j < k, Continuous (κ j)) → Continuous σ →
      Continuous (uncurry G₁) → Continuous (uncurry G₂) →
      mollifyAux hn k κ σ r G₁ y t - mollifyAux hn k κ σ r G₂ y t =
        mollifyAux hn k κ σ r (fun x s ↦ G₁ x s - G₂ x s) y t
  | 0, _, σ, r, G₁, G₂, y, t, _, hσ, hG₁, hG₂ => by
      simp only [mollifyAux]
      have hm : Continuous (fun τ : ℝ ↦ (y, t - r ^ 2 * τ)) := by fun_prop
      have hi1 : IntervalIntegrable (fun τ ↦ σ τ * G₁ y (t - r ^ 2 * τ)) volume 0 1 :=
        (hσ.mul (hG₁.comp hm)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun τ ↦ σ τ * G₂ y (t - r ^ 2 * τ)) volume 0 1 :=
        (hσ.mul (hG₂.comp hm)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
  | k + 1, κ, σ, r, G₁, G₂, y, t, hκ, hσ, hG₁, hG₂ => by
      simp only [mollifyAux]
      have hκ' : ∀ j < k, Continuous (κ j) := fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc1 := mollifyAux_continuous hn k κ σ G₁ hκ' hσ hG₁
      have hc2 := mollifyAux_continuous hn k κ σ G₂ hκ' hσ hG₂
      have hm : Continuous (fun s : ℝ ↦
          (r, y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1, t)) := by fun_prop
      have h1i : Continuous (fun s ↦ κ k s * mollifyAux hn k κ σ r G₁
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t) :=
        (hκ k (Nat.lt_succ_self k)).mul (hc1.comp hm)
      have h2i : Continuous (fun s ↦ κ k s * mollifyAux hn k κ σ r G₂
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t) :=
        (hκ k (Nat.lt_succ_self k)).mul (hc2.comp hm)
      rw [← intervalIntegral.integral_sub (h1i.intervalIntegrable _ _) (h2i.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_sub, mollifyAux_sub hn k κ σ r G₁ G₂ _ t hκ' hσ hG₁ hG₂]
def kernelWeight : ℕ → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → ℝ
  | 0, _, σ => ∫ τ in (0 : ℝ)..1, |σ τ|
  | k + 1, κ, σ => (∫ s in (-1 : ℝ)..1, |κ k s|) * kernelWeight k κ σ
theorem kernelWeight_nonneg :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ), 0 ≤ kernelWeight k κ σ
  | 0, _, σ => intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  | k + 1, κ, σ => mul_nonneg
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)
      (kernelWeight_nonneg k κ σ)
theorem abs_mollifyAux_le (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r M : ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
      {y : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      0 ≤ r → 0 ≤ M →
      (∀ j < k, Continuous (κ j)) → Continuous σ → Continuous (uncurry G) →
      (∀ x s, ‖x - y‖ ≤ (k : ℝ) * r → |s - t| ≤ r ^ 2 → |G x s| ≤ M) →
      |mollifyAux hn k κ σ r G y t| ≤ kernelWeight k κ σ * M
  | 0, _, σ, r, M, G, y, t, _, hM, _, hσ, hG, hGbd => by
      simp only [mollifyAux, kernelWeight]
      have habs : |∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ)| ≤
          ∫ τ in (0 : ℝ)..1, |σ τ| * M := by
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hσ.mul (hG.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))).abs.intervalIntegrable
              _ _)
          ((hσ.abs.mul continuous_const).intervalIntegrable _ _) fun τ hτ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (hGbd y (t - r ^ 2 * τ) (by simp) ?_) (abs_nonneg _)
        rw [show t - r ^ 2 * τ - t = -(r ^ 2 * τ) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (sq_nonneg r) hτ.1)]
        exact mul_le_of_le_one_right (sq_nonneg r) hτ.2
      exact habs.trans_eq (intervalIntegral.integral_mul_const M fun τ ↦ |σ τ|)
  | k + 1, κ, σ, r, M, G, y, t, hr, hM, hκ, hσ, hG, hGbd => by
      simp only [mollifyAux, kernelWeight]
      have hκ' : ∀ j < k, Continuous (κ j) := fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc := mollifyAux_continuous hn k κ σ G hκ' hσ hG
      have hbd_in : ∀ s ∈ Icc (-1 : ℝ) 1,
          |mollifyAux hn k κ σ r G
            (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t| ≤
            kernelWeight k κ σ * M := fun s hs ↦ by
        refine abs_mollifyAux_le hn k κ σ hr hM hκ' hσ hG fun x u hx hu ↦ hGbd x u ?_ hu
        have hstep : ‖(y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y‖ ≤ r := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hr, PiLp.norm_single, norm_one, mul_one]
          exact mul_le_of_le_one_right hr (abs_le.mpr hs)
        have htri : ‖x - y‖ ≤ ‖x - (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1)‖ +
            ‖(y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y‖ := by
          have := norm_add_le (x - (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1))
            ((y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y)
          rwa [sub_add_sub_cancel] at this
        have hcast : ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r := by push_cast; ring
        linarith
      have habs : |∫ s in (-1 : ℝ)..1, κ k s * mollifyAux hn k κ σ r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t| ≤
          ∫ s in (-1 : ℝ)..1, |κ k s| * (kernelWeight k κ σ * M) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((hκ k (Nat.lt_succ_self k)).mul (hc.comp (continuous_const.prodMk
            ((continuous_const.sub ((continuous_const.mul continuous_id).smul
              continuous_const)).prodMk continuous_const)))).abs.intervalIntegrable _ _)
          (((hκ k (Nat.lt_succ_self k)).abs.mul continuous_const).intervalIntegrable _ _)
          fun s hs ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd_in s hs) (abs_nonneg _)
      exact habs.trans_eq (by rw [intervalIntegral.integral_mul_const, mul_assoc])
theorem hasDerivAt_mollifyAux_time (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r : ℝ}, 0 < r →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ),
      (∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun t ↦ mollifyAux hn k κ σ r G y t)
        ((1 / r ^ 2) * mollifyAux hn k κ (deriv σ) r G y t₀) t₀
  | 0, _, σ, r, hr, G, y, t₀, _, hσ, hG => by
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hσc : Continuous σ := hσ.1.continuous
      have hσ'c : Continuous (deriv σ) := (contDiff_infty_iff_deriv.mp hσ.1).2.continuous
      let A : ℝ := t₀ - 2 * r ^ 2
      let B : ℝ := t₀ + r ^ 2
      let u : Set ℝ := Ioo (t₀ - r ^ 2 / 6) (t₀ + r ^ 2 / 6)
      have hu : u ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hrewrite : ∀ t ∈ u,
          mollifyAux hn 0 (fun _ ↦ 0) σ r G y t =
            (1 / r ^ 2) * ∫ v in A..B, σ ((t - v) / r ^ 2) * G y v := fun t ht ↦ by
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
          (d := t) hr2.ne'
        have h1 : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
            (r ^ 2)⁻¹ * ∫ v in (t - r ^ 2)..t, σ ((t - v) / r ^ 2) * G y v := by
          have hcongr : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
              ∫ τ in (0 : ℝ)..1, σ ((t - (t - r ^ 2 * τ)) / r ^ 2) * G y (t - r ^ 2 * τ) :=
            intervalIntegral.integral_congr fun τ _ ↦ by
              have : (t - (t - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
              rw [this]
          rw [hcongr, hcomp]
          simp [smul_eq_mul]
        rw [h1, one_div]
        congr 1
        refine (integral_eq_of_eq_zero_outside (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v)
          (a := t - r ^ 2) (b := t) (c := A) (d := B)
          (by dsimp only [A]; linarith [ht.1]) (by linarith) (by dsimp only [B]; linarith [ht.2])
          ((hσc.comp ((continuous_const.sub continuous_id).div_const _)).mul
            (hG.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)), zero_mul]
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)), zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun t v ↦ σ ((t - v) / r ^ 2) * G y v)
        (F' := fun t v ↦ (deriv σ ((t - v) / r ^ 2) / r ^ 2) * G y v)
        (x₀ := t₀) (a := A) (b := B) (u := u) hu
        (((hσc.comp (((continuous_fst.sub continuous_snd).div_const (r ^ 2)))).mul
          (hG.comp (continuous_const.prodMk continuous_snd))).continuousOn)
        (fun v _ t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ (s - v) / r ^ 2) (1 / r ^ 2) t := by
            simpa using ((hasDerivAt_id t).sub_const v).div_const (r ^ 2)
          have hσd : HasDerivAt σ (deriv σ ((t - v) / r ^ 2)) ((t - v) / r ^ 2) :=
            (hσ.1.differentiable (by simp) _).hasDerivAt
          exact ((hσd.comp t hlin).mul_const (G y v)).congr_deriv (by ring))
        (by
          have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) / r ^ 2) := by fun_prop
          have h2 : Continuous (fun p : ℝ × ℝ ↦ (y, p.2)) := by fun_prop
          exact (((hσ'c.comp h1).div_const (r ^ 2)).mul (hG.comp h2)).continuousOn)
      have hderiv_raw := (hdiff_int.const_mul (1 / r ^ 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      have hval : (1 / r ^ 2) * ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) / r ^ 2 * G y v =
          (1 / r ^ 2) * ((1 / r ^ 2) * ∫ v in (t₀ - r ^ 2)..t₀,
            deriv σ ((t₀ - v) / r ^ 2) * G y v) := by
        have hpull : ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) / r ^ 2 * G y v =
            (1 / r ^ 2) * ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) * G y v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        congr 2
        refine integral_eq_of_eq_zero_outside (f := fun v ↦ deriv σ ((t₀ - v) / r ^ 2) * G y v)
          (by dsimp only [A]; linarith) (by linarith)
          (by dsimp only [B]; linarith)
          ((hσ'c.comp ((continuous_const.sub continuous_id).div_const _)).mul
            (hG.comp (continuous_const.prodMk continuous_id))) fun v hv ↦ ?_
        have hσ' := isGoodKernel_deriv hσ
        rcases hv with hle | hge
        · rw [hσ'.2 ((t₀ - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)), zero_mul]
        · rw [hσ'.2 ((t₀ - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)), zero_mul]
      rw [hval]
      congr 1
      simp only [mollifyAux]
      have hcomp := intervalIntegral.integral_comp_sub_mul
        (f := fun v ↦ deriv σ ((t₀ - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
        (d := t₀) hr2.ne'
      have hcongr : ∫ τ in (0 : ℝ)..1, deriv σ τ * G y (t₀ - r ^ 2 * τ) =
          ∫ τ in (0 : ℝ)..1,
            deriv σ ((t₀ - (t₀ - r ^ 2 * τ)) / r ^ 2) * G y (t₀ - r ^ 2 * τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          have : (t₀ - (t₀ - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
          rw [this]
      rw [hcongr, hcomp]
      simp [smul_eq_mul, one_div]
  | k + 1, κ, σ, r, hr, G, y, t₀, hκ, hσ, hG => by
      have hκ' : ∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j) :=
        fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc1 := mollifyAux_continuous hn k κ σ G (fun j hj ↦ (hκ' j hj).1.continuous)
        hσ.1.continuous hG
      have hc2 := mollifyAux_continuous hn k κ (deriv σ) G (fun j hj ↦ (hκ' j hj).1.continuous)
        (contDiff_infty_iff_deriv.mp hσ.1).2.continuous hG
      have hm : Continuous (fun p : ℝ × ℝ ↦
          (r, y - (r * p.2) • EuclideanSpace.single (coordIdx hn k) 1, p.1)) := by fun_prop
      have hdiff := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun t s ↦ κ k s * mollifyAux hn k κ σ r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t)
        (F' := fun t s ↦ κ k s * ((1 / r ^ 2) * mollifyAux hn k κ (deriv σ) r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t))
        (x₀ := t₀) (a := -1) (b := 1) (u := univ) Filter.univ_mem
        ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
          (hc1.comp hm)).continuousOn)
        (fun s _ t _ ↦
          (hasDerivAt_mollifyAux_time hn k κ σ hr _ t hκ' hσ hG).const_mul (κ k s))
        ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
          (continuous_const.mul (hc2.comp hm))).continuousOn)
      refine hdiff.congr_deriv ?_
      simp only [mollifyAux]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
theorem hasDerivAt_mollifyAux_space (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r : ℝ}, 0 < r →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
      {j : ℕ}, j < k → k ≤ n - 1 →
      (∀ i < k, IsGoodKernel (-2 / 3) (2 / 3) (κ i)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun h : ℝ ↦ mollifyAux hn k κ σ r G
        (y₀ + h • EuclideanSpace.single (coordIdx hn j) 1) t)
        ((1 / r) * mollifyAux hn k (Function.update κ j (deriv (κ j))) σ r G y₀ t) 0
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, κ, σ, r, hr, G, y₀, t, j, hj, hk, hκ, hσ, hG => by
      have hκ' : ∀ i < k, IsGoodKernel (-2 / 3) (2 / 3) (κ i) :=
        fun i hi ↦ hκ i (Nat.lt_succ_of_lt hi)
      have hκc : ∀ i < k, Continuous (κ i) := fun i hi ↦ (hκ' i hi).1.continuous
      by_cases hjk : j = k
      · subst hjk
        let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (coordIdx hn j) 1
        let y_perp : EuclideanSpace ℝ (Fin n) := y₀ - y₀ (coordIdx hn j) • e_k
        let Φ : ℝ → ℝ := fun u ↦ mollifyAux hn j κ σ r G (y_perp + u • e_k) t
        have hΦc : Continuous Φ :=
          (mollifyAux_continuous hn j κ σ G hκc hσ.1.continuous hG).comp
            (continuous_const.prodMk ((continuous_const.add
              (continuous_id.smul continuous_const)).prodMk continuous_const))
        have hκj := hκ j (Nat.lt_succ_self j)
        have hκjc : Continuous (κ j) := hκj.1.continuous
        have hκj'c : Continuous (deriv (κ j)) := (contDiff_infty_iff_deriv.mp hκj.1).2.continuous
        let yk : ℝ := y₀ (coordIdx hn j)
        let A : ℝ := yk - 2 * r
        let B : ℝ := yk + 2 * r
        let u : Set ℝ := Ioo (-r / 3) (r / 3)
        have hu : u ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
        have hdecomp : ∀ (h s : ℝ),
            y₀ + h • e_k - (r * s) • e_k = y_perp + (yk + h - r * s) • e_k := fun h s ↦ by
          dsimp only [y_perp, yk]
          rw [sub_smul, add_smul]
          abel
        have hrewrite : ∀ h ∈ u,
            mollifyAux hn (j + 1) κ σ r G (y₀ + h • e_k) t =
              (1 / r) * ∫ v in A..B, κ j ((yk + h - v) / r) * Φ v := fun h hh ↦ by
          simp only [mollifyAux]
          have h1 : ∫ s in (-1 : ℝ)..1, κ j s * mollifyAux hn j κ σ r G
              (y₀ + h • e_k - (r * s) • e_k) t =
              (1 / r) * ∫ v in (yk + h - r)..(yk + h + r),
                κ j ((yk + h - v) / r) * Φ v := by
            have hcomp := intervalIntegral.integral_comp_sub_mul
              (f := fun v ↦ κ j ((yk + h - v) / r) * Φ v) (a := -1) (b := 1) (c := r)
              (d := yk + h) hr.ne'
            have hcongr : ∫ s in (-1 : ℝ)..1, κ j s * mollifyAux hn j κ σ r G
                (y₀ + h • e_k - (r * s) • e_k) t =
                ∫ s in (-1 : ℝ)..1,
                  κ j ((yk + h - (yk + h - r * s)) / r) * Φ (yk + h - r * s) :=
              intervalIntegral.integral_congr fun s _ ↦ by
                rw [hdecomp h s]
                have : (yk + h - (yk + h - r * s)) / r = s := by field_simp [hr.ne']; ring
                rw [this]
            rw [hcongr, hcomp]
            simp only [mul_neg, mul_one, sub_neg_eq_add, smul_eq_mul, one_div]
          rw [h1]
          congr 1
          refine (integral_eq_of_eq_zero_outside (f := fun v ↦ κ j ((yk + h - v) / r) * Φ v)
            (a := yk + h - r) (b := yk + h + r) (c := A) (d := B)
            (by dsimp only [A]; linarith [hh.1]) (by linarith) (by dsimp only [B]; linarith [hh.2])
            ((hκjc.comp ((continuous_const.sub continuous_id).div_const r)).mul hΦc) ?_).symm
          intro v hv
          rcases hv with hle | hge
          · rw [hκj.2 ((yk + h - v) / r) (Or.inr (by rw [le_div_iff₀ hr]; linarith)), zero_mul]
          · rw [hκj.2 ((yk + h - v) / r) (Or.inl (by rw [div_le_iff₀ hr]; linarith)), zero_mul]
        have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
          (F := fun h v ↦ κ j ((yk + h - v) / r) * Φ v)
          (F' := fun h v ↦ (deriv (κ j) ((yk + h - v) / r) / r) * Φ v)
          (x₀ := 0) (a := A) (b := B) (u := u) hu
          (((hκjc.comp (((continuous_const.add continuous_fst).sub continuous_snd).div_const r)).mul
            (hΦc.comp continuous_snd)).continuousOn)
          (fun v _ h _ ↦ by
            have hlin : HasDerivAt (fun s : ℝ ↦ (yk + s - v) / r) (1 / r) h := by
              simpa using (((hasDerivAt_id h).const_add yk).sub_const v).div_const r
            have hd : HasDerivAt (κ j) (deriv (κ j) ((yk + h - v) / r)) ((yk + h - v) / r) :=
              (hκj.1.differentiable (by simp) _).hasDerivAt
            exact ((hd.comp h hlin).mul_const (Φ v)).congr_deriv (by ring))
          ((((hκj'c.comp (((continuous_const.add continuous_fst).sub
            continuous_snd).div_const r)).div_const r).mul
            (hΦc.comp continuous_snd)).continuousOn)
        have hderiv_raw := (hdiff_int.const_mul (1 / r)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hu hrewrite)
        refine hderiv_raw.congr_deriv ?_
        have hκj' := isGoodKernel_deriv hκj
        have hval : (1 / r) * ∫ v in A..B, deriv (κ j) ((yk + 0 - v) / r) / r * Φ v =
            (1 / r) * ((1 / r) * ∫ v in (yk - r)..(yk + r), deriv (κ j) ((yk - v) / r) * Φ v) := by
          have hpull : ∫ v in A..B, deriv (κ j) ((yk + 0 - v) / r) / r * Φ v =
              (1 / r) * ∫ v in A..B, deriv (κ j) ((yk - v) / r) * Φ v := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun v _ ↦ by simp only [add_zero]; ring
          rw [hpull]
          congr 2
          refine integral_eq_of_eq_zero_outside (f := fun v ↦ deriv (κ j) ((yk - v) / r) * Φ v)
            (by dsimp only [A]; linarith) (by linarith) (by dsimp only [B]; linarith)
            ((hκj'c.comp ((continuous_const.sub continuous_id).div_const r)).mul hΦc) fun v hv ↦ ?_
          rcases hv with hle | hge
          · rw [hκj'.2 ((yk - v) / r) (Or.inr (by rw [le_div_iff₀ hr]; linarith)), zero_mul]
          · rw [hκj'.2 ((yk - v) / r) (Or.inl (by rw [div_le_iff₀ hr]; linarith)), zero_mul]
        rw [hval]
        congr 1
        simp only [mollifyAux, Function.update_self]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ deriv (κ j) ((yk - v) / r) * Φ v) (a := -1) (b := 1) (c := r)
          (d := yk) hr.ne'
        have hup : ∀ s, mollifyAux hn j (Function.update κ j (deriv (κ j))) σ r G
            (y₀ - (r * s) • e_k) t = Φ (yk - r * s) := by
          intro s
          have haux : ∀ m ≤ j, ∀ y,
              mollifyAux hn m (Function.update κ j (deriv (κ j))) σ r G y t =
                mollifyAux hn m κ σ r G y t := by
            intro m
            induction m with
            | zero => intro _ y; rfl
            | succ m ih =>
                intro hm y
                simp only [mollifyAux, Function.update_of_ne (by omega : m ≠ j)]
                exact intervalIntegral.integral_congr fun s' _ ↦ by rw [ih (by omega)]
          rw [haux j le_rfl]
          have heq : y₀ - (r * s) • e_k = y_perp + (yk - r * s) • e_k := by
            have := hdecomp 0 s; simpa using this
          rw [heq]
        have hcongr : ∫ s in (-1 : ℝ)..1, deriv (κ j) s *
            mollifyAux hn j (Function.update κ j (deriv (κ j))) σ r G (y₀ - (r * s) • e_k) t =
            ∫ s in (-1 : ℝ)..1,
              deriv (κ j) ((yk - (yk - r * s)) / r) * Φ (yk - r * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [hup s]
            have : (yk - (yk - r * s)) / r = s := by field_simp [hr.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp [mul_neg, smul_eq_mul, one_div]
      · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
        have hκu_c : ∀ i < k, Continuous (Function.update κ j (deriv (κ j)) i) := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simpa using (contDiff_infty_iff_deriv.mp (hκ' i hi).1).2.continuous
          · simpa [Function.update_of_ne hij] using hκc i hi
        have hc1 := mollifyAux_continuous hn k κ σ G hκc hσ.1.continuous hG
        have hc2 := mollifyAux_continuous hn k (Function.update κ j (deriv (κ j))) σ G
          hκu_c hσ.1.continuous hG
        let e_k := EuclideanSpace.single (coordIdx hn k) (1 : ℝ)
        let e_j := EuclideanSpace.single (coordIdx hn j) (1 : ℝ)
        have hm : Continuous (fun p : ℝ × ℝ ↦
            (r, y₀ + p.1 • e_j - (r * p.2) • e_k, t)) := by fun_prop
        have hdiff := hasDerivAt_intervalIntegral_of_continuousOn
          (F := fun h s ↦ κ k s * mollifyAux hn k κ σ r G (y₀ + h • e_j - (r * s) • e_k) t)
          (F' := fun h s ↦ κ k s * ((1 / r) * mollifyAux hn k (Function.update κ j (deriv (κ j)))
            σ r G (y₀ + h • e_j - (r * s) • e_k) t))
          (x₀ := 0) (a := -1) (b := 1) (u := univ) Filter.univ_mem
          ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
            (hc1.comp hm)).continuousOn)
          (fun s _ h _ ↦ by
            have h1 := hasDerivAt_mollifyAux_space hn k κ σ hr (y₀ + h • e_j - (r * s) • e_k) t
              hjlt (by omega) hκ' hσ hG
            have hshift := h1.comp_of_eq h ((hasDerivAt_id h).sub_const h) (by simp)
            dsimp only [Function.comp_def, id_eq] at hshift
            have hfun : (fun w : ℝ ↦ mollifyAux hn k κ σ r G
                (y₀ + h • e_j - (r * s) • e_k + (w - h) • e_j) t) =
                fun w : ℝ ↦ mollifyAux hn k κ σ r G (y₀ + w • e_j - (r * s) • e_k) t := by
              (first | ext w | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro w; try ext)); congr 1; rw [sub_smul]; abel
            rw [hfun] at hshift
            simpa using hshift.const_mul (κ k s))
          ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
            (continuous_const.mul (hc2.comp hm))).continuousOn)
        refine hdiff.congr_deriv ?_
        simp only [mollifyAux, Function.update_of_ne (Ne.symm hjk), zero_smul, add_zero]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
theorem hasDerivAt_mollifyAux_rad (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r₀ : ℝ}, 0 < r₀ →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun r ↦ mollifyAux hn k κ σ r G y t)
        (-(2 / r₀) * mollifyAux hn k κ (dilDeriv σ) r₀ G y t -
          (1 / r₀) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G y t) r₀
  | 0, _, σ, r₀, hr₀, G, y, t, _, hσ, hG => by
      have hσc : Continuous σ := hσ.1.continuous
      have hσ'c : Continuous (deriv σ) := (contDiff_infty_iff_deriv.mp hσ.1).2.continuous
      have hDσ : IsGoodKernel (1 / 6) (5 / 6) (dilDeriv σ) := isGoodKernel_dilDeriv hσ
      let A : ℝ := t - 2 * r₀ ^ 2
      let B : ℝ := t + r₀ ^ 2
      let u : Set ℝ := Ioo (4 / 5 * r₀) (6 / 5 * r₀)
      have hu : u ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hrewrite : ∀ r ∈ u,
          mollifyAux hn 0 (fun _ ↦ 0) σ r G y t =
            ∫ v in A..B, (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v := fun r hr ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
          (d := t) hr2.ne'
        have hcongr : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
            ∫ τ in (0 : ℝ)..1, σ ((t - (t - r ^ 2 * τ)) / r ^ 2) * G y (t - r ^ 2 * τ) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            have : (t - (t - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp only [mul_zero, sub_zero, mul_one, smul_eq_mul]
        have hpull : (r ^ 2)⁻¹ * ∫ v in (t - r ^ 2)..t, σ ((t - v) / r ^ 2) * G y v =
            ∫ v in (t - r ^ 2)..t, (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        refine (integral_eq_of_eq_zero_outside
          (f := fun v ↦ (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v)
          (a := t - r ^ 2) (b := t) (c := A) (d := B)
          (by dsimp only [A]; nlinarith [hr.2, hr₀]) (by linarith)
          (by dsimp only [B]; nlinarith [hr₀])
          ((continuous_const.mul (hσc.comp ((continuous_const.sub continuous_id).div_const _))).mul
            (hG.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)),
            mul_zero, zero_mul]
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)),
            mul_zero, zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun r v ↦ (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v)
        (F' := fun r v ↦ (-(2 / r) * (1 / r ^ 2) * dilDeriv σ ((t - v) / r ^ 2)) * G y v)
        (x₀ := r₀) (a := A) (b := B) (u := u) hu
        (by
          refine ContinuousOn.mul ?_ (hG.comp (continuous_const.prodMk continuous_snd)).continuousOn
          refine ContinuousOn.mul (continuousOn_const.div (continuous_fst.pow 2).continuousOn
            fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)) ?_
          exact hσc.comp_continuousOn ((continuous_const.sub continuous_snd).continuousOn.div
            (continuous_fst.pow 2).continuousOn
            fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)))
        (fun v _ r hr ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 / r ^ 3)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 / r ^ 3)) r :=
              ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_pos.ne')).congr_deriv
                (by field_simp [hr_pos.ne']; ring)
            simpa only [one_div] using h1
          have hd_arg : HasDerivAt (fun s : ℝ ↦ (t - v) / s ^ 2) (-(2 * (t - v) / r ^ 3)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (t - v) * (1 / s ^ 2))
                (-(2 * (t - v) / r ^ 3)) r := (hd1.const_mul (t - v)).congr_deriv (by ring)
            simpa only [mul_one_div] using h1
          have hd2 : HasDerivAt (fun s : ℝ ↦ σ ((t - v) / s ^ 2))
              (deriv σ ((t - v) / r ^ 2) * (-(2 * (t - v) / r ^ 3))) r :=
            ((hσ.1.differentiable (by simp) _).hasDerivAt).comp r hd_arg
          refine ((hd1.mul hd2).mul_const (G y v)).congr_deriv ?_
          rw [dilDeriv_eq (hσ.1.differentiable (by simp))]
          field_simp [hr_pos.ne']; ring)
        (by
          refine ContinuousOn.mul ?_ (hG.comp (continuous_const.prodMk continuous_snd)).continuousOn
          refine ContinuousOn.mul (ContinuousOn.mul
            ((continuousOn_const (c := (2 : ℝ)).div continuous_fst.continuousOn
              fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg)
            (continuousOn_const.div (continuous_fst.pow 2).continuousOn
              fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0))) ?_
          exact hDσ.1.continuous.comp_continuousOn
            ((continuous_const.sub continuous_snd).continuousOn.div
              (continuous_fst.pow 2).continuousOn
              fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)))
      have hderiv_raw := hdiff_int.congr_of_eventuallyEq (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, mollifyAux]
      have hr02 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
      have hpull : ∫ v in A..B, -(2 / r₀) * (1 / r₀ ^ 2) * dilDeriv σ ((t - v) / r₀ ^ 2) * G y v =
          -(2 / r₀) * ((1 / r₀ ^ 2) * ∫ v in A..B, dilDeriv σ ((t - v) / r₀ ^ 2) * G y v) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring
      rw [hpull]
      congr 1
      rw [integral_eq_of_eq_zero_outside (f := fun v ↦ dilDeriv σ ((t - v) / r₀ ^ 2) * G y v)
        (a := t - r₀ ^ 2) (b := t) (c := A) (d := B)
        (by dsimp only [A]; nlinarith [hr₀]) (by linarith) (by dsimp only [B]; nlinarith [hr₀])
        ((hDσ.1.continuous.comp ((continuous_const.sub continuous_id).div_const _)).mul
          (hG.comp (continuous_const.prodMk continuous_id))) fun v hv ↦ by
            rcases hv with hle | hge
            · rw [hDσ.2 ((t - v) / r₀ ^ 2) (Or.inr (by rw [le_div_iff₀ hr02]; linarith)), zero_mul]
            · rw [hDσ.2 ((t - v) / r₀ ^ 2) (Or.inl (by rw [div_le_iff₀ hr02]; linarith)), zero_mul]
        ]
      have hcomp := intervalIntegral.integral_comp_sub_mul
        (f := fun v ↦ dilDeriv σ ((t - v) / r₀ ^ 2) * G y v) (a := 0) (b := 1) (c := r₀ ^ 2)
        (d := t) hr02.ne'
      have hcongr : ∫ τ in (0 : ℝ)..1, dilDeriv σ τ * G y (t - r₀ ^ 2 * τ) =
          ∫ τ in (0 : ℝ)..1,
            dilDeriv σ ((t - (t - r₀ ^ 2 * τ)) / r₀ ^ 2) * G y (t - r₀ ^ 2 * τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          have : (t - (t - r₀ ^ 2 * τ)) / r₀ ^ 2 = τ := by field_simp [hr02.ne']; ring
          rw [this]
      rw [hcongr, hcomp]
      simp [smul_eq_mul, one_div]
  | k + 1, κ, σ, r₀, hr₀, G, y, t, hκ, hσ, hG => by
      have hκ' : ∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j) :=
        fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hκc : ∀ j < k, Continuous (κ j) := fun j hj ↦ (hκ' j hj).1.continuous
      have hκk := hκ k (Nat.lt_succ_self k)
      have hDκk := isGoodKernel_dilDeriv hκk
      have hDσ := isGoodKernel_dilDeriv hσ
      let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (coordIdx hn k) 1
      let y_perp : EuclideanSpace ℝ (Fin n) := y - y (coordIdx hn k) • e_k
      let yk : ℝ := y (coordIdx hn k)
      let Φ : ℝ → ℝ → ℝ := fun r v ↦ mollifyAux hn k κ σ r G (y_perp + v • e_k) t
      let dΦ : ℝ → ℝ → ℝ := fun r v ↦
        -(2 / r) * mollifyAux hn k κ (dilDeriv σ) r G (y_perp + v • e_k) t -
          (1 / r) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r G (y_perp + v • e_k) t
      have hΦ_cont : Continuous (uncurry Φ) :=
        (mollifyAux_continuous hn k κ σ G hκc hσ.1.continuous hG).comp
          (continuous_fst.prodMk ((continuous_const.add
            (continuous_snd.smul continuous_const)).prodMk continuous_const))
      have hdΦ_cont : ContinuousOn (uncurry dΦ) (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(2 / p.1) *
            mollifyAux hn k κ (dilDeriv σ) p.1 G (y_perp + p.2 • e_k) t)
            (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) :=
          (((continuousOn_const (c := (2 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg).mul
            ((mollifyAux_continuous hn k κ (dilDeriv σ) G hκc hDσ.1.continuous hG).comp
              (continuous_fst.prodMk ((continuous_const.add
                (continuous_snd.smul continuous_const)).prodMk continuous_const))).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / p.1) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ p.1 G
              (y_perp + p.2 • e_k) t)
            (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) := by
          refine ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul ?_
          refine continuousOn_finsetSum _ fun j hj ↦ ?_
          have hκuc : ∀ i < k, Continuous (Function.update κ j (dilDeriv (κ j)) i) := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simpa using (isGoodKernel_dilDeriv (hκ' i hi)).1.continuous
            · simpa [Function.update_of_ne hij] using hκc i hi
          exact ((mollifyAux_continuous hn k (Function.update κ j (dilDeriv (κ j))) σ G
            hκuc hσ.1.continuous hG).comp (continuous_fst.prodMk ((continuous_const.add
              (continuous_snd.smul continuous_const)).prodMk continuous_const))).continuousOn
        exact h1.sub h2
      let A : ℝ := yk - 2 * r₀
      let B : ℝ := yk + 2 * r₀
      let u : Set ℝ := Ioo (4 / 5 * r₀) (6 / 5 * r₀)
      have hu : u ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hdecomp : ∀ (r s : ℝ), y - (r * s) • e_k = y_perp + (yk - r * s) • e_k := fun r s ↦ by
        dsimp only [y_perp, yk]; rw [sub_smul]; abel
      have hrewrite : ∀ r ∈ u,
          mollifyAux hn (k + 1) κ σ r G y t =
            ∫ v in A..B, (1 / r) * κ k ((yk - v) / r) * Φ r v := fun r hr ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ κ k ((yk - v) / r) * Φ r v) (a := -1) (b := 1) (c := r)
          (d := yk) hr_pos.ne'
        have hcongr : ∫ s in (-1 : ℝ)..1, κ k s * mollifyAux hn k κ σ r G
            (y - (r * s) • e_k) t =
            ∫ s in (-1 : ℝ)..1, κ k ((yk - (yk - r * s)) / r) * Φ r (yk - r * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [hdecomp r s]
            have : (yk - (yk - r * s)) / r = s := by field_simp [hr_pos.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp only [mul_neg, mul_one, sub_neg_eq_add, smul_eq_mul]
        have hpull : r⁻¹ * ∫ v in (yk - r)..(yk + r), κ k ((yk - v) / r) * Φ r v =
            ∫ v in (yk - r)..(yk + r), (1 / r) * κ k ((yk - v) / r) * Φ r v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        refine (integral_eq_of_eq_zero_outside
          (f := fun v ↦ (1 / r) * κ k ((yk - v) / r) * Φ r v)
          (a := yk - r) (b := yk + r) (c := A) (d := B)
          (by dsimp only [A]; linarith [hr.2]) (by linarith) (by dsimp only [B]; linarith [hr.2])
          ((continuous_const.mul (hκk.1.continuous.comp
            ((continuous_const.sub continuous_id).div_const r))).mul
              (hΦ_cont.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hκk.2 ((yk - v) / r) (Or.inr (by rw [le_div_iff₀ hr_pos]; linarith)),
            mul_zero, zero_mul]
        · rw [hκk.2 ((yk - v) / r) (Or.inl (by rw [div_le_iff₀ hr_pos]; linarith)),
            mul_zero, zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun r v ↦ (1 / r) * κ k ((yk - v) / r) * Φ r v)
        (F' := fun r v ↦ (-(1 / r) * (1 / r) * dilDeriv (κ k) ((yk - v) / r)) * Φ r v +
          ((1 / r) * κ k ((yk - v) / r)) * dΦ r v)
        (x₀ := r₀) (a := A) (b := B) (u := u) hu
        (by
          refine ContinuousOn.mul ?_ hΦ_cont.continuousOn
          exact ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul
            (hκk.1.continuous.comp_continuousOn
              ((continuous_const.sub continuous_snd).continuousOn.div
              continuous_fst.continuousOn fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0))))
        (fun v _ r hr ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r := by
            simpa only [one_div] using hasDerivAt_inv hr_pos.ne'
          have hd_arg : HasDerivAt (fun s : ℝ ↦ (yk - v) / s) (-((yk - v) / r ^ 2)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (yk - v) * (1 / s)) (-((yk - v) / r ^ 2)) r :=
              (hd1.const_mul (yk - v)).congr_deriv (by ring)
            simpa only [mul_one_div] using h1
          have hd2 : HasDerivAt (fun s : ℝ ↦ κ k ((yk - v) / s))
              (deriv (κ k) ((yk - v) / r) * (-((yk - v) / r ^ 2))) r :=
            ((hκk.1.differentiable (by simp) _).hasDerivAt).comp r hd_arg
          have hd_kern : HasDerivAt (fun s : ℝ ↦ (1 / s) * κ k ((yk - v) / s))
              (-(1 / r) * (1 / r) * dilDeriv (κ k) ((yk - v) / r)) r := by
            refine (hd1.mul hd2).congr_deriv ?_
            rw [dilDeriv_eq (hκk.1.differentiable (by simp))]
            field_simp [hr_pos.ne']; ring
          have hd_phi : HasDerivAt (fun s : ℝ ↦ Φ s v) (dΦ r v) r :=
            hasDerivAt_mollifyAux_rad hn k κ σ hr_pos (y_perp + v • e_k) t hκ' hσ hG
          exact hd_kern.mul hd_phi)
        (by
          refine ContinuousOn.add ?_ ?_
          · refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
              (((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
                fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg)
              ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
                fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)))
              (hDκk.1.continuous.comp_continuousOn
                ((continuous_const.sub continuous_snd).continuousOn.div
                  continuous_fst.continuousOn
                  fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)))) hΦ_cont.continuousOn
          · refine ContinuousOn.mul ?_ (hdΦ_cont.mono (Set.prod_mono subset_rfl (subset_univ _)))
            exact ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
              fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul
              (hκk.1.continuous.comp_continuousOn
                ((continuous_const.sub continuous_snd).continuousOn.div
                  continuous_fst.continuousOn
                  fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0))))
      have hderiv_raw := hdiff_int.congr_of_eventuallyEq (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      have hcont_t1 : Continuous (fun v ↦
          (-(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀)) * Φ r₀ v) :=
        ((continuous_const.mul (hDκk.1.continuous.comp
          ((continuous_const.sub continuous_id).div_const r₀))).mul
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)))
      have hd_v : Continuous (fun v ↦ dΦ r₀ v) := by
        have hm : Continuous (fun v : ℝ ↦ (r₀, v)) := by fun_prop
        exact continuousOn_univ.mp (hdΦ_cont.comp (s := univ) hm.continuousOn
          fun v _ ↦ ⟨⟨by linarith, by linarith⟩, mem_univ v⟩)
      have hcont_t2 : Continuous (fun v ↦ (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v) :=
        (continuous_const.mul (hκk.1.continuous.comp
          ((continuous_const.sub continuous_id).div_const r₀))).mul hd_v
      rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable _ _)
        (hcont_t2.intervalIntegrable _ _)]
      have hback : ∀ (f_k : ℝ → ℝ) (Ψ : ℝ → ℝ),
          IsGoodKernel (-2 / 3) (2 / 3) f_k → Continuous Ψ →
          (1 / r₀) * ∫ v in A..B, f_k ((yk - v) / r₀) * Ψ v =
            ∫ s in (-1 : ℝ)..1, f_k s * Ψ (yk - r₀ * s) := fun f_k Ψ hfk hΨ ↦ by
        rw [integral_eq_of_eq_zero_outside (f := fun v ↦ f_k ((yk - v) / r₀) * Ψ v)
          (a := yk - r₀) (b := yk + r₀) (c := A) (d := B)
          (by dsimp only [A]; linarith) (by linarith) (by dsimp only [B]; linarith)
          ((hfk.1.continuous.comp ((continuous_const.sub continuous_id).div_const r₀)).mul hΨ)
          fun v hv ↦ by
            rcases hv with hle | hge
            · rw [hfk.2 ((yk - v) / r₀) (Or.inr (by rw [le_div_iff₀ hr₀]; linarith)), zero_mul]
            · rw [hfk.2 ((yk - v) / r₀) (Or.inl (by rw [div_le_iff₀ hr₀]; linarith)), zero_mul]
          ]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ f_k ((yk - v) / r₀) * Ψ v) (a := -1) (b := 1) (c := r₀)
          (d := yk) hr₀.ne'
        have hcongr : ∫ s in (-1 : ℝ)..1, f_k s * Ψ (yk - r₀ * s) =
            ∫ s in (-1 : ℝ)..1, f_k ((yk - (yk - r₀ * s)) / r₀) * Ψ (yk - r₀ * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            have : (yk - (yk - r₀ * s)) / r₀ = s := by field_simp [hr₀.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp [mul_neg, smul_eq_mul, one_div]
      have hpart1 : ∫ v in A..B,
          -(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v =
          -(1 / r₀) * mollifyAux hn (k + 1) (Function.update κ k (dilDeriv (κ k))) σ r₀ G y t := by
        have hpull : ∫ v in A..B, -(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v =
            -(1 / r₀) * ((1 / r₀) * ∫ v in A..B, dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull, hback _ (fun v ↦ Φ r₀ v) hDκk
          (hΦ_cont.comp (by fun_prop : Continuous fun v : ℝ ↦ (r₀, v)))]
        congr 1
        simp only [mollifyAux, Function.update_self]
        have hup : ∀ m ≤ k, ∀ z,
            mollifyAux hn m (Function.update κ k (dilDeriv (κ k))) σ r₀ G z t =
              mollifyAux hn m κ σ r₀ G z t := by
          intro m; induction m with
          | zero => intro _ z; rfl
          | succ m ih =>
              intro hm z
              simp only [mollifyAux, Function.update_of_ne (by omega : m ≠ k)]
              exact intervalIntegral.integral_congr fun s' _ ↦ by rw [ih (by omega)]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [hup k le_rfl, hdecomp r₀ s]
      have hpart2 : ∫ v in A..B, (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v =
          -(2 / r₀) * mollifyAux hn (k + 1) κ (dilDeriv σ) r₀ G y t -
            (1 / r₀) * ∑ j ∈ Finset.range k,
              mollifyAux hn (k + 1) (Function.update κ j (dilDeriv (κ j))) σ r₀ G y t := by
        have hpull : ∫ v in A..B, (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v =
            (1 / r₀) * ∫ v in A..B, κ k ((yk - v) / r₀) * dΦ r₀ v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull, hback _ (fun v ↦ dΦ r₀ v) hκk hd_v]
        have hterm_cont : ∀ j ∈ Finset.range k, Continuous (fun s ↦
            κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t) := fun j _ ↦ by
          have hκuc : ∀ i < k, Continuous (Function.update κ j (dilDeriv (κ j)) i) := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simpa using (isGoodKernel_dilDeriv (hκ' i hi)).1.continuous
            · simpa [Function.update_of_ne hij] using hκc i hi
          have hm : Continuous (fun s : ℝ ↦ (r₀, y_perp + (yk - r₀ * s) • e_k, t)) := by fun_prop
          exact hκk.1.continuous.mul
            ((mollifyAux_continuous hn k (Function.update κ j (dilDeriv (κ j))) σ G
              hκuc hσ.1.continuous hG).comp hm)
        have hsplit : ∫ s in (-1 : ℝ)..1, κ k s * dΦ r₀ (yk - r₀ * s) =
            (∫ s in (-1 : ℝ)..1, -(2 / r₀) * (κ k s * mollifyAux hn k κ (dilDeriv σ) r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t)) -
            (∫ s in (-1 : ℝ)..1, (1 / r₀) * ∑ j ∈ Finset.range k,
              κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
                (y_perp + (yk - r₀ * s) • e_k) t) := by
          have hm : Continuous (fun s : ℝ ↦ (r₀, y_perp + (yk - r₀ * s) • e_k, t)) := by fun_prop
          have h1c : Continuous (fun s ↦ -(2 / r₀) * (κ k s * mollifyAux hn k κ (dilDeriv σ) r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t)) :=
            continuous_const.mul (hκk.1.continuous.mul
              ((mollifyAux_continuous hn k κ (dilDeriv σ) G hκc hDσ.1.continuous hG).comp hm))
          have h2c : Continuous (fun s ↦ (1 / r₀) * ∑ j ∈ Finset.range k,
              κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
                (y_perp + (yk - r₀ * s) • e_k) t) :=
            continuous_const.mul (continuous_finsetSum _ hterm_cont)
          rw [← intervalIntegral.integral_sub (h1c.intervalIntegrable _ _)
            (h2c.intervalIntegrable _ _)]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [dΦ]
            rw [mul_sub, ← mul_assoc (κ k s) (1 / r₀), mul_comm (κ k s) (1 / r₀), mul_assoc,
              Finset.mul_sum]
            ring
        rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        congr 1
        · congr 1; simp only [mollifyAux]
          exact intervalIntegral.integral_congr fun s _ ↦ by rw [hdecomp r₀ s]
        · congr 1
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : k ≠ j := (Finset.mem_range.mp hj).ne'
            simp only [mollifyAux, Function.update_of_ne hne]
            exact intervalIntegral.integral_congr fun s _ ↦ by rw [hdecomp r₀ s]
          · exact fun j hj ↦ (hterm_cont j hj).intervalIntegrable _ _
      rw [hpart1, hpart2, Finset.sum_range_succ]
      ring
@[simp]
theorem projTang_add_last (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    projTang hn (y + a • EuclideanSpace.single (lastIdx hn) 1) = projTang hn y := by
  (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext))
  by_cases hi : i = lastIdx hn
  · subst hi; simp [projTang]
  · simp [projTang, Ne.symm hi]
theorem projTang_eq_self_of_last_zero (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) : projTang hn y = y := by
  simp [projTang, hy]
@[simp]
theorem isGoodKernel_iff {a b : ℝ} {f : ℝ → ℝ} :
    IsGoodKernel a b f ↔ ContDiff ℝ ∞ f ∧ ∀ x, x ≤ a ∨ b ≤ x → f x = 0 :=
  Iff.rfl
theorem radCutoff_deriv_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv radCutoff r = 0 := by
  by_cases hgt : 1 < r
  · have hev : radCutoff =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ radCutoff_zero hs.le
    rw [hev.deriv_eq]; simp
  · have heq : r = 1 := le_antisymm (not_lt.mp hgt) hr
    subst heq
    have hcont := (contDiff_infty_iff_deriv.mp contDiff_radCutoff).2.continuous
    have ht1 : Tendsto (deriv radCutoff) (𝓝[>] 1) (𝓝 (deriv radCutoff 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv radCutoff) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hev : radCutoff =ᶠ[𝓝 s] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun w hw ↦ radCutoff_zero hw.le
        rw [hev.deriv_eq]; simp)
    exact tendsto_nhds_unique ht1 ht2
theorem mollifyAux_add_last (hn : 0 < n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r a : ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r G (y + a • EuclideanSpace.single (lastIdx hn) 1) t =
        mollifyAux hn k κ σ r G y t
  | 0, _, σ, r, a, y, t => by
      simp only [mollifyAux]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hG_last]
  | k + 1, κ, σ, r, a, y, t => by
      simp only [mollifyAux]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : y + a • EuclideanSpace.single (lastIdx hn) 1 -
          (r * s) • EuclideanSpace.single (coordIdx hn k) 1 =
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) +
            a • EuclideanSpace.single (lastIdx hn) 1 := by abel
      rw [heq, mollifyAux_add_last hn hG_last k κ σ r a _ t]
theorem mollifyAux_shift (hn : 0 < n) (dy : EuclideanSpace ℝ (Fin n)) (dt : ℝ) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ)
      (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r G (y + dy) (t + dt) =
        mollifyAux hn k κ σ r (fun x s ↦ G (x + dy) (s + dt)) y t
  | 0, _, σ, r, G, y, t => by
      simp only [mollifyAux]
      exact intervalIntegral.integral_congr fun τ _ ↦ by congr 2; ring
  | k + 1, κ, σ, r, G, y, t => by
      simp only [mollifyAux]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : y + dy - (r * s) • EuclideanSpace.single (coordIdx hn k) 1 =
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) + dy := by abel
      rw [heq, mollifyAux_shift hn dy dt k κ σ r G _ t]
theorem mollifyAux_eq_zero_of_le (hn : 0 < n) {t₀ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG0 : ∀ x s, s ≤ t₀ → G x s = 0) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      mollifyAux hn k κ σ r G y t₀ = 0
  | 0, _, σ, r, y => by
      simp only [mollifyAux]
      refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le zero_le_one] at hτ
      have hle : t₀ - r ^ 2 * τ ≤ t₀ := by nlinarith [sq_nonneg r, hτ.1]
      rw [hG0 y _ hle, mul_zero]
  | k + 1, κ, σ, r, y => by
      simp only [mollifyAux]
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [mollifyAux_eq_zero_of_le hn hG0 k κ σ r _, mul_zero]
theorem abs_kernelMass_le :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
      |(∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range k, ∫ s in (-1 : ℝ)..1, κ j s| ≤
        kernelWeight k κ σ
  | 0, _, σ => by
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, kernelWeight]
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  | k + 1, κ, σ => by
      rw [Finset.prod_range_succ, ← mul_assoc, abs_mul,
        mul_comm _ (|∫ s in (-1 : ℝ)..1, κ k s|)]
      simp only [kernelWeight]
      exact mul_le_mul (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
        (abs_kernelMass_le k κ σ) (abs_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)
end Mollifier
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityParabolicmollifier
section ImportedPaperlibAnalysisNonlinearparabolicregularityHalfspacecorrection
section
noncomputable section
namespace TauCeti.PDE
open Filter Function Metric Set Topology MeasureTheory
open scoped ContDiff NNReal Interval
variable {n : ℕ}
section HalfSpaceCorrection
private def kernelMass (_ : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range (n - 1), ∫ s in (-1 : ℝ)..1, κ j s
private def mollifyExt (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if 0 < y (lastIdx hn)
  then mollifyAux hn (n - 1) κ σ (y (lastIdx hn)) G y t
  else kernelMass hn κ σ * G y t
private lemma mollifyExt_pos (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : 0 < y (lastIdx hn)) (t : ℝ) :
    mollifyExt hn κ σ G y t = mollifyAux hn (n - 1) κ σ (y (lastIdx hn)) G y t := by
  simp [mollifyExt, hy]
private lemma mollifyExt_zero (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) (t : ℝ) :
    mollifyExt hn κ σ G y t = kernelMass hn κ σ * G y t := by
  simp [mollifyExt, hy]
private lemma abs_mollifyExt_le (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hκ : ∀ j < n - 1, Continuous (κ j)) (hσ : Continuous σ) (hG : Continuous (uncurry G))
    (hGbd : ∀ x s, |G x s| ≤ M) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    |mollifyExt hn κ σ G y t| ≤ kernelWeight (n - 1) κ σ * M := by
  by_cases hy : 0 < y (lastIdx hn)
  · rw [mollifyExt_pos hn κ σ G hy]
    exact abs_mollifyAux_le hn (n - 1) κ σ hy.le hM hκ hσ hG fun x s _ _ ↦ hGbd x s
  · simp only [mollifyExt, hy, ↓reduceIte, abs_mul]
    have hmass : |kernelMass hn κ σ| ≤ kernelWeight (n - 1) κ σ := abs_kernelMass_le (n - 1) κ σ
    exact mul_le_mul hmass (hGbd y t) (abs_nonneg _) (kernelWeight_nonneg _ _ _)
private lemma abs_mollifyAux_sub_mass_le (hn : 0 < n) {α : ℝ≥0}
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hκ : ∀ j < n - 1, Continuous (κ j)) (hσ : Continuous σ)
    (hG : Continuous (uncurry G))
    (hGh : ∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    |mollifyAux hn (n - 1) κ σ r G y t - kernelMass hn κ σ * G y t| ≤
      kernelWeight (n - 1) κ σ * (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by
  dsimp only [kernelMass]
  rw [← mollifyAux_const hn (n - 1) κ σ r (G y t) y t,
    mollifyAux_sub hn (n - 1) κ σ r G (fun _ _ ↦ G y t) y t hκ hσ hG continuous_const]
  have hM : 0 ≤ (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by positivity
  have h1 := abs_mollifyAux_le hn (n - 1) κ σ (G := fun x s ↦ G x s - G y t) (y := y) (t := t)
    hr hM hκ hσ (hG.sub continuous_const) fun x s hx hs ↦ ?_
  · linarith
  · have hd : parabolicDist (x, s) (y, t) ≤ (n : ℝ) * r := by
      rw [parabolicDist_def]
      have hsq : Real.sqrt |s - t| ≤ r := by
        calc Real.sqrt |s - t| ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hs
          _ = r := Real.sqrt_sq hr
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      nlinarith
    calc |G x s - G y t| ≤ H * parabolicDist (x, s) (y, t) ^ (α : ℝ) := hGh (x, s) (y, t)
      _ ≤ H * ((n : ℝ) * r) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd
            (NNReal.coe_nonneg α)) hH
      _ = (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by
          rw [Real.mul_rpow (Nat.cast_nonneg n) hr]; ring
private lemma mollifyExt_holder (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ j))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ) :
    ∃ C_h ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      Continuous (uncurry G) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
      ∀ t₁ t₂ : ℝ,
        |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          C_h * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
  let W₀ := kernelWeight (n - 1) κ σ
  let W_dr : ℝ := 2 * kernelWeight (n - 1) κ (dilDeriv σ) +
    ∑ j ∈ Finset.range (n - 1),
      kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ
  have hW₀_nn : 0 ≤ W₀ := kernelWeight_nonneg _ _ _
  have hWdr_nn : 0 ≤ W_dr := add_nonneg (mul_nonneg zero_le_two (kernelWeight_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ kernelWeight_nonneg _ _ _)
  let C₁ : ℝ := 4 * W₀ * (n : ℝ) ^ (α : ℝ) + |kernelMass hn κ σ|
  let C₂ : ℝ := W₀ + W_dr * (n : ℝ) ^ (α : ℝ)
  let C_h : ℝ := max C₁ C₂
  refine ⟨C_h, le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _), ?_⟩
  intro G H hH hG hGh
  have hκc : ∀ j < n - 1, Continuous (κ j) :=
    fun j hj ↦ (isGoodKernel_iff.mp (hκ j hj)).1.continuous
  have hσc : Continuous σ := (isGoodKernel_iff.mp hσ).1.continuous
  have hpair : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      0 ≤ y₁ (lastIdx hn) → y₁ (lastIdx hn) ≤ y₂ (lastIdx hn) → ∀ t₁ t₂ : ℝ,
      |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
        C_h * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ y₂ hr₁_nn hr_le t₁ t₂
    let r₁ := y₁ (lastIdx hn)
    let r₂ := y₂ (lastIdx hn)
    let d := parabolicDist (y₁, t₁) (y₂, t₂)
    have hd_nn : 0 ≤ d := parabolicDist_nonneg _ _
    have hr_diff : r₂ - r₁ ≤ d := by
      have h1 : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ ‖y₁ - y₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (lastIdx hn)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr_le)] at h1
      have : 0 ≤ Real.sqrt |t₁ - t₂| := Real.sqrt_nonneg _
      dsimp only [d, r₁, r₂]; rw [parabolicDist_def]; linarith
    by_cases hcase : r₂ ≤ 2 * d
    · have h1 : |mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁| ≤
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ (α : ℝ) := by
        by_cases hp : 0 < y₁ (lastIdx hn)
        · rw [mollifyExt_pos hn κ σ G hp]
          exact abs_mollifyAux_sub_mass_le hn hH hκc hσc hG hGh hr₁_nn y₁ t₁
        · simp only [mollifyExt, hp, ↓reduceIte, sub_self, abs_zero]
          have hr1_pow : 0 ≤ r₁ ^ (α : ℝ) := Real.rpow_nonneg hr₁_nn _
          positivity
      have h2 : |mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂| ≤
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₂ ^ (α : ℝ) := by
        by_cases hp : 0 < y₂ (lastIdx hn)
        · rw [mollifyExt_pos hn κ σ G hp]
          exact abs_mollifyAux_sub_mass_le hn hH hκc hσc hG hGh
            (hr₁_nn.trans hr_le) y₂ t₂
        · simp only [mollifyExt, hp, ↓reduceIte, sub_self, abs_zero]
          have hr2_pow : 0 ≤ r₂ ^ (α : ℝ) := Real.rpow_nonneg (hr₁_nn.trans hr_le) _
          positivity
      have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast hα1)
        simpa using this
      have hr2α : r₂ ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) :=
        (Real.rpow_le_rpow (hr₁_nn.trans hr_le) hcase (NNReal.coe_nonneg α)).trans
          (by rw [Real.mul_rpow zero_le_two hd_nn]
              exact mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hd_nn _))
      have hr1α : r₁ ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) :=
        (Real.rpow_le_rpow hr₁_nn hr_le (NNReal.coe_nonneg α)).trans hr2α
      have hmid : |kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂| ≤
          |kernelMass hn κ σ| * H * d ^ (α : ℝ) := by
        rw [← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hGh (y₁, t₁) (y₂, t₂)) (abs_nonneg _)
      have htri : |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          |mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁| +
          |kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂| +
          |mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂| := by
        have heq : mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂ =
            (mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁) +
            (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂) -
            (mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂) := by ring
        rw [heq]
        linarith [abs_sub ((mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁) +
          (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂))
          (mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂),
          abs_add_le (mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁)
            (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂)]
      have hcomb : W₀ * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ (α : ℝ) +
          |kernelMass hn κ σ| * H * d ^ (α : ℝ) +
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₂ ^ (α : ℝ) ≤ C₁ * H * d ^ (α : ℝ) := by
        have hfac : 0 ≤ W₀ * (n : ℝ) ^ (α : ℝ) * H := by positivity
        calc _ ≤ W₀ * (n : ℝ) ^ (α : ℝ) * H * (2 * d ^ (α : ℝ)) +
              |kernelMass hn κ σ| * H * d ^ (α : ℝ) +
              W₀ * (n : ℝ) ^ (α : ℝ) * H * (2 * d ^ (α : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_left hr1α hfac,
                mul_le_mul_of_nonneg_left hr2α hfac]
          _ = C₁ * H * d ^ (α : ℝ) := by dsimp only [C₁]; ring
      exact (htri.trans (by linarith)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hH) (Real.rpow_nonneg hd_nn _))
    · have h2d_lt : 2 * d < r₂ := lt_of_not_ge hcase
      have hr₁_gt_d : d < r₁ := by linarith
      have hr₁_pos : 0 < r₁ := hd_nn.trans_lt hr₁_gt_d
      have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr_le
      rw [mollifyExt_pos hn κ σ G hr₁_pos, mollifyExt_pos hn κ σ G hr₂_pos]
      have hshift_eq : mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂ =
          mollifyAux hn (n - 1) κ σ r₁ (fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) y₁ t₁ :=
        by simpa [add_sub_cancel] using
          mollifyAux_shift hn (y₂ - y₁) (t₂ - t₁) (n - 1) κ σ r₁ G y₁ t₁
      have hstepA : |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ -
          mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| ≤ W₀ * H * d ^ (α : ℝ) := by
        let Gdiff : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
          fun x s ↦ G x s - G (x + (y₂ - y₁)) (s + (t₂ - t₁))
        have hGshift : Continuous (uncurry fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) :=
          hG.comp ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.add continuous_const))
        have hGdiff : Continuous (uncurry Gdiff) := hG.sub hGshift
        rw [hshift_eq, mollifyAux_sub hn (n - 1) κ σ r₁ G
          (fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) y₁ t₁ hκc hσc hG hGshift]
        have h1 := abs_mollifyAux_le hn (n - 1) κ σ (G := Gdiff) (y := y₁) (t := t₁) hr₁_pos.le
          (mul_nonneg hH (Real.rpow_nonneg hd_nn _)) hκc hσc hGdiff fun x s _ _ ↦ by
          have hd_eq : parabolicDist (x, s) (x + (y₂ - y₁), s + (t₂ - t₁)) = d := by
            dsimp only [d]; rw [parabolicDist_def, parabolicDist_def]
            congr 1
            · rw [show x - (x + (y₂ - y₁)) = -(y₂ - y₁) by abel, norm_neg, norm_sub_rev]
            · congr 1; rw [show s - (s + (t₂ - t₁)) = t₁ - t₂ by ring]
          simpa [Gdiff, hd_eq] using hGh (x, s) (x + (y₂ - y₁), s + (t₂ - t₁))
        simpa [W₀, Gdiff, mul_assoc] using h1
      have hstepB : |mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂ -
          mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| ≤
          W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) := by
        by_cases hd0 : d = 0
        · have hr_eq : r₁ = r₂ := le_antisymm hr_le (by linarith)
          rw [hr_eq, sub_self, abs_zero]; positivity
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          let f_r : ℝ → ℝ := fun ρ ↦ mollifyAux hn (n - 1) κ σ ρ G y₂ t₂
          let df_r : ℝ → ℝ := fun ρ ↦
            -(2 / ρ) * mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂ -
              (1 / ρ) * ∑ j ∈ Finset.range (n - 1),
                mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂
          have hmass_σ : kernelMass hn κ (dilDeriv σ) = 0 := by
            dsimp only [kernelMass]
            rw [integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hσ, zero_mul]
          have hmass_κ : ∀ j ∈ Finset.range (n - 1),
              kernelMass hn (Function.update κ j (dilDeriv (κ j))) σ = 0 := fun j hj ↦ by
            dsimp only [kernelMass]
            have hprod0 : ∏ i ∈ Finset.range (n - 1),
                ∫ s in (-1 : ℝ)..1, Function.update κ j (dilDeriv (κ j)) i s = 0 :=
              Finset.prod_eq_zero hj (by
                rw [Function.update_self]
                exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num)
                  (hκ j (Finset.mem_range.mp hj)))
            rw [hprod0, mul_zero]
          have hbd_df : ∀ ρ ∈ Icc r₁ r₂,
              ‖df_r ρ‖ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) := fun ρ hρ ↦ by
            have hρ_pos : 0 < ρ := hr₁_pos.trans_le hρ.1
            rw [Real.norm_eq_abs]
            have hA : |mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂| ≤
                kernelWeight (n - 1) κ (dilDeriv σ) * (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ) := by
              have h := abs_mollifyAux_sub_mass_le hn (α := α) hH hκc
                (isGoodKernel_iff.mp (isGoodKernel_dilDeriv hσ)).1.continuous hG hGh hρ_pos.le y₂ t₂
              simpa [hmass_σ] using h
            have hB : ∀ j ∈ Finset.range (n - 1),
                |mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| ≤
                kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ *
                  (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ) := fun j hj ↦ by
              have hκuc : ∀ i < n - 1, Continuous (Function.update κ j (dilDeriv (κ j)) i) := by
                intro i hi; by_cases hij : i = j
                · subst hij
                  simpa using (isGoodKernel_iff.mp (isGoodKernel_dilDeriv (hκ i hi))).1.continuous
                · simpa [Function.update_of_ne hij] using hκc i hi
              have h := abs_mollifyAux_sub_mass_le hn (α := α) hH hκuc
                hσc hG hGh hρ_pos.le y₂ t₂
              simpa [hmass_κ j hj] using h
            have hsum_bd : |∑ j ∈ Finset.range (n - 1),
                mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| ≤
                (∑ j ∈ Finset.range (n - 1),
                  kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ) *
                  ((n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun j hj ↦ (hB j hj).trans_eq (by ring)
            have hρ_pow : ρ ^ (α : ℝ) / ρ = ρ ^ ((α : ℝ) - 1) := by
              rw [Real.rpow_sub hρ_pos, Real.rpow_one]
            have hα1_r : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
            have hρ_mono : ρ ^ ((α : ℝ) - 1) ≤ r₁ ^ ((α : ℝ) - 1) :=
              Real.rpow_le_rpow_of_nonpos hr₁_pos hρ.1 (sub_nonpos.mpr hα1_r)
            calc |df_r ρ|
                ≤ |-(2 / ρ) * mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂| +
                  |(1 / ρ) * ∑ j ∈ Finset.range (n - 1),
                    mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| :=
                  abs_sub _ _
              _ ≤ (2 / ρ) * (kernelWeight (n - 1) κ (dilDeriv σ) *
                    (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ)) +
                  (1 / ρ) * ((∑ j ∈ Finset.range (n - 1),
                    kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ) *
                    ((n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ))) := by
                  rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two hρ_pos),
                    abs_mul, abs_of_pos (one_div_pos.mpr hρ_pos)]
                  exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
                    (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
              _ = W_dr * (n : ℝ) ^ (α : ℝ) * H * (ρ ^ (α : ℝ) / ρ) := by
                  dsimp only [W_dr]; ring
              _ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) := by
                  rw [hρ_pow]
                  exact mul_le_mul_of_nonneg_left hρ_mono (by positivity)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := f_r) (f' := df_r) (s := Icc r₁ r₂)
            (C := W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1))
            (fun ρ hρ ↦ (hasDerivAt_mollifyAux_rad hn (n - 1) κ σ (hr₁_pos.trans_le hρ.1)
              y₂ t₂ hκ hσ hG).hasDerivWithinAt)
            hbd_df (convex_Icc r₁ r₂) (left_mem_Icc.mpr hr_le) (right_mem_Icc.mpr hr_le)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr_le)] at hmvt
          have hpow_le : r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁) ≤ d ^ (α : ℝ) := by
            have hα1_r : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
            have h1 : r₁ ^ ((α : ℝ) - 1) ≤ d ^ ((α : ℝ) - 1) :=
              Real.rpow_le_rpow_of_nonpos hd_pos hr₁_gt_d.le (sub_nonpos.mpr hα1_r)
            calc r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁)
                ≤ d ^ ((α : ℝ) - 1) * d := mul_le_mul h1 hr_diff (sub_nonneg.mpr hr_le)
                  (Real.rpow_nonneg hd_nn _)
              _ = d ^ (α : ℝ) := by
                  rw [Real.rpow_sub hd_pos, Real.rpow_one, div_mul_cancel₀ _ hd_pos.ne']
          calc |f_r r₂ - f_r r₁|
              ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁) := hmvt
            _ = W_dr * (n : ℝ) ^ (α : ℝ) * H * (r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁)) := by ring
            _ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have htri : |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ -
          mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂| ≤
          |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ - mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| +
          |mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂ - mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| := by
        rw [abs_sub_comm (mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂)]
        exact abs_sub_le _ _ _
      calc _ ≤ W₀ * H * d ^ (α : ℝ) + W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) :=
            htri.trans (add_le_add hstepA hstepB)
        _ = C₂ * H * d ^ (α : ℝ) := by dsimp only [C₂]; ring
        _ ≤ C_h * H * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hH) (Real.rpow_nonneg hd_nn _)
  intro y₁ y₂ hy₁ hy₂ t₁ t₂
  rcases le_total (y₁ (lastIdx hn)) (y₂ (lastIdx hn)) with hle | hle
  · exact hpair y₁ y₂ hy₁ hle t₁ t₂
  · rw [abs_sub_comm, parabolicDist_comm]
    exact hpair y₂ y₁ hy₂ hle t₂ t₁
private lemma bound_and_holder_cutoff_mul_mollify (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ r, 1 ≤ r → c r = 0)
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ j))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ) :
    ∃ C ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
      Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ,
        |c (y (lastIdx hn)) * mollifyExt hn κ σ G y t| ≤ C * (M + H)) ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
        ∀ t₁ t₂ : ℝ,
        |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤
          C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  obtain ⟨C_c, hCc_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨L_c, hLc_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.mp hc).2.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  let Mc := max C_c 0
  let Lc := max L_c 0
  have hMc_nn : 0 ≤ Mc := le_max_right _ _
  have hLc_nn : 0 ≤ Lc := le_max_right _ _
  have hc_bd : ∀ r, 0 ≤ r → |c r| ≤ Mc := fun r hr ↦ by
    by_cases hle : r ≤ 1
    · have h1 : |c r| ≤ C_c := by simpa [Real.norm_eq_abs] using hCc_bd r ⟨hr, hle⟩
      exact h1.trans (le_max_left _ _)
    · rw [hc0 r (le_of_not_ge hle), abs_zero]; exact hMc_nn
  have hc_lip : ∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ r₂ → |c r₁ - c r₂| ≤ Lc * |r₁ - r₂| := fun r₁ r₂ h1 h2 ↦ by
    have hderiv_bd : ∀ r ∈ Ici (0 : ℝ), ‖deriv c r‖ ≤ Lc := fun r hr ↦ by
      by_cases hle : r ≤ 1
      · exact (hLc_bd r ⟨hr, hle⟩).trans (le_max_left _ _)
      · have hgt : 1 < r := lt_of_not_ge hle
        have hev : c =ᶠ[𝓝 r] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ hc0 s hs.le
        rw [hev.deriv_eq]; simp [hLc_nn]
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ hc.differentiable (by simp) r) hderiv_bd (convex_Ici 0) h2 h1
  obtain ⟨C_h, hCh_nn, hhold⟩ := mollifyExt_holder hn hα1 hκ hσ
  let W₀ := kernelWeight (n - 1) κ σ
  have hW₀_nn : 0 ≤ W₀ := kernelWeight_nonneg _ _ _
  let C := max (Mc * W₀) (max (Mc * C_h + Lc * W₀) (2 * Mc * W₀))
  refine ⟨C, le_trans (mul_nonneg hMc_nn hW₀_nn) (le_max_left _ _), ?_⟩
  intro G M H hM hH hG hGbd hGh
  have hκc : ∀ j < n - 1, Continuous (κ j) :=
    fun j hj ↦ (isGoodKernel_iff.mp (hκ j hj)).1.continuous
  have hM_bd : ∀ y t, |mollifyExt hn κ σ G y t| ≤ W₀ * M :=
    abs_mollifyExt_le hn hM hκc (isGoodKernel_iff.mp hσ).1.continuous hG hGbd
  refine ⟨fun y hy t ↦ ?_, fun y₁ y₂ hy₁ hy₂ t₁ t₂ ↦ ?_⟩
  · rw [abs_mul]
    calc |c (y (lastIdx hn))| * |mollifyExt hn κ σ G y t|
        ≤ Mc * (W₀ * M) := mul_le_mul (hc_bd _ hy) (hM_bd y t) (abs_nonneg _) hMc_nn
      _ = (Mc * W₀) * M := by ring
      _ ≤ C * (M + H) := mul_le_mul (le_max_left _ _) (by linarith) hM
          (le_trans (mul_nonneg hMc_nn hW₀_nn) (le_max_left _ _))
  · let d := parabolicDist (y₁, t₁) (y₂, t₂)
    have hd_nn : 0 ≤ d := parabolicDist_nonneg _ _
    by_cases hd1 : d ≤ 1
    · have hr_le : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ d := by
        have h1 : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ ‖y₁ - y₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (lastIdx hn)
        have : 0 ≤ Real.sqrt |t₁ - t₂| := Real.sqrt_nonneg _
        dsimp only [d]; rw [parabolicDist_def]; linarith
      have hd_le_pow : d ≤ d ^ (α : ℝ) := by
        by_cases hd0 : d = 0
        · rw [hd0]; exact Real.rpow_nonneg le_rfl _
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          have h := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by exact_mod_cast hα1)
          simpa using h
      have htri : |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤
          |c (y₁ (lastIdx hn))| * |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| +
          |c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))| * |mollifyExt hn κ σ G y₂ t₂| := by
        have heq : c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
            c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂ =
            c (y₁ (lastIdx hn)) * (mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂) +
            (c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))) * mollifyExt hn κ σ G y₂ t₂ := by ring
        rw [heq]
        have hab := abs_add_le
          (c (y₁ (lastIdx hn)) * (mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂))
          ((c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))) * mollifyExt hn κ σ G y₂ t₂)
        simpa only [abs_mul] using hab
      have ht1 : |c (y₁ (lastIdx hn))| * |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          Mc * (C_h * H * d ^ (α : ℝ)) :=
        mul_le_mul (hc_bd _ hy₁) (hhold hH hG hGh y₁ y₂ hy₁ hy₂ t₁ t₂) (abs_nonneg _) hMc_nn
      have ht2 : |c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))| * |mollifyExt hn κ σ G y₂ t₂| ≤
          (Lc * d ^ (α : ℝ)) * (W₀ * M) :=
        mul_le_mul ((hc_lip _ _ hy₁ hy₂).trans
          (mul_le_mul_of_nonneg_left (hr_le.trans hd_le_pow) hLc_nn))
          (hM_bd y₂ t₂) (abs_nonneg _) (by positivity)
      have hC_ge : Mc * C_h + Lc * W₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ (Mc * C_h * H + Lc * W₀ * M) * d ^ (α : ℝ) := by linarith
        _ ≤ (Mc * C_h + Lc * W₀) * (M + H) * d ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_nn _)
            nlinarith [mul_nonneg hMc_nn hCh_nn, mul_nonneg hLc_nn hW₀_nn]
        _ ≤ C * (M + H) * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (add_nonneg hM hH))
              (Real.rpow_nonneg hd_nn _)
    · have h1_le : (1 : ℝ) ≤ d ^ (α : ℝ) :=
        Real.one_le_rpow (le_of_not_ge hd1) (NNReal.coe_nonneg α)
      have htri : |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤ 2 * Mc * W₀ * M := by
        calc _ ≤ |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁| +
              |c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| := abs_sub _ _
          _ ≤ Mc * (W₀ * M) + Mc * (W₀ * M) := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul (hc_bd _ hy₁) (hM_bd y₁ t₁) (abs_nonneg _) hMc_nn)
                (mul_le_mul (hc_bd _ hy₂) (hM_bd y₂ t₂) (abs_nonneg _) hMc_nn)
          _ = 2 * Mc * W₀ * M := by ring
      have hC_ge : 2 * Mc * W₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc _ ≤ 2 * Mc * W₀ * M * 1 := by linarith
        _ ≤ C * (M + H) * d ^ (α : ℝ) :=
            mul_le_mul (mul_le_mul hC_ge (by linarith) hM (by positivity)) h1_le zero_le_one
              (by positivity)
private def pRad (r : ℝ) : ℝ := (1 / 2) * r ^ 2 * radCutoff r
private def qRad (r : ℝ) : ℝ := (1 / 2) * r * radCutoff r
private def pRadOverR (r : ℝ) : ℝ := radCutoff r + (1 / 2) * r * deriv radCutoff r
private lemma contDiff_pRad : ContDiff ℝ ∞ pRad :=
  (contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_radCutoff
private lemma contDiff_qRad : ContDiff ℝ ∞ qRad :=
  (contDiff_const.mul contDiff_id).mul contDiff_radCutoff
private lemma contDiff_pRadOverR : ContDiff ℝ ∞ pRadOverR :=
  contDiff_radCutoff.add
    ((contDiff_const.mul contDiff_id).mul (contDiff_infty_iff_deriv.mp contDiff_radCutoff).2)
private lemma hasDerivAt_pRad (r : ℝ) : HasDerivAt pRad (r * pRadOverR r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) r r := by
    have := ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact this
  have h2 : HasDerivAt radCutoff (deriv radCutoff r) r :=
    (contDiff_radCutoff.differentiable (by simp) r).hasDerivAt
  exact (h1.mul h2).congr_deriv (by dsimp only [pRadOverR]; ring)
private lemma hasDerivAt_qRad (r : ℝ) :
    HasDerivAt qRad ((1 / 2) * radCutoff r + (1 / 2) * r * deriv radCutoff r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) r := by
    simpa using (hasDerivAt_id r).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt radCutoff (deriv radCutoff r) r :=
    (contDiff_radCutoff.differentiable (by simp) r).hasDerivAt
  exact (h1.mul h2).congr_deriv (by ring)
private lemma pRad_zero : pRad 0 = 0 := by simp [pRad]
private lemma qRad_zero : qRad 0 = 0 := by simp [qRad]
private lemma deriv_pRad_zero : deriv pRad 0 = 0 := by
  rw [(hasDerivAt_pRad 0).deriv, zero_mul]
private lemma deriv_deriv_pRad_zero : deriv (deriv pRad) 0 = 1 := by
  have hev : pRad =ᶠ[𝓝 (0 : ℝ)] fun r ↦ (1 / 2 : ℝ) * r ^ 2 :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun r hr ↦ by
      simp [pRad, radCutoff_one hr.le]
  have hev1 : deriv pRad =ᶠ[𝓝 (0 : ℝ)] fun r ↦ r := by
    filter_upwards [hev.deriv] with r hr
    rw [hr]
    exact (((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  rw [hev1.deriv_eq]; simp
private lemma pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : pRad r = 0 := by
  simp [pRad, radCutoff_zero hr]
private lemma qRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : qRad r = 0 := by
  simp [qRad, radCutoff_zero hr]
private lemma pRadOverR_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : pRadOverR r = 0 := by
  simp [pRadOverR, radCutoff_zero hr, radCutoff_deriv_zero_of_ge hr]
private lemma deriv_pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv pRad r = 0 := by
  rw [(hasDerivAt_pRad r).deriv, pRadOverR_eq_zero_of_ge hr, mul_zero]
private lemma deriv_qRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv qRad r = 0 := by
  rw [(hasDerivAt_qRad r).deriv, radCutoff_zero hr, radCutoff_deriv_zero_of_ge hr]; ring
private lemma deriv_deriv_pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv (deriv pRad) r = 0 := by
  by_cases hgt : 1 < r
  · have hev : deriv pRad =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ deriv_pRad_eq_zero_of_ge hs.le
    rw [hev.deriv_eq]; simp
  · have heq : r = 1 := le_antisymm (not_lt.mp hgt) hr
    subst heq
    have hcont := (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp contDiff_pRad).2).2.continuous
    have ht1 : Tendsto (deriv (deriv pRad)) (𝓝[>] 1) (𝓝 (deriv (deriv pRad) 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (deriv pRad)) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hev : deriv pRad =ᶠ[𝓝 s] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun w hw ↦ deriv_pRad_eq_zero_of_ge hw.le
        rw [hev.deriv_eq]; simp)
    exact tendsto_nhds_unique ht1 ht2
private def cmTerm (hn : 0 < n) (c : ℝ → ℝ) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  c (y (lastIdx hn)) * mollifyExt hn κ σ G y t
private lemma bound_and_holder_cmList (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (L : List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)))
    (hL : ∀ e ∈ L, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 j)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2) :
    ∃ C ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
      Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
        (L.map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
      (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
        ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
          C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  induction L with
  | nil =>
      refine ⟨0, le_rfl, fun {_ _ _} hM hH _ _ _ ↦ ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩⟩
  | cons e rest ih =>
      obtain ⟨hc, hc0, hκ, hσ⟩ := hL e (List.mem_cons_self ..)
      obtain ⟨C₁, hC₁, h1⟩ := bound_and_holder_cutoff_mul_mollify hn hα1 hc hc0 hκ hσ
      obtain ⟨C₂, hC₂, h2⟩ := ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {G M H} hM hH hG hGbd hGh ↦ ?_⟩
      obtain ⟨h1s, h1h⟩ := h1 hM hH hG hGbd hGh
      obtain ⟨h2s, h2h⟩ := h2 hM hH hG hGbd hGh
      refine ⟨fun y hy t ↦ ?_, fun y₁ y₂ hy₁ hy₂ t₁ t₂ ↦ ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans ((add_le_add (h1s y hy t) (h2s y hy t)).trans_eq (by ring))
      · simp only [List.map_cons, List.sum_cons]
        have heq : (cmTerm hn e.1 e.2.1 e.2.2 G y₁ t₁ +
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₁ t₁).sum) -
            (cmTerm hn e.1 e.2.1 e.2.2 G y₂ t₂ +
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₂ t₂).sum) =
            (cmTerm hn e.1 e.2.1 e.2.2 G y₁ t₁ - cmTerm hn e.1 e.2.1 e.2.2 G y₂ t₂) +
            ((rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₁ t₁).sum -
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₂ t₂).sum) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans
          ((add_le_add (h1h y₁ y₂ hy₁ hy₂ t₁ t₂) (h2h y₁ y₂ hy₁ hy₂ t₁ t₂)).trans_eq (by ring))
private def κ₀ : ℕ → ℝ → ℝ := fun _ ↦ spaceKernel
private def d1Terms (hn : 0 < n) (j : Fin n) :
    List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)) :=
  if j = lastIdx hn then
    [(deriv pRad, κ₀, timeKernel),
     (fun r ↦ -2 * qRad r, κ₀, dilDeriv timeKernel)] ++
    (List.range (n - 1)).map fun l ↦
      (fun r ↦ -qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)
  else
    [(qRad, Function.update κ₀ j.1 (deriv spaceKernel), timeKernel)]
private def d2Terms (hn : 0 < n) (k j : Fin n) :
    List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)) :=
  if j = lastIdx hn then
    if k = lastIdx hn then
      [(deriv (deriv pRad), κ₀, timeKernel),
       (fun r ↦ -2 * pRadOverR r, κ₀, dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -pRadOverR r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)) ++
      [(fun r ↦ -2 * deriv qRad r, κ₀, dilDeriv timeKernel),
       (fun r ↦ 2 * radCutoff r, κ₀, dilDeriv (dilDeriv timeKernel))] ++
      ((List.range (n - 1)).map fun l ↦
        (radCutoff, Function.update κ₀ l (dilDeriv spaceKernel), dilDeriv timeKernel)) ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -deriv qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)) ++
      ((List.range (n - 1)).map fun l ↦
        (radCutoff, Function.update κ₀ l (dilDeriv spaceKernel), dilDeriv timeKernel)) ++
      ((List.range (n - 1)).flatMap fun l ↦
        (List.range (n - 1)).map fun l' ↦
          let κl := Function.update κ₀ l (dilDeriv spaceKernel)
          (fun r ↦ (1 / 2) * radCutoff r,
            Function.update κl l' (dilDeriv (κl l')), timeKernel))
    else
      [(pRadOverR, Function.update κ₀ k.1 (deriv spaceKernel), timeKernel),
       (fun r ↦ -radCutoff r, Function.update κ₀ k.1 (deriv spaceKernel),
         dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        let κl := Function.update κ₀ l (dilDeriv spaceKernel)
        (fun r ↦ -(1 / 2) * radCutoff r,
          Function.update κl k.1 (deriv (κl k.1)), timeKernel))
  else
    let κj := Function.update κ₀ j.1 (deriv spaceKernel)
    if k = lastIdx hn then
      [(deriv qRad, κj, timeKernel),
       (fun r ↦ -radCutoff r, κj, dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -(1 / 2) * radCutoff r,
          Function.update κj l (dilDeriv (κj l)), timeKernel))
    else
      [(fun r ↦ (1 / 2) * radCutoff r,
        Function.update κj k.1 (deriv (κj k.1)), timeKernel)]
private lemma eval_list_map_range_eq_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((List.range m).map f).sum = ∑ l ∈ Finset.range m, f l := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
private lemma isGoodKernel_κ₀ (i : ℕ) : IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) :=
  isGoodKernel_spaceKernel
private lemma isGoodKernel_update_all {κ : ℕ → ℝ → ℝ} {l : ℕ} {f : ℝ → ℝ}
    (hκ : ∀ i, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hf : IsGoodKernel (-2 / 3) (2 / 3) f) (i : ℕ) :
    IsGoodKernel (-2 / 3) (2 / 3) (Function.update κ l f i) := by
  by_cases hil : i = l
  · rw [hil, Function.update_self]; exact hf
  · rw [Function.update_of_ne hil]; exact hκ i
private lemma isGoodKernel_update {κ : ℕ → ℝ → ℝ} {l : ℕ} {f : ℝ → ℝ}
    (hκ : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hf : IsGoodKernel (-2 / 3) (2 / 3) f) :
    ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (Function.update κ l f i) := fun i hi ↦ by
  by_cases hil : i = l
  · subst hil; simpa using hf
  · simpa [Function.update_of_ne hil] using hκ i hi
private lemma d1Terms_good (hn : 0 < n) (j : Fin n) :
    ∀ e ∈ d1Terms hn j, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 i)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2 := by
  intro e he
  dsimp only [d1Terms] at he
  split_ifs at he with hj
  · rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_pRad).2,
          fun _ hr ↦ deriv_pRad_eq_zero_of_ge hr,
          fun i _ ↦ isGoodKernel_κ₀ i, isGoodKernel_timeKernel⟩
      · rcases List.mem_singleton.mp h1' with rfl
        exact ⟨contDiff_const.mul contDiff_qRad, fun _ hr ↦ by simp [qRad_eq_zero_of_ge hr],
          fun i _ ↦ isGoodKernel_κ₀ i, isGoodKernel_dilDeriv isGoodKernel_timeKernel⟩
    · rcases List.mem_map.mp h2 with ⟨l, -, rfl⟩
      exact ⟨contDiff_qRad.neg, fun _ hr ↦ by simp [qRad_eq_zero_of_ge hr],
        isGoodKernel_update (fun i _ ↦ isGoodKernel_κ₀ i)
          (isGoodKernel_dilDeriv isGoodKernel_spaceKernel), isGoodKernel_timeKernel⟩
  · rcases List.mem_singleton.mp he with rfl
    exact ⟨contDiff_qRad, fun _ hr ↦ qRad_eq_zero_of_ge hr,
      isGoodKernel_update (fun i _ ↦ isGoodKernel_κ₀ i)
        (isGoodKernel_deriv isGoodKernel_spaceKernel), isGoodKernel_timeKernel⟩
private lemma d2Terms_good (hn : 0 < n) (k j : Fin n) :
    ∀ e ∈ d2Terms hn k j, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 i)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2 := by
  intro e he
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hD2ψ := isGoodKernel_dilDeriv hDψ
  have hDη := isGoodKernel_dilDeriv isGoodKernel_spaceKernel
  have hη' := isGoodKernel_deriv isGoodKernel_spaceKernel
  dsimp only [d2Terms] at he
  split_ifs at he with hj hk
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatMap, List.mem_range] at he
    rcases he with ((((((((rfl | rfl) | ⟨l, -, rfl⟩) | (rfl | rfl)) | ⟨l, -, rfl⟩) |
        ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, l', -, rfl⟩))
    · exact ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp contDiff_pRad).2).2,
        fun _ hr ↦ deriv_deriv_pRad_eq_zero_of_ge hr, hκ0, hψ⟩
    · exact ⟨contDiff_const.mul contDiff_pRadOverR,
        fun _ hr ↦ by simp [pRadOverR_eq_zero_of_ge hr], hκ0, hDψ⟩
    · exact ⟨contDiff_pRadOverR.neg, fun _ hr ↦ by simp [pRadOverR_eq_zero_of_ge hr],
        isGoodKernel_update hκ0 hDη, hψ⟩
    · exact ⟨contDiff_const.mul (contDiff_infty_iff_deriv.mp contDiff_qRad).2,
        fun _ hr ↦ by simp [deriv_qRad_eq_zero_of_ge hr], hκ0, hDψ⟩
    · exact ⟨contDiff_const.mul contDiff_radCutoff,
        fun _ hr ↦ by simp [radCutoff_zero hr], hκ0, hD2ψ⟩
    · exact ⟨contDiff_radCutoff, fun _ hr ↦ radCutoff_zero hr,
        isGoodKernel_update hκ0 hDη, hDψ⟩
    · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_qRad).2.neg,
        fun _ hr ↦ by simp [deriv_qRad_eq_zero_of_ge hr], isGoodKernel_update hκ0 hDη, hψ⟩
    · exact ⟨contDiff_radCutoff, fun _ hr ↦ radCutoff_zero hr,
        isGoodKernel_update hκ0 hDη, hDψ⟩
    · have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l)
      exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκl i) (isGoodKernel_dilDeriv (hκl l')), hψ⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
    rcases he with (rfl | rfl) | ⟨l, -, rfl⟩
    · exact ⟨contDiff_pRadOverR, fun _ hr ↦ pRadOverR_eq_zero_of_ge hr,
        isGoodKernel_update hκ0 hη', hψ⟩
    · exact ⟨contDiff_radCutoff.neg, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update hκ0 hη', hDψ⟩
    · have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l)
      exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκl i) (isGoodKernel_deriv (hκl k.1)), hψ⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
    have hκj := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.1)
    rcases he with (rfl | rfl) | ⟨l, -, rfl⟩
    · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_qRad).2, fun _ hr ↦ deriv_qRad_eq_zero_of_ge hr,
        fun i _ ↦ hκj i, hψ⟩
    · exact ⟨contDiff_radCutoff.neg, fun _ hr ↦ by simp [radCutoff_zero hr],
        fun i _ ↦ hκj i, hDψ⟩
    · exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκj i) (isGoodKernel_dilDeriv (hκj l)), hψ⟩
  · simp only [List.mem_singleton] at he
    rcases he with rfl
    have hκj := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.1)
    exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
      isGoodKernel_update (fun i _ ↦ hκj i) (isGoodKernel_deriv (hκj k.1)), hψ⟩
private lemma hasDerivAt_cmTerm_space (hn : 0 < n)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG : Continuous (uncurry G))
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < y (lastIdx hn)) (t : ℝ) (k : Fin n) :
    HasDerivAt (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • EuclideanSpace.single k 1) t)
      (if k = lastIdx hn then
        deriv c (y (lastIdx hn)) * mollifyExt hn κ σ G y t -
          (2 * c (y (lastIdx hn)) / y (lastIdx hn)) * mollifyExt hn κ (dilDeriv σ) G y t -
          (c (y (lastIdx hn)) / y (lastIdx hn)) * ∑ l ∈ Finset.range (n - 1),
            mollifyExt hn (Function.update κ l (dilDeriv (κ l))) σ G y t
      else
        (c (y (lastIdx hn)) / y (lastIdx hn)) *
          mollifyExt hn (Function.update κ k.1 (deriv (κ k.1))) σ G y t) 0 := by
  let r := y (lastIdx hn)
  let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  by_cases hk : k = lastIdx hn
  · subst hk
    simp only [↓reduceIte]
    have hlast : ∀ s : ℝ, (y + s • e_k) (lastIdx hn) = r + s :=
      fun s ↦ by simp [r, e_k]
    have hev : (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ c (r + s) * mollifyAux hn (n - 1) κ σ (r + s) G y t := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hy)] with s hs
      have hpos : 0 < (y + s • e_k) (lastIdx hn) := by
        rw [hlast]; linarith [Set.mem_Ioi.mp hs]
      dsimp only [cmTerm]
      rw [mollifyExt_pos hn κ σ G hpos, hlast]
      dsimp only [e_k]
      rw [mollifyAux_add_last hn hG_last]
    have hdc : HasDerivAt (fun s : ℝ ↦ c (r + s)) (deriv c r) 0 := by
      have h1 := ((hc.differentiable (by simp) r).hasDerivAt).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add r) (add_zero r).symm
      simpa [Function.comp_def] using h1
    have hdm : HasDerivAt (fun s : ℝ ↦ mollifyAux hn (n - 1) κ σ (r + s) G y t)
        (-(2 / r) * mollifyAux hn (n - 1) κ (dilDeriv σ) r G y t -
          (1 / r) * ∑ l ∈ Finset.range (n - 1),
            mollifyAux hn (n - 1) (Function.update κ l (dilDeriv (κ l))) σ r G y t) 0 := by
      have h1 := (hasDerivAt_mollifyAux_rad hn (n - 1) κ σ hy y t hκ hσ hG).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add r) (add_zero r).symm
      simpa [Function.comp_def] using h1
    have hmul : HasDerivAt (fun s : ℝ ↦ c (r + s) * mollifyAux hn (n - 1) κ σ (r + s) G y t)
        (deriv c r * mollifyAux hn (n - 1) κ σ (r + 0) G y t +
          c (r + 0) * (-(2 / r) * mollifyAux hn (n - 1) κ (dilDeriv σ) r G y t -
            (1 / r) * ∑ l ∈ Finset.range (n - 1),
              mollifyAux hn (n - 1) (Function.update κ l (dilDeriv (κ l))) σ r G y t)) 0 :=
      hdc.mul hdm
    have hprod := hmul.congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    simp only [add_zero, mollifyExt_pos hn _ _ G hy]
    dsimp only [r]; ring
  · simp only [hk, ↓reduceIte]
    have hk_lt : k.1 < n - 1 := by
      have h1 : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
      omega
    have hcoord_eq : coordIdx hn k.1 = k := by
      apply Fin.ext; exact coordIdx_val_of_lt hn k.2
    have hlast : ∀ s : ℝ, (y + s • e_k) (lastIdx hn) = r := fun s ↦ by
      simp [r, e_k, Ne.symm hk]
    have hfun : (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t) =
        fun s : ℝ ↦ c r * mollifyAux hn (n - 1) κ σ r G
          (y + s • EuclideanSpace.single (coordIdx hn k.1) 1) t := by
      (first | ext s | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; try ext))
      dsimp only [cmTerm]
      have hpos : 0 < (y + s • e_k) (lastIdx hn) := by rw [hlast]; exact hy
      rw [mollifyExt_pos hn κ σ G hpos, hlast, hcoord_eq]
    rw [show (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • EuclideanSpace.single k 1) t) =
        fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t from rfl, hfun]
    have h1 := (hasDerivAt_mollifyAux_space hn (n - 1) κ σ hy y t hk_lt le_rfl hκ hσ hG).const_mul
      (c r)
    refine h1.congr_deriv ?_
    rw [mollifyExt_pos hn _ _ G hy]
    ring
private lemma evalList_deriv_eq (hn : 0 < n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG : Continuous (uncurry G))
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < y (lastIdx hn)) (t : ℝ) :
    let evalL := fun (L : List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ))) (x : EuclideanSpace ℝ (Fin n)) ↦
      (L.map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G x t).sum
    (∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ cmTerm hn pRad κ₀ timeKernel G
        (y + s • EuclideanSpace.single j 1) t)
        (evalL (d1Terms hn j) y) 0) ∧
    (∀ k j : Fin n,
      HasDerivAt (fun s : ℝ ↦ evalL (d1Terms hn j) (y + s • EuclideanSpace.single k 1))
        (evalL (d2Terms hn k j) y) 0) := by
  intro evalL
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hDη := isGoodKernel_dilDeriv isGoodKernel_spaceKernel
  have hη' := isGoodKernel_deriv isGoodKernel_spaceKernel
  let r := y (lastIdx hn)
  have hr : r ≠ 0 := hy.ne'
  have hp_div : pRad r / r = qRad r := by dsimp only [pRad, qRad]; field_simp [hr]
  have hq_div : qRad r / r = (1 / 2) * radCutoff r := by dsimp only [qRad]; field_simp [hr]
  have hp'_div : deriv pRad r / r = pRadOverR r := by
    rw [(hasDerivAt_pRad r).deriv]; field_simp [hr]
  refine ⟨fun j ↦ ?_, fun k j ↦ ?_⟩
  · have h1 := hasDerivAt_cmTerm_space hn contDiff_pRad hκ0 hψ hG hG_last hy t j
    refine h1.congr_deriv ?_
    dsimp only [evalL, d1Terms]
    split_ifs with hj
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      simp only [cmTerm, neg_mul, Finset.sum_neg_distrib]
      have h2p : 2 * pRad r / r = 2 * qRad r := by rw [mul_div_assoc, hp_div]
      rw [h2p, hp_div, Finset.mul_sum]
      dsimp only [r, κ₀]; ring
    · simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, cmTerm]
      rw [hp_div]; rfl
  · dsimp only [evalL, d1Terms, d2Terms]
    by_cases hj : j = lastIdx hn
    · simp only [hj, ↓reduceIte]
      have hfun : (fun s : ℝ ↦
          (((deriv pRad, κ₀, timeKernel) :: (fun r ↦ -2 * qRad r, κ₀, dilDeriv timeKernel) :: [] ++
            (List.range (n - 1)).map fun l ↦
              (fun r ↦ -qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)).map
            fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G (y + s • EuclideanSpace.single k 1) t).sum) =
          fun s : ℝ ↦
            cmTerm hn (deriv pRad) κ₀ timeKernel G (y + s • EuclideanSpace.single k 1) t +
            cmTerm hn (fun r ↦ -2 * qRad r) κ₀ (dilDeriv timeKernel) G
              (y + s • EuclideanSpace.single k 1) t +
            ∑ l ∈ Finset.range (n - 1),
              cmTerm hn (fun r ↦ -qRad r) (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G
                (y + s • EuclideanSpace.single k 1) t := by
        (first | ext s | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; try ext))
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hfun]
      have hd1 := hasDerivAt_cmTerm_space hn (contDiff_infty_iff_deriv.mp contDiff_pRad).2
        hκ0 hψ hG hG_last hy t k
      have hd2 := hasDerivAt_cmTerm_space hn (c := fun r ↦ (-2 : ℝ) * qRad r)
        (contDiff_const.mul contDiff_qRad) hκ0 hDψ hG hG_last hy t k
      have hd3 : ∀ l ∈ Finset.range (n - 1),
          HasDerivAt (fun s : ℝ ↦ cmTerm hn (fun r ↦ -qRad r)
            (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G
            (y + s • EuclideanSpace.single k 1) t) _ 0 := fun l _ ↦
        hasDerivAt_cmTerm_space hn contDiff_qRad.neg
          (isGoodKernel_update hκ0 hDη) hψ hG hG_last hy t k
      have htot := (hd1.fun_add hd2).fun_add (HasDerivAt.fun_sum hd3)
      refine htot.congr_deriv ?_
      by_cases hk : k = lastIdx hn
      · simp only [hk, ↓reduceIte]
        have hd_m2q : deriv (fun s ↦ -2 * qRad s) r = -2 * deriv qRad r :=
          (((contDiff_qRad.differentiable (by simp) r).hasDerivAt).const_mul (-2)).deriv
        have hd_mq : deriv (fun s ↦ -qRad s) r = -deriv qRad r :=
          ((contDiff_qRad.differentiable (by simp) r).hasDerivAt).neg.deriv
        have h2p' : 2 * deriv pRad r / r = 2 * pRadOverR r := by rw [mul_div_assoc, hp'_div]
        have h2q : 2 * (-2 * qRad r) / r = -2 * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have h1q : -2 * qRad r / r = -radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have hmq1 : 2 * -qRad r / r = -radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have hmq2 : -qRad r / r = -(1 / 2) * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        rw [hd_m2q, hd_mq, h2p', hp'_div, h2q, h1q, hmq1, hmq2]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, List.map_flatMap,
          list_sum_flatMap, eval_list_map_range_eq_sum, cmTerm]
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.mul_sum, neg_mul, sub_neg_eq_add]
        dsimp only [r, κ₀]; ring
      · simp only [hk, ↓reduceIte]
        have h1q : -2 * qRad r / r = -radCutoff r := by dsimp only [qRad]; field_simp [hr]
        have hmq2 : -qRad r / r = -(1 / 2) * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        rw [hp'_div, h1q, hmq2]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum,
          cmTerm]
        dsimp only [r, κ₀]
    · simp only [hj, ↓reduceIte]
      have hκj : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3)
          (Function.update κ₀ j.1 (deriv spaceKernel) i) :=
        isGoodKernel_update hκ0 hη'
      have hfun : (fun s : ℝ ↦ ([(qRad, Function.update κ₀ j.1 (deriv spaceKernel), timeKernel)].map
          fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G (y + s • EuclideanSpace.single k 1) t).sum) =
          fun s : ℝ ↦ cmTerm hn qRad (Function.update κ₀ j.1 (deriv spaceKernel)) timeKernel G
            (y + s • EuclideanSpace.single k 1) t := by (first | ext s | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; try ext)); simp
      rw [hfun]
      have hd := hasDerivAt_cmTerm_space hn contDiff_qRad hκj hψ hG hG_last hy t k
      refine hd.congr_deriv ?_
      by_cases hk : k = lastIdx hn
      · simp only [hk, ↓reduceIte]
        have h2q : 2 * qRad r / r = radCutoff r := by dsimp only [qRad]; field_simp [hr]
        rw [h2q, hq_div]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum,
          cmTerm, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul]
        dsimp only [r, κ₀]; ring
      · simp only [hk, ↓reduceIte]
        rw [hq_div]
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, cmTerm]
        rfl
private lemma kernelMass_eq_zero_of_sigma_zero (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : ∫ τ in (0 : ℝ)..1, σ τ = 0) : kernelMass hn κ σ = 0 := by
  simp [kernelMass, hσ]
private lemma kernelMass_eq_zero_of_kappa_zero (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    {l : ℕ} (hl : l < n - 1) (hκ : ∫ s in (-1 : ℝ)..1, κ l s = 0) :
    kernelMass hn κ σ = 0 := by
  dsimp only [kernelMass]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hl) hκ, mul_zero]
private lemma kernelMass_κ₀_ψ (hn : 0 < n) : kernelMass hn κ₀ timeKernel = 1 := by
  dsimp only [kernelMass, κ₀]
  rw [integral_timeKernel, one_mul]
  exact Finset.prod_eq_one fun _ _ ↦ integral_spaceKernel
private lemma d2_boundary_value (hn : 0 < n)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) (t : ℝ) (k j : Fin n) :
    ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum =
      if k = lastIdx hn ∧ j = lastIdx hn then G y t else 0 := by
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hη := isGoodKernel_spaceKernel
  have hDη := isGoodKernel_dilDeriv hη
  have hη' := isGoodKernel_deriv hη
  have hI_Dψ : ∫ τ in (0 : ℝ)..1, dilDeriv timeKernel τ = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hψ
  have hI_D2ψ : ∫ τ in (0 : ℝ)..1, dilDeriv (dilDeriv timeKernel) τ = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hDψ
  have hI_Dη : ∫ s in (-1 : ℝ)..1, dilDeriv spaceKernel s = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hη
  have hI_η' : ∫ s in (-1 : ℝ)..1, deriv spaceKernel s = 0 :=
    integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hη
  have hcm0_σ : ∀ c κ σ, ∫ τ in (0 : ℝ)..1, σ τ = 0 → cmTerm hn c κ σ G y t = 0 :=
    fun c κ σ h0 ↦ by
      simp [cmTerm, mollifyExt_zero hn κ σ G hy, kernelMass_eq_zero_of_sigma_zero hn h0]
  have hcm0_κ : ∀ c κ σ l, l < n - 1 → ∫ s in (-1 : ℝ)..1, κ l s = 0 →
      cmTerm hn c κ σ G y t = 0 := fun c κ σ l hl h0 ↦ by
    simp [cmTerm, mollifyExt_zero hn κ σ G hy, kernelMass_eq_zero_of_kappa_zero hn hl h0]
  dsimp only [d2Terms]
  by_cases hj : j = lastIdx hn
  · by_cases hk : k = lastIdx hn
    · simp only [hj, hk, and_self, ↓reduceIte]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, List.map_flatMap,
        list_sum_flatMap, eval_list_map_range_eq_sum]
      have hfirst : cmTerm hn (deriv (deriv pRad)) κ₀ timeKernel G y t = G y t := by
        rw [cmTerm, hy, deriv_deriv_pRad_zero, mollifyExt_zero hn κ₀ timeKernel G hy,
          kernelMass_κ₀_ψ hn, one_mul, one_mul]
      have hzero_l : ∀ c, ∑ l ∈ Finset.range (n - 1),
          cmTerm hn c (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G y t = 0 :=
        fun c ↦ Finset.sum_eq_zero fun l hl ↦
          hcm0_κ c _ _ l (Finset.mem_range.mp hl) (by simpa using hI_Dη)
      have hzero_l2 : ∀ c, ∑ l ∈ Finset.range (n - 1),
          cmTerm hn c (Function.update κ₀ l (dilDeriv spaceKernel)) (dilDeriv timeKernel) G y t =
            0 := fun c ↦ Finset.sum_eq_zero fun l _ ↦ hcm0_σ c _ _ hI_Dψ
      have hzero_ll : ∑ l ∈ Finset.range (n - 1), ∑ l' ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ (1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ l (dilDeriv spaceKernel)) l'
              (dilDeriv (Function.update κ₀ l (dilDeriv spaceKernel) l')))
            timeKernel G y t = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun l' hl' ↦ ?_
        have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l) l'
        exact hcm0_κ _ _ _ l' (Finset.mem_range.mp hl') (by
          rw [Function.update_self]
          exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hκl)
      rw [hfirst, hcm0_σ _ _ _ hI_Dψ, hcm0_σ _ _ _ hI_Dψ, hcm0_σ _ _ _ hI_D2ψ,
        hzero_l, hzero_l, hzero_l2, hzero_ll]
      ring
    · simp only [hj, hk, false_and, ↓reduceIte]
      have hk_lt : k.1 < n - 1 := by
        have h1 : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
        omega
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hcm0_κ _ _ _ k.1 hk_lt (by simpa using hI_η'), hcm0_σ _ _ _ hI_Dψ]
      have hsum0 : ∑ l ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ -(1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ l (dilDeriv spaceKernel)) k.1
              (deriv (Function.update κ₀ l (dilDeriv spaceKernel) k.1)))
            timeKernel G y t = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l) k.1
        exact hcm0_κ _ _ _ k.1 hk_lt (by
          rw [Function.update_self]
          exact integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hκl)
      rw [hsum0]; ring
  · have hj_lt : j.1 < n - 1 := by
      have h1 : j.1 ≠ n - 1 := fun heq ↦ hj (Fin.ext (heq.trans (lastIdx_val hn).symm))
      omega
    have hκj_good := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.1)
    by_cases hk : k = lastIdx hn
    · simp only [hj, hk, and_false, ↓reduceIte]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hcm0_κ _ _ _ j.1 hj_lt (by simpa using hI_η'), hcm0_σ _ _ _ hI_Dψ]
      have hsum0 : ∑ l ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ -(1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ j.1 (deriv spaceKernel)) l
              (dilDeriv (Function.update κ₀ j.1 (deriv spaceKernel) l)))
            timeKernel G y t = 0 :=
        Finset.sum_eq_zero fun l hl ↦ hcm0_κ _ _ _ l (Finset.mem_range.mp hl) (by
          rw [Function.update_self]
          exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) (hκj_good l))
      rw [hsum0]; ring
    · simp only [hj, hk, and_false, ↓reduceIte]
      have hk_lt : k.1 < n - 1 := by
        have h1 : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
        omega
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      exact hcm0_κ _ _ _ k.1 hk_lt (by
        rw [Function.update_self]
        exact integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) (hκj_good k.1))
private lemma norm_sum_proj_smulRight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin n → E) :
    ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (v j)‖ ≤ ∑ j : Fin n, ‖v j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  have hx : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx (norm_nonneg (v j))
theorem exists_halfSpace_correction (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C_corr > 0,
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M_g H_g : ℝ},
        0 ≤ M_g → 0 ≤ H_g →
        let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y i_last}
        let H_op : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y i_last}
        (∀ y, y i_last = 0 → g y (-1) = 0) →
        (∀ y, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, |g y t| ≤ M_g) →
        (∀ y₁, y₁ i_last = 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
          ∀ y₂, y₂ i_last = 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
            |g y₁ t₁ - g y₂ t₂| ≤ H_g * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) →
        ∃ (W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
          (DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (D2W : EuclideanSpace ℝ (Fin n) → ℝ →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          (∀ y ∈ H_cl, W y (-1) = 0) ∧
          (∀ y ∈ H_cl, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
            W y t = 0 ∧ DW y t = 0 ∧ dtW y t = 0 ∧
            ∀ i j, D2W y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              if i = i_last ∧ j = i_last then g y t else 0) ∧
          (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ W x t) (DW y t) y) ∧
          (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ DW x t) (D2W y t) y) ∧
          (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivAt (W y) (dtW y t) t) ∧
          let B := C_corr * (M_g + H_g)
          (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
            |W y t| ≤ B ∧ ‖DW y t‖ ≤ B ∧ ‖D2W y t‖ ≤ B ∧ |dtW y t| ≤ B) ∧
          (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
            let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
            |W y₁ t₁ - W y₂ t₂| ≤ B * dα ∧
            ‖DW y₁ t₁ - DW y₂ t₂‖ ≤ B * dα ∧
            ‖D2W y₁ t₁ - D2W y₂ t₂‖ ≤ B * dα ∧
            |dtW y₁ t₁ - dtW y₂ t₂| ≤ B * dα) := by
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  obtain ⟨C_W, hCW_nn, hW_est⟩ := bound_and_holder_cutoff_mul_mollify hn hα1.le
    contDiff_pRad (fun _ hr ↦ pRad_eq_zero_of_ge hr) hκ0 hψ
  obtain ⟨C_dt, hCdt_nn, hdt_est⟩ := bound_and_holder_cutoff_mul_mollify hn hα1.le
    (c := fun r ↦ (1 / 2 : ℝ) * radCutoff r)
    (contDiff_const.mul contDiff_radCutoff) (fun _ hr ↦ by simp [radCutoff_zero hr])
    hκ0 (isGoodKernel_deriv hψ)
  have hd1_ex : ∀ j : Fin n, ∃ C ≥ 0,
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
        Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
        (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
          ((d1Terms hn j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
        (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
          ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
            C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :=
    fun j ↦ bound_and_holder_cmList hn hα1.le (d1Terms hn j) (d1Terms_good hn j)
  choose C_d1 hCd1_nn hd1_est using hd1_ex
  have hd2_ex : ∀ k j : Fin n, ∃ C ≥ 0,
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
        Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
        (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
          ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
        (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
          ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
            C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :=
    fun k j ↦ bound_and_holder_cmList hn hα1.le (d2Terms hn k j) (d2Terms_good hn k j)
  choose C_d2 hCd2_nn hd2_est using hd2_ex
  let C_corr : ℝ := 1 + C_W + C_dt + (∑ j : Fin n, C_d1 j) + ∑ k : Fin n, ∑ j : Fin n, C_d2 k j
  have hC1_nn : 0 ≤ ∑ j : Fin n, C_d1 j := Finset.sum_nonneg fun j _ ↦ hCd1_nn j
  have hC2_nn : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hCd2_nn k j
  refine ⟨C_corr, by positivity, ?_⟩
  intro g M_g H_g hMg hHg i_last H_cl H_op hg_init hg_bd hg_h
  have hil_eq : i_last = lastIdx hn := Fin.ext (lastIdx_val hn).symm
  dsimp only [H_cl, H_op] at *
  simp only [hil_eq] at *
  let G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ g (projTang hn y) (max (-1) (min t 0))
  have hclamp_mem : ∀ t : ℝ, max (-1 : ℝ) (min t 0) ∈ Icc (-1 : ℝ) 0 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp_lip : ∀ t₁ t₂ : ℝ,
      |max (-1 : ℝ) (min t₁ 0) - max (-1 : ℝ) (min t₂ 0)| ≤ |t₁ - t₂| := fun t₁ t₂ ↦ by
    have h1 : |max (-1 : ℝ) (min t₁ 0) - max (-1 : ℝ) (min t₂ 0)| ≤ |min t₁ 0 - min t₂ 0| := by
      simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (min t₁ 0 - min t₂ 0), le_abs_self (min t₁ 0 - min t₂ 0)]
    have h2 : |min t₁ 0 - min t₂ 0| ≤ |t₁ - t₂| := by
      simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]
    exact h1.trans h2
  have hG_bd : ∀ y t, |G y t| ≤ M_g := fun y t ↦
    hg_bd (projTang hn y) (projTang_last hn y) _ (hclamp_mem t)
  have hG_h : ∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H_g * parabolicDist z₁ z₂ ^ (α : ℝ) :=
    fun z₁ z₂ ↦ by
      have hd_le : parabolicDist (projTang hn z₁.1, max (-1) (min z₁.2 0))
          (projTang hn z₂.1, max (-1) (min z₂.2 0)) ≤ parabolicDist z₁ z₂ := by
        rw [parabolicDist_def, parabolicDist_def]
        exact add_le_add (norm_projTang_sub_le hn z₁.1 z₂.1)
          (Real.sqrt_le_sqrt (hclamp_lip z₁.2 z₂.2))
      exact (hg_h _ (projTang_last hn z₁.1) _ (hclamp_mem z₁.2)
        _ (projTang_last hn z₂.1) _ (hclamp_mem z₂.2)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd_le
          (NNReal.coe_nonneg α)) hHg)
  have hG_cont : Continuous (uncurry G) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    let η : ℝ := min 1 ((ε / (H_g + 1)) ^ (1 / (α : ℝ)) / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    let δ : ℝ := (η / 2) ^ 2
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have hdx : ‖z.1 - z₀.1‖ < δ := by
      have := (Prod.dist_eq (x := z) (y := z₀)) ▸ hz
      exact lt_of_le_of_lt (le_max_left _ _) this
    have hdt : |z.2 - z₀.2| < δ := by
      have := (Prod.dist_eq (x := z) (y := z₀)) ▸ hz
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) this
    have hδ_le_half : δ ≤ η / 2 := by dsimp only [δ]; nlinarith
    have hsqrt_δ : Real.sqrt δ = η / 2 := Real.sqrt_sq (by positivity)
    have hd_lt : parabolicDist z z₀ < η := by
      rw [parabolicDist_def]
      have h2 : Real.sqrt |z.2 - z₀.2| < η / 2 :=
        hsqrt_δ ▸ Real.sqrt_lt_sqrt (abs_nonneg _) hdt
      linarith
    have hη_lt : η < (ε / (H_g + 1)) ^ (1 / (α : ℝ)) :=
      (min_le_right _ _).trans_lt (half_lt_self (by positivity))
    have hpow_lt : parabolicDist z z₀ ^ (α : ℝ) < ε / (H_g + 1) := by
      calc parabolicDist z z₀ ^ (α : ℝ)
          < ((ε / (H_g + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_lt_rpow (parabolicDist_nonneg _ _) (hd_lt.trans hη_lt) hα_pos
        _ = (ε / (H_g + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (H_g + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hHg_lt : H_g * (ε / (H_g + 1)) < ε := by
      have hden : 0 < H_g + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    exact (hG_h z z₀).trans_lt ((mul_le_mul_of_nonneg_left hpow_lt.le hHg).trans_lt hHg_lt)
  have hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u :=
    fun x a u ↦ by dsimp only [G]; rw [projTang_add_last]
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ cmTerm hn pRad κ₀ timeKernel G y t
  let dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ cmTerm hn (fun r ↦ (1 / 2) * radCutoff r) κ₀ (deriv timeKernel) G y t
  let d1W : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun j y t ↦
    ((d1Terms hn j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
  let d2W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k j y t ↦
    ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
  let DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d1W j y t)
  let D2W : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    ∑ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
      (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j y t))
  obtain ⟨hW_s, hW_h⟩ := hW_est hMg hHg hG_cont hG_bd hG_h
  obtain ⟨hdt_s, hdt_h⟩ := hdt_est hMg hHg hG_cont hG_bd hG_h
  have hd1_s : ∀ j y, 0 ≤ y (lastIdx hn) → ∀ t, |d1W j y t| ≤ C_d1 j * (M_g + H_g) :=
    fun j ↦ (hd1_est j hMg hHg hG_cont hG_bd hG_h).1
  have hd1_h : ∀ j y₁ y₂, 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) → ∀ t₁ t₂,
      |d1W j y₁ t₁ - d1W j y₂ t₂| ≤
        C_d1 j * (M_g + H_g) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun j ↦ (hd1_est j hMg hHg hG_cont hG_bd hG_h).2
  have hd2_s : ∀ k j y, 0 ≤ y (lastIdx hn) → ∀ t, |d2W k j y t| ≤ C_d2 k j * (M_g + H_g) :=
    fun k j ↦ (hd2_est k j hMg hHg hG_cont hG_bd hG_h).1
  have hd2_h : ∀ k j y₁ y₂, 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) → ∀ t₁ t₂,
      |d2W k j y₁ t₁ - d2W k j y₂ t₂| ≤
        C_d2 k j * (M_g + H_g) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun k j ↦ (hd2_est k j hMg hHg hG_cont hG_bd hG_h).2
  have hcont_of_hold : ∀ {E : Type} [NormedAddCommGroup E] {F : EuclideanSpace ℝ (Fin n) → E}
      {C : ℝ}, 0 ≤ C →
      (∀ x₁ x₂, 0 ≤ x₁ (lastIdx hn) → 0 ≤ x₂ (lastIdx hn) →
        ‖F x₁ - F x₂‖ ≤ C * ‖x₁ - x₂‖ ^ (α : ℝ)) →
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastIdx hn)}, ContinuousAt F y := by
    intro E _ F C hC hFh y hy
    have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hy_pos : 0 < y (lastIdx hn) := hy
    let δ : ℝ := min (y (lastIdx hn)) ((ε / (C + 1)) ^ (1 / (α : ℝ)))
    have hδ_pos : 0 < δ := lt_min hy_pos (by positivity)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [dist_eq_norm] at hx
    have hx_pos : 0 ≤ x (lastIdx hn) := by
      have h1 : |x (lastIdx hn) - y (lastIdx hn)| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (lastIdx hn)
      have h2 : ‖x - y‖ < y (lastIdx hn) := hx.trans_le (min_le_left _ _)
      linarith [neg_abs_le (x (lastIdx hn) - y (lastIdx hn))]
    have hpow : ‖x - y‖ ^ (α : ℝ) < ε / (C + 1) := by
      calc ‖x - y‖ ^ (α : ℝ)
          < ((ε / (C + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_lt_rpow (norm_nonneg _) (hx.trans_le (min_le_right _ _)) hα_pos
        _ = (ε / (C + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (C + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hC_lt : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C + 1)]; nlinarith
    rw [dist_eq_norm]
    exact (hFh x y hx_pos hy_pos.le).trans_lt
      ((mul_le_mul_of_nonneg_left hpow.le hC).trans_lt hC_lt)
  have hHop_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous
  have hI_ψ' : ∫ τ in (0 : ℝ)..1, deriv timeKernel τ = 0 :=
    integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hψ
  refine ⟨W, DW, D2W, dtW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro y hy
    by_cases hpos : 0 < y (lastIdx hn)
    · dsimp only [W, cmTerm]
      rw [mollifyExt_pos hn _ _ G hpos]
      have hG0 : ∀ x s, s ≤ -1 → G x s = 0 := fun x s hs ↦ by
        dsimp only [G]
        have hm : max (-1 : ℝ) (min s 0) = -1 := by
          rw [min_eq_left (by linarith), max_eq_left hs]
        rw [hm]; exact hg_init _ (projTang_last hn x)
      rw [mollifyAux_eq_zero_of_le hn hG0, mul_zero]
    · have h0 : y (lastIdx hn) = 0 := le_antisymm (not_lt.mp hpos) hy
      simp [W, cmTerm, h0, pRad_zero]
  ·
    intro y _ hy0 t ht
    have hW0 : W y t = 0 := by simp [W, cmTerm, hy0, pRad_zero]
    have hdt0 : dtW y t = 0 := by
      simp [dtW, cmTerm, mollifyExt_zero hn _ _ G hy0,
        kernelMass_eq_zero_of_sigma_zero hn hI_ψ']
    have hDW0 : DW y t = 0 := by
      have hd10 : ∀ j : Fin n, d1W j y t = 0 := fun j ↦ by
        dsimp only [d1W, d1Terms]
        split_ifs
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
          simp [cmTerm, hy0, deriv_pRad_zero, qRad_zero]
        · simp [cmTerm, hy0, qRad_zero]
      simp [DW, hd10]
    refine ⟨hW0, hDW0, hdt0, fun i j ↦ ?_⟩
    have hev : D2W y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2W i j y t := by
      simp only [D2W, sum_apply, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
          PiLp.proj_apply, PiLp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro a _ hai; simp [hai]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hev]
    dsimp only [d2W]
    rw [d2_boundary_value hn G hy0 t i j]
    have hG_eq : G y t = g y t := by
      dsimp only [G]
      rw [projTang_eq_self_of_last_zero hn hy0, min_eq_left ht.2, max_eq_right ht.1]
    rw [hG_eq]
  ·
    intro y hy t _
    exact hasFDerivAt_of_partialDerivs (f := fun x ↦ W x t) (df := fun j x ↦ d1W j x t)
      hHop_open hy
      (fun j x hx ↦ (evalList_deriv_eq hn hG_cont hG_last hx t).1 j)
      (fun j ↦ hcont_of_hold (mul_nonneg (hCd1_nn j) (add_nonneg hMg hHg))
        (fun x₁ x₂ h1 h2 ↦ by
          simpa [Real.norm_eq_abs, parabolicDist_def] using hd1_h j x₁ x₂ h1 h2 t t) y hy)
  ·
    intro y hy t _
    refine hasFDerivAt_of_partialDerivs (f := fun x ↦ DW x t)
      (df := fun k x ↦ ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t))
      hHop_open hy (fun k x hx ↦ ?_) (fun k ↦ ?_)
    · have hsum : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (d1W j (x + s • EuclideanSpace.single k 1) t))
            ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t)) 0 := fun j _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ d1W j (x + s • EuclideanSpace.single k 1) t)
            (d2W k j x t) 0 := (evalList_deriv_eq hn hG_cont hG_last hx t).2 k j
        have h2 := h1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) j)
        have hfun : (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (d1W j (x + s • EuclideanSpace.single k 1) t)) =
            fun s : ℝ ↦ d1W j (x + s • EuclideanSpace.single k 1) t •
              EuclideanSpace.proj (𝕜 := ℝ) j := by
          (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; ext v) | (ext s : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext) | ext s v); simp [mul_comm]
        have hder : (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t) =
            d2W k j x t • EuclideanSpace.proj (𝕜 := ℝ) j := by
          (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext)); simp [mul_comm]
        rw [hfun, hder]; exact h2
      simpa [DW] using HasDerivAt.fun_sum hsum
    · refine hcont_of_hold
        (C := (∑ j : Fin n, C_d2 k j) * (M_g + H_g))
        (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hCd2_nn k j) (add_nonneg hMg hHg))
        (fun x₁ x₂ h1 h2 ↦ ?_) y hy
      have hsub : (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₁ t)) -
          (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₂ t)) =
          ∑ j : Fin n,
            (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₁ t - d2W k j x₂ t) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext)); simp [mul_sub]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d2W k j x₁ t - d2W k j x₂ t‖
          ≤ ∑ j : Fin n, C_d2 k j * (M_g + H_g) * ‖x₁ - x₂‖ ^ (α : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs, parabolicDist_def] using hd2_h k j x₁ x₂ h1 h2 t t
        _ = (∑ j : Fin n, C_d2 k j) * (M_g + H_g) * ‖x₁ - x₂‖ ^ (α : ℝ) := by
            simp_rw [← Finset.sum_mul]
  ·
    intro y hy t _
    by_cases hpos : 0 < y (lastIdx hn)
    · let r := y (lastIdx hn)
      have hr : r ≠ 0 := hpos.ne'
      have hfun : W y = fun s ↦ pRad r * mollifyAux hn (n - 1) κ₀ timeKernel r G y s := by
        (first | ext s | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; try ext)); dsimp only [W, cmTerm]; rw [mollifyExt_pos hn _ _ G hpos]
      rw [hfun]
      have h1 := (hasDerivAt_mollifyAux_time hn (n - 1) κ₀ timeKernel hpos y t
        hκ0 hψ hG_cont).const_mul (pRad r)
      refine h1.congr_deriv ?_
      dsimp only [dtW, cmTerm]
      rw [mollifyExt_pos hn _ _ G hpos]
      have hpr : pRad r * (1 / r ^ 2) = (1 / 2) * radCutoff r := by
        dsimp only [pRad]; field_simp [hr]
      rw [← mul_assoc, hpr]
    · have h0 : y (lastIdx hn) = 0 := le_antisymm (not_lt.mp hpos) hy
      have hfun : W y = fun _ ↦ (0 : ℝ) := by (first | ext s | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro s; try ext)); simp [W, cmTerm, h0, pRad_zero]
      have hdt0 : dtW y t = 0 := by
        simp [dtW, cmTerm, mollifyExt_zero hn _ _ G h0,
          kernelMass_eq_zero_of_sigma_zero hn hI_ψ']
      rw [hfun, hdt0]; exact hasDerivAt_const t (0 : ℝ)
  ·
    intro y hy t _
    have hMH : 0 ≤ M_g + H_g := add_nonneg hMg hHg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hW_s y hy t).trans (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH)
    · refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d1W j y t‖
          ≤ ∑ j : Fin n, C_d1 j * (M_g + H_g) :=
            Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hd1_s j y hy t
        _ = (∑ j : Fin n, C_d1 j) * (M_g + H_g) := (Finset.sum_mul _ _ _).symm
        _ ≤ C_corr * (M_g + H_g) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH
    · refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ k : Fin n, ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j y t)‖
          ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j * (M_g + H_g) :=
            Finset.sum_le_sum fun k _ ↦ (norm_sum_proj_smulRight_le _).trans
              (Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hd2_s k j y hy t)
        _ = (∑ k : Fin n, ∑ j : Fin n, C_d2 k j) * (M_g + H_g) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH
    · exact (hdt_s y hy t).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH)
  ·
    intro y₁ hy₁ t₁ _ y₂ hy₂ t₂ _
    let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
    have hMH : 0 ≤ M_g + H_g := add_nonneg hMg hHg
    have hdα_nn : 0 ≤ dα := Real.rpow_nonneg (parabolicDist_nonneg _ _) _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hW_h y₁ y₂ hy₁ hy₂ t₁ t₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn)
    · have hsub : DW y₁ t₁ - DW y₂ t₂ =
          ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d1W j y₁ t₁ - d1W j y₂ t₂) := by
        dsimp only [DW]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by (first | ext v | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; try ext)); simp [mul_sub]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d1W j y₁ t₁ - d1W j y₂ t₂‖
          ≤ ∑ j : Fin n, C_d1 j * (M_g + H_g) * dα :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs] using hd1_h j y₁ y₂ hy₁ hy₂ t₁ t₂
        _ = (∑ j : Fin n, C_d1 j) * (M_g + H_g) * dα := by simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) * dα := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn
    · have hsub : D2W y₁ t₁ - D2W y₂ t₂ =
          ∑ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
            (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
              (d2W k j y₁ t₁ - d2W k j y₂ t₂)) := by
        (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; ext w) | (ext v : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro w; try ext) | ext v w)
        simp only [D2W, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
          _root_.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ k : Fin n, ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
              (d2W k j y₁ t₁ - d2W k j y₂ t₂)‖
          ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j * (M_g + H_g) * dα :=
            Finset.sum_le_sum fun k _ ↦ (norm_sum_proj_smulRight_le _).trans
              (Finset.sum_le_sum fun j _ ↦ by
                simpa [Real.norm_eq_abs] using hd2_h k j y₁ y₂ hy₁ hy₂ t₁ t₂)
        _ = (∑ k : Fin n, ∑ j : Fin n, C_d2 k j) * (M_g + H_g) * dα := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) * dα := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn
    · exact (hdt_h y₁ y₂ hy₁ hy₂ t₁ t₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn)
end HalfSpaceCorrection
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityHalfspacecorrection
section ImportedPaperlibAnalysisNonlinearparabolicregularityQseeleyextension
section
noncomputable section
namespace TauCeti.PDE
open Matrix Set
variable {n : ℕ}
section SeeleyReflection
def seeleyScale {K : ℕ} (j : Fin (K + 1)) : ℝ := -((j : ℝ) + 1)
@[simp] lemma seeleyScale_apply {K : ℕ} (j : Fin (K + 1)) :
    seeleyScale j = -((j : ℝ) + 1) := rfl
lemma seeleyScale_neg {K : ℕ} (j : Fin (K + 1)) : seeleyScale j < 0 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  dsimp only [seeleyScale]; linarith
lemma abs_seeleyScale_le {K : ℕ} (j : Fin (K + 1)) : |seeleyScale j| ≤ (K + 1 : ℝ) := by
  have hj : (j : ℝ) + 1 ≤ (K + 1 : ℝ) := by exact_mod_cast j.isLt
  have hpos : 0 ≤ (j : ℝ) + 1 := by positivity
  dsimp only [seeleyScale]
  rw [abs_neg, abs_of_nonneg hpos]
  exact hj
lemma seeleyScale_injective (K : ℕ) : Function.Injective (@seeleyScale K) := by
  intro i j h
  dsimp only [seeleyScale] at h
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hcast)
def seeleyCoeffs (K : ℕ) : Fin (K + 1) → ℝ :=
  ((Matrix.vandermonde (@seeleyScale K))ᵀ)⁻¹.mulVec (fun _ ↦ (1 : ℝ))
@[simp] lemma seeleyCoeffs_def (K : ℕ) :
    seeleyCoeffs K = ((Matrix.vandermonde (@seeleyScale K))ᵀ)⁻¹.mulVec (fun _ ↦ (1 : ℝ)) := rfl
lemma seeleyCoeffs_sum_pow (K : ℕ) {m : ℕ} (hm : m ≤ K) :
    ∑ j : Fin (K + 1), seeleyCoeffs K j * seeleyScale j ^ m = 1 := by
  let V := Matrix.vandermonde (@seeleyScale K)
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (seeleyScale_injective K)
  have hunit : IsUnit Vᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hmul : Vᵀ.mulVec (seeleyCoeffs K) = fun _ ↦ (1 : ℝ) := by
    dsimp only [seeleyCoeffs, V]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hrow := congrFun hmul ⟨m, Nat.lt_succ_of_le hm⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, V] at hrow
  simpa only [mul_comm] using hrow
def seeleySpaceCLM (i_last : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ +
    (s - 1) • ((EuclideanSpace.proj i_last).smulRight (EuclideanSpace.single i_last (1 : ℝ)))
@[simp] lemma seeleySpaceCLM_apply (i_last : Fin n) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    seeleySpaceCLM i_last s x k = if k = i_last then s * x i_last else x k := by
  change (x + (s - 1) • (x i_last • EuclideanSpace.single i_last (1 : ℝ))) k = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hk
  · subst hk; ring
  · ring
lemma norm_seeleySpaceCLM_le (i_last : Fin n) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖seeleySpaceCLM i_last s x‖ ≤ max 1 |s| * ‖x‖ := by
  have hM_nn : 0 ≤ max 1 |s| := le_trans zero_le_one (le_max_left _ _)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin n, ‖seeleySpaceCLM i_last s x k‖ ^ 2 ≤
      (max 1 |s|) ^ 2 * ∑ k : Fin n, ‖x k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [seeleySpaceCLM_apply, Real.norm_eq_abs]
    split_ifs with hk
    · subst hk
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
    · have h1 : (1 : ℝ) ^ 2 ≤ (max 1 |s|) ^ 2 :=
        pow_le_pow_left₀ zero_le_one (le_max_left _ _) 2
      nlinarith [sq_nonneg |x k|]
  calc Real.sqrt (∑ k : Fin n, ‖seeleySpaceCLM i_last s x k‖ ^ 2)
      ≤ Real.sqrt ((max 1 |s|) ^ 2 * ∑ k : Fin n, ‖x k‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = max 1 |s| * Real.sqrt (∑ k : Fin n, ‖x k‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]
end SeeleyReflection
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityQseeleyextension
section ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliclocalization
section
namespace TauCeti.PDE
open Set Metric ParabolicSpaceTime
open scoped NNReal
variable {n : ℕ}
lemma dist_slab_eq_parabolicDist {a b : ℝ}
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    dist p q = parabolicDist (p.1.space, p.1.time) (q.1.space, q.1.time) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, parabolicDist_def, dist_eq_norm]
lemma toQuadraticForm'_eq_doubleSum (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring
lemma holderSpace_norm_sub_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : HolderSpace α X Y) (p q : X) :
    ‖f p - f q‖ ≤ ‖f‖ * dist p q ^ (α : ℝ) := by
  have h := f.holderWith.dist_le p q
  rw [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by simp only [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]; exact le_add_of_nonneg_left (norm_nonneg f.toBoundedContinuousFunction))
    (Real.rpow_nonneg dist_nonneg _))
end TauCeti.PDE
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliclocalization
section ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofHalfspaceextension
section
noncomputable section
namespace TauCeti.PDE
open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction
variable {n : ℕ}
private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
section ShearAndReflection
def hsShearLinear (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ y i + c i * y (lastIdx hn)
  map_add' _ _ := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; ring
  map_smul' _ _ := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; ring
  invFun x := WithLp.toLp 2 fun i ↦ x i - c i * x (lastIdx hn)
  left_inv y := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; rw [hc_last]; ring
  right_inv x := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; rw [hc_last]; ring
def hsShearEquiv (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (hsShearLinear hn c hc_last).toContinuousLinearEquiv
lemma hsShearEquiv_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    hsShearEquiv hn c hc_last y (lastIdx hn) = y (lastIdx hn) := by
  change y (lastIdx hn) + c (lastIdx hn) * y (lastIdx hn) = _; rw [hc_last, zero_mul, add_zero]
lemma hsShearEquiv_symm_last (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hsShearEquiv hn c hc_last).symm x (lastIdx hn) = x (lastIdx hn) := by
  change x (lastIdx hn) - c (lastIdx hn) * x (lastIdx hn) = _; rw [hc_last, zero_mul, sub_zero]
private lemma hsShearEquiv_single (hn : 0 < n) (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0)
    (p : Fin n) :
    hsShearEquiv hn c hc_last (EuclideanSpace.single p 1) =
      if p = lastIdx hn
      then EuclideanSpace.single (lastIdx hn) 1 + ∑ i : Fin n, c i • EuclideanSpace.single i 1
      else EuclideanSpace.single p 1 := by
  (first | ext j | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext)); by_cases hp : p = lastIdx hn
  · subst hp
    change (EuclideanSpace.single (lastIdx hn) (1 : ℝ) j +
        c j * EuclideanSpace.single (lastIdx hn) (1 : ℝ) (lastIdx hn)) = _
    simp only [PiLp.single_apply, mul_one, ↓reduceIte, PiLp.add_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, add_right_inj]
    rw [Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
  · change (EuclideanSpace.single p (1 : ℝ) j +
        c j * EuclideanSpace.single p (1 : ℝ) (lastIdx hn)) = _
    simp [hp, Ne.symm hp, PiLp.single_apply]
lemma hsShearEquiv_norm_le (hn : 0 < n) {c : Fin n → ℝ} (hc_last : c (lastIdx hn) = 0)
    {M : ℝ} (hc : ∀ i, |c i| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    ‖hsShearEquiv hn c hc_last y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ ∧
    ‖(hsShearEquiv hn c hc_last).symm y‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ := by
  let vc : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  have hvc_le : ‖vc‖ ≤ (n : ℝ) * M := by
    rw [show vc = ∑ i : Fin n, c i • EuclideanSpace.single i 1 from by
      (first | ext j | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext)); simp [vc, Pi.single_apply]]
    calc ‖∑ i : Fin n, c i • EuclideanSpace.single i (1 : ℝ)‖
        ≤ ∑ i : Fin n, ‖c i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; exact hc i
      _ = (n : ℝ) * M := by simp
  have hyl : |y (lastIdx hn)| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (lastIdx hn)
  have hbound : ∀ s : ℝ, |s| = 1 →
      ‖y + (s * y (lastIdx hn)) • vc‖ ≤ (1 + (n : ℝ) * M) * ‖y‖ := fun s hs ↦ by
    calc ‖y + (s * y (lastIdx hn)) • vc‖ ≤ ‖y‖ + ‖(s * y (lastIdx hn)) • vc‖ := norm_add_le _ _
      _ = ‖y‖ + |y (lastIdx hn)| * ‖vc‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul]
      _ ≤ ‖y‖ + ‖y‖ * ((n : ℝ) * M) :=
            add_le_add_right (mul_le_mul hyl hvc_le (norm_nonneg _) (norm_nonneg _)) _
      _ = (1 + (n : ℝ) * M) * ‖y‖ := by ring
  refine ⟨?_, ?_⟩
  · rw [show hsShearEquiv hn c hc_last y = y + ((1 : ℝ) * y (lastIdx hn)) • vc from by
      (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); change y i + c i * y (lastIdx hn) = _; simp [vc]; ring]
    exact hbound 1 (by norm_num)
  · rw [show (hsShearEquiv hn c hc_last).symm y = y + ((-1 : ℝ) * y (lastIdx hn)) • vc from by
      (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); change y i - c i * y (lastIdx hn) = _; simp [vc]; ring]
    exact hbound (-1) (by norm_num)
private lemma abs_symm_entry_le_of_quad {A : Matrix (Fin n) (Fin n) ℝ} {Lam : ℝ}
    (hAsymm : ∀ i j, A i j = A j i)
    (hA0 : ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ A.toQuadraticForm' ξ)
    (hALam : ∀ ξ : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (i j : Fin n) : |A i j| ≤ Lam := by
  have hLam_nn : 0 ≤ Lam := by
    simpa using (hA0 (EuclideanSpace.single i 1)).trans (hALam (EuclideanSpace.single i 1))
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hpair : ∀ a b : Fin n,
      ∑ p : Fin n, ∑ q : Fin n, A p q * EuclideanSpace.single a (1 : ℝ) p *
        EuclideanSpace.single b (1 : ℝ) q = A a b := fun a b ↦ by
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b] <;> simp +contextual
  have hq : ∀ s : ℝ, A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) =
      A i i + 2 * s * A i j + s ^ 2 * A j j := fun s ↦ by
    rw [toQuadraticForm'_eq_doubleSum]
    have hterm : ∀ p q : Fin n, A p q * (ei + s • ej) p * (ei + s • ej) q =
        A p q * ei p * ei q + s * (A p q * ei p * ej q) + s * (A p q * ej p * ei q) +
        s ^ 2 * (A p q * ej p * ej q) := fun p q ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hpair i i, hpair i j, hpair j i, hpair j j, hAsymm j i]; ring
  have hbd : ∀ s : ℝ, |s| = 1 →
      0 ≤ A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) ∧
      A.toQuadraticForm' (ei + s • ej : EuclideanSpace ℝ (Fin n)) ≤ Lam * 4 := fun s hs ↦ by
    have h1 : ‖ei + s • ej‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, hs]; simp [ei, ej]; norm_num)
    have h2 : ‖ei + s • ej‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ei + s • ej)]
    exact ⟨hA0 (ei + s • ej), (hALam (ei + s • ej)).trans (mul_le_mul_of_nonneg_left h2 hLam_nn)⟩
  obtain ⟨hp_lo, hp_hi⟩ := hbd 1 (by norm_num)
  obtain ⟨hm_lo, hm_hi⟩ := hbd (-1) (by norm_num)
  rw [hq 1] at hp_lo hp_hi; rw [hq (-1)] at hm_lo hm_hi
  rw [abs_le]; constructor <;> linarith
lemma exists_hsShear_block_diag (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) :
    let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
    let lam_B : ℝ := lam / K_S ^ 2
    let Lam_B : ℝ := Lam * K_S ^ 2
    ∃ (c : Fin n → ℝ) (hc_last : c (lastIdx hn) = 0) (B : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, |c i| ≤ Lam / lam) ∧
      (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) ∧
      (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) ∧
      lam ≤ B (lastIdx hn) (lastIdx hn) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) ∧
      (∀ p q, |B p q| ≤ Lam_B) ∧
      ∀ (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        (∀ v₁ v₂, H v₁ v₂ = H v₂ v₁) →
        ∑ p, ∑ q, B p q *
          H (hsShearEquiv hn c hc_last (EuclideanSpace.single p 1))
            (hsShearEquiv hn c hc_last (EuclideanSpace.single q 1)) =
        ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  intro K_S lam_B Lam_B
  obtain ⟨-, -, hA_symm_m, hA_quad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hAsymm : ∀ i j, A i j = A j i := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA_symm_m.eq j) i
  have hA_qf : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧ A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]; exact hA_quad ξ
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  have hlamB_pos : 0 < lam_B := by positivity
  have hA_entry : ∀ i j, |A i j| ≤ Lam := fun i j ↦
    abs_symm_entry_le_of_quad hAsymm
      (fun ξ ↦ (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hA_qf ξ).1) (fun ξ ↦ (hA_qf ξ).2) i j
  have hA_ll : lam ≤ A (lastIdx hn) (lastIdx hn) := by
    have h1 := (hA_qf (EuclideanSpace.single (lastIdx hn) 1)).1
    rw [PiLp.norm_single, norm_one, one_pow, mul_one, toQuadraticForm'_eq_doubleSum,
      Finset.sum_eq_single (lastIdx hn) (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
    rw [Finset.sum_eq_single (lastIdx hn)] at h1 <;> simp_all
  have hA_ll_pos : 0 < A (lastIdx hn) (lastIdx hn) := hlam.trans_le hA_ll
  let c : Fin n → ℝ := fun i ↦
    if i = lastIdx hn then 0 else A i (lastIdx hn) / A (lastIdx hn) (lastIdx hn)
  have hc_last : c (lastIdx hn) = 0 := by simp [c]
  have hc_bd : ∀ i, |c i| ≤ Lam / lam := fun i ↦ by
    dsimp only [c]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_of_pos hA_ll_pos]
      exact div_le_div₀ hLam_pos.le (hA_entry i (lastIdx hn)) hlam hA_ll
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q ↦
    A p q - c p * A (lastIdx hn) q - c q * A p (lastIdx hn) +
      c p * c q * A (lastIdx hn) (lastIdx hn)
  have hB_off_r : ∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0 := fun p hp ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, c, hp, ↓reduceIte]
    field_simp [hA_ll_pos.ne']; ring
  have hB_off_l : ∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0 := fun q hq ↦ by
    simp only [B, Matrix.of_apply, zero_mul, sub_zero, add_zero, c, hq, ↓reduceIte,
      hAsymm (lastIdx hn) q]
    field_simp [hA_ll_pos.ne']; ring
  have hB_ll : B (lastIdx hn) (lastIdx hn) = A (lastIdx hn) (lastIdx hn) := by simp [B, hc_last]
  have hB_ellip : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2 := by
    intro ξ
    let s : ℝ := ∑ p : Fin n, c p * ξ p
    let η : EuclideanSpace ℝ (Fin n) := ξ - s • EuclideanSpace.single (lastIdx hn) 1
    have hB_eq : B.toQuadraticForm' ξ = A.toQuadraticForm' η := by
      rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum]
      have hLHS : ∑ p : Fin n, ∑ q : Fin n, B p q * ξ p * ξ q =
          (∑ p, ∑ q, A p q * ξ p * ξ q) - s * (∑ q, A (lastIdx hn) q * ξ q) -
          s * (∑ p, A p (lastIdx hn) * ξ p) + A (lastIdx hn) (lastIdx hn) * s * s := by
        simp only [B, Matrix.of_apply]
        have hterm : ∀ p q : Fin n,
            (A p q - c p * A (lastIdx hn) q - c q * A p (lastIdx hn) +
              c p * c q * A (lastIdx hn) (lastIdx hn)) * ξ p * ξ q =
            A p q * ξ p * ξ q - (c p * ξ p) * (A (lastIdx hn) q * ξ q) -
            (A p (lastIdx hn) * ξ p) * (c q * ξ q) +
            A (lastIdx hn) (lastIdx hn) * ((c p * ξ p) * (c q * ξ q)) := fun _ _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ p, ∑ q, c p * ξ p * (A (lastIdx hn) q * ξ q) =
            s * ∑ q, A (lastIdx hn) q * ξ q := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        have h2 : ∑ p, ∑ q, A p (lastIdx hn) * ξ p * (c q * ξ q) =
            s * ∑ p, A p (lastIdx hn) * ξ p := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [mul_comm]
        have h3 : ∑ p, ∑ q, A (lastIdx hn) (lastIdx hn) * ((c p * ξ p) * (c q * ξ q)) =
            A (lastIdx hn) (lastIdx hn) * s * s := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← mul_assoc]
        rw [h1, h2, h3]
      have hRHS : ∑ i : Fin n, ∑ j : Fin n, A i j * η i * η j =
          (∑ i, ∑ j, A i j * ξ i * ξ j) - s * (∑ j, A (lastIdx hn) j * ξ j) -
          s * (∑ i, A i (lastIdx hn) * ξ i) + A (lastIdx hn) (lastIdx hn) * s * s := by
        have hterm : ∀ i j : Fin n, A i j * η i * η j = A i j * ξ i * ξ j -
            (if i = lastIdx hn then s * (A (lastIdx hn) j * ξ j) else 0) -
            (if j = lastIdx hn then s * (A i (lastIdx hn) * ξ i) else 0) +
            (if i = lastIdx hn ∧ j = lastIdx hn
              then A (lastIdx hn) (lastIdx hn) * s * s else 0) := fun i j ↦ by
          simp only [η, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn <;> simp [hi, hj] <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn then s * (A (lastIdx hn) j * ξ j) else 0) =
            s * ∑ j : Fin n, A (lastIdx hn) j * ξ j := by
          rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual [Finset.mul_sum]
        have hs2 : ∑ i : Fin n, ∑ j : Fin n,
            (if j = lastIdx hn then s * (A i (lastIdx hn) * ξ i) else 0) =
            s * ∑ i : Fin n, A i (lastIdx hn) * ξ i := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        have hs3 : ∑ i : Fin n, ∑ j : Fin n,
            (if i = lastIdx hn ∧ j = lastIdx hn
              then A (lastIdx hn) (lastIdx hn) * s * s else 0) =
            A (lastIdx hn) (lastIdx hn) * s * s := by
          rw [Finset.sum_eq_single (lastIdx hn) (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual
        rw [hs1, hs2, hs3]
      rw [hLHS, hRHS]
    have hsum_c : ∀ v : EuclideanSpace ℝ (Fin n),
        |∑ p : Fin n, c p * v p| ≤ (n : ℝ) * (Lam / lam) * ‖v‖ := fun v ↦ by
      calc |∑ p : Fin n, c p * v p|
          ≤ ∑ p : Fin n, |c p * v p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin n, (Lam / lam) * ‖v‖ := Finset.sum_le_sum fun p _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hc_bd p) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p)
              (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (Lam / lam) * ‖v‖ := by simp [mul_assoc]
    have hcs : ∑ p : Fin n, c p * η p = s := Finset.sum_congr rfl fun p _ ↦ by
      simp only [η, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hp : p = lastIdx hn
      · rw [hp, hc_last, zero_mul, zero_mul]
      · simp [hp]
    have hη_le : ‖η‖ ≤ K_S * ‖ξ‖ := by
      calc ‖ξ - s • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖ξ‖ + ‖s • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ := norm_sub_le _ _
        _ = ‖ξ‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ K_S * ‖ξ‖ := by dsimp only [K_S]; linarith [hsum_c ξ]
    have hξ_le : ‖ξ‖ ≤ K_S * ‖η‖ := by
      rw [show ξ = η + s • EuclideanSpace.single (lastIdx hn) 1 by simp [η]]
      calc ‖η + s • EuclideanSpace.single (lastIdx hn) 1‖
          ≤ ‖η‖ + ‖s • EuclideanSpace.single (lastIdx hn) (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖η‖ + |∑ p : Fin n, c p * η p| := by
              rw [hcs, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ K_S * ‖η‖ := by dsimp only [K_S]; linarith [hsum_c η]
    rw [hB_eq]; refine ⟨?_, ?_⟩
    · have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le 2; rw [mul_pow] at hsq
      dsimp only [lam_B]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K_S ^ 2)]
      nlinarith only [hsq, (hA_qf η).1, hlam]
    · have hsq := pow_le_pow_left₀ (norm_nonneg η) hη_le 2; rw [mul_pow] at hsq
      exact (hA_qf η).2.trans (by dsimp only [Lam_B]; nlinarith only [hsq, hLam_pos])
  have hB_entry : ∀ p q, |B p q| ≤ Lam_B := fun p q ↦
    abs_symm_entry_le_of_quad
      (fun i j ↦ by simp only [B, Matrix.of_apply, hAsymm i j, hAsymm (lastIdx hn) j,
        hAsymm i (lastIdx hn)]; ring)
      (fun ξ ↦ (by positivity : 0 ≤ lam_B * ‖ξ‖ ^ 2).trans (hB_ellip ξ).1)
      (fun ξ ↦ (hB_ellip ξ).2) p q
  refine ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, by rwa [hB_ll], hB_ellip, hB_entry, ?_⟩
  intro H _; let S := hsShearEquiv hn c hc_last
  have hS_lin : ∀ p : Fin n, S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 +
      (if p = lastIdx hn then ∑ i : Fin n, c i • EuclideanSpace.single i 1 else 0) := fun p ↦ by
    simp only [S, hsShearEquiv_single]; split_ifs with h <;> simp [h]
  have hcol_r : ∀ q : Fin n, ∑ p : Fin n, B p q *
      H (S (EuclideanSpace.single p 1)) (S (EuclideanSpace.single q 1)) =
      ∑ i : Fin n, (A i q - c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (S (EuclideanSpace.single q 1)) := by
    intro q; by_cases hq : q = lastIdx hn
    · subst hq; set sq := S (EuclideanSpace.single (lastIdx hn) 1)
      rw [Finset.sum_eq_single (lastIdx hn) (fun p _ hp ↦ by simp [hB_off_r p hp])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hB_ll]
      have hH_exp : H (S (EuclideanSpace.single (lastIdx hn) 1)) sq =
          H (EuclideanSpace.single (lastIdx hn) 1) sq +
            ∑ i : Fin n, c i * H (EuclideanSpace.single i 1) sq := by
        conv_lhs => arg 1; arg 2; rw [hS_lin (lastIdx hn)]
        simp only [↓reduceIte, map_add, _root_.add_apply, map_sum, map_smul, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hH_exp, mul_add, Finset.mul_sum]
      have heq1 : A (lastIdx hn) (lastIdx hn) * H (EuclideanSpace.single (lastIdx hn) 1) sq =
          ∑ i : Fin n, (if i = lastIdx hn then A i (lastIdx hn) else 0) *
            H (EuclideanSpace.single i 1) sq := by
        rw [Finset.sum_eq_single (lastIdx hn)] <;> simp +contextual
      have heq2 : ∑ i : Fin n,
          A (lastIdx hn) (lastIdx hn) * (c i * H (EuclideanSpace.single i 1) sq) =
          ∑ i : Fin n, (if i ≠ lastIdx hn then A i (lastIdx hn) else 0) *
            H (EuclideanSpace.single i 1) sq := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = lastIdx hn
        · simp [hi, hc_last]
        · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, c]
          rw [← mul_assoc, mul_div_cancel₀ _ hA_ll_pos.ne']
      rw [heq1, heq2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = lastIdx hn <;> simp [hi, hc_last]
    · have h1 : ∑ p : Fin n, B p q *
          H (S (EuclideanSpace.single p 1)) (S (EuclideanSpace.single q 1)) =
          ∑ p : Fin n, (if p = lastIdx hn then 0 else
            (A p q - c q * A p (lastIdx hn)) *
              H (EuclideanSpace.single p 1) (S (EuclideanSpace.single q 1))) :=
        Finset.sum_congr rfl fun p _ ↦ by
          by_cases hp : p = lastIdx hn
          · simp [hp, hB_off_l q hq]
          · have hSp : S (EuclideanSpace.single p 1) = EuclideanSpace.single p 1 := by
              simp [hS_lin p, hp]
            have hBpq : B p q = A p q - c q * A p (lastIdx hn) := by
              simp only [B, Matrix.of_apply, c, hp, hq, ↓reduceIte, hAsymm (lastIdx hn) q]
              field_simp [hA_ll_pos.ne']; ring
            simp only [hp, ↓reduceIte, hSp, hBpq]
      rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = lastIdx hn
      · simp only [hi, c, hq, ↓reduceIte, hAsymm (lastIdx hn) q]
        field_simp [hA_ll_pos.ne']; ring
      · simp [hi]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun q _ ↦ hcol_r q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let tail : ℝ := ∑ j : Fin n,
    (c j * A i (lastIdx hn)) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hS_row : ∀ q : Fin n, (A i q - c q * A i (lastIdx hn)) *
      H (EuclideanSpace.single i 1) (S (EuclideanSpace.single q 1)) =
      A i q * H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1) +
      (if q = lastIdx hn then tail
       else -(c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) := fun q ↦ by
    by_cases hq : q = lastIdx hn
    · subst hq
      simp only [hc_last, zero_mul, sub_zero, hS_lin (lastIdx hn), ↓reduceIte, map_add, map_sum,
        map_smul, smul_eq_mul, mul_add, Finset.mul_sum, tail]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [hq, ↓reduceIte, hS_lin q, add_zero]; ring
  simp_rw [hS_row, Finset.sum_add_distrib]
  have hcancel : ∑ q : Fin n, (if q = lastIdx hn then tail else
      -(c q * A i (lastIdx hn)) *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn))]
    simp only [↓reduceIte]
    have hrest : ∑ q ∈ Finset.univ.erase (lastIdx hn), (if q = lastIdx hn then tail else
        -(c q * A i (lastIdx hn)) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single q 1)) = -tail := by
      rw [← Finset.sum_neg_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn))]
      simp only [hc_last, zero_mul, neg_zero, zero_add]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
    linarith
  linarith
def hsReflLastLinear (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  map_add' _ _ := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; split_ifs <;> ring
  map_smul' _ _ := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; split_ifs <;> ring
  invFun y := WithLp.toLp 2 fun i ↦ if i = lastIdx hn then -y i else y i
  left_inv y := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; split_ifs <;> simp
  right_inv y := by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); dsimp; split_ifs <;> simp
def hsReflLast (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { hsReflLastLinear hn with
    norm_map' := fun y ↦ by
      have hsq : ‖hsReflLastLinear hn y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [hsReflLastLinear]; split_ifs <;> simp
      nlinarith [norm_nonneg (hsReflLastLinear hn y), norm_nonneg y] }
def hsReflLastCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (hsReflLast hn).toContinuousLinearMap
@[simp] lemma hsReflLastCLM_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    hsReflLastCLM hn y = hsReflLast hn y := rfl
private lemma hsReflLast_apply (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hsReflLast hn y i = if i = lastIdx hn then -y i else y i := rfl
private lemma hsReflLast_invol (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    hsReflLast hn (hsReflLast hn y) = y := by
  (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); simp only [hsReflLast_apply]; split_ifs <;> simp
lemma hsReflLast_of_last_zero (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) : hsReflLast hn y = y := by
  (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); simp only [hsReflLast_apply]; split_ifs with h
  · subst h; simp [hy]
  · rfl
lemma hsReflLast_single (hn : 0 < n) (i : Fin n) :
    hsReflLast hn (EuclideanSpace.single i 1) =
      if i = lastIdx hn then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1 := by
  (first | ext j | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext)); by_cases hi : i = lastIdx hn <;> simp [hi, hsReflLast_apply, PiLp.single_apply] <;>
    split_ifs <;> simp_all
end ShearAndReflection
section SlabAndSeeleyExtension
lemma mkSlabHolderWith {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderWith H.toNNReal α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦ g p.1.space p.1.time) := by
  intro p q
  rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α), ← ENNReal.ofReal_mul hH]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_slab_eq_parabolicDist]
  exact hhold p.1.space p.1.time (mem_slab.mp p.2) q.1.space q.1.time (mem_slab.mp q.2)
def mkSlabBCFOn {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ g p.1.space p.1.time) ((mkSlabHolderWith hH hhold).continuous hα) M
    (fun p ↦ hbd p.1.space p.1.time (mem_slab.mp p.2))
def mkSlabHolderOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0} {a b : ℝ}
    (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) E :=
  HolderSpace.ofBoundedContinuousFunction (mkSlabBCFOn hα hH hbd hhold)
    (by simpa only [mkSlabBCFOn, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
      (mkSlabHolderWith hH hhold).memHolder)
@[simp] lemma mkSlabHolderOn_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    mkSlabHolderOn hα hH hbd hhold p = g p.1.space p.1.time := by
  rw [mkSlabHolderOn, HolderSpace.ofBoundedContinuousFunction_apply]; rfl
lemma norm_mkSlabHolderOn_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    ‖mkSlabHolderOn hα hH hbd hhold‖ ≤ M + H := by
  rw [HolderSpace.norm_def, mkSlabHolderOn,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hsup : ‖mkSlabBCFOn hα hH hbd hhold‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM).2 fun p ↦ hbd p.1.space p.1.time (mem_slab.mp p.2)
  have hsemi : (nnHolderNorm α (mkSlabBCFOn hα hH hbd hhold : _ → _) : ℝ) ≤ H :=
    (NNReal.coe_le_coe.mpr (mkSlabHolderWith hH hhold).nnholderNorm_le).trans
      (by rw [Real.coe_toNNReal H hH])
  linarith
private lemma piecewise_halfSpace_holder {G : Type} [NormedAddCommGroup G]
    (hn : 0 < n) {α : ℝ≥0} {a b : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → G} {H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hf₁ : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc a b,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc a b,
        ‖f₁ y₁ t₁ - f₁ y₂ t₂‖ ≤ H₁ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hf₂ : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc a b,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc a b,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤ H₂ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc a b, f₁ y t = f₂ y t) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ → G := fun y t ↦
      if 0 ≤ y (lastIdx hn) then f₁ y t else f₂ y t
    ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖F y₁ t₁ - F y₂ t₂‖ ≤
        max (H₁ + H₂) (max H₁ H₂) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
  intro F y₁ t₁ ht₁ y₂ t₂ ht₂
  let C : ℝ := max (H₁ + H₂) (max H₁ H₂)
  have hC1 : H₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : H₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC12 : H₁ + H₂ ≤ C := le_max_left _ _
  have hcross : ∀ x₁, 0 ≤ x₁ (lastIdx hn) → ∀ s₁ ∈ Icc a b,
      ∀ x₂, x₂ (lastIdx hn) < 0 → ∀ s₂ ∈ Icc a b,
      ‖f₁ x₁ s₁ - f₂ x₂ s₂‖ ≤ C * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) := by
    intro x₁ hx₁ s₁ hs₁ x₂ hx₂ s₂ hs₂
    have hden : 0 < x₁ (lastIdx hn) - x₂ (lastIdx hn) := by linarith
    let θ : ℝ := x₁ (lastIdx hn) / (x₁ (lastIdx hn) - x₂ (lastIdx hn))
    have hθ0 : 0 ≤ θ := div_nonneg hx₁ hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
    let xm : EuclideanSpace ℝ (Fin n) := (1 - θ) • x₁ + θ • x₂
    have hxm0 : xm (lastIdx hn) = 0 := by
      simp only [xm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]; field_simp [hden.ne']; ring
    have hd1 : parabolicDist (x₁, s₁) (xm, s₁) ≤ parabolicDist (x₁, s₁) (x₂, s₂) := by
      rw [parabolicDist_def, parabolicDist_def, sub_self, abs_zero, Real.sqrt_zero, add_zero,
        show x₁ - xm = θ • (x₁ - x₂) by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); simp [xm]; ring, norm_smul, Real.norm_of_nonneg hθ0]
      linarith [mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) hθ1, Real.sqrt_nonneg |s₁ - s₂|]
    have hd2 : parabolicDist (xm, s₁) (x₂, s₂) ≤ parabolicDist (x₁, s₁) (x₂, s₂) := by
      rw [parabolicDist_def, parabolicDist_def,
        show xm - x₂ = (1 - θ) • (x₁ - x₂) by (first | ext i | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; try ext)); simp [xm]; ring,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      linarith [mul_le_of_le_one_left (norm_nonneg (x₁ - x₂)) (by linarith : 1 - θ ≤ 1)]
    have h1 := (hf₁ x₁ hx₁ s₁ hs₁ xm hxm0.ge s₁ hs₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd1 (NNReal.coe_nonneg α)) hH₁)
    have h2 := (hf₂ xm hxm0.le s₁ hs₁ x₂ hx₂.le s₂ hs₂).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd2 (NNReal.coe_nonneg α)) hH₂)
    rw [← hmatch xm hxm0 s₁ hs₁] at h2
    calc ‖f₁ x₁ s₁ - f₂ x₂ s₂‖ ≤ ‖f₁ x₁ s₁ - f₁ xm s₁‖ + ‖f₁ xm s₁ - f₂ x₂ s₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (H₁ + H₂) * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) := by linarith
      _ ≤ C * parabolicDist (x₁, s₁) (x₂, s₂) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hC12 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  have hd_nn : 0 ≤ parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  dsimp only [F]; by_cases h1 : 0 ≤ y₁ (lastIdx hn) <;> by_cases h2 : 0 ≤ y₂ (lastIdx hn)
  · simp only [h1, h2, ↓reduceIte]
    exact (hf₁ y₁ h1 t₁ ht₁ y₂ h2 t₂ ht₂).trans (mul_le_mul_of_nonneg_right hC1 hd_nn)
  · simp only [h1, ↓reduceIte, h2]; exact hcross y₁ h1 t₁ ht₁ y₂ (lt_of_not_ge h2) t₂ ht₂
  · simp only [h1, ↓reduceIte, h2]; rw [norm_sub_rev, parabolicDist_comm]
    exact hcross y₂ h2 t₂ ht₂ y₁ (lt_of_not_ge h1) t₁ ht₁
  · simp only [h1, ↓reduceIte, h2]
    exact (hf₂ y₁ (le_of_not_ge h1) t₁ ht₁ y₂ (le_of_not_ge h2) t₂ ht₂).trans
      (mul_le_mul_of_nonneg_right hC2 hd_nn)
private def seeley2Ext {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) (L : Fin 3 → (G →L[ℝ] G)) (F : EuclideanSpace ℝ (Fin n) → ℝ → G)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : G :=
  if 0 ≤ y (lastIdx hn) then F y t
  else ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)
private lemma seeleySpaceCLM_scale_nonneg (hn : 0 < n) (j : Fin 3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y (lastIdx hn) ≤ 0) :
    0 ≤ seeleySpaceCLM (lastIdx hn) (seeleyScale j) y (lastIdx hn) := by
  simp only [seeleySpaceCLM_apply, ↓reduceIte]
  exact mul_nonneg_of_nonpos_of_nonpos (seeleyScale_neg j).le hy
private lemma seeleySpaceCLM_scale_norm_le (hn : 0 < n) (j : Fin 3)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖seeleySpaceCLM (lastIdx hn) (seeleyScale j) y‖ ≤ 3 * ‖y‖ := by
  refine (norm_seeleySpaceCLM_le (lastIdx hn) (seeleyScale j) y).trans
    (mul_le_mul_of_nonneg_right (max_le (by norm_num) ?_) (norm_nonneg y))
  exact (abs_seeleyScale_le j).trans (by norm_num)
private lemma seeley2Ext_bounds {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hn : 0 < n) {α : ℝ≥0} {L : Fin 3 → (G →L[ℝ] G)} {K_L : ℝ} (hKL : 0 ≤ K_L)
    (hL_norm : ∀ j : Fin 3, ‖L j‖ ≤ K_L)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → G} {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hbd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0, ‖F y t‖ ≤ M)
    (hhold : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖F y₁ t₁ - F y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (hcompat : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
      ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F y t) = F y t) :
    let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
    (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, ‖seeley2Ext hn L F y t‖ ≤ (1 + S_c * K_L) * M) ∧
    (∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
      ‖seeley2Ext hn L F y₁ t₁ - seeley2Ext hn L F y₂ t₂‖ ≤
        (1 + S_c * K_L * (3 : ℝ) ^ (α : ℝ)) * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  intro S_c
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3α_pos : (0 : ℝ) < (3 : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ → G := fun y t ↦
    ∑ j : Fin 3, seeleyCoeffs 2 j • L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)
  have hf₂_hold : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤
          (S_c * K_L * (3 : ℝ) ^ (α : ℝ) * H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂
    dsimp only [f₂]; rw [← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin 3, (seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁) t₁) -
            seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂) t₂))‖
        ≤ ∑ j : Fin 3, ‖seeleyCoeffs 2 j •
            L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁) t₁ -
              F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂) t₂)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [← smul_sub, ← map_sub])
      _ ≤ ∑ j : Fin 3, |seeleyCoeffs 2 j| *
            (K_L * (H * ((3 : ℝ) * parabolicDist (y₁, t₁) (y₂, t₂)) ^ (α : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hdist : parabolicDist (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₁, t₁)
                  (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y₂, t₂) ≤
                  3 * parabolicDist (y₁, t₁) (y₂, t₂) := by
                rw [parabolicDist_def, parabolicDist_def, ← map_sub]
                linarith [seeleySpaceCLM_scale_norm_le hn j (y₁ - y₂),
                  le_mul_of_one_le_left (Real.sqrt_nonneg |t₁ - t₂|) (by norm_num : (1 : ℝ) ≤ 3)]
              exact ((L j).le_of_opNorm_le (hL_norm j) _).trans (mul_le_mul_of_nonneg_left
                ((hhold _ (seeleySpaceCLM_scale_nonneg hn j hy₁) t₁ ht₁ _
                  (seeleySpaceCLM_scale_nonneg hn j hy₂) t₂ ht₂).trans
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _)
                    hdist (NNReal.coe_nonneg α)) hH)) hKL)
      _ = (S_c * K_L * (3 : ℝ) ^ (α : ℝ) * H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
            rw [← Finset.sum_mul, Real.mul_rpow (by norm_num) (parabolicDist_nonneg _ _)]; ring
  have hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, F y t = f₂ y t := fun y hy t ht ↦ by
    have hfix : ∀ s : ℝ, seeleySpaceCLM (lastIdx hn) s y = y := fun s ↦ by
      (first | ext k | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro k; try ext)); simp only [seeleySpaceCLM_apply]; split_ifs with hk
      · subst hk; simp [hy]
      · rfl
    dsimp only [f₂]; simp_rw [hfix]; exact (hcompat y hy t ht).symm
  have hpw := piecewise_halfSpace_holder hn (α := α) hH (by positivity) hhold hf₂_hold hmatch
  refine ⟨fun y t ht ↦ ?_, fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ ?_⟩
  · dsimp only [seeley2Ext]; split_ifs with hy
    · exact (hbd y hy t ht).trans (le_mul_of_one_le_left hM (by nlinarith))
    · calc ‖f₂ y t‖ ≤ ∑ j : Fin 3, ‖seeleyCoeffs 2 j •
              L j (F (seeleySpaceCLM (lastIdx hn) (seeleyScale j) y) t)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, |seeleyCoeffs 2 _j| * (K_L * M) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (((L j).le_of_opNorm_le (hL_norm j) _).trans
                (mul_le_mul_of_nonneg_left
                  (hbd _ (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hy)) t ht) hKL))
                (abs_nonneg _)
        _ ≤ (1 + S_c * K_L) * M := by rw [← Finset.sum_mul]; nlinarith
  · refine (hpw y₁ t₁ ht₁ y₂ t₂ ht₂).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hnn : 0 ≤ S_c * K_L * (3 : ℝ) ^ (α : ℝ) := by positivity
    exact max_le (by ring_nf; rfl) (max_le (by nlinarith) (by nlinarith))
private lemma seeleySpaceCLM_single (hn : 0 < n) (s : ℝ) (p : Fin n) :
    seeleySpaceCLM (lastIdx hn) s (EuclideanSpace.single p 1) =
      (if p = lastIdx hn then s else 1) • EuclideanSpace.single p 1 := by
  (first | ext k | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro k; try ext)); simp only [seeleySpaceCLM_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hp : p = lastIdx hn <;> by_cases hk : k = lastIdx hn <;> simp_all [Ne.symm]
private lemma seeley2_bilinear_compat (hn : 0 < n)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (∑ j : Fin 3, seeleyCoeffs 2 j •
      ((ContinuousLinearMap.postcomp (EuclideanSpace ℝ (Fin n))
          ((seeleySpaceCLM (lastIdx hn) (seeleyScale j)).precomp ℝ)).comp
        ((seeleySpaceCLM (lastIdx hn) (seeleyScale j)).precomp
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) M) = M := by
  have hbasis : ∀ p q : Fin n, ∑ j : Fin 3, seeleyCoeffs 2 j *
      M (seeleySpaceCLM (lastIdx hn) (seeleyScale j) (EuclideanSpace.single p 1))
        (seeleySpaceCLM (lastIdx hn) (seeleyScale j) (EuclideanSpace.single q 1)) =
      M (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun p q ↦ by
    have hpow : ∀ m ≤ 2, ∑ j : Fin 3, seeleyCoeffs 2 j * seeleyScale j ^ m = 1 :=
      fun _ hm ↦ seeleyCoeffs_sum_pow 2 hm
    simp_rw [seeleySpaceCLM_single, map_smul, _root_.smul_apply, smul_eq_mul]
    by_cases hp : p = lastIdx hn <;> by_cases hq : q = lastIdx hn <;>
      simp only [hp, hq, ↓reduceIte]
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 2 le_rfl, one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 1 (by omega), one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 1 (by omega), one_mul]); ring
    · refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [← Finset.sum_mul, hpow 0 (by omega), one_mul]); ring
  (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v₁; ext v₂) | (ext v₁ : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v₂; try ext) | ext v₁ v₂)
  have hv₁ : v₁ = ∑ p : Fin n, v₁ p • EuclideanSpace.single p 1 := by (first | ext k | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro k; try ext)); simp [Pi.single_apply]
  have hv₂ : v₂ = ∑ q : Fin n, v₂ q • EuclideanSpace.single q 1 := by (first | ext k | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro k; try ext)); simp [Pi.single_apply]
  conv_lhs => rw [hv₁, hv₂]
  conv_rhs => rw [hv₁, hv₂]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, map_sum, map_smul, smul_eq_mul]
  simp_rw [hbasis]
def seeley2Factor (α : ℝ≥0) : ℝ :=
  let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
  6 + 24 * S_c * (3 : ℝ) ^ (α : ℝ) + 14 * S_c
lemma seeley2Factor_pos (α : ℝ≥0) : 0 < seeley2Factor α := by
  dsimp only [seeley2Factor]
  have hSc : 0 ≤ ∑ j : Fin 3, |seeleyCoeffs 2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity
lemma seeley2_correction_to_slab (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    {W dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {D2W : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hW_init : ∀ y, 0 ≤ y (lastIdx hn) → W y (-1) = 0)
    (hW_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
      W y t = 0 ∧ DW y t = 0 ∧ dtW y t = 0)
    (hDW_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun x ↦ W x t) (DW y t) y)
    (hD2W_fd : ∀ y, 0 < y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasFDerivAt (fun x ↦ DW x t) (D2W y t) y)
    (hdtW_fd : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      HasDerivAt (W y) (dtW y t) t)
    (hW_sup : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t ∈ Icc (-1 : ℝ) 0,
      |W y t| ≤ B ∧ ‖DW y t‖ ≤ B ∧ ‖D2W y t‖ ≤ B ∧ |dtW y t| ≤ B)
    (hW_h : ∀ y₁, 0 ≤ y₁ (lastIdx hn) → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, 0 ≤ y₂ (lastIdx hn) → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |W y₁ t₁ - W y₂ t₂| ≤ B * dα ∧ ‖DW y₁ t₁ - DW y₂ t₂‖ ≤ B * dα ∧
        ‖D2W y₁ t₁ - D2W y₂ t₂‖ ≤ B * dα ∧ |dtW y₁ t₁ - dtW y₂ t₂| ≤ B * dα) :
    ∃ W_neg : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0),
      (∀ y, W_neg (slabMk y ⟨-1, left_mem_Icc.mpr (by norm_num)⟩) = 0) ∧
      (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (-1 : ℝ) 0,
        W_neg (slabMk y t) = W y t.1 ∧
        spatialSecondFDerivL W_neg (slabMk y t) = D2W y t.1 ∧
        timeDerivL W_neg (slabMk y t) = dtW y t.1) ∧
      ‖W_neg‖ ≤ seeley2Factor α * B := by
  let S_c : ℝ := ∑ j : Fin 3, |seeleyCoeffs 2 j|
  let T : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ seeleySpaceCLM (lastIdx hn) (seeleyScale j)
  let L0 : Fin 3 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let L1 : Fin 3 → ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    fun j ↦ (T j).precomp ℝ
  let L2 : Fin 3 → ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
    fun j ↦ (ContinuousLinearMap.postcomp (EuclideanSpace ℝ (Fin n)) (L1 j)).comp
      ((T j).precomp (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hT_norm : ∀ j : Fin 3, ‖T j‖ ≤ 3 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (seeleySpaceCLM_scale_norm_le hn j)
  have hL0_norm : ∀ j : Fin 3, ‖L0 j‖ ≤ 1 := fun _ ↦ ContinuousLinearMap.norm_id_le
  have hL1_norm : ∀ j : Fin 3, ‖L1 j‖ ≤ 3 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦
      (ContinuousLinearMap.opNorm_comp_le f (T j)).trans
        ((mul_le_mul_of_nonneg_left (hT_norm j) (norm_nonneg f)).trans_eq (mul_comm _ _))
  have hL2_norm : ∀ j : Fin 3, ‖L2 j‖ ≤ 9 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun M ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          simp only [L2, L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
            ContinuousLinearMap.precomp_apply]
          calc ‖M (T j v) (T j w)‖ ≤ ‖M‖ * ‖T j v‖ * ‖T j w‖ := M.le_opNorm₂ _ _
            _ ≤ ‖M‖ * (3 * ‖v‖) * (3 * ‖w‖) := by
                  gcongr <;> exact seeleySpaceCLM_scale_norm_le hn j _
            _ = 9 * ‖M‖ * ‖v‖ * ‖w‖ := by ring
  obtain ⟨hWe_bd, hWe_h⟩ := seeley2Ext_bounds hn (α := α) zero_le_one hL0_norm hB hB
    (fun y hy t ht ↦ by simpa [Real.norm_eq_abs] using (hW_sup y hy t ht).1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ by
      simpa [Real.norm_eq_abs] using (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).1)
    (fun y hy t ht ↦ by simp [L0, (hW_bdy y hy t ht).1])
  obtain ⟨hDWe_bd, hDWe_h⟩ := seeley2Ext_bounds hn (α := α) (by norm_num : (0 : ℝ) ≤ 3) hL1_norm
    hB hB (fun y hy t ht ↦ (hW_sup y hy t ht).2.1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.1)
    (fun y hy t ht ↦ by simp [(hW_bdy y hy t ht).2.1])
  obtain ⟨hD2We_bd, hD2We_h⟩ := seeley2Ext_bounds hn (α := α) (by norm_num : (0 : ℝ) ≤ 9) hL2_norm
    hB hB (fun y hy t ht ↦ (hW_sup y hy t ht).2.2.1)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.1)
    (fun y _ t _ ↦ seeley2_bilinear_compat hn (D2W y t))
  obtain ⟨hdtWe_bd, hdtWe_h⟩ := seeley2Ext_bounds hn (α := α) zero_le_one hL0_norm hB hB
    (fun y hy t ht ↦ by simpa [Real.norm_eq_abs] using (hW_sup y hy t ht).2.2.2)
    (fun y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂ ↦ by
      simpa [Real.norm_eq_abs] using (hW_h y₁ hy₁ t₁ ht₁ y₂ hy₂ t₂ ht₂).2.2.2)
    (fun y hy t ht ↦ by simp [L0, (hW_bdy y hy t ht).2.2])
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let u_bcf := mkSlabBCFOn hα (by positivity) hWe_bd hWe_h
  let ux_bcf := mkSlabBCFOn hα (by positivity) hDWe_bd hDWe_h
  let uxx_hs := mkSlabHolderOn hα (by positivity) hD2We_bd hD2We_h
  let ut_hs := mkSlabHolderOn hα (by positivity) hdtWe_bd hdtWe_h
  have hu_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      u_bcf p = seeley2Ext hn L0 W p.1.space p.1.time := fun _ ↦ rfl
  have hux_apply : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0,
      ux_bcf p = seeley2Ext hn L1 DW p.1.space p.1.time := fun _ ↦ rfl
  have hcont_slice : ∀ {E : Type} [NormedAddCommGroup E]
      (f : slab (E := EuclideanSpace ℝ (Fin n)) (-1) 0 →ᵇ E) (t : Icc (-1 : ℝ) 0),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (slabMk x t)) :=
    fun f t ↦ f.continuous.comp (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
  have hHop : IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous
  have hHneg : IsOpen {x : EuclideanSpace ℝ (Fin n) | x (lastIdx hn) < 0} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous continuous_const
  have hil_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  have hx_fd : ∀ (t : Icc (-1 : ℝ) 0) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ u_bcf (slabMk y t)) (ux_bcf (slabMk x t)) x := fun t x ↦ by
    refine hasFDerivAt_of_ne_last_continuous hn (hcont_slice u_bcf t)
      ((hcont_slice ux_bcf t).continuousAt) fun y hy ↦ ?_
    rw [hil_eq] at hy
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y]
          fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • W (T j q) t.1 :=
        Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q (hq : q (lastIdx hn) < 0) ↦ by
          dsimp only; rw [hu_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, not_le.mpr hq, ↓reduceIte, L0, ContinuousLinearMap.id_apply]; rfl
      have hfd1 : HasFDerivAt (fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • W (T j q) t.1)
          (∑ j : Fin 3, seeleyCoeffs 2 j • ((DW (T j y) t.1).comp (T j))) y :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          have hposT : 0 < T j y (lastIdx hn) := by
            simp only [T, seeleySpaceCLM_apply, ↓reduceIte]
            exact mul_pos_of_neg_of_neg (seeleyScale_neg j) hneg
          exact ((hDW_fd (T j y) hposT t.1 t.2).comp y (T j).hasFDerivAt).const_smul
            (seeleyCoeffs 2 j)
      have hval : ux_bcf (slabMk y t) =
          ∑ j : Fin 3, seeleyCoeffs 2 j • ((DW (T j y) t.1).comp (T j)) := by
        rw [hux_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, not_le.mpr hneg, ↓reduceIte]; rfl
      rw [hval]; exact hfd1.congr_of_eventuallyEq hev
    · have hev : (fun q ↦ u_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ W q t.1 :=
        Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q (hq : 0 < q (lastIdx hn)) ↦ by
          dsimp only; rw [hu_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, le_of_lt hq, ↓reduceIte]
      have hval : ux_bcf (slabMk y t) = DW y t.1 := by
        rw [hux_apply, space_slabMk, time_slabMk]; simp only [seeley2Ext, hpos.le, ↓reduceIte]
      rw [hval]; exact (hDW_fd y hpos t.1 t.2).congr_of_eventuallyEq hev
  have hxx_fd : ∀ (t : Icc (-1 : ℝ) 0) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ ux_bcf (slabMk y t)) (uxx_hs (slabMk x t)) x := fun t x ↦ by
    rw [← HolderSpace.coe_toBoundedContinuousFunction uxx_hs]
    refine hasFDerivAt_of_ne_last_continuous hn (hcont_slice ux_bcf t)
      ((hcont_slice uxx_hs.toBoundedContinuousFunction t).continuousAt) fun y hy ↦ ?_
    rw [hil_eq] at hy; rw [HolderSpace.coe_toBoundedContinuousFunction]
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y]
          fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • L1 j (DW (T j q) t.1) :=
        Filter.eventually_of_mem (hHneg.mem_nhds hneg) fun q (hq : q (lastIdx hn) < 0) ↦ by
          dsimp only; rw [hux_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, not_le.mpr hq, ↓reduceIte]; rfl
      have hfd1 : HasFDerivAt (fun q ↦ ∑ j : Fin 3, seeleyCoeffs 2 j • L1 j (DW (T j q) t.1))
          (∑ j : Fin 3, seeleyCoeffs 2 j • L2 j (D2W (T j y) t.1)) y :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          have hposT : 0 < T j y (lastIdx hn) := by
            simp only [T, seeleySpaceCLM_apply, ↓reduceIte]
            exact mul_pos_of_neg_of_neg (seeleyScale_neg j) hneg
          have hterm := ((L1 j).hasFDerivAt.comp y
            ((hD2W_fd (T j y) hposT t.1 t.2).comp y (T j).hasFDerivAt)).const_smul
            (seeleyCoeffs 2 j)
          rwa [show (L1 j).comp ((D2W (T j y) t.1).comp (T j)) = L2 j (D2W (T j y) t.1) by
            (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro v; ext w) | (ext v : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro w; try ext) | ext v w); rfl] at hterm
      have hval : uxx_hs (slabMk y t) =
          ∑ j : Fin 3, seeleyCoeffs 2 j • L2 j (D2W (T j y) t.1) := by
        rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, not_le.mpr hneg, ↓reduceIte]; rfl
      rw [hval]; exact hfd1.congr_of_eventuallyEq hev
    · have hev : (fun q ↦ ux_bcf (slabMk q t)) =ᶠ[𝓝 y] fun q ↦ DW q t.1 :=
        Filter.eventually_of_mem (hHop.mem_nhds hpos) fun q (hq : 0 < q (lastIdx hn)) ↦ by
          dsimp only; rw [hux_apply, space_slabMk, time_slabMk]
          simp only [seeley2Ext, le_of_lt hq, ↓reduceIte]
      have hval : uxx_hs (slabMk y t) = D2W y t.1 := by
        rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
        simp only [seeley2Ext, hpos.le, ↓reduceIte]
      rw [hval]; exact (hD2W_fd y hpos t.1 t.2).congr_of_eventuallyEq hev
  have ht_fd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : Icc (-1 : ℝ) 0),
      HasDerivWithinAt (timeExtension (by norm_num : (-1 : ℝ) ≤ 0) u_bcf x)
        (ut_hs (slabMk x t)) (Icc (-1) 0) t := fun x t ↦ by
    have hcongr : EqOn (timeExtension (by norm_num : (-1 : ℝ) ≤ 0) u_bcf x)
        (fun s ↦ seeley2Ext hn L0 W x s) (Icc (-1) 0) := fun s hs ↦ by
      rw [show s = (⟨s, hs⟩ : Icc (-1 : ℝ) 0).1 from rfl,
        timeExtension_of_mem (by norm_num) u_bcf x ⟨s, hs⟩, hu_apply, space_slabMk, time_slabMk]
    have hraw : HasDerivWithinAt (fun s ↦ seeley2Ext hn L0 W x s)
        (seeley2Ext hn L0 dtW x t.1) (Icc (-1) 0) t.1 := by
      by_cases hx : 0 ≤ x (lastIdx hn)
      · simpa only [seeley2Ext, hx, ↓reduceIte] using (hdtW_fd x hx t.1 t.2).hasDerivWithinAt
      · simp only [seeley2Ext, hx, ↓reduceIte, L0, ContinuousLinearMap.id_apply]
        exact HasDerivWithinAt.fun_sum fun j _ ↦ ((hdtW_fd (T j x)
          (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hx)) t.1 t.2).hasDerivWithinAt).const_smul
          (seeleyCoeffs 2 j)
    rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]; exact hraw.congr hcongr (hcongr t.2)
  let W_neg : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ (by norm_num : (-1 : ℝ) < 0) :=
    ParabolicC2HolderSpace.mk u_bcf ux_bcf uxx_hs ut_hs hx_fd hxx_fd ht_fd
  have hWneg_apply : ∀ p, W_neg p = seeley2Ext hn L0 W p.1.space p.1.time := fun p ↦ by
    dsimp only [W_neg]; rw [← valueL_apply, valueL_mk, hu_apply]
  refine ⟨W_neg, fun y ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · rw [hWneg_apply, space_slabMk, time_slabMk]
    by_cases hy : 0 ≤ y (lastIdx hn)
    · simp [seeley2Ext, hy, hW_init y hy]
    · simp only [seeley2Ext, hy, ↓reduceIte, L0, ContinuousLinearMap.id_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hW_init _ (seeleySpaceCLM_scale_nonneg hn j (le_of_not_ge hy))]; simp
  · refine ⟨by rw [hWneg_apply, space_slabMk, time_slabMk]; simp [seeley2Ext, hy], ?_, ?_⟩
    · dsimp only [W_neg]
      rw [spatialSecondFDerivL_mk, mkSlabHolderOn_apply, space_slabMk, time_slabMk]
      simp [seeley2Ext, hy]
    · dsimp only [W_neg]; rw [timeDerivL_mk, mkSlabHolderOn_apply, space_slabMk, time_slabMk]
      simp [seeley2Ext, hy]
  · rw [ParabolicC2HolderSpace.norm_eq]
    dsimp only [W_neg]; rw [valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk, timeDerivL_mk]
    have h0 : ‖u_bcf‖ ≤ (1 + S_c * 1) * B :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ hWe_bd _ _ (mem_slab.mp p.2)
    have h1 : ‖ux_bcf‖ ≤ (1 + S_c * 3) * B :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ hDWe_bd _ _ (mem_slab.mp p.2)
    have h2 : ‖uxx_hs‖ ≤ (1 + S_c * 9) * B + (1 + S_c * 9 * (3 : ℝ) ^ (α : ℝ)) * B :=
      norm_mkSlabHolderOn_le hα (by positivity) (by positivity) hD2We_bd hD2We_h
    have h3 : ‖ut_hs‖ ≤ (1 + S_c * 1) * B + (1 + S_c * 1 * (3 : ℝ) ^ (α : ℝ)) * B :=
      norm_mkSlabHolderOn_le hα (by positivity) (by positivity) hdtWe_bd hdtWe_h
    have h3α_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (α : ℝ) := Real.rpow_nonneg (by norm_num) _
    dsimp only [seeley2Factor]
    have h10 : 10 * (S_c * (3 : ℝ) ^ (α : ℝ) * B) ≤ 24 * (S_c * (3 : ℝ) ^ (α : ℝ) * B) := by
      gcongr; norm_num
    linarith
lemma exists_oddReflect_holderSpace_unit (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    (h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
    (hbdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, h (slabMk y t) = 0) :
    ∃ h_odd : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ,
      (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) 1, h_odd (slabMk y t) = h (slabMk y t)) ∧
      (∀ y, ∀ t : Icc (0 : ℝ) 1, h_odd (slabMk (hsReflLast hn y) t) = -h_odd (slabMk y t)) ∧
      ‖h_odd‖ ≤ 3 * ‖h‖ := by
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ h (slabMk y (projIcc 0 1 zero_le_one t))
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    -h (slabMk (hsReflLast hn y) (projIcc 0 1 zero_le_one t))
  have hh_hold : ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖f₁ y₁ t₁ - f₁ y₂ t₂‖ ≤ ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ t₁ ht₁ y₂ t₂ ht₂
    have h1 := holderSpace_norm_sub_le h
      (slabMk y₁ (projIcc 0 1 zero_le_one t₁)) (slabMk y₂ (projIcc 0 1 zero_le_one t₂))
    rw [dist_slab_eq_parabolicDist, space_slabMk, space_slabMk, time_slabMk, time_slabMk] at h1
    simpa [f₁, projIcc_of_mem zero_le_one ht₁, projIcc_of_mem zero_le_one ht₂] using h1
  have hf₂_hold : ∀ y₁, y₁ (lastIdx hn) ≤ 0 → ∀ t₁ ∈ Icc (0 : ℝ) 1,
      ∀ y₂, y₂ (lastIdx hn) ≤ 0 → ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖f₂ y₁ t₁ - f₂ y₂ t₂‖ ≤ ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ _ t₁ ht₁ y₂ _ t₂ ht₂
    rw [show f₂ y₁ t₁ - f₂ y₂ t₂ = -(f₁ (hsReflLast hn y₁) t₁ - f₁ (hsReflLast hn y₂) t₂) by
      simp [f₂, f₁]; ring, norm_neg]
    have hR : parabolicDist (hsReflLast hn y₁, t₁) (hsReflLast hn y₂, t₂) =
        parabolicDist (y₁, t₁) (y₂, t₂) := by
      rw [parabolicDist_def, parabolicDist_def, ← map_sub, (hsReflLast hn).norm_map]
    simpa [hR] using hh_hold (hsReflLast hn y₁) t₁ ht₁ (hsReflLast hn y₂) t₂ ht₂
  have hmatch : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f₁ y t = f₂ y t := fun y hy t _ ↦ by
    dsimp only [f₁, f₂]; rw [hsReflLast_of_last_zero hn hy, hbdy y hy _, neg_zero]
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ if 0 ≤ y (lastIdx hn) then f₁ y t else f₂ y t
  have hg_bd : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, ‖g y t‖ ≤ ‖h‖ := fun y t _ ↦ by
    dsimp only [g, f₁, f₂]; split_ifs
    · exact h.norm_apply_le _
    · rw [norm_neg]; exact h.norm_apply_le _
  have hg_hold : ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ 2 * ‖h‖ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦
      (piecewise_halfSpace_holder hn (α := α) (norm_nonneg h) (norm_nonneg h)
        (fun x₁ _ s₁ hs₁ x₂ _ s₂ hs₂ ↦ hh_hold x₁ s₁ hs₁ x₂ s₂ hs₂) hf₂_hold hmatch
        y₁ t₁ ht₁ y₂ t₂ ht₂).trans (mul_le_mul_of_nonneg_right
          (max_le (by ring_nf; rfl) (max_le (by linarith [norm_nonneg h])
            (by linarith [norm_nonneg h])))
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  let h_odd := mkSlabHolderOn hα (by positivity) hg_bd hg_hold
  refine ⟨h_odd, fun y hy t ↦ ?_, fun y t ↦ ?_, ?_⟩
  · rw [mkSlabHolderOn_apply, space_slabMk, time_slabMk]
    simp [g, f₁, hy, projIcc_of_mem zero_le_one t.2]
  · rw [mkSlabHolderOn_apply, mkSlabHolderOn_apply, space_slabMk, space_slabMk,
      time_slabMk, time_slabMk]
    dsimp only [g, f₁, f₂]; rw [projIcc_of_mem zero_le_one t.2]
    rcases lt_trichotomy (y (lastIdx hn)) 0 with hlt | heq | hgt
    · have hR_pos : 0 ≤ hsReflLast hn y (lastIdx hn) := by
        simp only [hsReflLast_apply, ↓reduceIte]; linarith
      simp [not_le.mpr hlt, hR_pos]
    · rw [hsReflLast_of_last_zero hn heq]; simp [heq, hbdy y heq t]
    · have hR_neg : hsReflLast hn y (lastIdx hn) < 0 := by
        simp only [hsReflLast_apply, ↓reduceIte]; linarith
      simp [hgt.le, not_le.mpr hR_neg, hsReflLast_invol]
  · calc ‖h_odd‖ ≤ ‖h‖ + 2 * ‖h‖ :=
          norm_mkSlabHolderOn_le hα (norm_nonneg h) (by positivity) hg_bd hg_hold
      _ = 3 * ‖h‖ := by ring
end SlabAndSeeleyExtension
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofHalfspaceextension
section ImportedPaperlibAnalysisHolderEquiv
section
noncomputable section
open scoped NNReal
namespace TauCeti
namespace HolderSpace
section Functoriality
variable {α : ℝ≥0} {X X' X'' Y Y' Y'' : Type*}
  [MetricSpace X] [MetricSpace X'] [MetricSpace X'']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Y''] [NormedSpace ℝ Y'']
def compBiLipschitzCLE {K₁ K₂ : ℝ≥0} (e : X' ≃ X) (he : LipschitzWith K₁ e)
    (he_symm : LipschitzWith K₂ e.symm) : HolderSpace α X Y ≃L[ℝ] HolderSpace α X' Y :=
  ContinuousLinearEquiv.equivOfInverse
    (compLipschitzL (α := α) (Y := Y) e he) (compLipschitzL (α := α) (Y := Y) e.symm he_symm)
    (fun f ↦ by apply HolderSpace.ext; intro x; simp) (fun f ↦ by apply HolderSpace.ext; intro x; simp)
@[simp] theorem compBiLipschitzCLE_symm_apply {K₁ K₂ : ℝ≥0} (e : X' ≃ X)
    (he : LipschitzWith K₁ e) (he_symm : LipschitzWith K₂ e.symm) (f : HolderSpace α X' Y)
    (x : X) : (compBiLipschitzCLE (α := α) (Y := Y) e he he_symm).symm f x = f (e.symm x) :=
  compLipschitzL_apply he_symm f x
theorem norm_compIsometry (e : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    ‖compLipschitzL (e : X' → X) e.isometry.lipschitz f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · simpa using
      (compLipschitzL (α := α) (Y := Y) (e : X' → X) e.isometry.lipschitz).le_of_opNorm_le
        (norm_compLipschitzL_le_one e.isometry.lipschitz) f
  · have hinv : compLipschitzL (e.symm : X → X') e.symm.isometry.lipschitz
        (compLipschitzL (e : X' → X) e.isometry.lipschitz f) = f := by apply HolderSpace.ext; intro x; simp
    calc
      ‖f‖ = ‖compLipschitzL (e.symm : X → X') e.symm.isometry.lipschitz
          (compLipschitzL (e : X' → X) e.isometry.lipschitz f)‖ := by rw [hinv]
      _ ≤ ‖compLipschitzL (e : X' → X) e.isometry.lipschitz f‖ := by
        simpa using (compLipschitzL (α := α) (Y := Y) (e.symm : X → X')
          e.symm.isometry.lipschitz).le_of_opNorm_le
          (norm_compLipschitzL_le_one e.symm.isometry.lipschitz) _
def compIsometryLIE (e : X' ≃ᵢ X) : HolderSpace α X Y ≃ₗᵢ[ℝ] HolderSpace α X' Y :=
  LinearIsometryEquiv.mk
    (compBiLipschitzCLE (α := α) (Y := Y) e.toEquiv
      e.isometry.lipschitz e.symm.isometry.lipschitz).toLinearEquiv (norm_compIsometry e)
theorem compIsometryLIE_def (e : X' ≃ᵢ X) (f : HolderSpace α X Y) :
    compIsometryLIE (α := α) (Y := Y) e f =
      compLipschitzL (e : X' → X) e.isometry.lipschitz f := by rfl
@[simp] theorem compIsometryLIE_apply (e : X' ≃ᵢ X) (f : HolderSpace α X Y) (x : X') :
    compIsometryLIE (α := α) (Y := Y) e f x = f (e x) := by
  rw [compIsometryLIE_def, compLipschitzL_apply]
@[simp] theorem compIsometryLIE_symm_apply (e : X' ≃ᵢ X) (f : HolderSpace α X' Y)
    (x : X) : (compIsometryLIE (α := α) (Y := Y) e).symm f x = f (e.symm x) :=
  compLipschitzL_apply e.symm.isometry.lipschitz f x
end Functoriality
end HolderSpace
end TauCeti
end
end
end ImportedPaperlibAnalysisHolderEquiv
section ImportedPaperlibAnalysisParabolicellipticschauderTimeshift
section
noncomputable section
open Set Metric
open scoped NNReal ENNReal BoundedContinuousFunction
namespace TauCeti
namespace ParabolicSpaceTime
section TimeShift
variable {E : Type*} [PseudoEMetricSpace E]
def timeShift (s : ℝ) : ParabolicSpaceTime E ≃ᵢ ParabolicSpaceTime E where
  toFun p := ofCoords p.space (p.time + s)
  invFun p := ofCoords p.space (p.time - s)
  left_inv p := by apply ParabolicSpaceTime.ext <;> simp
  right_inv p := by apply ParabolicSpaceTime.ext <;> simp
  isometry_toFun p q := by
    rw [edist_ofCoords, edist_eq, edist_dist (p.time + s), edist_dist p.time,
      Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
theorem timeShift_def (s : ℝ) (p : ParabolicSpaceTime E) :
    timeShift s p = ofCoords p.space (p.time + s) := by rfl
@[simp] theorem space_timeShift (s : ℝ) (p : ParabolicSpaceTime E) :
    (timeShift s p).space = p.space := by rw [timeShift_def, space_ofCoords]
@[simp] theorem time_timeShift (s : ℝ) (p : ParabolicSpaceTime E) :
    (timeShift s p).time = p.time + s := by rw [timeShift_def, time_ofCoords]
@[simp] theorem timeShift_ofCoords (s : ℝ) (x : E) (t : ℝ) :
    timeShift s (ofCoords x t) = ofCoords x (t + s) := by
  rw [timeShift_def, space_ofCoords, time_ofCoords]
@[simp] theorem timeShift_symm (s : ℝ) :
    (timeShift (E := E) s).symm = timeShift (-s) := by
  ext p : 1; change ofCoords p.space (p.time - s) = timeShift (-s) p
  rw [timeShift_def, sub_eq_add_neg]
@[simp] theorem timeShift_zero :
    timeShift (E := E) 0 = IsometryEquiv.refl (ParabolicSpaceTime E) := by
  ext p : 1; change timeShift 0 p = p; apply ParabolicSpaceTime.ext <;> simp
@[simp] theorem timeShift_timeShift (s₁ s₂ : ℝ) (p : ParabolicSpaceTime E) :
    timeShift s₁ (timeShift s₂ p) = timeShift (s₁ + s₂) p :=
  ParabolicSpaceTime.ext (by simp) (by simp only [time_timeShift]; ring)
theorem preimage_timeShift_slab (s a b : ℝ) :
    timeShift s ⁻¹' slab (E := E) a b = slab (a - s) (b - s) := by
  ext p; simp only [mem_preimage, mem_slab, time_timeShift, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
def slabTimeShift (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    slab (E := E) a' b' ≃ᵢ slab (E := E) a b where
  toFun p := ⟨timeShift s p, by
    rw [← mem_preimage, preimage_timeShift_slab, ← ha, ← hb]; exact p.2⟩
  invFun q := ⟨timeShift (-s) q, by
    obtain ⟨hq₁, hq₂⟩ := mem_slab.mp q.2
    rw [mem_slab, time_timeShift, mem_Icc]; subst ha hb; exact ⟨by linarith, by linarith⟩⟩
  left_inv p := Subtype.ext (by
    change timeShift (-s) (timeShift s (p : ParabolicSpaceTime E)) = p
    rw [timeShift_timeShift, neg_add_cancel, timeShift_zero]; rfl)
  right_inv q := Subtype.ext (by
    change timeShift s (timeShift (-s) (q : ParabolicSpaceTime E)) = q
    rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl)
  isometry_toFun p q := (timeShift s).edist_eq (p : ParabolicSpaceTime E) q
@[simp] theorem coe_slabTimeShift (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) (p : slab (E := E) a' b') :
    (slabTimeShift s ha hb p : ParabolicSpaceTime E) = timeShift s p := by rfl
@[simp] theorem slabTimeShift_slabMk (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) (x : E) (t : Icc a' b') :
    slabTimeShift s ha hb (slabMk x t) = slabMk x ⟨(t : ℝ) + s, by
      obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ := by
  apply Subtype.ext; apply ParabolicSpaceTime.ext <;> simp
@[simp] theorem slabTimeShift_symm (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    (slabTimeShift (E := E) s ha hb).symm = slabTimeShift (-s) (by linarith) (by linarith) := by
  ext q : 1; apply Subtype.ext
  change timeShift (-s) (q : ParabolicSpaceTime E) = _; rw [coe_slabTimeShift]
end TimeShift
end ParabolicSpaceTime
namespace HolderSpace
open ParabolicSpaceTime
section SlabOperations
variable {α : ℝ≥0} {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def slabTimeShiftLIE (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    HolderSpace α (slab (E := E) a b) F ≃ₗᵢ[ℝ] HolderSpace α (slab (E := E) a' b') F :=
  compIsometryLIE (slabTimeShift s ha hb)
theorem slabTimeShiftLIE_def (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    slabTimeShiftLIE (α := α) (E := E) (F := F) s ha hb =
      compIsometryLIE (slabTimeShift s ha hb) := by rfl
@[simp] theorem slabTimeShiftLIE_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s)
    (f : HolderSpace α (slab (E := E) a b) F) (p : slab (E := E) a' b') :
    slabTimeShiftLIE s ha hb f p = f (slabTimeShift s ha hb p) := by
  rw [slabTimeShiftLIE_def, compIsometryLIE_apply]
@[simp] theorem slabTimeShiftLIE_symm_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s)
    (f : HolderSpace α (slab (E := E) a' b') F) (p : slab (E := E) a b) :
    (slabTimeShiftLIE s ha hb).symm f p =
      f (slabTimeShift (-s) (by linarith) (by linarith) p) := by
  rw [slabTimeShiftLIE_def, compIsometryLIE_symm_apply, slabTimeShift_symm]
end SlabOperations
end HolderSpace
namespace ParabolicC2HolderSpace
open ParabolicSpaceTime
section TimeShift
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance instNormedAddCommGroupHessianShift :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance instNormedSpaceHessianShift :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
private def shiftAux (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace α E F hab' :=
  mk ((valueL f).compContinuous ⟨_, (slabTimeShift s ha hb).continuous⟩)
    ((spatialFDerivL f).compContinuous ⟨_, (slabTimeShift s ha hb).continuous⟩)
    (HolderSpace.slabTimeShiftLIE s ha hb (spatialSecondFDerivL f))
    (HolderSpace.slabTimeShiftLIE s ha hb (timeDerivL f))
    (fun t x ↦ by
      simpa using f.hasSpatialFDerivAt ⟨(t : ℝ) + s, by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ x)
    (fun t x ↦ by
      simpa using f.hasSpatialSecondFDerivAt ⟨(t : ℝ) + s, by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ x)
    (fun x t ↦ by
      have ht_mem : (t : ℝ) + s ∈ Icc a b := by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩
      have hcomp := HasDerivWithinAt.scomp (t : ℝ)
        (f.hasTimeDerivWithinAt x ⟨(t : ℝ) + s, ht_mem⟩)
        ((hasDerivWithinAt_id (t : ℝ) (Icc a' b')).add_const s)
        (fun τ hτ ↦ by dsimp only [id]; subst ha hb; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      rw [one_smul] at hcomp; rw [HolderSpace.slabTimeShiftLIE_apply, slabTimeShift_slabMk]
      refine hcomp.congr_of_mem (fun τ hτ ↦ ?_) t.2
      have hτ_mem : τ + s ∈ Icc a b := by
        subst ha hb; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simp [timeExtension_def, projIcc_of_mem hab'.le hτ, projIcc_of_mem hab.le hτ_mem])
private theorem shiftAux_apply (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') :
    shiftAux s ha hb hab' f p = f (slabTimeShift s ha hb p) := by
  rw [shiftAux, mk_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    valueL_apply]
private theorem norm_shiftAux_le (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ‖shiftAux s ha hb hab' f‖ ≤ ‖f‖ := by
  rw [norm_eq, norm_eq f, shiftAux, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
    timeDerivL_mk, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  gcongr <;> exact BoundedContinuousFunction.norm_compContinuous_le _ _
def timeShiftLIE (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') :
    ParabolicC2HolderSpace α E F hab ≃ₗᵢ[ℝ] ParabolicC2HolderSpace α E F hab' :=
  LinearIsometryEquiv.ofBounds
    { toFun := shiftAux s ha hb hab'
      invFun := shiftAux (-s) (by linarith) (by linarith) hab
      map_add' f g := by apply ParabolicC2HolderSpace.ext; intro p; simp only [shiftAux_apply, add_apply]
      map_smul' c f := by apply ParabolicC2HolderSpace.ext; intro p; simp only [shiftAux_apply, smul_apply, RingHom.id_apply]
      left_inv f := by
        apply ParabolicC2HolderSpace.ext; intro p; rw [shiftAux_apply, shiftAux_apply, ← slabTimeShift_symm s ha hb,
          IsometryEquiv.apply_symm_apply]
      right_inv g := by
        apply ParabolicC2HolderSpace.ext; intro p; rw [shiftAux_apply, shiftAux_apply]
        have hsymm := (slabTimeShift (E := E) s ha hb).symm_apply_apply p
        rw [slabTimeShift_symm] at hsymm; rw [hsymm] }
    (norm_shiftAux_le s ha hb hab') (norm_shiftAux_le (-s) (by linarith) (by linarith) hab)
private theorem timeShiftLIE_eq_aux (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    timeShiftLIE s ha hb hab' f = shiftAux s ha hb hab' f := by rfl
@[simp] theorem timeShiftLIE_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a' b') :
    timeShiftLIE s ha hb hab' f p = f (slabTimeShift s ha hb p) :=
  shiftAux_apply s ha hb hab' f p
@[simp] theorem timeShiftLIE_symm_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab') (p : slab (E := E) a b) :
    (timeShiftLIE (hab := hab) s ha hb hab').symm f p =
      f (slabTimeShift (-s) (by linarith) (by linarith) p) :=
  shiftAux_apply (-s) (by linarith) (by linarith) hab f p
@[simp] theorem spatialFDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a' b') :
    spatialFDerivL (timeShiftLIE s ha hb hab' f) p =
      spatialFDerivL f (slabTimeShift s ha hb p) := by
  rw [timeShiftLIE_eq_aux, shiftAux, spatialFDerivL_mk,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
@[simp] theorem spatialSecondFDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (timeShiftLIE s ha hb hab' f) =
      HolderSpace.slabTimeShiftLIE s ha hb (spatialSecondFDerivL f) := by
  rw [timeShiftLIE_eq_aux, shiftAux, spatialSecondFDerivL_mk]
@[simp] theorem timeDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (timeShiftLIE s ha hb hab' f) =
      HolderSpace.slabTimeShiftLIE s ha hb (timeDerivL f) := by
  rw [timeShiftLIE_eq_aux, shiftAux, timeDerivL_mk]
end TimeShift
end ParabolicC2HolderSpace
end TauCeti
end
end
end ImportedPaperlibAnalysisParabolicellipticschauderTimeshift
section ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofHalfspacedirichlet
section
noncomputable section
namespace TauCeti.PDE
open Set Metric Function Filter Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal BoundedContinuousFunction
variable {n : ℕ}
section HalfSpaceDirichletSolver
private def clampSlab {τ : ℝ} (hτ : 0 < τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 1) :
    slab (E := EuclideanSpace ℝ (Fin n)) 0 τ :=
  slabMk (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space
    (projIcc 0 τ hτ.le (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).time)
private lemma lipschitzWith_clampSlab {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith 1 (clampSlab (n := n) hτ) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_slab_eq_parabolicDist, dist_slab_eq_parabolicDist,
    parabolicDist_def, parabolicDist_def]
  simp only [clampSlab, space_slabMk, time_slabMk]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  simpa [Real.dist_eq, Subtype.dist_eq] using
    (LipschitzWith.projIcc (a := (0 : ℝ)) (b := τ) hτ.le).dist_le_mul p.1.time q.1.time
set_option maxHeartbeats 1600000 in
private lemma halfSpace_dirichlet_unit_blockDiag (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hsolve : FrozenCauchySolver n α hα1.le)
    {lam lam_B Lam_B : ℝ} (hlam : 0 < lam) (hlamB : 0 < lam_B) (hLamB_nn : 0 ≤ Lam_B) :
    ∃ C_unit > 0, ∀ (B : Matrix (Fin n) (Fin n) ℝ),
      (∀ p, p ≠ lastIdx hn → B p (lastIdx hn) = 0) →
      (∀ q, q ≠ lastIdx hn → B (lastIdx hn) q = 0) →
      lam ≤ B (lastIdx hn) (lastIdx hn) →
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam_B * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ ∧ B.toQuadraticForm' ξ ≤ Lam_B * ‖ξ‖ ^ 2) →
      (∀ p q, |B p q| ≤ Lam_B) →
      ∀ (f_B : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f_B (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) →
        ∃ v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
          (∀ y, v₁ (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, v₁ (slabMk y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) 1,
            timeDerivL v₁ (slabMk y t) -
              ∑ p, ∑ q, B p q *
                spatialSecondFDerivL v₁ (slabMk y t)
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
              f_B (slabMk y t)) ∧
          ‖v₁‖ ≤ C_unit * ‖f_B‖ := by
  obtain ⟨C_corr, hCcorr_pos, hcorr⟩ := exists_halfSpace_correction (n := n) hn hα hα1
  unfold FrozenCauchySolver at hsolve
  obtain ⟨C_par, hCpar_pos, hpar⟩ :=
    @hsolve lam_B Lam_B hlamB
  have hWext_pos : 0 < seeley2Factor α := seeley2Factor_pos α
  let C₁ : ℝ := seeley2Factor α * C_corr * (2 / lam)
  let C_opB : ℝ := 1 + (n : ℝ) ^ 2 * Lam_B
  let C₂ : ℝ := 3 * C_par * (1 + C_opB * C₁)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro B hB_off_r hB_off_l hBll_ge hB_ellip hB_entry f_B hf0
  have hBll_pos : 0 < B (lastIdx hn) (lastIdx hn) := hlam.trans_le hBll_ge
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
    -(1 / B (lastIdx hn) (lastIdx hn)) * f_B (slabMk y (projIcc 0 1 zero_le_one (t + 1)))
  have hg_init : ∀ y, y (lastIdx hn) = 0 → g y (-1) = 0 := fun y hy ↦ by
    have hp0 : projIcc (0 : ℝ) 1 zero_le_one ((-1 : ℝ) + 1) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    simp only [g, hp0, hf0 y hy, mul_zero]
  have hg_bd : ∀ y, y (lastIdx hn) = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, |g y t| ≤ ‖f_B‖ / lam := by
    intro y _ t _; dsimp only [g]
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hBll_pos), one_div_mul_eq_div]
    exact div_le_div₀ (norm_nonneg f_B)
      (by simpa [Real.norm_eq_abs] using f_B.norm_apply_le _) hlam hBll_ge
  have hg_h : ∀ y₁, y₁ (lastIdx hn) = 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
      ∀ y₂, y₂ (lastIdx hn) = 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |g y₁ t₁ - g y₂ t₂| ≤ (‖f_B‖ / lam) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ _ t₁ ht₁ y₂ _ t₂ ht₂
    have ht1' : t₁ + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have ht2' : t₂ + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have hsub : |g y₁ t₁ - g y₂ t₂| =
        |f_B (slabMk y₁ (projIcc 0 1 zero_le_one (t₁ + 1))) -
          f_B (slabMk y₂ (projIcc 0 1 zero_le_one (t₂ + 1)))| / B (lastIdx hn) (lastIdx hn) := by
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hBll_pos), one_div_mul_eq_div]
    rw [hsub]
    have hfh := holderSpace_norm_sub_le f_B
      (slabMk y₁ (projIcc 0 1 zero_le_one (t₁ + 1))) (slabMk y₂ (projIcc 0 1 zero_le_one (t₂ + 1)))
    rw [Real.norm_eq_abs, dist_slab_eq_parabolicDist, space_slabMk, space_slabMk,
      time_slabMk, time_slabMk] at hfh
    have hd_eq : parabolicDist (y₁, (projIcc (0 : ℝ) 1 zero_le_one (t₁ + 1) : ℝ))
        (y₂, (projIcc (0 : ℝ) 1 zero_le_one (t₂ + 1) : ℝ)) = parabolicDist (y₁, t₁) (y₂, t₂) := by
      rw [projIcc_of_mem zero_le_one ht1', projIcc_of_mem zero_le_one ht2',
        parabolicDist_def, parabolicDist_def, add_sub_add_right_eq_sub]
    rw [hd_eq] at hfh
    exact (div_le_div₀ (mul_nonneg (norm_nonneg f_B)
      (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)) hfh hlam hBll_ge).trans_eq (by ring)
  have hlast_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
    Fin.ext (lastIdx_val hn).symm
  obtain ⟨W, DW, D2W, dtW, hW_init, hW_bdy, hDW_fd, hD2W_fd, hdtW_fd, hW_sup, hW_h⟩ :=
    hcorr (g := g) (M_g := ‖f_B‖ / lam) (H_g := ‖f_B‖ / lam) (by positivity) (by positivity)
      (by simpa only [← hlast_eq] using hg_init) (by simpa only [← hlast_eq] using hg_bd)
      (by simpa only [← hlast_eq] using hg_h)
  simp only [hlast_eq] at hW_init hW_bdy hDW_fd hD2W_fd hdtW_fd hW_sup hW_h
  obtain ⟨W_neg, hWneg_init, hWneg_pos, hWneg_norm⟩ :=
    seeley2_correction_to_slab hn hα (by positivity) hW_init
      (fun y hy t ht ↦ let h := hW_bdy y hy.ge hy t ht; ⟨h.1, h.2.1, h.2.2.1⟩)
      hDW_fd hD2W_fd hdtW_fd hW_sup hW_h
  let W_glob : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one :=
    ParabolicC2HolderSpace.timeShiftLIE (-1 : ℝ) (by norm_num) (by norm_num) zero_lt_one W_neg
  have hWglob_norm : ‖W_glob‖ ≤ C₁ * ‖f_B‖ := by
    rw [show ‖W_glob‖ = ‖W_neg‖ from
      (ParabolicC2HolderSpace.timeShiftLIE (-1 : ℝ) (by norm_num) (by norm_num)
        zero_lt_one).norm_map W_neg]
    exact hWneg_norm.trans_eq (by dsimp only [C₁]; ring)
  have hWglob_init : ∀ y, W_glob (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := fun y ↦ by
    dsimp only [W_glob]; rw [timeShiftLIE_apply, slabTimeShift_slabMk]; simpa using hWneg_init y
  have hWglob_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1,
      W_glob (slabMk y t) = 0 := fun y hy t ↦ by
    dsimp only [W_glob]; rw [timeShiftLIE_apply, slabTimeShift_slabMk, (hWneg_pos y hy.ge _).1]
    exact (hW_bdy y hy.ge hy (t.1 + -1) ⟨by linarith [t.2.1], by linarith [t.2.2]⟩).1
  let B_h : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    fun i j ↦ HolderSpace.const (B i j)
  let h : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    f_B - euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob
  have hh_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, h (slabMk y t) = 0 := by
    intro y hy t; dsimp only [h]; rw [HolderSpace.sub_apply, euclideanParabolicOperatorL_apply]
    simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    let t' : Icc (-1 : ℝ) 0 := ⟨t.1 + -1, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
    have hdt0 : timeDerivL W_glob (slabMk y t) = 0 := by
      dsimp only [W_glob]
      rw [timeDerivL_timeShiftLIE, HolderSpace.slabTimeShiftLIE_apply, slabTimeShift_slabMk]
      change timeDerivL W_neg (slabMk y t') = 0
      rw [(hWneg_pos y hy.ge t').2.2]; exact (hW_bdy y hy.ge hy t'.1 t'.2).2.2.1
    have hD2 : ∀ i j : Fin n,
        spatialSecondFDerivL W_glob (slabMk y t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        if i = lastIdx hn ∧ j = lastIdx hn then g y t'.1 else 0 := fun i j ↦ by
      dsimp only [W_glob]
      rw [spatialSecondFDerivL_timeShiftLIE, HolderSpace.slabTimeShiftLIE_apply,
        slabTimeShift_slabMk]
      change spatialSecondFDerivL W_neg (slabMk y t') _ _ = _
      rw [(hWneg_pos y hy.ge t').2.1]; exact (hW_bdy y hy.ge hy t'.1 t'.2).2.2.2 i j
    simp_rw [hD2]; rw [hdt0, zero_sub, sub_neg_eq_add]
    have hsum_ll : ∑ i : Fin n, ∑ j : Fin n,
        B i j * (if i = lastIdx hn ∧ j = lastIdx hn then g y t'.1 else 0) =
        B (lastIdx hn) (lastIdx hn) * g y t'.1 := by
      rw [Finset.sum_eq_single (lastIdx hn)
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [Finset.sum_eq_single (lastIdx hn) (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hpt : projIcc (0 : ℝ) 1 zero_le_one (t'.1 + 1) = t := by
      ext; simp [t', projIcc_of_mem zero_le_one t.2]
    rw [hsum_ll]; dsimp only [g]; rw [hpt]; field_simp [hBll_pos.ne']; ring
  have hLB_norm : ‖euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob‖ ≤ C_opB * ‖W_glob‖ := by
    have hBsum : ∑ i : Fin n, ∑ j : Fin n, ‖B_h i j‖ ≤ (n : ℝ) ^ 2 * Lam_B := by
      calc ∑ i : Fin n, ∑ j : Fin n, ‖B_h i j‖
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, Lam_B := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ (HolderSpace.norm_const_le (B i j)).trans (hB_entry i j)
        _ = (n : ℝ) ^ 2 * Lam_B := by simp [sq, mul_assoc]
    have hNorm : ‖euclideanParabolicOperatorL (ht := zero_lt_one) hα1.le B_h 0 0‖ ≤ C_opB := by
      rw [euclideanParabolicOperatorL_def]
      have h := norm_parabolicOperatorL_le (ht := zero_lt_one) hα1.le
        (A := euclideanSecondOrderCoeff B_h)
        (B := euclideanFirstOrderCoeff (0 : Fin n → HolderSpace α _ ℝ))
        (C := euclideanZerothOrderCoeff (0 : HolderSpace α _ ℝ))
      have hA := (norm_euclideanSecondOrderCoeff_le B_h).trans hBsum
      have hB := norm_euclideanFirstOrderCoeff_le
        (0 : Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
      have hC := norm_euclideanZerothOrderCoeff_le
        (0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero] at hB hC
      dsimp only [C_opB]
      linarith
    exact (euclideanParabolicOperatorL hα1.le B_h 0 0).le_of_opNorm_le hNorm W_glob
  have hh_norm : ‖h‖ ≤ (1 + C_opB * C₁) * ‖f_B‖ := by
    calc ‖h‖ ≤ ‖f_B‖ + ‖euclideanParabolicOperatorL hα1.le B_h 0 0 W_glob‖ := norm_sub_le _ _
      _ ≤ ‖f_B‖ + C_opB * (C₁ * ‖f_B‖) := add_le_add_right
          (hLB_norm.trans (mul_le_mul_of_nonneg_left hWglob_norm (by positivity))) _
      _ = (1 + C_opB * C₁) * ‖f_B‖ := by ring
  obtain ⟨h_odd, hodd_pos, hodd_symm, hodd_norm⟩ :=
    exists_oddReflect_holderSpace_unit hn hα h hh_bdy
  have hB_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam_B * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ B_h i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    rw [show (Matrix.of fun i j ↦ B_h i j p) = B by (first | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro i; ext j) | (ext i : 1; (first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro j; try ext) | ext i j); simp [B_h]]; exact (hB_ellip ξ).1
  obtain ⟨Z, hZ_init, hZ_pde, hZ_bd⟩ :=
    hpar zero_lt_one le_rfl B (fun ξ => (hB_ellip ξ).1) (fun ξ => (hB_ellip ξ).2) h_odd
  have hZ_norm : ‖Z‖ ≤ C₂ * ‖f_B‖ := by
    refine le_trans hZ_bd ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hodd_norm (mul_le_mul_of_nonneg_left hh_norm (by norm_num))) hCpar_pos.le) ?_
    exact le_of_eq (by dsimp only [C₂]; ring)
  obtain ⟨Z_refl, hZrefl_def⟩ :
      ∃ Z_refl : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
        Z_refl = -(compSpatialL α ℝ zero_lt_one (hsReflLastCLM hn) Z) :=
    ⟨_, rfl⟩
  have hZ_refl_eq : Z_refl = Z := by
    refine eq_of_euclideanParabolicOperatorL_eq hα1.le (b := 0) (c := 0)
      (fun p ξ ↦ (by positivity : 0 ≤ lam_B * ‖ξ‖ ^ 2).trans (hB_low p ξ)) ?_ ?_
    · rw [hZ_pde]; (first | ext p | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro p; try ext))
      obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
      rw [euclideanParabolicOperatorL_apply]
      simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, hZrefl_def, map_neg, HolderSpace.neg_apply,
        timeDerivL_compSpatialL, spatialSecondFDerivL_compSpatialL, slabSpaceMap_slabMk,
        _root_.neg_apply, ContinuousLinearMap.bilinearComp_apply, hsReflLastCLM_apply]
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
          B i j * -(spatialSecondFDerivL Z (slabMk (hsReflLast hn y) t)
            (hsReflLast hn (EuclideanSpace.single i 1))
            (hsReflLast hn (EuclideanSpace.single j 1))) =
          -(∑ i : Fin n, ∑ j : Fin n,
            B i j * spatialSecondFDerivL Z (slabMk (hsReflLast hn y) t)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsReflLast_single hn i, hsReflLast_single hn j]
        by_cases hi : i = lastIdx hn <;> by_cases hj : j = lastIdx hn
        · simp [hi, hj]
        · simp [hi, hj, hB_off_l j hj]
        · simp [hi, hj, hB_off_r i hi]
        · simp [hi, hj]
      rw [hsum]
      have hZ_pde := congrArg (fun u ↦ u (slabMk (hsReflLast hn y) t)) hZ_pde
      rw [euclideanParabolicOperatorL_apply] at hZ_pde
      simp only [B_h, HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at hZ_pde
      have hodd_neg : -h_odd (slabMk (hsReflLast hn y) t) = h_odd (slabMk y t) := by
        rw [hodd_symm y t, neg_neg]
      linarith
    · intro x
      simp only [hZrefl_def, ParabolicC2HolderSpace.neg_apply, compSpatialL_apply,
        slabSpaceMap_slabMk, hsReflLastCLM_apply, hZ_init, neg_zero]
  have hZ_bdy : ∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) 1, Z (slabMk y t) = 0 := fun y hy t ↦ by
    have h1 := congrArg (fun u ↦ u (slabMk y t)) hZ_refl_eq
    simp only [hZrefl_def, ParabolicC2HolderSpace.neg_apply, compSpatialL_apply,
      slabSpaceMap_slabMk, hsReflLastCLM_apply, hsReflLast_of_last_zero hn hy] at h1
    linarith
  obtain ⟨v₁, hv1_def⟩ : ∃ v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one,
      v₁ = W_glob + Z :=
    ⟨_, rfl⟩
  refine ⟨v₁, fun y ↦ ?_, fun y hy t ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · simp only [hv1_def, ParabolicC2HolderSpace.add_apply, hWglob_init y, hZ_init y, add_zero]
  · simp only [hv1_def, ParabolicC2HolderSpace.add_apply, hWglob_bdy y hy t, hZ_bdy y hy t,
      add_zero]
  · have hv1_pde : timeDerivL v₁ (slabMk y t) -
        ∑ p : Fin n, ∑ q : Fin n,
          B p q * spatialSecondFDerivL v₁ (slabMk y t)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        euclideanParabolicOperatorL hα1.le B_h 0 0 v₁ (slabMk y t) := by
      rw [euclideanParabolicOperatorL_apply]; simp [B_h]
    rw [hv1_pde, hv1_def, map_add, HolderSpace.add_apply, hZ_pde, hodd_pos y hy t]
    dsimp only [h]; rw [HolderSpace.sub_apply, add_sub_cancel]
  · have htri : ‖v₁‖ ≤ ‖W_glob‖ + ‖Z‖ := by
      rw [hv1_def, ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq W_glob,
        ParabolicC2HolderSpace.norm_eq Z, map_add, map_add, map_add, map_add]
      have h1 := norm_add_le (valueL W_glob) (valueL Z)
      have h2 := norm_add_le (spatialFDerivL W_glob) (spatialFDerivL Z)
      have h3 := norm_add_le (spatialSecondFDerivL W_glob) (spatialSecondFDerivL Z)
      have h4 := norm_add_le (timeDerivL W_glob) (timeDerivL Z)
      linarith
    have hsum_le : ‖W_glob‖ + ‖Z‖ ≤ (C₁ + C₂) * ‖f_B‖ := by linarith
    exact htri.trans hsum_le
private lemma hs_pullback_shear {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {K_S : ℝ} (hKS_ge1 : 1 ≤ K_S) (S : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hSi : ‖S.symm.toContinuousLinearMap‖ ≤ K_S)
    (v₁ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one) :
    ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ y (t : Icc (0 : ℝ) τ),
        w (slabMk y t) = v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))) ∧
      (∀ y (t : Icc (0 : ℝ) τ),
        timeDerivL w (slabMk y t) =
          timeDerivL v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))) ∧
      (∀ y (t : Icc (0 : ℝ) τ) p q,
        spatialSecondFDerivL w (slabMk y t) (S (EuclideanSpace.single p 1))
            (S (EuclideanSpace.single q 1)) =
          spatialSecondFDerivL v₁ (slabMk (S.symm y) (inclusion (Icc_subset_Icc le_rfl hτ1) t))
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) ∧
      ‖w‖ ≤ K_S ^ 2 * K_S ^ (α : ℝ) * ‖v₁‖ := by
  refine ⟨compSpatialL α ℝ hτ S.symm.toContinuousLinearMap (restrictL le_rfl hτ1 hτ v₁),
    fun y t ↦ ?_, fun y t ↦ ?_, fun y t p q ↦ ?_, ?_⟩
  · rw [compSpatialL_apply, slabSpaceMap_slabMk, restrictL_apply, inclusion_slabMk]
    rfl
  · rw [timeDerivL_compSpatialL, slabSpaceMap_slabMk, timeDerivL_restrictL, inclusion_slabMk]
    rfl
  · rw [spatialSecondFDerivL_compSpatialL, slabSpaceMap_slabMk,
      ContinuousLinearMap.bilinearComp_apply]
    change spatialSecondFDerivL (restrictL le_rfl hτ1 hτ v₁)
        (slabMk (S.symm y) t) (S.symm (S (EuclideanSpace.single p 1)))
        (S.symm (S (EuclideanSpace.single q 1))) = _
    rw [S.symm_apply_apply, S.symm_apply_apply, spatialSecondFDerivL_restrictL, inclusion_slabMk]
  · let r : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ := restrictL le_rfl hτ1 hτ v₁
    have h1 := (compSpatialL α ℝ hτ S.symm.toContinuousLinearMap).le_of_opNorm_le
        (norm_compSpatialL_le_of_norm_le α ℝ hτ hKS_ge1 hSi) r
    have h2 := norm_restrictL_apply_le (ha := le_rfl) (hb := hτ1) (hab' := hτ) v₁
    simp only [ParabolicC2HolderSpace.norm_eq] at h1 h2 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
theorem exists_halfSpace_dirichlet_const (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hsolve : FrozenCauchySolver n α hα1.le)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_hs > 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix lam Lam A →
      ∀ (f : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ y, w (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
            timeDerivL w (slabMk y t) -
              ∑ i, ∑ j, A i j *
                spatialSecondFDerivL w (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              f (slabMk y t)) ∧
          ‖w‖ ≤ C_hs * ‖f‖ := by
  have hLam_pos : 0 < Lam := hlam.trans_le hLam
  let K_S : ℝ := 1 + (n : ℝ) * (Lam / lam)
  have hKS_ge1 : 1 ≤ K_S := by
    dsimp only [K_S]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (Lam / lam) by positivity]
  have hKS_pos : 0 < K_S := by linarith
  let lam_B : ℝ := lam / K_S ^ 2
  let Lam_B : ℝ := Lam * K_S ^ 2
  obtain ⟨C_unit, hCunit_pos, hunit⟩ := halfSpace_dirichlet_unit_blockDiag hn hα hα1 hsolve hlam
    (by positivity : 0 < lam_B) (by positivity : 0 ≤ Lam_B)
  refine ⟨K_S ^ 2 * K_S ^ (α : ℝ) * (C_unit * K_S ^ (α : ℝ)), by positivity, ?_⟩
  intro τ hτ hτ1 A hA f hf0
  obtain ⟨c, hc_last, B, hc_bd, hB_off_r, hB_off_l, hBll_ge, hB_ellip, hB_entry, hB_trace⟩ :=
    exists_hsShear_block_diag hn hlam hLam hA
  let S := hsShearEquiv hn c hc_last
  have hS_opnorm : ‖S.toContinuousLinearMap‖ ≤ K_S :=
    ContinuousLinearMap.opNorm_le_bound _ hKS_pos.le fun y ↦
      (hsShearEquiv_norm_le hn hc_last hc_bd y).1
  have hSi_opnorm : ‖S.symm.toContinuousLinearMap‖ ≤ K_S :=
    ContinuousLinearMap.opNorm_le_bound _ hKS_pos.le fun x ↦
      (hsShearEquiv_norm_le hn hc_last hc_bd x).2
  let f_clamped : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    HolderSpace.compLipschitzL (clampSlab hτ) (lipschitzWith_clampSlab hτ) f
  have hf_clamped_norm : ‖f_clamped‖ ≤ ‖f‖ :=
    ((HolderSpace.compLipschitzL (clampSlab hτ) (lipschitzWith_clampSlab hτ)).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one (lipschitzWith_clampSlab hτ)) f).trans_eq (one_mul _)
  let f_B : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ :=
    HolderSpace.compLipschitzL (slabSpaceMap S.toContinuousLinearMap)
      (lipschitzWith_slabSpaceMap S.toContinuousLinearMap.lipschitz) f_clamped
  have hfB_apply : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) 1),
      f_B (slabMk y t) = f (slabMk (S y) (projIcc 0 τ hτ.le t.1)) := fun y t ↦ by
    dsimp only [f_B, f_clamped]
    rw [HolderSpace.compLipschitzL_apply, slabSpaceMap_slabMk, HolderSpace.compLipschitzL_apply]
    rw [clampSlab, space_slabMk, time_slabMk]; rfl
  have hfB_norm : ‖f_B‖ ≤ K_S ^ (α : ℝ) * ‖f‖ := by
    have hL := HolderSpace.norm_compLipschitzL_le (α := α) (Y := ℝ)
      (lipschitzWith_slabSpaceMap (a := (0 : ℝ)) (b := 1) S.toContinuousLinearMap.lipschitz)
    have hMα : max (1 : ℝ) (((max ‖S.toContinuousLinearMap‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) ≤
        K_S ^ (α : ℝ) :=
      max_le (Real.one_le_rpow hKS_ge1 (NNReal.coe_nonneg α)) (Real.rpow_le_rpow (by positivity)
        (by simpa using max_le hS_opnorm hKS_ge1) (NNReal.coe_nonneg α))
    calc ‖f_B‖ ≤ max (1 : ℝ) (((max ‖S.toContinuousLinearMap‖₊ 1 : ℝ≥0) : ℝ) ^ (α : ℝ)) *
            ‖f_clamped‖ :=
          (HolderSpace.compLipschitzL _ _).le_of_opNorm_le hL f_clamped
      _ ≤ K_S ^ (α : ℝ) * ‖f‖ :=
          mul_le_mul hMα hf_clamped_norm (norm_nonneg _) (Real.rpow_nonneg hKS_pos.le _)
  have hfB_init : ∀ y, y (lastIdx hn) = 0 →
      f_B (slabMk y ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := fun y hy ↦ by
    rw [hfB_apply, show projIcc (0 : ℝ) τ hτ.le (0 : ℝ) = ⟨0, left_mem_Icc.mpr hτ.le⟩ by
      ext; simp]
    exact hf0 (S y) (by rw [hsShearEquiv_last, hy])
  obtain ⟨v₁, hv1_init, hv1_bdy, hv1_pde, hv1_norm⟩ :=
    hunit B hB_off_r hB_off_l hBll_ge hB_ellip hB_entry f_B hfB_init
  obtain ⟨w, hw_val, hw_dt, hw_d2, hw_norm⟩ := hs_pullback_shear hτ hτ1 hKS_ge1 S hSi_opnorm v₁
  refine ⟨w, fun y ↦ ?_, fun y hy t ↦ ?_, fun y hy t ↦ ?_, ?_⟩
  · rw [hw_val y ⟨0, left_mem_Icc.mpr hτ.le⟩]
    exact hv1_init (S.symm y)
  · exact (hw_val y t).trans (hv1_bdy (S.symm y) (by rw [hsShearEquiv_symm_last, hy]) _)
  · let x : EuclideanSpace ℝ (Fin n) := S.symm y
    have hx_nn : 0 ≤ x (lastIdx hn) := by dsimp only [x]; rwa [hsShearEquiv_symm_last]
    let t' : Icc (0 : ℝ) 1 := inclusion (Icc_subset_Icc le_rfl hτ1) t
    have hD2w_symm : ∀ u₁ u₂,
        spatialSecondFDerivL w (slabMk y t) u₁ u₂ = spatialSecondFDerivL w (slabMk y t) u₂ u₁ :=
      fun u₁ u₂ ↦ by
        simpa [w.fderiv_fderiv_eq t y] using
          ((w.contDiff_spatialSlice t).contDiffAt (x := y)).isSymmSndFDerivAt (by simp) u₁ u₂
    have htrace : ∑ i : Fin n, ∑ j : Fin n,
        A i j * spatialSecondFDerivL w (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ p : Fin n, ∑ q : Fin n,
          B p q * spatialSecondFDerivL v₁ (slabMk x t')
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      rw [← hB_trace (spatialSecondFDerivL w (slabMk y t)) hD2w_symm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hw_d2 y t p q]
    rw [hw_dt y t, htrace, hv1_pde x hx_nn t', hfB_apply x t', S.apply_symm_apply y,
      show projIcc (0 : ℝ) τ hτ.le t'.1 = t by
        exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem hτ.le t.2))]
  · refine le_trans hw_norm ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hv1_norm (mul_le_mul_of_nonneg_left hfB_norm hCunit_pos.le)) (by positivity)) ?_
    exact le_of_eq (by ring)
end HalfSpaceDirichletSolver
section SmallTimeInterpolation
end SmallTimeInterpolation
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofHalfspacedirichlet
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
theorem exists_c2_of_plain_jets {τ M : ℝ} (hτ : 0 < τ) {v θ : E × ℝ → F}
    {g : E × ℝ → E →L[ℝ] F} {h : E × ℝ → E →L[ℝ] E →L[ℝ] F}
    (hv : PlainB τ M v) (hg : PlainB τ M g) (hh : PlainB τ M h) (hθ : PlainB τ M θ)
    (hd : ∀ x, ∀ t ∈ Icc 0 τ, HasFDerivAt (fun y => v (y, t)) (g (x, t)) x ∧
        HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
        HasDerivWithinAt (fun s => v (x, s)) (θ (x, t)) (Icc 0 τ) t) :
    ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hτ,
      (∀ x (t : Icc (0 : ℝ) τ), w (slabMk x t) = v (x, t) ∧
        timeDerivL w (slabMk x t) = θ (x, t) ∧ spatialFDerivL w (slabMk x t) = g (x, t) ∧
        spatialSecondFDerivL w (slabMk x t) = h (x, t)) ∧ ‖w‖ ≤ 8 * M := by
  obtain ⟨v', hv', nv⟩ := exists_holderSpace_of_plainB hτ hv
  obtain ⟨g', hg', ng⟩ := exists_holderSpace_of_plainB hτ hg
  obtain ⟨h', hh', nh⟩ := exists_holderSpace_of_plainB hτ hh
  obtain ⟨θ', hθ', nθ⟩ := exists_holderSpace_of_plainB hτ hθ
  have hx : ∀ (t : Icc (0 : ℝ) τ) x, HasFDerivAt
      (fun y ↦ v'.toBoundedContinuousFunction (slabMk y t))
      (g'.toBoundedContinuousFunction (slabMk x t)) x := fun t x => by
    simpa only [HolderSpace.toBoundedContinuousFunction_apply, hv', hg'] using (hd x t t.2).1
  have hxx : ∀ (t : Icc (0 : ℝ) τ) x, HasFDerivAt
      (fun y ↦ g'.toBoundedContinuousFunction (slabMk y t)) (h' (slabMk x t)) x := fun t x => by
    simpa only [HolderSpace.toBoundedContinuousFunction_apply, hg', hh'] using (hd x t t.2).2.1
  have ht : ∀ x (t : Icc (0 : ℝ) τ), HasDerivWithinAt
      (timeExtension hτ.le v'.toBoundedContinuousFunction x) (θ' (slabMk x t)) (Icc 0 τ) t := by
    intro x t
    have H := (hd x t t.2).2.2
    rw [← hθ' x t] at H
    refine H.congr (fun s hs => ?_) ?_
    · rw [timeExtension_def]
      simp only [projIcc_of_mem hτ.le hs, HolderSpace.toBoundedContinuousFunction_apply]
      exact hv' x ⟨s, hs⟩
    · rw [timeExtension_of_mem, HolderSpace.toBoundedContinuousFunction_apply]
      exact hv' x t
  refine ⟨ParabolicC2HolderSpace.mk (hab := hτ) _ _ h' θ' hx hxx ht,
    fun x t => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mk_apply, HolderSpace.toBoundedContinuousFunction_apply]
    exact hv' x t
  · rw [timeDerivL_mk]
    exact hθ' x t
  · rw [spatialFDerivL_mk, HolderSpace.toBoundedContinuousFunction_apply]
    exact hg' x t
  · rw [spatialSecondFDerivL_mk]
    exact hh' x t
  · rw [norm_eq, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk, timeDerivL_mk]
    linarith [v'.norm_toBoundedContinuousFunction_le, g'.norm_toBoundedContinuousFunction_le]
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
theorem bundledSol_of_plain {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {τ C : ℝ}
    (hτ : 0 < τ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (H : ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) M, PlainB τ M f →
      (∀ x ∈ frontier W, f (x, 0) = 0) → PlainSol W q τ f (C * M))
    (f' : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hf0 : ∀ x ∈ frontier W, f' (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    BundledSol W q hτ f' (8 * C * ‖f'‖) := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  obtain ⟨v, θ, g, h, bv, bg, bh, bθ, hd⟩ := H _ _ (plainB_of_holderSpace hτ f')
    (fun x hx => (timeExtension_of_mem hτ.le f' x ⟨0, h0⟩).trans (hf0 x hx))
  obtain ⟨w, hid, nw⟩ := exists_c2_of_plain_jets hτ bv bg bh bθ
    (fun x t ht => ⟨((hd x).2 t ht).2.1, ((hd x).2 t ht).2.2.1, ((hd x).2 t ht).2.2.2.1⟩)
  refine ⟨w, fun x => ((hid x ⟨0, h0⟩).1).trans (hd x).1,
    fun x hx t => ((hid x t).1).trans (((hd x).2 t t.2).1 hx), fun x hx t => ?_,
    nw.trans (le_of_eq (by ring))⟩
  obtain ⟨e1, e2, e3, e4⟩ := hid x t
  rw [e1, e2, e3, e4, ((hd x).2 t t.2).2.2.2.2 hx]
  exact timeExtension_of_mem hτ.le f' x t
theorem toQuadraticForm'_eq_sum' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    M.toQuadraticForm' ξ = ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring
theorem sum_symm_part {n : ℕ} (A D : Fin n → Fin n → ℝ) (hD : ∀ i j, D i j = D j i) :
    ∑ i, ∑ j, (A i j + A j i) / 2 * D i j = ∑ i, ∑ j, A i j * D i j := by
  have h2 : ∑ i, ∑ j, A j i * D i j = ∑ i, ∑ j, A i j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hD]
  have h3 : ∑ i, ∑ j, (A i j + A j i) / 2 * D i j =
      (∑ i, ∑ j, A i j * D i j + ∑ i, ∑ j, A j i * D i j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h2]
  ring
theorem frozenCauchySolver_of_plain {n : ℕ} (hn : 0 < n)
    (H : ∀ l L, 0 < l → l ≤ L → PlainG (univ : Set (EuclideanSpace ℝ (Fin n))) l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0))) :
    TauCeti.PDE.FrozenCauchySolver n (1 / 2 : ℝ≥0) (by norm_num) := by
  intro lam Lam hlam
  by_cases hle : lam ≤ Lam
  · obtain ⟨C, hC, H'⟩ := H lam Lam hlam hle
    refine ⟨8 * C, by positivity, fun {τ} hτ hτ1 A hlo hup f' => ?_⟩
    have hquad (ξ : EuclideanSpace ℝ (Fin n)) :
        ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j = A.toQuadraticForm' ξ := by
      rw [toQuadraticForm'_eq_sum']
      simp only [mul_assoc]
      exact sum_symm_part A (fun i j => ξ i * ξ j) (fun i j => mul_comm _ _)
    let A' : Fin n → Fin n → ℝ := fun i j => (A i j + A j i) / 2
    let q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
      fun _ => (A', 0, 0)
    have hq𝒜 : ∃ B, ∀ z, q z = (B, 0, 0) := ⟨A', fun _ => rfl⟩
    have hell : ∀ x ∈ closure (univ : Set (EuclideanSpace ℝ (Fin n))), ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
            ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := by
      intro x _ t _
      refine ⟨fun i j => ?_, fun ξ => ?_⟩
      · change (A i j + A j i) / 2 = (A j i + A i j) / 2
        ring
      · change lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j ∧
          ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2
        rw [hquad]
        exact ⟨hlo ξ, hup ξ⟩
    have HP := H' q hq𝒜 hell τ hτ hτ1
    obtain ⟨w, hw0, -, hwP, nw⟩ := bundledSol_of_plain hτ q HP f'
      (fun x hx => absurd hx (by simp))
    refine ⟨w, hw0, ?_, nw⟩
    apply HolderSpace.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hsymm : ∀ u₁ u₂, spatialSecondFDerivL w (slabMk x t) u₁ u₂ =
        spatialSecondFDerivL w (slabMk x t) u₂ u₁ := fun u₁ u₂ => by
      simpa [w.fderiv_fderiv_eq t x] using
        ((w.contDiff_spatialSlice t).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u₁ u₂
    have h2 := sum_symm_part A (fun i j => spatialSecondFDerivL w (slabMk x t)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fun i j => hsymm _ _)
    have h3 : timeDerivL w (slabMk x t) - (∑ i, ∑ j, (A i j + A j i) / 2 *
        spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i : Fin n, (0 : ℝ) * spatialFDerivL w (slabMk x t) (EuclideanSpace.single i 1) +
        0 * w (slabMk x t)) = f' (slabMk x t) := hwP x (by simp) t
    rw [h2] at h3
    rw [euclideanParabolicOperatorL_apply, ← h3]
    simp [HolderSpace.const_apply, HolderSpace.zero_apply]
  · refine ⟨1, one_pos, fun {τ} hτ hτ1 A hlo hup f' => absurd ?_ hle⟩
    have h1 := hlo (EuclideanSpace.single ⟨0, hn⟩ 1)
    have h2 := hup (EuclideanSpace.single ⟨0, hn⟩ 1)
    simp only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] at h1 h2
    exact h1.trans h2
open TauCeti.PDE
theorem halfSpace_closure_frontier {n : ℕ} (k : Fin n) :
    closure {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = {y | 0 ≤ y k} ∧
    frontier {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = {y | y k = 0} := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have ho : IsOpenMap p := p.isOpenMap (fun r => ⟨EuclideanSpace.single k r, by simp [p]⟩)
  have e : {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = p ⁻¹' Ioi 0 := by
    (first | ext y | ((first | apply HolderSpace.ext | apply ParabolicC2HolderSpace.ext | apply CkHolderSpace.ext); intro y; try ext))
    simp [p]
  rw [e, ← ho.preimage_closure_eq_closure_preimage p.continuous,
    ← ho.preimage_frontier_eq_frontier_preimage p.continuous, closure_Ioi, frontier_Ioi]
  constructor <;> (ext y; simp [p])
theorem half_plain {n : ℕ} (hn : 0 < n)
    (HF : ∀ l L, 0 < l → l ≤ L → PlainG (univ : Set (EuclideanSpace ℝ (Fin n))) l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0)))
    (l L : ℝ) (hl : 0 < l) (hL : l ≤ L) (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    PlainG {y : EuclideanSpace ℝ (Fin n) | 0 < y k} l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0)) := by
  obtain ⟨hcl, hfr⟩ := halfSpace_closure_frontier k
  have hk' : lastIdx hn = k := Fin.ext (by rw [lastIdx_val]; omega)
  obtain ⟨C, hC, H⟩ := exists_halfSpace_dirichlet_const hn (α := 1 / 2)
    (by norm_num) (by norm_num) (frozenCauchySolver_of_plain hn HF) hl hL
  refine ⟨48 * C, by positivity, ?_⟩
  rintro q ⟨A, hq⟩ hell τ hτ hτ1 f M hf hf0
  have hA0 := hell 0 (by rw [hcl]; simp) 0 ⟨le_rfl, zero_le_one⟩
  simp only [hq] at hA0
  have hA : IsUniformlyParabolicMatrix l L (A : Matrix (Fin n) (Fin n) ℝ) :=
    isUniformlyParabolicMatrix_iff.mpr
      ⟨hl, hL, Matrix.IsSymm.ext fun i j => hA0.1 j i, hA0.2⟩
  refine plainSol_of_bundled hτ hC.le q f hf hf0 (fun f' hf'0 => ?_)
  obtain ⟨w, hw0, hwl, hwP, nw⟩ := H hτ hτ1 A hA f'
    (fun y hy => hf'0 y (by rw [hfr]; rw [hk'] at hy; exact hy))
  refine ⟨w, hw0, fun x hx t => hwl x (by rw [hfr] at hx; rw [hk']; exact hx) t,
    fun x hx t => ?_, nw⟩
  rw [← hwP x (by rw [hcl] at hx; rw [hk']; exact hx) t]
  simp [hq]
end OMA.Mo455308
end ImportedMo455308R2Bridge
section ImportedH2Leaf
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Mo455308
open OMA.S_mo_455308
theorem h2_leaf : OMA.R_mo_455308_R2_H1_R1.H2 := by
  intro n hn B hB G hG HF l L hl hL k hk
  have hB' : ∀ {F : Type} [NormedAddCommGroup F] (τ M : ℝ)
      (f : EuclideanSpace ℝ (Fin n) × ℝ → F), B τ M f ↔ PlainB τ M f := fun τ M f => hB _ τ M f
  have hG' : ∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ PlainG W l L δ 𝒜 := fun W l L δ 𝒜 =>
    (hG W l L δ 𝒜).trans (by simp only [hB']; exact Iff.rfl)
  exact (hG' _ _ _ _ _).mpr (half_plain hn
    (fun l L hl hL => (hG' _ _ _ _ _).mp (HF l L hl hL)) l L hl hL k hk)
end OMA.Mo455308
end ImportedH2Leaf
theorem OMA.solution : OMA.R_mo_455308_R2_H1_R1.H2 := OMA.Mo455308.h2_leaf
