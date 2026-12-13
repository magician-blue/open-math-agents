import OMAReductions.R_mo_455308_R2_H1_R1
-- Step R2.H1.R1.H3 of mo-455308: the parametrix on a smooth bounded domain, from the two constant-coefficient model problems
-- Credit: @magician-blue
-- Sources of ported code: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/{Analysis/PDE/Parabolic/SpaceTime/Basic,Topology/MetricSpace/Holder,Analysis/Holder/Interpolation,Analysis/Holder/Basic,Analysis/Holder/Normed,Analysis/PDE/Parabolic/SpaceTime/Holder,Analysis/Calculus/ContDiff/ClosedInterval,Analysis/Calculus/UniformLimitsDeriv,Analysis/PDE/Parabolic/SpaceTime/Calculus,Analysis/PDE/Parabolic/Holder/Two,Analysis/PDE/Parabolic/SpaceTime/Interpolation,Analysis/PDE/Parabolic/Holder/Interpolation,Analysis/PDE/Parabolic/Holder/Trace,Analysis/Normed/Operator/Holder,Analysis/Holder/Bilinear,Analysis/PDE/Parabolic/Holder/Bilinear,LinearAlgebra/Matrix/ToQuadraticForm,Analysis/PDE/Parabolic/Holder/Operator,Analysis/Calculus/BumpFunction/LatticePartition}.lean https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/{NonlinearParabolicRegularity/SmoothDomain,NonlinearParabolicRegularity/ParabolicContinuationProof/SlabExtension,ParabolicEllipticSchauder/CauchyProblem/FrozenSolver,NonlinearParabolicRegularity/BoundaryCharts,NonlinearParabolicRegularity/ParabolicMollifier,NonlinearParabolicRegularity/ParabolicContinuationProof/HalfSpaceDirichlet,NonlinearParabolicRegularity/ParabolicContinuationProof/SpatialLiftHelpers,NonlinearParabolicRegularity/ParabolicContinuationProof/SmoothPullback,NonlinearParabolicRegularity/ParabolicContinuationProof/DomainAtlas,NonlinearParabolicRegularity/ParabolicContinuationProof/DomainParametrix,PDE/ParabolicParametrix/DomainLinearPieces,NonlinearParabolicRegularity/ParabolicContinuationProof/DomainDirichletSolver}.lean
open _root_ renaming Nat → O
open _root_ renaming Real → o
open OMA.S_mo_455308 renaming Point → Q9,ScalarField → Ra,SmoothBoundary → Rc
noncomputable section
namespace OMA.Cf
end OMA.Cf
noncomputable section
section K7
open Set Filter
open scoped ContDiff Topology Matrix Pointwise
namespace OMA.Cf
open OMA.S_mo_455308
variable {n : ℕ}
lemma Ji {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q9 n → E} {s : Set (Q9 n)} {x : Q9 n}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ g : Q9 n → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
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
lemma I5 {U : Set (Q9 n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hB : Rc U) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let V := e ⁻¹' U
    IsOpen V ∧ Bornology.IsBounded V ∧ ∀ x ∈ frontier V,
      ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen W ∧ x ∈ W ∧ ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
        W ∩ V = W ∩ {y | ρ y < 0} := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  change IsOpen (e ⁻¹' U) ∧ Bornology.IsBounded (e ⁻¹' U) ∧ _
  refine ⟨hU.preimage e.continuous, ?_, ?_⟩
  · apply ((hUb.isCompact_closure.image e.symm.continuous).isBounded).subset
    exact fun y hy => ⟨e y, subset_closure hy, e.symm_apply_apply y⟩
  intro x hx
  have hx' : e x ∈ frontier U := by
    change x ∈ frontier (e.toHomeomorph ⁻¹' U) at hx
    rw [← e.toHomeomorph.preimage_frontier] at hx
    exact hx
  obtain ⟨O, f, hO, hxO, hf, hf₀, hdf, hside⟩ := hB (e x) hx'
  obtain ⟨g, hg, heg⟩ := Ji hf hO hxO
  have hn : {y | g y = f y} ∩ O ∈ 𝓝 (e x) := inter_mem heg (hO.mem_nhds hxO)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp hn
  refine ⟨e ⁻¹' W, g ∘ e, hW.preimage e.continuous, hxW, hg.comp e.contDiff,
    heg.eq_of_nhds.trans hf₀, ?_, ?_⟩
  · intro hgrad
    have hzero := toDual_gradient (f := g ∘ e) (x := x)
    rw [hgrad, map_zero, e.comp_right_fderiv, heg.fderiv_eq] at hzero
    apply hdf
    exact ContinuousLinearMap.ext fun w => by
      have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (e.symm w)) hzero
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        zero_apply, e.apply_symm_apply] using h.symm
  · (first | ext y | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro y; try ext))
    have heq : ∀ hy : e y ∈ W, (e y ∈ U ↔ g (e y) < 0) := by
      intro hy
      have hy' := hWsub hy
      rw [show g (e y) = f (e y) from hy'.1]
      exact hside (e y) hy'.2
    exact and_congr_right heq
namespace N2
end N2
structure Gj (n : ℕ) where
  value : Ra n
  gradient : Q9 n × ℝ → Q9 n →L[ℝ] ℝ
  hessian : Q9 n × ℝ → Q9 n →L[ℝ] Q9 n →L[ℝ] ℝ
  time : Ra n
namespace Gj
variable {U : Set (Q9 n)} {a b c : ℝ}
end Gj
namespace Gj
variable {U : Set (Q9 n)} {a b : ℝ}
end Gj
section
open Function
open scoped NNReal
section
variable {E : Type*} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]
end
end
namespace N3
variable {S : Set (Q9 n)} {I : Set ℝ} {k : ℕ} {f g : Ra n}
end N3
namespace Gj
variable {U : Set (Q9 n)} {a b : ℝ} {u : Gj n}
variable {I : Set ℝ} {k : ℕ}
end Gj
section
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
end
section
open MeasureTheory
end
section
open Function ContinuousLinearMap
section Pu
variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
end Pu
section Nk
variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
end Nk
section Nl
open ContinuousLinearMap
end Nl
end
section Mp
variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
end Mp
open ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace ContDiff Topology
noncomputable section Transposition
variable {V X : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
end Transposition
noncomputable section Ow
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end Ow
open MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section Pr
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
end Pr
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff
noncomputable section O9
variable {Z E : Type*} [MeasurableSpace Z] (μ : Measure Z)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end O9
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Qd
variable {n : ℕ}
end Qd
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section P3
variable {n : ℕ}
end P3
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Ng
variable {n : ℕ}
end Ng
end OMA.Cf
noncomputable section
namespace H6
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end H6
end
noncomputable section
namespace H6
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end H6
end
namespace OMA.Cf
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff ENNReal
noncomputable section Lj
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
end Lj
end OMA.Cf
namespace OMA.Cf
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
end OMA.Cf
namespace OMA.Cf
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ContDiff
end OMA.Cf
namespace OMA.Cf
open OMA.S_mo_455308 Matrix
open scoped InnerProductSpace Matrix
noncomputable section Nf
variable {n : ℕ}
end Nf
end OMA.Cf
namespace OMA.Cf
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Pp
variable {n : ℕ}
end Pp
end OMA.Cf
namespace OMA.Cf
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology ENNReal Distributions
noncomputable section Po
variable {n : ℕ}
end Po
end OMA.Cf
namespace OMA.Cf
open Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section Mw
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end Mw
end OMA.Cf
namespace OMA.Cf
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section Qm
variable {n : ℕ}
end Qm
end OMA.Cf
namespace OMA.Cf
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section P2
variable {n : ℕ}
end P2
end OMA.Cf
end K7
section Fl
section
noncomputable section
open Set Metric
open scoped NNReal
namespace A2
abbrev K9 : Type := Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)
abbrev Ah (E : Type*) : Type _ := WithLp 1 (E × K9)
namespace Ah
variable {E : Type*}
def E4 (x : E) (t : ℝ) : Ah E :=
  WithLp.toLp 1 (x, Snowflaking.toSnowflaking t)
def space (p : Ah E) : E := p.fst
def time (p : Ah E) : ℝ := p.snd.ofSnowflaking
@[simp]
lemma Q5 (x : E) (t : ℝ) : (E4 x t).space = x := (rfl)
@[simp]
lemma Q6 (x : E) (t : ℝ) : (E4 x t).time = t := (rfl)
@[simp]
lemma Ka (p : Ah E) : E4 p.space p.time = p := (rfl)
lemma ext {p q : Ah E} (hspace : p.space = q.space)
    (htime : p.time = q.time) : p = q := by
  rw [← Ka p, ← Ka q, hspace, htime]
def Ar (a b : ℝ) : Set (Ah E) := time ⁻¹' Icc a b
@[simp]
lemma Lq {a b : ℝ} {p : Ah E} : p ∈ Ar a b ↔ p.time ∈ Icc a b :=
  Iff.rfl
def Af {a b : ℝ} (x : E) (t : Icc a b) : Ar (E := E) a b :=
  ⟨E4 x t, t.2⟩
@[simp]
lemma Ax {a b : ℝ} (x : E) (t : Icc a b) :
    (Af x t : Ah E).space = x :=
  (rfl)
@[simp]
lemma Gh {a b : ℝ} (x : E) (t : Icc a b) :
    (Af x t : Ah E).time = t :=
  (rfl)
def Cg {a b : ℝ} (p : Ar (E := E) a b) : Icc a b :=
  ⟨(p : Ah E).time, p.2⟩
@[simp]
lemma Q7 {a b : ℝ} (p : Ar (E := E) a b) :
    (Cg p : ℝ) = (p : Ah E).time :=
  (rfl)
@[simp]
lemma J5 {a b : ℝ} (x : E) (t : Icc a b) : Cg (Af x t) = t :=
  (rfl)
@[simp]
lemma Be {a b : ℝ} (p : Ar (E := E) a b) :
    Af (p : Ah E).space (Cg p) = p :=
  (rfl)
@[simp]
lemma Qy {a b a' b' : ℝ} (h : Ar (E := E) a' b' ⊆ Ar a b) (x : E)
    (t : Icc a' b') :
    inclusion h (Af x t) = Af x ⟨t, by simpa using h (Af x t).2⟩ :=
  (rfl)
def A0 {E' : Type*} {a b : ℝ} (f : E → E') (p : Ar (E := E) a b) :
    Ar (E := E') a b :=
  Af (f (p : Ah E).space) (Cg p)
@[simp]
lemma Bj {E' : Type*} {a b : ℝ} (f : E → E') (x : E) (t : Icc a b) :
    A0 f (Af x t) = Af (f x) t :=
  (rfl)
@[simp]
lemma Qb {E' : Type*} {a b : ℝ} (f : E → E') (p : Ar (E := E) a b) :
    Cg (A0 f p) = Cg p :=
  (rfl)
@[simp]
lemma Qr {E' : Type*} {a b : ℝ} (f : E → E') (p : Ar (E := E) a b) :
    (A0 f p : Ah E').space = f (p : Ah E).space :=
  (rfl)
@[simp]
lemma Qw {E' : Type*} {a b : ℝ} (f : E → E') (p : Ar (E := E) a b) :
    (A0 f p : Ah E').time = (p : Ah E).time :=
  (rfl)
@[simp]
lemma Q4 {a b : ℝ} : A0 (a := a) (b := b) (id : E → E) = id :=
  (rfl)
@[simp]
lemma Pm {E' E'' : Type*} {a b : ℝ} (f : E' → E'') (g : E → E')
    (p : Ar (E := E) a b) : A0 f (A0 g p) = A0 (f ∘ g) p :=
  (rfl)
section PseudoEMetricSpace
variable [PseudoEMetricSpace E]
lemma Pe (x y : E) (t s : ℝ) :
    edist (E4 x t) (E4 y s) = edist x y + edist t s ^ (1 / 2 : ℝ) := by
  rw [WithLp.prod_edist_eq_add (by simp)]
  simp [E4, Snowflaking.edist_def]
lemma Fv {a b : ℝ} (x y : E) (t s : Icc a b) :
    edist (Af x t) (Af y s) = edist x y + edist t s ^ (1 / 2 : ℝ) :=
  Pe x y t s
lemma Gp {a b : ℝ} (x : E) (t s : Icc a b) (α : ℝ≥0) :
    edist (Af x t) (Af x s) ^ (α : ℝ) = edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
  rw [Fv, edist_self, zero_add, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring
lemma Pf (p q : Ah E) : edist p.space q.space ≤ edist p q :=
  WithLp.edist_fst_le p q
lemma If {a b : ℝ} :
    LipschitzWith 1 fun p : Ar (E := E) a b ↦ (p : Ah E).space :=
  LipschitzWith.of_edist_le fun p q ↦ Pf (p : Ah E) q
lemma B3 {E' : Type*} [PseudoEMetricSpace E'] {a b : ℝ} {K : ℝ≥0}
    {f : E → E'} (hf : LipschitzWith K f) :
    LipschitzWith (max K 1) (A0 (a := a) (b := b) f) := by
  intro p q
  rw [← Be p, ← Be q, Bj,
    Bj, Fv, Fv, mul_add]
  gcongr
  · exact (hf _ _).trans (mul_le_mul_left (by exact_mod_cast le_max_left K 1) _)
  · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast le_max_right K 1)
end PseudoEMetricSpace
section PseudoMetricSpace
variable [PseudoMetricSpace E]
lemma La (x y : E) (t s : ℝ) :
    dist (E4 x t) (E4 y s) = dist x y + √|t - s| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [E4, Real.sqrt_eq_rpow, Real.dist_eq]
lemma dist_eq (p q : Ah E) :
    dist p q = dist p.space q.space + √|p.time - q.time| := by
  simpa using La p.space q.space p.time q.time
lemma Hu (p q : Ah E) : dist p.space q.space ≤ dist p q :=
  WithLp.dist_fst_le p q
@[simp]
lemma N6 (x y : E) (t : ℝ) :
    dist (E4 x t) (E4 y t) = dist x y := by
  simp [La]
@[simp]
lemma Nz (x : E) (t s : ℝ) :
    dist (E4 x t) (E4 x s) = √|t - s| := by
  simp [La]
end PseudoMetricSpace
section TopologicalSpace
variable [TopologicalSpace E]
def Jg : Ah E ≃ₜ E × ℝ :=
  (WithLp.homeomorphProd 1 E K9).trans
    ((Homeomorph.refl E).prodCongr Snowflaking.homeomorph)
@[simp]
lemma P5 (p : Ah E) :
    Jg p = (p.space, p.time) := (rfl)
@[simp]
lemma O6 (z : E × ℝ) :
    Jg.symm z = E4 z.1 z.2 := (rfl)
lemma E7 : Continuous (space : Ah E → E) :=
  WithLp.continuous_fst 1 E K9
lemma Mz : Continuous fun z : E × ℝ => E4 z.1 z.2 :=
  Jg.symm.continuous
lemma Iv {a b : ℝ} :
    Continuous fun z : E × Icc a b => Af (a := a) (b := b) z.1 z.2 :=
  (Mz.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
def L7 {a b : ℝ} (t : Icc a b) : C(E, Ar (E := E) a b) :=
  ⟨fun x => Af x t, Iv.comp (continuous_id.prodMk continuous_const)⟩
@[simp]
lemma Ny {a b : ℝ} (t : Icc a b) (x : E) : L7 t x = Af x t :=
  (rfl)
def Op {a b : ℝ} (x : E) : C(Icc a b, Ar (E := E) a b) :=
  ⟨Af x, Iv.comp (continuous_const.prodMk continuous_id)⟩
@[simp]
lemma O5 {a b : ℝ} (x : E) (t : Icc a b) : Op x t = Af x t :=
  (rfl)
end TopologicalSpace
section Ir
variable [PseudoEMetricSpace E]
end Ir
end Ah
end A2
end
end
end Fl
section Gy
section
open Set Filter Topology
open scoped NNReal ENNReal
lemma ENNReal.M5 {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r)
    (f : ι → ℝ≥0∞) : (⨅ i, f i) ^ r = ⨅ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact (ENNReal.orderIsoRpow r hr).map_iInf f
variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
  {C r : ℝ≥0} {f : X → Y} {s : Set X}
lemma HolderOnWith.Nx {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)
lemma HolderOnWith.Mn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K D δ r : ℝ≥0} {f : X → Y} {s : Set X} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (r : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) :
    HolderOnWith (K + D * δ ^ (-(r : ℝ))) r f s := by
  have hδ' : (0 : ℝ) < δ := hδ
  refine HolderOnWith.Nx fun x hx y hy => ?_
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
lemma HolderOnWith.Lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K D δ β γ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ))
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ D) (hγβ : γ ≤ β) (hδ : 0 < δ) :
    HolderOnWith (K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) γ f s := by
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  refine HolderOnWith.Mn hδ (fun x hx y hy h => ?_) hD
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
namespace A2
end A2
lemma Mj {X : Type*} [MetricSpace X] {r : ℝ≥0} {a C : ℝ≥0∞}
    {x y : X} (hxy : x ≠ y) :
    a ≤ C * edist x y ^ (r : ℝ) ↔ a / edist x y ^ (r : ℝ) ≤ C :=
  (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.2 hxy) (edist_ne_top x y)).ne'
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).symm
lemma Gm {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
    {f : X → Y} {C : ℝ≥0∞} :
    eHolderNorm r f ≤ C ↔ ∀ x y, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ) := by
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rw [Mj hxy]
    exact (le_iInf₂ fun c hc => ENNReal.div_le_of_le_mul (hc x y)).trans h
  · intro h
    rcases eq_or_ne C ∞ with rfl | hC
    · exact le_top
    lift C to ℝ≥0 using hC
    exact HolderWith.eHolderNorm_le h
lemma Hv {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] (r : ℝ≥0)
    (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eHolderNorm r f * edist x y ^ (r : ℝ) :=
  Gm.1 le_rfl x y
lemma MemHolder.M4 {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    eHolderNorm (α * β) (f ∘ g) ≤ eHolderNorm α f * eHolderNorm β g ^ (α : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have : Nonempty {D // HolderWith D β g} := ⟨⟨D, hD⟩⟩
  conv_rhs => rw [eHolderNorm, eHolderNorm, iInf_subtype', iInf_subtype',
    ENNReal.M5 α.coe_nonneg]
  refine ENNReal.le_iInf_mul_iInf ⟨⟨C, hC⟩, ENNReal.coe_ne_top⟩
    ⟨⟨D, hD⟩, ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.coe_ne_top⟩
    fun C D ↦ ?_
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul]
  exact (C.2.comp D.2).eHolderNorm_le
lemma MemHolder.Ms {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    nnHolderNorm (α * β) (f ∘ g) ≤ nnHolderNorm α f * nnHolderNorm β g ^ (α : ℝ) := by
  have hf' : (nnHolderNorm α f : ℝ≥0∞) = eHolderNorm α f :=
    ENNReal.coe_toNNReal hf.eHolderNorm_ne_top
  have hg' : (nnHolderNorm β g : ℝ≥0∞) = eHolderNorm β g :=
    ENNReal.coe_toNNReal hg.eHolderNorm_ne_top
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, hf', hg']
  exact coe_nnHolderNorm_le_eHolderNorm.trans (hf.M4 hg)
lemma nnHolderNorm_smul {X Y 𝕜 : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedRing 𝕜]
    [Module 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  rw [nnHolderNorm, nnHolderNorm, eHolderNorm_smul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
namespace A2
end A2
end
end Gy
section Gi
section
open Set
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace HolderOnWith
lemma Dy {s : Set E} {g : E → F}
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
lemma Ib {s : Set E} {g : E → F} {g' : E → E →L[ℝ] F}
    {H α : ℝ≥0} (hH : HolderOnWith H α g' s) (hg : ∀ y ∈ s, HasFDerivWithinAt g (g' y) s y)
    {x w : E} (hxw : segment ℝ x (x + w) ⊆ s) :
    ‖g' x w‖ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
  have hT := hH.Dy hg hxw
  calc ‖g' x w‖ = ‖(g (x + w) - g x) - (g (x + w) - g x - g' x w)‖ := by abel_nf
    _ ≤ ‖g (x + w) - g x‖ + ‖g (x + w) - g x - g' x w‖ := norm_sub_le _ _
    _ ≤ ‖g (x + w)‖ + ‖g x‖ + H * ‖w‖ ^ (1 + (α : ℝ)) := by
      linarith [norm_sub_le (g (x + w)) (g x)]
end HolderOnWith
namespace HolderWith
lemma I0 {g : E → F} {g' : E → E →L[ℝ] F} {H α : ℝ≥0}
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
  have hD := (hH.holderOnWith univ).Ib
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
namespace A2
lemma E9 {u : E → ℝ → F}
    {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
    {a b : ℝ} {C₂ Cₜ α : ℝ≥0}
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hC₂ : ∀ y, HolderOnWith C₂ (α / 2) (u'' y) (Icc a b))
    (hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ α (uₜ · t)) (x : E) :
    HolderOnWith (C₂ + Cₜ) ((1 + α) / 2) (u' x) (Icc a b) := by
  refine HolderOnWith.Nx fun t ht s hs => ?_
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
    HolderOnWith.Nx fun y _ z _ => by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => ((hu'' t ht y).sub (hu'' s hs y)).hasFDerivWithinAt) (fun y _ => hK y)
        convex_univ (mem_univ z) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  set w := h • v with hw_def
  have hw : ‖w‖ = h := by rw [hw_def, norm_smul, hv, Real.norm_of_nonneg hh.le, mul_one]
  have hT := hlip.Dy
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
end A2
end
end Gi
section H7
section
noncomputable section
namespace A2
open scoped NNReal BoundedContinuousFunction
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y]
def Eu (α : ℝ≥0) (f : X →ᵇ Y) : ℝ := ‖f‖ + nnHolderNorm α (f : X → Y)
lemma Iz (α : ℝ≥0) (f : X →ᵇ Y) :
    Eu α f = ‖f‖ + nnHolderNorm α (f : X → Y) := by
  rfl
@[simp]
lemma O0 (α : ℝ≥0) : Eu α (0 : X →ᵇ Y) = 0 := by
  simp [Iz]
lemma N9 {α : ℝ≥0} (f : X →ᵇ Y) : 0 ≤ Eu α f :=
  add_nonneg (norm_nonneg f) NNReal.zero_le_coe
lemma Kp {α : ℝ≥0} (f : X →ᵇ Y) :
    ‖f‖ ≤ Eu α f :=
  le_add_of_nonneg_right NNReal.zero_le_coe
lemma Ha {α : ℝ≥0} (f : X →ᵇ Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ Eu α f :=
  le_add_of_nonneg_left (norm_nonneg f)
lemma N8 {α : ℝ≥0} (f g : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) (hg : MemHolder α (g : X → Y)) :
    Eu α (f + g) ≤ Eu α f + Eu α g := by
  simp only [Iz, FunLike.coe_add]
  calc
    ‖f + g‖ + (nnHolderNorm α ((f : X → Y) + (g : X → Y)) : ℝ) ≤
        (‖f‖ + ‖g‖) + (nnHolderNorm α (f : X → Y) + nnHolderNorm α (g : X → Y)) :=
      add_le_add (norm_add_le _ _) (by exact_mod_cast hf.nnHolderNorm_add_le hg)
    _ = (‖f‖ + (nnHolderNorm α (f : X → Y) : ℝ)) +
          (‖g‖ + (nnHolderNorm α (g : X → Y) : ℝ)) := add_add_add_comm _ _ _ _
@[simp]
lemma Ma {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {α : ℝ≥0} (c : 𝕜) (f : X →ᵇ Y) :
    Eu α (c • f) = ‖c‖ * Eu α f := by
  have hsup : ‖c • f‖ = ‖c‖ * ‖f‖ := by
    simp only [BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.smul_apply, norm_smul,
      ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
  have hcoe : (⇑(c • f) : X → Y) = c • (f : X → Y) := rfl
  simp only [Iz, hsup, hcoe, nnHolderNorm_smul, NNReal.coe_mul,
    coe_nnnorm, mul_add]
variable (𝕜 : Type*) [SeminormedRing 𝕜] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y]
def H2 (α : ℝ≥0) : Submodule 𝕜 (X →ᵇ Y) where
  carrier := {f | MemHolder α (f : X → Y)}
  zero_mem' := memHolder_zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => hf.smul
variable {𝕜}
@[simp]
lemma Ig {α : ℝ≥0} (f : X →ᵇ Y) :
    f ∈ H2 𝕜 α ↔ MemHolder α (f : X → Y) := Iff.rfl
namespace H2
variable {α : ℝ≥0}
end H2
end A2
end
end
end H7
section Hs
section
noncomputable section
namespace A2
open Filter Topology
open scoped NNReal BoundedContinuousFunction
universe u v
variable (α : ℝ≥0) (X : Type u) (Y : Type v) [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
structure Aa where
  toHolderSubmodule : H2 (X := X) (Y := Y) ℝ α
namespace Aa
variable {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
instance : CoeFun (Aa α X Y) fun _ ↦ X → Y := ⟨fun f ↦ f.1.1⟩
def toBoundedContinuousFunction (f : Aa α X Y) : X →ᵇ Y := f.1.1
def Au (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    Aa α X Y :=
  ⟨⟨f, (Ig f).mpr hf⟩⟩
@[simp]
lemma Bo (f : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) :
    (Au f hf).toBoundedContinuousFunction = f := (rfl)
@[simp]
lemma toBoundedContinuousFunction_apply (f : Aa α X Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := (rfl)
@[simp]
lemma coe_toBoundedContinuousFunction (f : Aa α X Y) :
    (f.toBoundedContinuousFunction : X → Y) = f :=
  (rfl)
@[simp]
lemma B8 (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y))
    (x : X) : Au f hf x = f x := (rfl)
lemma continuous (f : Aa α X Y) : Continuous (f : X → Y) := by
  simpa using f.toBoundedContinuousFunction.continuous
lemma memHolder (f : Aa α X Y) :
    MemHolder α (f.toBoundedContinuousFunction : X → Y) :=
  (Ig f.toHolderSubmodule.1).mp f.toHolderSubmodule.2
@[simp]
lemma Jy (f : Aa α X Y) :
    Au f.toBoundedContinuousFunction f.memHolder = f :=
  (rfl)
lemma ext {f g : Aa α X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      congr 1
      apply Subtype.ext
      (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
      exact h x
instance : Zero (Aa α X Y) := ⟨⟨0⟩⟩
instance : Add (Aa α X Y) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
instance : Neg (Aa α X Y) := ⟨fun f ↦ ⟨-f.1⟩⟩
instance : Sub (Aa α X Y) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
instance : SMul ℝ (Aa α X Y) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
instance : SMul ℕ (Aa α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
instance : SMul ℤ (Aa α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
@[simp] lemma Dz :
    (0 : Aa α X Y).toBoundedContinuousFunction = 0 := (rfl)
@[simp] lemma C2 (f g : Aa α X Y) :
    (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction := (rfl)
@[simp] lemma Ja (f : Aa α X Y) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := (rfl)
@[simp] lemma C3 (f g : Aa α X Y) :
    (f - g).toBoundedContinuousFunction = f.toBoundedContinuousFunction -
      g.toBoundedContinuousFunction := (rfl)
@[simp] lemma Cy (c : ℝ) (f : Aa α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := (rfl)
@[simp] lemma Ip (n : ℕ) (f : Aa α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp] lemma Iq (n : ℤ) (f : Aa α X Y) :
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
lemma Cd :
    Function.Injective (toBoundedContinuousFunction : Aa α X Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
instance : AddCommGroup (Aa α X Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    Cd Dz
    C2 Ja
    C3 (fun f n ↦ Ip n f)
    (fun f n ↦ Iq n f)
instance : Module ℝ (Aa α X Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := Dz
       map_add' := C2 } : Aa α X Y →+ (X →ᵇ Y))
    Cd Cy
instance instNorm : Norm (Aa α X Y) where
  norm f := Eu α f.toBoundedContinuousFunction
lemma B4 (f : Aa α X Y) :
    ‖f‖ = Eu α f.toBoundedContinuousFunction := (rfl)
lemma norm_def (f : Aa α X Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) := by
  rw [B4, Iz]
instance instNormedAddCommGroup : NormedAddCommGroup (Aa α X Y) :=
  let core : NormedSpace.Core ℝ (Aa α X Y) :=
    { norm_nonneg := fun f ↦ by
        rw [B4]
        exact N9 f.toBoundedContinuousFunction
      norm_smul := fun c f ↦ by
        rw [B4, B4, Cy]
        exact Ma c f.toBoundedContinuousFunction
      norm_triangle := fun f g ↦ by
        rw [B4, B4, B4,
          C2]
        exact N8 f.toBoundedContinuousFunction g.toBoundedContinuousFunction
          f.memHolder g.memHolder
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          apply ext
          intro x
          apply norm_eq_zero.mp
          exact le_antisymm
            ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
              ((Kp f.toBoundedContinuousFunction).trans_eq
                ((B4 f).symm.trans hf)))
            (norm_nonneg (f x))
        · rintro rfl
          rw [B4, Dz]
          exact O0 α }
  NormedAddCommGroup.ofCore core
instance instNormedSpace : NormedSpace ℝ (Aa α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [B4, B4, Cy]
      exact (Ma c f.toBoundedContinuousFunction).le }
lemma norm_toBoundedContinuousFunction_le (f : Aa α X Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  Kp f.toBoundedContinuousFunction
def toBoundedContinuousFunctionCLM : Aa α X Y →L[ℝ] (X →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := C2
      map_smul' := Cy } 1 fun f ↦ by
        rw [one_mul]
        exact norm_toBoundedContinuousFunction_le f
@[simp]
lemma toBoundedContinuousFunctionCLM_apply (f : Aa α X Y) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := (rfl)
def evalCLM (x : X) : Aa α X Y →L[ℝ] Y :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM
lemma Qh (x : X) : evalCLM (α := α) (Y := Y) x =
    (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM := (rfl)
@[simp]
lemma evalCLM_apply (x : X) (f : Aa α X Y) : evalCLM x f = f x := by
  simp [Qh]
@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Aa α X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [evalCLM_apply] using map_sum (evalCLM (α := α) (Y := Y) x) f s
lemma norm_apply_le (f : Aa α X Y) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  simpa using (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    f.norm_toBoundedContinuousFunction_le
lemma Ba {f : Aa α X Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (hK : HolderWith K α f) : ‖f‖ ≤ M + K := by
  rw [norm_def]
  gcongr
  · exact (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by simpa using hM x
  · simpa using hK.nnholderNorm_le
lemma D5 {u : ℕ → Aa α X Y}
    {F : X →ᵇ Y} (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    HolderWith C α (fun x ↦ F x - u N x) := by
  refine HolderWith.of_tendsto (u := fun n x ↦ (u n).toBoundedContinuousFunction x - u N x)
    (fun x ↦ ((((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto F).comp hF).sub
      tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hseminorm :
      nnHolderNorm α ((u n - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    exact_mod_cast (Ha
      (u n - u N).toBoundedContinuousFunction).trans (hbound n hn)
  exact (u n - u N).memHolder.holderWith.mono hseminorm
lemma F8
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
      rw [dist_eq_norm, C3]
    _ ≤ ‖u n - u N‖ := norm_toBoundedContinuousFunction_le _
    _ ≤ C := hbound n hn
lemma Il {u : ℕ → Aa α X Y} {F : X →ᵇ Y}
    (hu : CauchySeq u) (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F)) :
    MemHolder α (F : X → Y) := by
  rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N, hN⟩
  have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ (1 : ℝ) := fun n hn ↦ by
    simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
  have h :=
    (D5 hF N 1 hbound).memHolder.add (u N).memHolder
  have heq :
      ((fun x ↦ F x - u N x) + ((u N).toBoundedContinuousFunction : X → Y)) = (F : X → Y) := by
    funext x
    exact sub_add_cancel (F x) (u N x)
  rwa [heq] at h
lemma G5 {u : ℕ → Aa α X Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    (hholderF : MemHolder α (F : X → Y)) (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    ‖u N - Au F hholderF‖ ≤ 2 * C := by
  have hfF : (Au F hholderF).toBoundedContinuousFunction = F :=
    Bo F hholderF
  have hseminorm : nnHolderNorm α
      ((Au F hholderF - u N).toBoundedContinuousFunction : X → Y) ≤ C := by
    rw [C3, hfF]
    exact (D5 hF N C hbound).nnholderNorm_le
  have hsup :
      ‖(Au F hholderF - u N).toBoundedContinuousFunction‖ ≤ C := by
    rw [C3, hfF]
    exact_mod_cast F8 hF N C hbound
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
    refine ⟨Au F (Il hu hF),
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
      ‖u n - Au F _‖ =
          ‖(u n - u N) + (u N - Au F _)‖ := congrArg norm (by abel)
      _ ≤ ‖u n - u N‖ + ‖u N - Au F _‖ := norm_add_le _ _
      _ ≤ C + 2 * C := add_le_add (hbound n hn)
        (G5 hF _ N C hbound)
      _ < ε := by
        rw [hC]
        linarith
lemma Fp (f : Aa α X Y) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤ ‖f‖ :=
  Ha f.toBoundedContinuousFunction
lemma Oa (f : Aa α X Y) : HolderWith ‖f‖₊ α f :=
  f.holderWith.mono f.Fp
def const (c : Y) : Aa α X Y :=
  Au (BoundedContinuousFunction.const X c) memHolder_const
@[simp]
lemma N0 (c : Y) :
    (const (α := α) (X := X) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const X c := (rfl)
@[simp]
lemma const_apply (c : Y) (x : X) : const (α := α) c x = c := (rfl)
@[simp]
lemma const_zero : const (α := α) (X := X) (0 : Y) = 0 :=
  Aa.ext fun _ => rfl
@[simp]
lemma const_add (c d : Y) :
    const (α := α) (X := X) (c + d) = const c + const d := by
  apply Cd
  (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp
@[simp]
lemma const_smul (c : ℝ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  apply Cd
  (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp
section Pv
variable {X' : Type*} [MetricSpace X'] {K : ℝ≥0}
def Az (g : X' → X) (hg : LipschitzWith K g) :
    Aa α X Y →L[ℝ] Aa α X' Y :=
  LinearMap.mkContinuous
    { toFun f := Au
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
        have h := f.holderWith.memHolder.Ms hg.holderWith.memHolder
        rw [mul_one] at h
        exact_mod_cast h.trans (by gcongr; exact hg.holderWith.nnholderNorm_le)
      have hM₁ : (1 : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_left _ _
      have hMK : (K : ℝ) ^ (α : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_right _ _
      have hH : (0 : ℝ) ≤ nnHolderNorm α (f : X → Y) := NNReal.coe_nonneg _
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, norm_def f,
        Bo,
        BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
        coe_toBoundedContinuousFunction]
      nlinarith [norm_nonneg f.toBoundedContinuousFunction]
variable {g : X' → X}
@[simp]
lemma Bi (hg : LipschitzWith K g) (f : Aa α X Y) (x : X') :
    Az g hg f x = f (g x) := (rfl)
@[simp]
lemma Qu (hg : LipschitzWith K (id : X → X)) :
    Az (α := α) (Y := Y) id hg = ContinuousLinearMap.id ℝ (Aa α X Y) := by
  exact ContinuousLinearMap.ext fun _ => Aa.ext fun _ => rfl
@[simp]
lemma L9 (hg : LipschitzWith K g)
    (f : Aa α X Y) : (Az g hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩ := (rfl)
lemma Dx (hg : LipschitzWith K g) :
    ‖Az (α := α) (Y := Y) g hg‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_max_of_le_left zero_le_one) _
lemma Hb (hg : LipschitzWith 1 g) :
    ‖Az (α := α) (Y := Y) g hg‖ ≤ 1 := by
  simpa using Dx (α := α) (Y := Y) hg
end Pv
section compLeft
variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
def Jf (g : Y →L[ℝ] Y') : Aa α X Y →L[ℝ] Aa α X Y' :=
  LinearMap.mkContinuous
    { toFun f := Au
        (g.compLeftContinuousBounded X f.toBoundedContinuousFunction) (by
          have h := (holderWith_one.2 g.lipschitz).comp f.memHolder.holderWith
          rw [NNReal.coe_one, one_mul] at h
          have e : ⇑(g.compLeftContinuousBounded X f.toBoundedContinuousFunction) =
              ⇑g ∘ ⇑f.toBoundedContinuousFunction :=
            funext fun x ↦ g.compLeftContinuousBounded_apply _ x
          rw [e]
          exact h.memHolder)
      map_add' f₁ f₂ := Aa.ext fun _ => by simp [B8]
      map_smul' c f := Aa.ext fun _ => by simp [B8] }
    ‖g‖ fun f ↦ by
      have hH : HolderWith (‖g‖₊ * nnHolderNorm α (f : X → Y)) α (fun x ↦ g (f x)) := by
        have h := (holderWith_one.2 g.lipschitz).comp f.holderWith
        rwa [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (Ba (M := ‖g‖ * ‖f.toBoundedContinuousFunction‖)
        (K := ‖g‖₊ * nnHolderNorm α (f : X → Y)) (by positivity) (fun x ↦ ?_) ?_).trans ?_
      · rw [B8, g.compLeftContinuousBounded_apply]
        exact g.le_of_opNorm_le_of_le le_rfl (f.toBoundedContinuousFunction.norm_coe_le_norm x)
      · convert hH using 1
        exact funext fun x ↦ g.compLeftContinuousBounded_apply _ x
      · rw [norm_def f, mul_add, coe_toBoundedContinuousFunction]
        push_cast
        exact le_rfl
@[simp]
lemma Q2 (g : Y →L[ℝ] Y') (f : Aa α X Y) (x : X) :
    Jf g f x = g (f x) := by
  simp [Jf, B8]
lemma Ob (g : Y →L[ℝ] Y') : ‖Jf (α := α) (X := X) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _
end compLeft
end Aa
end A2
end
end
end Hs
section Fa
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
namespace A2.Ah
variable {E F : Type*} {a b : ℝ}
variable [PseudoEMetricSpace F]
def Cv [PseudoEMetricSpace E] (α : ℝ≥0) (v : Ar (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ t : Icc a b, eHolderNorm α fun x => v (Af x t)
def By (γ : ℝ≥0) (v : Ar (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ x : E, eHolderNorm γ fun t : Icc a b => v (Af x t)
lemma Cm [MetricSpace E] {α : ℝ≥0} {v : Ar (E := E) a b → F} {C : ℝ≥0∞} :
    Cv α v ≤ C ↔ ∀ (t : Icc a b) (x y : E),
      edist (v (Af x t)) (v (Af y t)) ≤ C * edist x y ^ (α : ℝ) := by
  simp only [Cv, iSup_le_iff, Gm]
lemma Cr {γ : ℝ≥0} {v : Ar (E := E) a b → F} {C : ℝ≥0∞} :
    By γ v ≤ C ↔ ∀ (x : E) (t s : Icc a b),
      edist (v (Af x t)) (v (Af x s)) ≤ C * edist t s ^ (γ : ℝ) := by
  simp only [By, iSup_le_iff, Gm]
variable [MetricSpace E]
lemma I9 (α : ℝ≥0) (v : Ar (E := E) a b → F) :
    Cv α v ≤ eHolderNorm α v := by
  refine Cm.2 fun t x y => ?_
  simpa [Fv] using Hv α v (Af x t) (Af y t)
lemma He (α : ℝ≥0) (v : Ar (E := E) a b → F) :
    By (α / 2) v ≤ eHolderNorm α v := by
  refine Cr.2 fun x t s => ?_
  rw [← Gp x t s]
  exact Hv α v (Af x t) (Af x s)
lemma E8 (α : ℝ≥0)
    (v : Ar (E := E) a b → F) :
    eHolderNorm α v ≤ Cv α v + By (α / 2) v := by
  refine Gm.2 fun p q => ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
  obtain ⟨y, s, rfl⟩ : ∃ y s, Af y s = q := ⟨_, _, Be q⟩
  have hspace : edist x y ^ (α : ℝ) ≤ edist (Af x t) (Af y s) ^ (α : ℝ) := by
    rw [Fv]
    gcongr
    exact le_self_add
  have htime : edist t s ^ ((α / 2 : ℝ≥0) : ℝ) ≤ edist (Af x t) (Af y s) ^ (α : ℝ) := by
    rw [← Gp x t s, Fv, Fv, edist_self, zero_add]
    gcongr
    exact le_add_self
  calc edist (v (Af x t)) (v (Af y s))
      ≤ edist (v (Af x t)) (v (Af y t)) + edist (v (Af y t)) (v (Af y s)) :=
        edist_triangle _ _ _
    _ ≤ Cv α v * edist x y ^ (α : ℝ) +
        By (α / 2) v * edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
        gcongr
        · exact Cm.1 le_rfl t x y
        · exact Cr.1 le_rfl y t s
    _ ≤ (Cv α v + By (α / 2) v) *
        edist (Af x t) (Af y s) ^ (α : ℝ) := by
        rw [add_mul]
        gcongr
end A2.Ah
namespace A2.Ah
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {u : E → ℝ → F}
  {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F} {uₜ : E → ℝ → F}
lemma Em (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    By ((1 + α) / 2)
        (fun p : Ar (E := E) a b => u' (p : Ah E).space (Cg p)) ≤
      By (α / 2)
          (fun p : Ar (E := E) a b => u'' (p : Ah E).space (Cg p)) +
        Cv α
          (fun p : Ar (E := E) a b => uₜ (p : Ah E).space (Cg p)) := by
  set C₂ := By (α / 2)
    (fun p : Ar (E := E) a b => u'' (p : Ah E).space (Cg p))
  set Cₜ := Cv α
    (fun p : Ar (E := E) a b => uₜ (p : Ah E).space (Cg p))
  rcases eq_or_ne C₂ ∞ with h₂ | h₂
  · simp [h₂]
  rcases eq_or_ne Cₜ ∞ with hₜ | hₜ
  · simp [hₜ]
  have hC₂ : ∀ y, HolderOnWith C₂.toNNReal (α / 2) (u'' y) (Icc a b) := fun y t ht s hs => by
    simpa [ENNReal.coe_toNNReal h₂] using Cr.1 (le_refl C₂) y ⟨t, ht⟩ ⟨s, hs⟩
  have hCₜ : ∀ t ∈ Icc a b, HolderWith Cₜ.toNNReal α (uₜ · t) := fun t ht y z => by
    simpa [ENNReal.coe_toNNReal hₜ] using Cm.1 (le_refl Cₜ) ⟨t, ht⟩ y z
  refine Cr.2 fun x t s => ?_
  have := E9 hu' hu'' huₜ hC₂ hCₜ x t t.2 s s.2
  simpa [ENNReal.coe_toNNReal h₂, ENNReal.coe_toNNReal hₜ, Subtype.edist_eq] using this
lemma F4 (α : ℝ≥0)
    (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t) :
    By ((1 + α) / 2)
        (fun p : Ar (E := E) a b => u' (p : Ah E).space (Cg p)) ≤
      eHolderNorm α
          (fun p : Ar (E := E) a b => u'' (p : Ah E).space (Cg p)) +
        eHolderNorm α
          (fun p : Ar (E := E) a b => uₜ (p : Ah E).space (Cg p)) :=
  (Em α hu' hu'' huₜ).trans
    (add_le_add (He α _) (I9 α _))
end A2.Ah
namespace A2.Aa
variable {α : ℝ≥0} {E Y : Type*} [MetricSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a b : ℝ}
open Ah
end A2.Aa
end
end
end Fa
section Ey
section
open Set Filter Topology
open scoped ContDiff
namespace A2
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {f g : ℝ → F}
lemma Ho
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
end A2
end
end Ey
section Fi
section
namespace A2
open Filter Topology
open scoped BoundedContinuousFunction
universe u v
lemma I8 {𝕜 : Type*} {E : Type u} {Y Z : Type*}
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
lemma Kn {𝕜 : Type*} {E : Type u} {Y : Type v}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsClosed {J : (E →ᵇ Y) × (E →ᵇ (E →L[𝕜] Y)) |
      ∀ x, HasFDerivAt (J.1 : E → Y) (J.2 x) x} :=
  I8 id uniformContinuous_id
lemma Hx {F : Type*}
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
    Ho
      (j.1.continuous.comp continuous_projIcc).continuousOn
      (j.2.continuous.comp continuous_projIcc).continuousOn hinter t.property
end A2
end
end Fi
section E5
section
namespace A2
open Set
open scoped BoundedContinuousFunction
namespace Ah
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
lemma Ed {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (t : Icc a b) :
    IsClosed {p : (Ar (E := E) a b →ᵇ G) × (Ar (E := E) a b →ᵇ (E →L[ℝ] G)) |
      ∀ x, HasFDerivAt (fun y ↦ p.1 (Af y t)) (p.2 (Af x t)) x} := by
  simpa only [preimage_ofPred_eq, Prod.map_fst, Prod.map_snd,
    BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.compContinuous_apply,
    Function.comp_def, Ny] using
    (Kn (𝕜 := ℝ) (E := E) (Y := G)).preimage
      ((BoundedContinuousFunction.continuous_compContinuous (L7 t)).prodMap
        (BoundedContinuousFunction.continuous_compContinuous (L7 t)))
end Ah
end A2
end
end E5
section F9
section
noncomputable section
namespace A2
open Set Filter Topology Ah
open scoped NNReal ENNReal BoundedContinuousFunction
variable (α : ℝ≥0) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
namespace Ac
variable (E F) (a b : ℝ)
local instance : NormedAddCommGroup (Ar (E := E) a b →ᵇ F) := inferInstance
local instance : NormedAddCommGroup (Ar (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (Ar (E := E) a b →ᵇ F) := inferInstance
local instance : NormedSpace ℝ (Ar (E := E) a b →ᵇ (E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ
    (Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F)) := inferInstance
local instance : NormedSpace ℝ (Aa α (Ar (E := E) a b) F) := inferInstance
abbrev Qe := WithLp 1
  (WithLp 1 ((Ar (E := E) a b →ᵇ F) × (Ar (E := E) a b →ᵇ (E →L[ℝ] F))) ×
    WithLp 1 (Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
      Aa α (Ar (E := E) a b) F))
variable {α E F a b}
def Fs : Qe α E F a b →L[ℝ] (Ar (E := E) a b →ᵇ F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
def D2 : Qe α E F a b →L[ℝ] (Ar (E := E) a b →ᵇ (E →L[ℝ] F)) :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
def Ie : Qe α E F a b →L[ℝ]
    Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
  (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
def Kw : Qe α E F a b →L[ℝ] Aa α (Ar (E := E) a b) F :=
  (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
def A4 (hab : a ≤ b) (f : Ar (E := E) a b → F) (x : E) (t : ℝ) : F :=
  f (Af x (projIcc a b hab t))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma Bc (hab : a ≤ b) (f : Ar (E := E) a b → F) (x : E) :
    A4 hab f x = fun t ↦ f (Af x (projIcc a b hab t)) := (rfl)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp]
lemma Qv (hab : a ≤ b) (f g : Ar (E := E) a b → F) :
    A4 hab (f + g) = A4 hab f + A4 hab g := by
  funext x t
  simp only [Bc, Pi.add_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
lemma Qs (hab : a ≤ b) (c : ℝ) (f : Ar (E := E) a b → F) :
    A4 hab (c • f) = c • A4 hab f := by
  funext x t
  simp only [Bc, Pi.smul_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
lemma Bn (hab : a ≤ b) (f : Ar (E := E) a b → F)
    (x : E) (t : Icc a b) : A4 hab f x t = f (Af x t) := by
  simp [A4, projIcc_of_mem hab t.2]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma Do (hab : a ≤ b) (f : Ar (E := E) a b → F) :
    (fun p : Ar (E := E) a b ↦
      A4 hab f (p : Ah E).space (Cg p)) = f :=
  funext fun p ↦ by rw [Bn, Be]
def Lw (hab : a < b) (J : Qe α E F a b) : Prop :=
  (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Fs J (Af y t))
    (D2 J (Af x t)) x) ∧
  (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ D2 J (Af y t))
    (Ie J (Af x t)) x) ∧
  ∀ (x : E) (t : Icc a b), HasDerivWithinAt (A4 hab.le (Fs J) x)
    (Kw J (Af x t)) (Icc a b) t
variable (α E F) in
def _root_.A2.Ac (hab : a < b) : Type _ :=
  let Qe := WithLp 1
    (WithLp 1 ((Ar (E := E) a b →ᵇ F) × (Ar (E := E) a b →ᵇ (E →L[ℝ] F))) ×
      WithLp 1 (Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F) ×
        Aa α (Ar (E := E) a b) F))
  let Fs : Qe →L[ℝ] (Ar (E := E) a b →ᵇ F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let D2 : Qe →L[ℝ] (Ar (E := E) a b →ᵇ (E →L[ℝ] F)) :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.fstL 1 ℝ _ _)
  let Ie : Qe →L[ℝ]
      Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
    (WithLp.fstL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let Kw : Qe →L[ℝ] Aa α (Ar (E := E) a b) F :=
    (WithLp.sndL 1 ℝ _ _).comp (WithLp.sndL 1 ℝ _ _)
  let Lw (J : Qe) : Prop :=
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ Fs J (Af y t))
      (D2 J (Af x t)) x) ∧
    (∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ D2 J (Af y t))
      (Ie J (Af x t)) x) ∧
    ∀ (x : E) (t : Icc a b), HasDerivWithinAt (A4 hab.le (Fs J) x)
      (Kw J (Af x t)) (Icc a b) t
  let graph : Submodule ℝ Qe :=
    { carrier := {J | Lw J}
      zero_mem' := by
        constructor
        · intro t x
          simpa [Fs, D2] using hasFDerivAt_const (x := x) (c := (0 : F))
        constructor
        · intro t x
          simpa [D2, Ie] using
            hasFDerivAt_const (x := x) (c := (0 : E →L[ℝ] F))
        · intro x t
          simpa [Fs, Kw, Bc] using
            (hasDerivWithinAt_const (x := (t : ℝ)) (s := Icc a b) (c := (0 : F)))
      add_mem' := by
        rintro J K ⟨hJ, hJ', hJt⟩ ⟨hK, hK', hKt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_add, BoundedContinuousFunction.add_apply, Pi.add_def] using
            (hJ t x).add (hK t x)
        · simpa only [map_add, BoundedContinuousFunction.add_apply,
            Aa.add_apply, Pi.add_def] using
            (hJ' t x).add (hK' t x)
        · simpa only [map_add, Bc, BoundedContinuousFunction.add_apply,
            Aa.add_apply, Pi.add_def] using (hJt x t).add (hKt x t)
      smul_mem' := by
        rintro c J ⟨hJ, hJ', hJt⟩
        refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ ?_⟩
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply, Pi.smul_def] using
            (hJ t x).const_smul c
        · simpa only [map_smul, BoundedContinuousFunction.smul_apply,
            Aa.smul_apply, Pi.smul_def] using
            (hJ' t x).const_smul c
        · simpa only [map_smul, Bc, BoundedContinuousFunction.smul_apply,
            Aa.smul_apply, Pi.smul_def] using (hJt x t).const_smul c }
  graph
variable {hab : a < b}
instance : NormedAddCommGroup (Ac α E F hab) := by
  unfold Ac
  infer_instance
instance : NormedSpace ℝ (Ac α E F hab) := by
  unfold Ac
  infer_instance
def Pj : Ac α E F hab →L[ℝ] Qe α E F a b :=
  (by unfold Ac; exact Submodule.subtypeL _)
def Aw : Ac α E F hab →L[ℝ] (Ar (E := E) a b →ᵇ F) :=
  Fs.comp Pj
def Ag : Ac α E F hab →L[ℝ]
    (Ar (E := E) a b →ᵇ (E →L[ℝ] F)) := D2.comp Pj
def Ad : Ac α E F hab →L[ℝ]
    Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F) := Ie.comp Pj
def An : Ac α E F hab →L[ℝ]
    Aa α (Ar (E := E) a b) F := Kw.comp Pj
instance : CoeFun (Ac α E F hab) fun _ ↦ Ar (E := E) a b → F :=
  ⟨fun f ↦ Aw f⟩
@[simp]
lemma Da (f : Ac α E F hab) (p : Ar (E := E) a b) :
    Aw f p = f p := (rfl)
lemma add_apply (f g : Ac α E F hab) (p : Ar (E := E) a b) :
    (f + g) p = f p + g p := by
  simpa only [Da, BoundedContinuousFunction.add_apply] using
    congrArg (fun g : Ar (E := E) a b →ᵇ F ↦ g p) (Aw.map_add f g)
lemma B2 (f : Ac α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ f (Af y t)) (Ag f (Af x t)) x := f.2.1 t x
lemma Bs (f : Ac α E F hab)
    (t : Icc a b) (x : E) : HasFDerivAt (fun y ↦ Ag f (Af y t))
      (Ad f (Af x t)) x := f.2.2.1 t x
lemma Cn (f : Ac α E F hab) (x : E) (t : Icc a b) :
    HasDerivWithinAt (A4 hab.le f x) (An f (Af x t)) (Icc a b) t :=
  f.2.2.2 x t
@[simp]
lemma fderiv_eq (f : Ac α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fun y ↦ f (Af y t)) x = Ag f (Af x t) :=
  (f.B2 t x).fderiv
@[simp]
lemma Ep (f : Ac α E F hab)
    (t : Icc a b) (x : E) : fderiv ℝ (fun y ↦ Ag f (Af y t)) x =
      Ad f (Af x t) := (f.Bs t x).fderiv
@[simp]
lemma Jj (f : Ac α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ f (Af y t)) x = Ad f (Af x t) := by
  have hx : fderiv ℝ (fun y ↦ f (Af y t)) =
      fun y ↦ Ag f (Af y t) := funext (f.fderiv_eq t)
  rw [hx, f.Ep]
@[simp]
lemma derivWithin_eq (f : Ac α E F hab) (x : E) (t : Icc a b) :
    derivWithin (A4 hab.le f x) (Icc a b) t = An f (Af x t) :=
  (f.Cn x t).derivWithin (uniqueDiffOn_Icc hab t t.2)
section Locality
variable {f g : Ac α E F hab} {U : Set (Ar (E := E) a b)}
end Locality
def mk (u : Ar (E := E) a b →ᵇ F) (ux : Ar (E := E) a b →ᵇ (E →L[ℝ] F))
    (uxx : Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] F))
    (ut : Aa α (Ar (E := E) a b) F)
    (hx : ∀ t x, HasFDerivAt (fun y ↦ u (Af y t)) (ux (Af x t)) x)
    (hxx : ∀ t x, HasFDerivAt (fun y ↦ ux (Af y t)) (uxx (Af x t)) x)
    (ht : ∀ x (t : Icc a b), HasDerivWithinAt (A4 hab.le u x)
      (ut (Af x t)) (Icc a b) t) : Ac α E F hab :=
  ⟨WithLp.toLp 1 (WithLp.toLp 1 (u, ux), WithLp.toLp 1 (uxx, ut)), hx, hxx, ht⟩
@[simp]
lemma Ki (u ux uxx ut hx hxx ht) :
    Aw (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = u := (rfl)
lemma mk_apply (u ux uxx ut hx hxx ht) (p : Ar (E := E) a b) :
    mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht p = u p := by
  rw [← Da, Ki]
@[simp]
lemma F0 (u ux uxx ut hx hxx ht) :
    Ag (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ux :=
  (rfl)
@[simp]
lemma C1 (u ux uxx ut hx hxx ht) :
    Ad (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) =
      uxx := (rfl)
@[simp]
lemma H0 (u ux uxx ut hx hxx ht) :
    An (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ut := (rfl)
lemma ext {f g : Ac α E F hab} (h : ∀ p, f p = g p) : f = g := by
  have hv : Aw f = Aw g := DFunLike.ext _ _ h
  have hx : Ag f = Ag g := by
    apply DFunLike.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    rw [← f.fderiv_eq, ← g.fderiv_eq]
    exact congrArg (fun q : E → F ↦ fderiv ℝ q x) (funext fun y ↦ h (Af y t))
  have hxx : Ad f = Ad g := by
    apply Aa.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    rw [← f.Ep, ← g.Ep, hx]
  have ht : An f = An g := by
    apply Aa.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    rw [← f.derivWithin_eq, ← g.derivWithin_eq]
    congr 1
    exact funext fun s ↦ h _
  apply Subtype.ext
  exact congrArg (WithLp.toLp 1) (Prod.ext
    (congrArg (WithLp.toLp 1) (Prod.ext hv hx))
    (congrArg (WithLp.toLp 1) (Prod.ext hxx ht)))
lemma Qq (f : Ac α E F hab) :
    ‖Pj f‖ = ‖f‖ := Submodule.norm_coe f
lemma norm_eq (f : Ac α E F hab) :
    ‖f‖ = ‖Aw f‖ + ‖Ag f‖ +
      (‖Ad f‖ + ‖An f‖) := by
  rw [← Qq f]
  simp only [WithLp.prod_norm_eq_add (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by norm_num),
    Real.rpow_one, ENNReal.toReal_one, one_div_one]
  rfl
lemma norm_def (f : Ac α E F hab) :
    ‖f‖ = ‖Aw f‖ + ‖Ag f‖ +
      (‖(Ad f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((Ad f).toBoundedContinuousFunction : _ → _)) +
      (‖(An f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((An f).toBoundedContinuousFunction : _ → _)) := by
  rw [norm_eq, Aa.norm_def, Aa.norm_def]
  ring
lemma Kr (f : Ac α E F hab) : ‖Aw f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (Ag f), norm_nonneg (Ad f),
    norm_nonneg (An f)]
lemma Gv (f : Ac α E F hab) :
    ‖Ad f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (Aw f), norm_nonneg (Ag f), norm_nonneg (An f)]
lemma Kq (f : Ac α E F hab) :
    ‖An f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (Aw f), norm_nonneg (Ag f),
    norm_nonneg (Ad f)]
lemma Dc (f : Ac α E F hab) :
    ‖Ad f‖ + ‖An f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (Aw f), norm_nonneg (Ag f)]
lemma Mh (t : Icc a b) : IsClosed {J : Qe α E F a b |
      ∀ x, HasFDerivAt (fun y ↦ Fs J (Af y t))
        (D2 J (Af x t)) x} :=
  (Ed t).preimage
    (Fs.continuous.prodMk D2.continuous)
lemma Mr (t : Icc a b) : IsClosed {J : Qe α E F a b |
      ∀ x, HasFDerivAt (fun y ↦ D2 J (Af y t))
        (Ie J (Af x t)) x} := by
  simpa only [preimage_ofPred_eq, Function.comp_def,
    Aa.toBoundedContinuousFunctionCLM_apply,
    Aa.toBoundedContinuousFunction_apply] using
    (Ed (G := E →L[ℝ] F) t).preimage
      (D2.continuous.prodMk
        (Aa.toBoundedContinuousFunctionCLM.continuous.comp Ie.continuous))
lemma Nq (x : E) : IsClosed {J : Qe α E F a b |
      ∀ t : Icc a b, HasDerivWithinAt (A4 hab.le (Fs J) x)
        (Kw J (Af x t)) (Icc a b) t} := by
    simpa only [preimage_ofPred_eq, Function.comp_def,
      BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.compContinuous_apply,
      Aa.toBoundedContinuousFunctionCLM_apply,
      Aa.toBoundedContinuousFunction_apply, O5,
      Bc] using
      (Hx (F := F) hab).preimage
      (((BoundedContinuousFunction.continuous_compContinuous (Op x)).comp
        Fs.continuous).prodMk
          ((BoundedContinuousFunction.continuous_compContinuous (Op x)).comp
            (Aa.toBoundedContinuousFunctionCLM.continuous.comp Kw.continuous)))
lemma M9 : IsClosed {J : Qe α E F a b | Lw hab J} := by
  simpa only [Lw, ofPred_and, ofPred_forall] using
    (isClosed_iInter (Mh (α := α) (E := E) (F := F))).inter
      ((isClosed_iInter (Mr (α := α) (E := E) (F := F))).inter
        (isClosed_iInter (Nq (α := α) (E := E) (F := F) (hab := hab))))
instance [CompleteSpace F] : CompleteSpace (Ac α E F hab) := by
  unfold Ac
  exact (M9 (α := α) (E := E) (F := F) (hab := hab)).completeSpace_coe
end Ac
end A2
end
end
end F9
section Ee
section
noncomputable section
open Set
open scoped ENNReal NNReal
namespace A2.Ah
variable {E F : Type*} {a b : ℝ}
lemma G0 [PseudoMetricSpace F]
    {v : Ar (E := E) a b → F} {β γ K D δ : ℝ≥0} (h : By β v ≤ K)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hγ : γ ≤ β) (hδ : 0 < δ) :
    By γ v ≤ ↑(K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) := by
  refine Cr.2 fun x => ?_
  have hx : HolderOnWith K β (fun t => v (Af x t)) univ :=
    fun t _ s _ => Cr.1 h x t s
  exact fun t s => HolderOnWith.Lt (fun _ ht _ hs _ => hx.dist_le ht hs)
    (fun _ _ _ _ => hD _ _) hγ hδ t (mem_univ t) s (mem_univ s)
lemma Ci [MetricSpace E]
    [PseudoMetricSpace F] {v : Ar (E := E) a b → F} {α β₁ β₂ K₁ K₂ D δ₁ δ₂ : ℝ≥0}
    (h₁ : Cv β₁ v ≤ K₁) (h₂ : By β₂ v ≤ K₂)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hα₁ : α ≤ β₁) (hα₂ : α / 2 ≤ β₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    eHolderNorm α v ≤ ↑(K₁ * δ₁ ^ ((β₁ : ℝ) - α) + D * δ₁ ^ (-(α : ℝ)) +
      (K₂ * δ₂ ^ ((β₂ : ℝ) - (α / 2 : ℝ≥0)) + D * δ₂ ^ (-((α / 2 : ℝ≥0) : ℝ)))) := by
  refine (E8 α v).trans ?_
  rw [ENNReal.coe_add]
  gcongr
  · refine Cm.2 fun t => ?_
    have ht : HolderOnWith K₁ β₁ (fun x => v (Af x t)) univ :=
      fun x _ y _ => Cm.1 h₁ t x y
    exact fun x y => HolderOnWith.Lt (fun _ hx _ hy _ => ht.dist_le hx hy)
      (fun _ _ _ _ => hD _ _) hα₁ hδ₁ x (mem_univ x) y (mem_univ y)
  · exact G0 h₂ hD hα₂ hδ₂
lemma G7 [SeminormedAddCommGroup F] {w : E → ℝ → F} {C : ℝ≥0}
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w y t‖ ≤ C) (p q : Ar (E := E) a b) :
    dist (w (p : Ah E).space (Cg p))
      (w (q : Ah E).space (Cg q)) ≤ ((2 * C : ℝ≥0) : ℝ) := by
  have := add_le_add (hC (p : Ah E).space _ (Cg p).2)
    (hC (q : Ah E).space _ (Cg q).2)
  push_cast
  linarith [dist_le_norm_add_norm (w (p : Ah E).space (Cg p))
    (w (q : Ah E).space (Cg q))]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma Gn {w wₜ : E → ℝ → F} {C : ℝ≥0}
    (hw : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (w y) (wₜ y t) (Icc a b) t)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖wₜ y t‖ ≤ C) :
    By 1
        (fun p : Ar (E := E) a b => w (p : Ah E).space (Cg p)) ≤ C := by
  refine Cr.2 fun x t s => ?_
  have hlip := ((convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hw x)
    fun t ht => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC x t ht).to_restrict
  simpa only [Ax, J5, Set.domRestrict_apply] using holderWith_one.2 hlip t s
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma El {w : E → ℝ → F} {w' : E → ℝ → E →L[ℝ] F}
    {C : ℝ≥0} (hw : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (w · t) (w' y t) y)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w' y t‖ ≤ C) :
    Cv 1
        (fun p : Ar (E := E) a b => w (p : Ah E).space (Cg p)) ≤ C := by
  refine Cm.2 fun t x y => ?_
  have hlip := lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z _ => (hw t t.2 z).hasFDerivWithinAt)
    fun z _ => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC z t t.2)
  simpa only [Ax, J5] using holderWith_one.2 hlip x y
lemma Lz {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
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
lemma Jh {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hα : α ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hM₀ : ∀ y, ∀ t ∈ Icc a b, ‖u y t‖ ≤ M₀) (hM₂ : ∀ y, ∀ t ∈ Icc a b, ‖u'' y t‖ ≤ M₂)
    (hMₜ : ∀ y, ∀ t ∈ Icc a b, ‖uₜ y t‖ ≤ Mₜ)
    (hH₂ : eHolderNorm α
      (fun p : Ar (E := E) a b => u'' (p : Ah E).space (Cg p)) ≤ H₂)
    (hHₜ : eHolderNorm α
      (fun p : Ar (E := E) a b => uₜ (p : Ah E).space (Cg p)) ≤ Hₜ) :
    eHolderNorm α (fun p : Ar (E := E) a b => u (p : Ah E).space (Cg p)) +
        eHolderNorm α
          (fun p : Ar (E := E) a b => u' (p : Ah E).space (Cg p)) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀) := by
  have hS₂ := El hu'' hM₂
  set M₁ : ℝ≥0 := 2 * M₀ / ε + M₂ * ε with hM₁_def
  have hM₁ : ∀ y, ∀ t ∈ Icc a b, ‖u' y t‖ ≤ M₁ := fun y t ht => by
    have hlip : HolderWith M₂ 1 fun x => u' x t := fun x z => by
      simpa only [Ax, J5] using Cm.1 hS₂ ⟨t, ht⟩ x z
    simpa [hM₁_def] using hlip.I0 (hu' t ht) (fun z => hM₀ z t ht)
      (NNReal.coe_pos.2 hε) y
  have hK : By ((1 + α) / 2)
      (fun p : Ar (E := E) a b => u' (p : Ah E).space (Cg p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (F4 α hu' hu'' huₜ).trans
      (add_le_add hH₂ hHₜ)
  have hα₂ : α / 2 ≤ 1 := (half_le_self α.coe_nonneg).trans hα
  have hα₂' : α / 2 ≤ (1 + α) / 2 := by gcongr; exact le_add_self
  have hε₂ : 0 < ε ^ 2 := by positivity
  have hU := Ci
    (El hu' hM₁)
    (Gn huₜ hMₜ) (G7 hM₀) hα
    hα₂ hε hε₂
  have hU' := Ci hS₂ hK
    (G7 hM₁) hα hα₂' hε hε₂
  refine (add_le_add hU hU').trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact Lz hε hε₁
end A2.Ah
end
end
end Ee
section Er
section
noncomputable section
namespace A2
open Set Ah
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Ac
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
lemma L5 (f : Ac α E F hab) {ε : ℝ} (hε : 0 < ε) :
    ‖Ag f‖ ≤
      2 * ‖Aw f‖ / ε + ‖(Ad f).toBoundedContinuousFunction‖ * ε := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
  have hlip : HolderWith ‖(Ad f).toBoundedContinuousFunction‖₊ 1
      fun y ↦ Ag f (Af y t) := by
    refine holderWith_one.2 (lipschitzWith_of_nnnorm_fderiv_le
      (fun y ↦ (f.Bs t y).differentiableAt) fun y ↦ ?_)
    rw [f.Ep, ← Aa.toBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.nnnorm_coe_le_nnnorm _ _
  simpa using hlip.I0 (f.B2 t)
    (fun y ↦ (Aw f).norm_coe_le_norm (Af y t)) hε x
lemma Bz (hα : α ≤ 1)
    (f : Ac α E F hab) {ε : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    eHolderNorm α (Aw f : Ar (E := E) a b → F) +
        eHolderNorm α (Ag f : Ar (E := E) a b → E →L[ℝ] F) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) *
          (‖(Ad f).toBoundedContinuousFunction‖₊ +
            ‖(An f).toBoundedContinuousFunction‖₊ +
            nnHolderNorm α ((Ad f).toBoundedContinuousFunction : _ → _) +
            nnHolderNorm α ((An f).toBoundedContinuousFunction : _ → _)) +
        14 * ε ^ (-(1 + (α : ℝ))) * ‖Aw f‖₊) := by
  have hx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ A4 hab.le f z t)
        (A4 hab.le (Ag f) y t) y := by
    intro t ht y
    simpa [Bc, projIcc_of_mem hab.le ht] using f.B2 ⟨t, ht⟩ y
  have hxx : ∀ t ∈ Icc a b, ∀ y,
      HasFDerivAt (fun z ↦ A4 hab.le (Ag f) z t)
        (A4 hab.le (Ad f) y t) y := by
    intro t ht y
    simpa [Bc, projIcc_of_mem hab.le ht] using
      f.Bs ⟨t, ht⟩ y
  have ht : ∀ y, ∀ t ∈ Icc a b,
      HasDerivWithinAt (A4 hab.le f y)
        (A4 hab.le (An f) y t) (Icc a b) t := by
    intro y t ht
    simpa [Bc, projIcc_of_mem hab.le ht] using f.Cn y ⟨t, ht⟩
  have h := Ah.Jh hα hε hε₁ hx hxx ht
    (M₀ := ‖Aw f‖₊) (M₂ := ‖(Ad f).toBoundedContinuousFunction‖₊)
    (Mₜ := ‖(An f).toBoundedContinuousFunction‖₊)
    (H₂ := nnHolderNorm α ((Ad f).toBoundedContinuousFunction : _ → _))
    (Hₜ := nnHolderNorm α ((An f).toBoundedContinuousFunction : _ → _))
    (fun y t _ ↦ by
      rw [Bc, coe_nnnorm]
      exact (Aw f).norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [Bc, Aa.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (Ad f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [Bc, Aa.toBoundedContinuousFunction_apply, coe_nnnorm]
        using (An f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (by
      rw [Do, ← Aa.coe_toBoundedContinuousFunction,
        (Ad f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
    (by
      rw [Do, ← Aa.coe_toBoundedContinuousFunction,
        (An f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
  rwa [Do, Do] at h
lemma Lo (hα : α ≤ 1) (f : Ac α E F hab) :
    MemHolder α (Aw f : Ar (E := E) a b → F) := by
  have h := Bz hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_self_add.trans h).trans_lt ENNReal.coe_lt_top)
lemma Hy (hα : α ≤ 1) (f : Ac α E F hab) :
    MemHolder α (Ag f : Ar (E := E) a b → E →L[ℝ] F) := by
  have h := Bz hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_add_self.trans h).trans_lt ENNReal.coe_lt_top)
lemma Dk (hα : α ≤ 1)
    (f : Ac α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖Aw f‖ + nnHolderNorm α (Aw f : Ar (E := E) a b → F) +
        (‖Ag f‖ +
          nnHolderNorm α (Ag f : Ar (E := E) a b → E →L[ℝ] F)) ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖Aw f‖ := by
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε := NNReal.coe_pos.1 hε
  have h := Bz hα f hε' hε₁
  rw [← (Lo hα f).coe_nnHolderNorm_eq_eHolderNorm,
    ← (Hy hα f).coe_nnHolderNorm_eq_eHolderNorm, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h
  push_cast at h
  have hN : ‖(Ad f).toBoundedContinuousFunction‖ +
      ‖(An f).toBoundedContinuousFunction‖ +
      nnHolderNorm α ((Ad f).toBoundedContinuousFunction : _ → _) +
      nnHolderNorm α ((An f).toBoundedContinuousFunction : _ → _) ≤ ‖f‖ := by
    rw [norm_def]
    linarith [norm_nonneg (Aw f), norm_nonneg (Ag f)]
  have hM₂ : ‖(Ad f).toBoundedContinuousFunction‖ ≤ ‖f‖ :=
    le_trans (by linarith [NNReal.coe_nonneg (nnHolderNorm α
      ((Ad f).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm α ((An f).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (An f).toBoundedContinuousFunction]) hN
  have hD := f.L5 hε
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  have hpow₁ : (ε : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε₁' (by linarith [α.coe_nonneg] :
      1 - (α : ℝ) ≤ 1)
  have hpow₂ : (ε : ℝ)⁻¹ ≤ ε ^ (-(1 + (α : ℝ))) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁'
      (by linarith [α.coe_nonneg] : -(1 + (α : ℝ)) ≤ -1)
  have hpow₃ : (1 : ℝ) ≤ ε ^ (-(1 + (α : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁' (by linarith [α.coe_nonneg])
  have hM₀ := norm_nonneg (Aw f)
  have hf := norm_nonneg f
  have hP : (0 : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by positivity
  have hdiv : 2 * ‖Aw f‖ / ε = 2 * (ε : ℝ)⁻¹ * ‖Aw f‖ := by ring
  rw [hdiv] at hD
  nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 6 * ε ^ (1 - (α : ℝ))),
    mul_le_mul_of_nonneg_right hpow₂ hM₀, mul_le_mul_of_nonneg_right hpow₃ hM₀,
    mul_le_mul hpow₁ hM₂ (norm_nonneg _) hP]
def Ap (hα : α ≤ 1) :
    Ac α E F hab →L[ℝ] Aa α (Ar (E := E) a b) F :=
  LinearMap.mkContinuous
    { toFun f := Aa.Au (Aw f) (Lo hα f)
      map_add' f g := Aa.ext fun p ↦ by simp [Aa.add_apply]
      map_smul' c f := Aa.ext fun p ↦ by simp [Aa.smul_apply] }
    24 fun f ↦ by
      have h := Dk hα f one_pos le_rfl
      have hD := add_nonneg (norm_nonneg (Ag f)) (NNReal.coe_nonneg
        (nnHolderNorm α (Ag f : Ar (E := E) a b → E →L[ℝ] F)))
      have hv := Kr f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Aa.norm_def,
        Aa.Bo]
      simp only [Real.one_rpow] at h
      linarith
def Aj (hα : α ≤ 1) :
    Ac α E F hab →L[ℝ] Aa α (Ar (E := E) a b) (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun f := Aa.Au (Ag f)
        (Hy hα f)
      map_add' f g := Aa.ext fun p ↦ by simp [Aa.add_apply]
      map_smul' c f := Aa.ext fun p ↦ by simp [Aa.smul_apply] }
    24 fun f ↦ by
      have h := Dk hα f one_pos le_rfl
      have hV := add_nonneg (norm_nonneg (Aw f)) (NNReal.coe_nonneg
        (nnHolderNorm α (Aw f : Ar (E := E) a b → F)))
      have hv := Kr f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Aa.norm_def,
        Aa.Bo]
      simp only [Real.one_rpow] at h
      linarith
@[simp]
lemma D7 (hα : α ≤ 1)
    (f : Ac α E F hab) :
    (Ap hα f).toBoundedContinuousFunction = Aw f := by
  simp [Ap]
@[simp]
lemma Bk (hα : α ≤ 1) (f : Ac α E F hab)
    (p : Ar (E := E) a b) : Ap hα f p = f p := by
  rw [← Aa.toBoundedContinuousFunction_apply, D7,
    Da]
@[simp]
lemma Dd (hα : α ≤ 1)
    (f : Ac α E F hab) :
    (Aj hα f).toBoundedContinuousFunction = Ag f := by
  simp [Aj]
@[simp]
lemma A7 (hα : α ≤ 1) (f : Ac α E F hab)
    (p : Ar (E := E) a b) : Aj hα f p = Ag f p := by
  rw [← Aa.toBoundedContinuousFunction_apply,
    Dd]
lemma C8 (hα : α ≤ 1)
    (f : Ac α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖Ap hα f‖ + ‖Aj hα f‖ ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖Aw f‖ := by
  rw [Aa.norm_def, Aa.norm_def, D7,
    Dd, add_assoc]
  exact (add_assoc _ _ _).symm.trans_le (Dk hα f hε hε₁)
lemma Bh (hα : α ≤ 1)
    (f : Ac α E F hab) :
    ‖Ap hα f‖ + ‖Aj hα f‖ ≤ 24 * ‖f‖ := by
  have h := C8 hα f one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at h
  linarith [Kr f]
lemma Lg (hα : α ≤ 1) (f : Ac α E F hab) :
    ‖Ap hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    (Bh hα f)
lemma I1 (hα : α ≤ 1) (f : Ac α E F hab) :
    ‖Aj hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans
    (Bh hα f)
end Ac
end A2
end
end
end Er
section F1
section
noncomputable section
namespace A2.Ac
open Set Ah
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
lemma Md (f : Ac α E F hab) (t : Icc a b) :
    ContDiff ℝ 2 (fun x ↦ f (Af x t)) := by
  have hx : _root_.fderiv ℝ (fun x ↦ f (Af x t)) =
      fun x ↦ Ag f (Af x t) := funext (f.fderiv_eq t)
  have hxx : _root_.fderiv ℝ (_root_.fderiv ℝ fun x ↦ f (Af x t)) =
      fun x ↦ Ad f (Af x t) :=
    funext (f.Jj t)
  have hc : Continuous (fun x : E ↦ Af x t) :=
    Iv.comp (continuous_id.prodMk continuous_const)
  rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (f.B2 t x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_fderiv, hxx, hx]
  exact ⟨fun x ↦ (f.Bs t x).differentiableAt,
    (Ad f).continuous.comp hc⟩
section Ir
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end Ir
end A2.Ac
namespace A2.Lx
open Set Ah
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
section Ir
variable {a' b' T : ℝ} {ha : a' = T - b} {hb : b' = T - a}
end Ir
end A2.Lx
end
end
end F1
section Ge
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
lemma Jt (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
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
lemma Km (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
    {α Kf Kg Mf Mg : ℝ≥0} {f : X → E} {g : X → F}
    (hf : HolderWith Kf α f) (hg : HolderWith Kg α g)
    (hfnorm : ∀ x, ‖f x‖ ≤ Mf) (hgnorm : ∀ x, ‖g x‖ ≤ Mg) :
    HolderWith (‖B‖₊ * (Mf * Kg + Mg * Kf)) α (fun x ↦ B (f x) (g x)) :=
  holderOnWith_univ.mp (B.Jt (hf.holderOnWith univ)
    (hg.holderOnWith univ) (fun x _ ↦ hfnorm x) (fun x _ ↦ hgnorm x))
lemma Ju (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
    {α Kf Kg Mf Mg : ℝ≥0} {f : X → E} {g : X → F} {s : Set X}
    (hf : HolderOnWith Kf α f s) (hg : HolderWith Kg α g)
    (hfnorm : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgnorm : ∀ x ∈ s, ‖g x‖ ≤ Mg) (hg0 : ∀ x ∉ s, g x = 0) :
    HolderWith (‖B‖₊ * (Mf * Kg + Mg * Kf)) α (fun x ↦ B (f x) (g x)) := by
  have hcross : ∀ x ∈ s, ∀ y ∉ s, edist (B (f x) (g x)) (B (f y) (g y)) ≤
      (‖B‖₊ * (Mf * Kg + Mg * Kf)) * edist x y ^ (α : ℝ) := by
    intro x hx y hy
    have hle : ‖B (f x) (g x) - B (f y) (g y)‖ ≤ ‖B‖ * ‖f x‖ * ‖g x - g y‖ := by
      rw [hg0 y hy, map_zero, sub_zero, sub_zero]
      exact B.le_opNorm₂ _ _
    calc
      edist (B (f x) (g x)) (B (f y) (g y)) ≤ ‖B‖₊ * ‖f x‖₊ * edist (g x) (g y) := by
        simp only [edist_nndist, nndist_eq_nnnorm]
        exact_mod_cast hle
      _ ≤ ‖B‖₊ * Mf * (Kg * edist x y ^ (α : ℝ)) := by
        gcongr
        · exact_mod_cast hfnorm x hx
        · exact hg.edist_le x y
      _ ≤ (‖B‖₊ * (Mf * Kg + Mg * Kf)) * edist x y ^ (α : ℝ) := by
        rw [← mul_assoc, mul_assoc (‖B‖₊ : ℝ≥0∞)]
        gcongr
        exact_mod_cast le_self_add
  have hboth := B.Jt hf (hg.holderOnWith s) hfnorm hgnorm
  intro x y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · exact hboth.edist_le hx hy
  · exact hcross x hx y hy
  · rw [edist_comm, edist_comm x]
    exact hcross y hy x hx
  · simp [hg0 x hx, hg0 y hy]
end ContinuousLinearMap
namespace HolderWith
variable {𝕜 X G : Type*} [NontriviallyNormedField 𝕜] [PseudoEMetricSpace X]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
end HolderWith
end
end Ge
section Hf
section
noncomputable section
open scoped NNReal BoundedContinuousFunction
open A2
namespace ContinuousLinearMap
variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ≥0}
def Iy (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) : Aa α X G :=
  Aa.Au
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ B (f x) (g x))
      ((B.continuous.comp f.continuous).clm_apply g.continuous)
      (‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
      (fun x ↦ (B.le_opNorm₂ _ _).trans (by
        gcongr
        · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
        · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)))
    (by
      simpa using (B.Km
        (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
        f.memHolder.holderWith g.memHolder.holderWith
        f.toBoundedContinuousFunction.norm_coe_le_norm
        g.toBoundedContinuousFunction.norm_coe_le_norm).memHolder)
lemma C6 (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) (x : X) :
    Iy B f g x = B (f x) (g x) := by
  simp [Iy]
lemma L3 (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) :
    ‖Iy B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  have hholder := B.Km
    (Mf := ‖f.toBoundedContinuousFunction‖₊) (Mg := ‖g.toBoundedContinuousFunction‖₊)
    f.memHolder.holderWith g.memHolder.holderWith
    f.toBoundedContinuousFunction.norm_coe_le_norm
    g.toBoundedContinuousFunction.norm_coe_le_norm
  refine (Aa.Ba
    (M := ‖B‖ * ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖)
    (by positivity) (fun x ↦ ?_)
    (by rw [funext (C6 B f g)]; simpa using hholder)).trans ?_
  · rw [C6]
    exact (B.le_opNorm₂ _ _).trans (by
      gcongr
      · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
      · simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x)
  · simp only [Aa.norm_def, NNReal.coe_mul, NNReal.coe_add, coe_nnnorm,
      Aa.coe_toBoundedContinuousFunction]
    nlinarith [mul_nonneg (norm_nonneg B)
      (mul_nonneg (NNReal.coe_nonneg (nnHolderNorm α (f : X → E)))
        (NNReal.coe_nonneg (nnHolderNorm α (g : X → F))))]
def Js (B : E →L[ℝ] F →L[ℝ] G) :
    Aa α X E →ₗ[ℝ] Aa α X F →ₗ[ℝ] Aa α X G :=
  LinearMap.mk₂ ℝ (Iy B)
    (fun f₁ f₂ g ↦ Aa.ext fun x ↦ by
      simp [C6])
    (fun c f g ↦ Aa.ext fun x ↦ by
      simp [C6])
    (fun f g₁ g₂ ↦ Aa.ext fun x ↦ by
      simp [C6])
    (fun c f g ↦ Aa.ext fun x ↦ by
      simp [C6])
def Ao (B : E →L[ℝ] F →L[ℝ] G) :
    Aa α X E →L[ℝ] Aa α X F →L[ℝ] Aa α X G :=
  (Js B).mkContinuous₂ ‖B‖ (L3 B)
@[simp]
lemma Bw (B : E →L[ℝ] F →L[ℝ] G)
    (f : Aa α X E) (g : Aa α X F) (x : X) :
    B.Ao f g x = B (f x) (g x) := by
  simp [Ao, Js, C6]
lemma Mk (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.Ao (α := α) (X := X)‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _
lemma A3 (B : E →L[ℝ] F →L[ℝ] G) (f : Aa α X E)
    (g : Aa α X F) : ‖B.Ao f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
  (B.Ao.le_opNorm₂ f g).trans (by gcongr; exact B.Mk)
lemma Ej (B : E →L[ℝ] F →L[ℝ] G) (f : Aa α X E)
    (g : Aa α X F) {s : Set X} {δ : ℝ≥0} (hf : ∀ x ∈ s, ‖f x‖ ≤ δ)
    (hg : ∀ x ∉ s, g x = 0) :
    ‖B.Ao f g‖ ≤
      ‖B‖ * (δ * ‖g‖ + nnHolderNorm α (f : X → E) * ‖g.toBoundedContinuousFunction‖) := by
  have hgM : ∀ x, ‖g x‖ ≤ ‖g.toBoundedContinuousFunction‖₊ := fun x ↦ by
    simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x
  have hsup : ‖(B.Ao f g).toBoundedContinuousFunction‖ ≤
      ‖B‖ * δ * ‖g.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [Aa.toBoundedContinuousFunction_apply, Bw]
    by_cases hx : x ∈ s
    · exact (B.le_opNorm₂ _ _).trans (by gcongr; exacts [hf x hx, hgM x])
    · rw [hg x hx, map_zero, norm_zero]
      positivity
  have hsemi : (nnHolderNorm α ((B.Ao f g).toBoundedContinuousFunction : X → G) : ℝ) ≤
      ‖B‖ * (δ * nnHolderNorm α (g : X → F) +
        ‖g.toBoundedContinuousFunction‖ * nnHolderNorm α (f : X → E)) := by
    have heq : ((B.Ao f g).toBoundedContinuousFunction : X → G) =
        fun x ↦ B (f x) (g x) := by
      funext x
      rw [Aa.toBoundedContinuousFunction_apply, Bw]
    rw [heq]
    have h := B.Ju (f.memHolder.holderWith.holderOnWith s)
      g.memHolder.holderWith (Mf := δ) (Mg := ‖g.toBoundedContinuousFunction‖₊)
      (fun x hx ↦ by simpa using hf x hx) (fun x _ ↦ by simpa using hgM x)
      (fun x hx ↦ by simpa using hg x hx)
    exact_mod_cast (by simpa using h.nnholderNorm_le :
      nnHolderNorm α (fun x ↦ B (f x) (g x)) ≤
        ‖B‖₊ * (δ * nnHolderNorm α (g : X → F) +
          ‖g.toBoundedContinuousFunction‖₊ * nnHolderNorm α (f : X → E)))
  rw [Aa.norm_def, Aa.norm_def g]
  simp only [Aa.coe_toBoundedContinuousFunction] at hsemi ⊢
  linarith
@[simp]
lemma Qo (B : E →L[ℝ] F →L[ℝ] G) :
    B.flip.Ao (α := α) (X := X) = B.Ao.flip := by
  ext f g : 2
  apply Aa.ext
  intro x
  simp
@[simp]
lemma Ql (B : E →L[ℝ] F →L[ℝ] G) (e : E) (f : F) :
    B.Ao (Aa.const (α := α) (X := X) e) (Aa.const f) =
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
end Hf
section Fj
section
noncomputable section
namespace ContinuousLinearMap
open Set A2 Ah Ac
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {a b : ℝ} {hab : a < b}
private local instance On : NormedAddCommGroup (E →L[ℝ] G) :=
  inferInstance
private local instance Ou : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] H) :=
  inferInstance
private local instance P8 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] H) :=
  inferInstance
variable (B : F →L[ℝ] G →L[ℝ] H) (hα : α ≤ 1)
def Kx (u : Ac α E F hab)
    (v : Ac α E G hab) : Aa α (Ar (E := E) a b) H :=
  B.Ao (Ap hα u) (Ap hα v)
def Fg (u : Ac α E F hab)
    (v : Ac α E G hab) : Aa α (Ar (E := E) a b) (E →L[ℝ] H) :=
  (B.precompR E).Ao (Ap hα u) (Aj hα v) +
    (B.precompL E).Ao (Aj hα u) (Ap hα v)
def Ef (u : Ac α E F hab)
    (v : Ac α E G hab) :
    Aa α (Ar (E := E) a b) (E →L[ℝ] E →L[ℝ] H) :=
  (((B.precompR E).precompR E).Ao (Ap hα u) (Ad v) +
      ((B.precompR E).precompL E).Ao (Aj hα u)
        (Aj hα v)) +
    (((B.precompL E).precompR E).Ao (Aj hα u)
        (Aj hα v) +
      ((B.precompL E).precompL E).Ao (Ad u) (Ap hα v))
def I2 (u : Ac α E F hab)
    (v : Ac α E G hab) : Aa α (Ar (E := E) a b) H :=
  B.Ao (Ap hα u) (An v) +
    B.Ao (An u) (Ap hα v)
def Bx (u : Ac α E F hab)
    (v : Ac α E G hab) : Ac α E H hab :=
  Ac.mk (Kx B hα u v).toBoundedContinuousFunction
    (Fg B hα u v).toBoundedContinuousFunction
    (Ef B hα u v) (I2 B hα u v)
    (fun t x ↦ by
      simpa [Kx, Fg, Aa.add_apply] using
        B.hasFDerivAt_of_bilinear (u.B2 t x) (v.B2 t x))
    (fun t x ↦ by
      refine ((((B.precompR E).hasFDerivAt_of_bilinear (u.B2 t x)
          (v.Bs t x)).add ((B.precompL E).hasFDerivAt_of_bilinear
          (u.Bs t x) (v.B2 t x))).congr_of_eventuallyEq
          (.of_forall fun y ↦ ?_)).congr_fderiv ?_ <;>
        simp [Fg, Ef, Aa.add_apply])
    (fun x t ↦ by
      simpa [Kx, I2, Bc, Aa.add_apply] using
        B.hasDerivWithinAt_of_bilinear (u.Cn x t) (v.Cn x t))
lemma Cj (u : Ac α E F hab)
    (v : Ac α E G hab) (p : Ar (E := E) a b) :
    Bx B hα u v p = B (u p) (v p) := by
  simp [Bx, Kx]
set_option maxHeartbeats 1600000 in
lemma Fx (u : Ac α E F hab)
    (v : Ac α E G hab) :
    ‖Bx B hα u v‖ ≤ 1200 * ‖B‖ * ‖u‖ * ‖v‖ := by
  set U := ‖u‖
  set V := ‖v‖
  set u₀ := ‖Ap hα u‖
  set u₁ := ‖Aj hα u‖
  set v₀ := ‖Ap hα v‖
  set v₁ := ‖Aj hα v‖
  set u₂ := ‖Ad u‖
  set uₜ := ‖An u‖
  set v₂ := ‖Ad v‖
  set vₜ := ‖An v‖
  have hR : ‖B.precompR E‖ ≤ ‖B‖ := norm_precompR_le _ _
  have hL : ‖B.precompL E‖ ≤ ‖B‖ := norm_precompL_le _ _
  have hRR : ‖(B.precompR E).precompR E‖ ≤ ‖B‖ := (norm_precompR_le _ _).trans hR
  have hRL : ‖(B.precompR E).precompL E‖ ≤ ‖B‖ := (norm_precompL_le _ _).trans hR
  have hLR : ‖(B.precompL E).precompR E‖ ≤ ‖B‖ := (norm_precompR_le _ _).trans hL
  have hLL : ‖(B.precompL E).precompL E‖ ≤ ‖B‖ := (norm_precompL_le _ _).trans hL
  have h₀ : ‖(Kx B hα u v).toBoundedContinuousFunction‖ ≤ ‖B‖ * u₀ * v₀ :=
    (Aa.norm_toBoundedContinuousFunction_le _).trans (B.A3 _ _)
  have h₁ : ‖(Fg B hα u v).toBoundedContinuousFunction‖ ≤
      ‖B‖ * u₀ * v₁ + ‖B‖ * u₁ * v₀ :=
    (Aa.norm_toBoundedContinuousFunction_le _).trans ((norm_add_le _ _).trans
      (add_le_add ((B.precompR E).A3 _ _ |>.trans (by gcongr))
        ((B.precompL E).A3 _ _ |>.trans (by gcongr))))
  have h₂ : ‖Ef B hα u v‖ ≤
      ‖B‖ * u₀ * v₂ + ‖B‖ * u₁ * v₁ + (‖B‖ * u₁ * v₁ + ‖B‖ * u₂ * v₀) :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        (((B.precompR E).precompR E).A3 _ _ |>.trans (by gcongr))
        (((B.precompR E).precompL E).A3 _ _ |>.trans (by gcongr))))
      ((norm_add_le _ _).trans (add_le_add
        (((B.precompL E).precompR E).A3 _ _ |>.trans (by gcongr))
        (((B.precompL E).precompL E).A3 _ _ |>.trans (by gcongr)))))
  have hₜ : ‖I2 B hα u v‖ ≤ ‖B‖ * u₀ * vₜ + ‖B‖ * uₜ * v₀ :=
    (norm_add_le _ _).trans (add_le_add (B.A3 _ _)
      (B.A3 _ _))
  have hu : u₀ + u₁ ≤ 24 * U := Bh hα u
  have hv : v₀ + v₁ ≤ 24 * V := Bh hα v
  have hu' : u₂ + uₜ ≤ U := Dc u
  have hv' : v₂ + vₜ ≤ V := Dc v
  have hB := norm_nonneg B
  have hu₀ := norm_nonneg (Ap hα u)
  have hu₁ := norm_nonneg (Aj hα u)
  have hv₀ := norm_nonneg (Ap hα v)
  have hv₁ := norm_nonneg (Aj hα v)
  have hsum : u₀ * v₀ + (u₀ * v₁ + u₁ * v₀) + (u₀ * v₂ + 2 * (u₁ * v₁) + u₂ * v₀) +
      (u₀ * vₜ + uₜ * v₀) ≤ 1200 * (U * V) := by
    nlinarith [mul_le_mul hu hv (by positivity) (by positivity),
      mul_le_mul (show u₀ ≤ 24 * U by linarith) hv' (by positivity) (by positivity),
      mul_le_mul hu' (show v₀ ≤ 24 * V by linarith) (by positivity) (by positivity)]
  rw [Ac.norm_eq, Bx, Ki, F0,
    C1, H0]
  nlinarith [mul_le_mul_of_nonneg_left hsum hB]
def A5 :
    Ac α E F hab →L[ℝ] Ac α E G hab →L[ℝ]
      Ac α E H hab :=
  (LinearMap.mk₂ ℝ (Bx B hα)
    (fun _ _ _ ↦ Ac.ext fun _ ↦ by
      simp [Cj])
    (fun _ _ _ ↦ Ac.ext fun _ ↦ by
      simp [Cj])
    (fun _ _ _ ↦ Ac.ext fun _ ↦ by
      simp [Cj])
    (fun _ _ _ ↦ Ac.ext fun _ ↦ by
      simp [Cj])).mkContinuous₂
    (1200 * ‖B‖) (Fx B hα)
lemma Cw (u : Ac α E F hab)
    (v : Ac α E G hab) :
    B.A5 hα u v = Bx B hα u v := (rfl)
@[simp]
lemma Bv (u : Ac α E F hab)
    (v : Ac α E G hab) (p : Ar (E := E) a b) :
    B.A5 hα u v p = B (u p) (v p) := by
  rw [Cw, Cj]
@[simp]
lemma Cz (u : Ac α E F hab)
    (v : Ac α E G hab) (p : Ar (E := E) a b) (h : E) :
    Ag (B.A5 hα u v) p h =
      B (u p) (Ag v p h) + B (Ag u p h) (v p) := by
  simp [Cw, Bx, Fg]
@[simp]
lemma Ch (u : Ac α E F hab)
    (v : Ac α E G hab) (p : Ar (E := E) a b) (h k : E) :
    Ad (B.A5 hα u v) p h k =
      B (u p) (Ad v p h k) + B (Ag u p h) (Ag v p k) +
        (B (Ag u p k) (Ag v p h) +
          B (Ad u p h k) (v p)) := by
  simp [Cw, Bx, Ef,
    Aa.add_apply]
@[simp]
lemma Dm (u : Ac α E F hab)
    (v : Ac α E G hab) (p : Ar (E := E) a b) :
    An (B.A5 hα u v) p =
      B (u p) (An v p) + B (An u p) (v p) := by
  simp [Cw, Bx, I2, Aa.add_apply]
lemma Ek (u : Ac α E F hab)
    (v : Ac α E G hab) :
    ‖B.A5 hα u v‖ ≤ 1200 * ‖B‖ * ‖u‖ * ‖v‖ := by
  rw [Cw]
  exact Fx B hα u v
@[simp]
lemma Oq :
    B.flip.A5 (E := E) (hab := hab) hα =
      (B.A5 hα).flip := by
  ext v u : 2
  apply Ac.ext
  intro p
  simp
end ContinuousLinearMap
end
end
end Fj
section Dq
section
noncomputable section
namespace A2.PDE
open Matrix
open scoped ContDiff Topology
section Pt
variable {n : ℕ}
def A8 (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}
lemma K0 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    A8 Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}) := by
  rw [A8]
lemma Fo {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    A8 Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ ∞ φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0} := by
  rw [K0]
section Projections
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
lemma A8.isOpen (hΩ : A8 Ω) : IsOpen Ω :=
  (Fo.mp hΩ).1
lemma A8.isBounded (hΩ : A8 Ω) : Bornology.IsBounded Ω :=
  (Fo.mp hΩ).2.1
lemma A8.isCompact_closure (hΩ : A8 Ω) :
    IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure
end Projections
end Pt
section Pq
variable {n : ℕ}
end Pq
section Jz
variable {n : ℕ}
def A9 (lam₀ Lam₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2
lemma Ck {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A9 lam₀ Lam₀ A ↔
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  rw [A9]
end Jz
section I4
variable {n : ℕ}
end I4
end A2.PDE
end
end
end Dq
section Je
open Set A2
open A2.Ah A2.Ac
open scoped NNReal
namespace OMA.Cf
open OMA.S_mo_455308
variable {n : ℕ} {a b : ℝ}
lemma In {U : Set (Q9 n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hB : Rc U) :
    A2.PDE.A8 ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' U) :=
  I5 hU hUb hB
end OMA.Cf
end Je
section Cb
section
noncomputable section
namespace A2.PDE
open Filter Function Metric Set Topology Finset Ah
open scoped NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
lemma Bb {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} {f : X → Y} {C : ℝ≥0}
    (h : ∀ a b, ‖f a - f b‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ)) : HolderWith C α f := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h a b)
section Kb
abbrev C5 (Q : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Type :=
  {p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ // p.1.space ∈ closure Q}
def C0 {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ →L[ℝ]
      Aa α (C5 Q τ) ℝ :=
  Aa.Az
    (Subtype.val : C5 Q τ → Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq])
lemma Pz {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} :
    C0 (α := α) (Q := Q) (τ := τ) =
      Aa.Az
        (Subtype.val : C5 Q τ → Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
        (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq]) := rfl
@[simp]
lemma Fr {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) (p : C5 Q τ) :
    C0 f p = f p.1 := by
  rw [Pz, Aa.Bi]
lemma K5 {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖C0 (α := α) (Q := Q) (τ := τ) f‖ ≤ ‖f‖ :=
  ((C0 (α := α) (Q := Q) (τ := τ)).le_of_opNorm_le
    (Aa.Hb
      (LipschitzWith.of_edist_le fun _ _ ↦ by simp [Subtype.edist_eq])) f).trans_eq (one_mul _)
lemma Nn (M x y : ℝ) : |min M x - min M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [min_eq_right hx, min_eq_right hy]
lemma Nm (M x y : ℝ) : |max M x - max M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [max_eq_left hx, max_eq_left hy]
lemma Oj (M x y : ℝ) :
    |max (-M) (min M x) - max (-M) (min M y)| ≤ |x - y| :=
  (Nm (-M) (min M x) (min M y)).trans (Nn M x y)
def Ev {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} (h : Aa α (C5 Q τ) ℝ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) : ℝ :=
  let M : ℝ := ‖h.toBoundedContinuousFunction‖
  let K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ) : ℝ)
  max (-M) (min M (⨅ q : C5 Q τ, h q + K * dist p q.1 ^ (α : ℝ)))
lemma Jc {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : Aa α (C5 Q τ) ℝ) (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    BddBelow (Set.range fun q : C5 Q τ ↦
      h q + (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ) : ℝ) *
        dist p q.1 ^ (α : ℝ)) := by
  refine ⟨-‖h.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq : |h q| ≤ ‖h.toBoundedContinuousFunction‖ := by
    simpa only [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm q
  have h1 := (abs_le.mp hq).1
  have h2 : 0 ≤ (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ) : ℝ) *
      dist p q.1 ^ (α : ℝ) := by positivity
  linarith
lemma K1 {α : ℝ≥0} (hα₀ : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) {p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    Ev h p = h ⟨p, hp⟩ := by
  have : Nonempty (C5 Q τ) :=
    ⟨⟨Af hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [Ax] using subset_closure hQ_ne.some_mem⟩⟩
  set M := ‖h.toBoundedContinuousFunction‖
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ) : ℝ)
  have hinf_eq : (⨅ q : C5 Q τ, h q + K * dist p q.1 ^ (α : ℝ)) = h ⟨p, hp⟩ := by
    apply le_antisymm
    · refine (ciInf_le (Jc h p) ⟨p, hp⟩).trans_eq ?_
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
  dsimp only [Ev]
  rw [hinf_eq, min_eq_right hri, max_eq_right hle]
lemma Is {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : Aa α (C5 Q τ) ℝ) (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |Ev h p| ≤ ‖h.toBoundedContinuousFunction‖ := by
  have hM : 0 ≤ ‖h.toBoundedContinuousFunction‖ := norm_nonneg _
  dsimp only [Ev]
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)
lemma G8 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) :
    HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ)) α
      (Ev h) := by
  have : Nonempty (C5 Q τ) :=
    ⟨⟨Af hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [Ax] using subset_closure hQ_ne.some_mem⟩⟩
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ) : ℝ)
  have hraw : ∀ p₁ p₂,
      (⨅ q : C5 Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) ≤
        (⨅ q : C5 Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ)) + K * dist p₁ p₂ ^ (α : ℝ) := by
    intro p₁ p₂
    have h1 : ∀ q : C5 Q τ,
        (⨅ r : C5 Q τ, h r + K * dist p₁ r.1 ^ (α : ℝ)) - K * dist p₁ p₂ ^ (α : ℝ) ≤
          h q + K * dist p₂ q.1 ^ (α : ℝ) := fun q ↦ by
      have hc := ciInf_le (Jc h p₁) q
      have htri : dist p₁ q.1 ^ (α : ℝ) ≤ dist p₁ p₂ ^ (α : ℝ) + dist p₂ q.1 ^ (α : ℝ) :=
        (Real.rpow_le_rpow dist_nonneg (dist_triangle p₁ p₂ q.1) α.coe_nonneg).trans
          (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα₀.le (by exact_mod_cast hα₁))
      have hK : 0 ≤ K := NNReal.coe_nonneg _
      nlinarith
    linarith [le_ciInf h1]
  refine Bb fun p₁ p₂ ↦ ?_
  rw [Real.norm_eq_abs]
  have h2 := hraw p₂ p₁
  rw [dist_comm p₂ p₁] at h2
  have habs_raw :
      |(⨅ q : C5 Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) -
          (⨅ q : C5 Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ))| ≤
        K * dist p₁ p₂ ^ (α : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith [hraw p₁ p₂], by linarith⟩
  exact (Oj _ _ _).trans habs_raw
def Gq {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hK := G8 hα₀ hα₁ hQ_ne hτ h
  Aa.Au
    (BoundedContinuousFunction.ofNormedAddCommGroup (Ev h) (hK.continuous hα₀)
      ‖h.toBoundedContinuousFunction‖ fun p ↦ by
        rw [Real.norm_eq_abs]; exact Is h p)
    hK.memHolder
lemma Hp {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Gq hα₀ hα₁ hQ_ne hτ h p = Ev h p :=
  rfl
@[simp]
lemma Hl {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) {p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    Gq hα₀ hα₁ hQ_ne hτ h p = h ⟨p, hp⟩ := by
  rw [Hp, K1 hα₀ hQ_ne hτ h hp]
lemma Lr {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : Aa α (C5 Q τ) ℝ) :
    ‖Gq hα₀ hα₁ hQ_ne hτ h‖ ≤ ‖h‖ := by
  have hK : HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : C5 Q τ → ℝ)) α
      (Gq hα₀ hα₁ hQ_ne hτ h :
        Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    intro p q
    simpa only [Hp] using G8 hα₀ hα₁ hQ_ne hτ h p q
  refine (Aa.Ba (norm_nonneg _) (fun p ↦ by
    rw [Real.norm_eq_abs, Hp]; exact Is h p) hK).trans_eq ?_
  exact (Aa.norm_def h).symm
def Fz {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max :=
  Af p.1.space ⟨p.1.time, (Lq.mp p.2).1, (Lq.mp p.2).2.trans hτ_le⟩
lemma Fc {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    LipschitzWith 1 (Fz (n := n) hτ_le) :=
  LipschitzWith.of_edist_le fun p q ↦ by
    have hp : (Fz hτ_le p : Ah (EuclideanSpace ℝ (Fin n))) = p.1 := by
      apply Ah.ext <;> simp [Fz, Ax, Gh]
    have hq : (Fz hτ_le q : Ah (EuclideanSpace ℝ (Fin n))) = q.1 := by
      apply Ah.ext <;> simp [Fz, Ax, Gh]
    rw [Subtype.edist_eq, Subtype.edist_eq, hp, hq]
def At {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ →L[ℝ]
      Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  Aa.Az (Fz hτ_le) (Fc hτ_le)
lemma L6 {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max) :
    At (n := n) (α := α) hτ_le =
      Aa.Az (Fz hτ_le) (Fc hτ_le) := rfl
@[simp]
lemma F3 {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (φ : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    At hτ_le φ (Af x t) =
      φ (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩) := by
  rw [L6, Aa.Bi]
  simp [Fz, Ax, Gh]
lemma Cl {α : ℝ≥0} {τ τ_max : ℝ} (hτ_le : τ ≤ τ_max)
    (φ : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ) :
    ‖At hτ_le φ‖ ≤ ‖φ‖ :=
  ((At hτ_le).le_of_opNorm_le
    (Aa.Hb (Fc hτ_le)) φ).trans_eq
    (one_mul _)
end Kb
end A2.PDE
end
end
end Cb
section Fm
section
open QuadraticMap
namespace Matrix
variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
lemma D0 (A : Matrix ι ι R) (x : ι → R) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
@[simp]
lemma Qc (c : R) (A : Matrix ι ι R) :
    (c • A).toQuadraticForm' = c • A.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm']
@[simp]
lemma Qj (A B : Matrix ι ι R) :
    (A + B).toQuadraticForm' = A.toQuadraticForm' + B.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_add]
@[simp]
lemma Pk (A : Matrix ι ι R) :
    (Aᵀ).toQuadraticForm' = A.toQuadraticForm' := by
  (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
  rw [D0, D0, dotProduct_transpose_mulVec]
@[simp]
lemma Qk (A : Matrix ι ι R) :
    (-A).toQuadraticForm' = -A.toQuadraticForm' := by
  (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
  simp [D0, neg_mulVec]
end Matrix
end
end Fm
section Fk
section
noncomputable section
namespace A2.Ac
open Set Ah
open scoped NNReal BoundedContinuousFunction
variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
section General
def Jo (hα : α ≤ 1)
    (A : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : Aa α (Ar (E := E) t₀ t₁) (F →L[ℝ] F)) :
    Ac α E F ht →L[ℝ] Aa α (Ar (E := E) t₀ t₁) F :=
  (ContinuousLinearMap.id ℝ _).Ao A ∘L Ad +
    (ContinuousLinearMap.id ℝ _).Ao B ∘L Aj hα +
    (ContinuousLinearMap.id ℝ _).Ao C ∘L Ap hα
def Ic (hα : α ≤ 1)
    (A : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : Aa α (Ar (E := E) t₀ t₁) (F →L[ℝ] F)) :
    Ac α E F ht →L[ℝ] Aa α (Ar (E := E) t₀ t₁) F :=
  An - Jo hα A B C
variable (hα : α ≤ 1)
  {A A' : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F)}
  {B B' : Aa α (Ar (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F)}
  {C C' : Aa α (Ar (E := E) t₀ t₁) (F →L[ℝ] F)}
@[simp]
lemma P9 (u : Ac α E F ht)
    (p : Ar (E := E) t₀ t₁) :
    Jo hα A B C u p =
      A p (Ad u p) + B p (Ag u p) + C p (u p) := by
  simp [Jo]
@[simp]
lemma Py (u : Ac α E F ht)
    (p : Ar (E := E) t₀ t₁) :
    Ic hα A B C u p =
      An u p - (A p (Ad u p) + B p (Ag u p) +
        C p (u p)) := by
  simp [Ic]
end General
section Euclidean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
  inferInstance
def Co
    (a : ι → ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁)
      ((EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ).Ao (a i j)
    (Aa.const ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))))
def Ct (b : ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ((EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.lsmul ℝ ℝ).Ao (b i)
    (Aa.const (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)))
omit [DecidableEq ι] in
def Cp (c : Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) (ℝ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).Ao c (Aa.const (ContinuousLinearMap.id ℝ ℝ))
@[simp]
lemma Oe
    (a : ι → ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Ar (E := EuclideanSpace ℝ ι) t₀ t₁)
    (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    Co a p H =
      ∑ i, ∑ j, a i j p * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [Co]
@[simp]
lemma Om
    (b : ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Ar (E := EuclideanSpace ℝ ι) t₀ t₁) (v : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    Ct b p v = ∑ i, b i p * v (EuclideanSpace.single i 1) := by
  simp [Ct]
omit [DecidableEq ι] in
@[simp]
lemma Of
    (c : Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : Ar (E := EuclideanSpace ℝ ι) t₀ t₁) (y : ℝ) :
    Cp c p y = c p * y := by
  simp [Cp]
@[simp]
lemma Os
    (a a' : ι → ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Co (a - a') =
      Co a - Co a' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun H ↦ by
    simp [Aa.sub_apply, sub_mul, Finset.sum_sub_distrib]
@[simp]
lemma Oz
    (b b' : ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Ct (b - b') =
      Ct b - Ct b' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [Aa.sub_apply, sub_mul, Finset.sum_sub_distrib]
omit [DecidableEq ι] in
@[simp]
lemma Ot
    (c c' : Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Cp (c - c') =
      Cp c - Cp c' :=
  Aa.ext fun p ↦ ContinuousLinearMap.ext fun y ↦ by
    simp [Aa.sub_apply, sub_mul]
def Av (hα : α ≤ 1)
    (a : ι → ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    Ac α (EuclideanSpace ℝ ι) ℝ ht →L[ℝ]
      Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ :=
  Ic hα (Co a) (Ct b)
    (Cp c)
variable (hα : α ≤ 1) {a : ι → ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b : ι → Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c : Aa α (Ar (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
@[simp]
lemma Bq
    (u : Ac α (EuclideanSpace ℝ ι) ℝ ht)
    (p : Ar (E := EuclideanSpace ℝ ι) t₀ t₁) :
    Av hα a b c u p = An u p -
      (∑ i, ∑ j, a i j p * Ad u p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i p * Ag u p (EuclideanSpace.single i 1) +
        c p * u p) := by
  simp [Av]
end Euclidean
end A2.Ac
end
end
end Fk
section C4
section
open Set
open scoped NNReal
namespace A2.PDE
open Ah Ac
def Kj (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : Prop :=
  ∀ {lam Lam : ℝ}, 0 < lam →
    ∃ C > (0 : ℝ), ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        (∀ ξ : EuclideanSpace ℝ (Fin n), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        ∀ f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
          ∃ w : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            Av hα (fun i j => Aa.const (A i j)) 0 0 w = f ∧
            ‖w‖ ≤ C * ‖f‖
end A2.PDE
end
end C4
section Dp
section
noncomputable section
namespace Jq.Analysis.Cs
open Filter Function Matrix Metric Set Topology A2 A2.PDE
open scoped ContDiff
variable {n : ℕ}
section Pn
def Eg (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  { rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hr }
def Gk {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    EuclideanSpace ℝ (Fin n) → F :=
  fun y ↦ Eg rIn rOut hrIn hr y • f y
@[simp] lemma Q1 {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    Gk rIn rOut hrIn hr f 0 = f 0 := by
  change Eg rIn rOut hrIn hr (0 : EuclideanSpace ℝ (Fin n)) • f 0 = f 0
  rw [(Eg rIn rOut hrIn hr).one_of_mem_closedBall (mem_closedBall_self hrIn.le),
    one_smul]
lemma F5 {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rIn) :
    Gk rIn rOut hrIn hr f y = f y := by
  change Eg rIn rOut hrIn hr y • f y = f y
  rw [(Eg rIn rOut hrIn hr).one_of_mem_closedBall hy, one_smul]
lemma Gf {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : rOut ≤ dist y 0) :
    Gk rIn rOut hrIn hr f y = 0 := by
  change Eg rIn rOut hrIn hr y • f y = 0
  rw [(Eg rIn rOut hrIn hr).zero_of_le_dist hy, zero_smul]
lemma J2 {F : Type*} [AddCommGroup F] [Module ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    HasCompactSupport (Gk rIn rOut hrIn hr f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut) fun y hy ↦ ?_
  by_contra hnot
  apply hy
  have hle : rOut ≤ dist y 0 := le_of_lt (not_le.mp (by simpa only [mem_closedBall] using hnot))
  exact Gf rIn rOut hrIn hr f hle
lemma J8 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut, ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (Gk rIn rOut hrIn hr f) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) rOut
  · exact ((Eg rIn rOut hrIn hr).contDiff.contDiffAt).smul (hf y hy)
  · have hgt : rOut < dist y 0 := not_le.mp (by simpa only [mem_closedBall] using hy)
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | rOut < dist z 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hev : Gk rIn rOut hrIn hr f =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact Gf rIn rOut hrIn hr f (le_of_lt (Set.mem_ofPred_eq.mp hz))
    exact contDiffAt_const.congr_of_eventuallyEq hev
end Pn
section N1
lemma Kh (j i : Fin n) :
    (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0 := by
  simp
lemma Hg {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (EuclideanSpace.proj i) f s
lemma Le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]
structure B7 (hn : 0 < n)
    (Q U : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) where
  e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  R : ℝ
  hR : 0 < R
  x₀_mem : x₀ ∈ e.source
  toFun_x₀ : e x₀ = 0
  toFun_cd : ContDiff ℝ ∞ e
  ball_sub_target : ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ⊆ e.target
  symm_maps_U : MapsTo e.symm (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) U
  symm_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), ContDiffAt ℝ ∞ e.symm y
  symm_mem_Q_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ Q ↔ 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  symm_mem_closure_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ closure Q ↔ 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  symm_mem_frontier_iff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
    e.symm y ∈ frontier Q ↔ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0
@[simp] lemma B7.symm_zero {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀) :
    C.e.symm 0 = x₀ := by
  rw [← C.toFun_x₀, C.e.left_inv C.x₀_mem]
lemma B7.closedBall_sub_ball {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀) {r : ℝ} (hr : r ≤ C.R) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
  closedBall_subset_ball (by linarith [C.hR])
lemma B7.Qt {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R)) :
    C.e (C.e.symm y) = y :=
  C.e.right_inv (C.ball_sub_target hy)
lemma Mq (hn : 0 < n) {Q U : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : A8 Q) (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U ∩ frontier Q) :
    Nonempty (B7 hn Q U x₀) := by
  obtain ⟨hQ_open, _, hQ_bdy⟩ := Fo.mp hQ
  obtain ⟨V, φ, hV_open, hx₀_V, hφ_cd, hφ_zero, hgrad_ne, hVQ⟩ := hQ_bdy x₀ hx₀.2
  have hk₀_ex : ∃ k₀ : Fin n, gradient φ x₀ k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hgrad_ne (by (first | ext k | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro k; try ext)); exact h k)
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap k₀ i_last
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    (-φ x) • EuclideanSpace.single i_last (1 : ℝ) +
    ∑ j ∈ Finset.univ.erase i_last, ((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ)
  have hΦ_coord_last : ∀ x, Φ x i_last = -φ x := fun x ↦ by
    dsimp only [Φ]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Kh, Hg]
    simp only [↓reduceIte, mul_one]
    have hsum0 : ∑ j ∈ Finset.univ.erase i_last,
        (((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ)) i_last = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i_last := (Finset.mem_erase.mp hj).1
      rw [PiLp.smul_apply, smul_eq_mul, Kh]
      simp only [hne.symm, ↓reduceIte, mul_zero]
    rw [hsum0, add_zero]
  have hΦ_x₀ : Φ x₀ = 0 := by
    (first | ext j | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro j; try ext))
    dsimp only [Φ]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hφ_zero, neg_zero, zero_mul, zero_add,
      Hg]
    have hsum0 : ∑ k ∈ Finset.univ.erase i_last,
        (((x₀ - x₀) (σ k)) • EuclideanSpace.single k (1 : ℝ)) j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hsum0]; rfl
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    refine (hφ_cd.neg.smul contDiff_const).add ?_
    refine ContDiff.sum fun j _ ↦ ?_
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - x₀) (σ j)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).contDiff.comp (contDiff_id.sub contDiff_const)
    exact hproj.smul contDiff_const
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ Φ x₀
  have hL₀_eval : ∀ v : EuclideanSpace ℝ (Fin n),
      L₀ v = (-fderiv ℝ φ x₀ v) • EuclideanSpace.single i_last (1 : ℝ) +
        ∑ j ∈ Finset.univ.erase i_last, (v (σ j)) • EuclideanSpace.single j (1 : ℝ) := by
    intro v
    have h1 : HasFDerivAt (fun x ↦ (-φ x) • EuclideanSpace.single i_last (1 : ℝ))
        ((-(fderiv ℝ φ x₀)).smulRight (EuclideanSpace.single i_last (1 : ℝ))) x₀ :=
      ((hφ_cd.differentiable (by simp) x₀).hasFDerivAt.neg).smul_const _
    have h2 : HasFDerivAt (fun x ↦ ∑ j ∈ Finset.univ.erase i_last,
          ((x - x₀) (σ j)) • EuclideanSpace.single j (1 : ℝ))
        (∑ j ∈ Finset.univ.erase i_last,
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).smulRight (EuclideanSpace.single j (1 : ℝ))) x₀ := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - x₀) (σ j))
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)) x₀ := by
        have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
          (hasFDerivAt_id (𝕜 := ℝ) x₀).sub_const x₀
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).hasFDerivAt.comp x₀ hsub
        rwa [ContinuousLinearMap.comp_id] at hcomp
      exact hp.smul_const _
    have hsum := h1.add h2
    have hfeq : L₀ = (-(fderiv ℝ φ x₀)).smulRight (EuclideanSpace.single i_last (1 : ℝ)) +
        ∑ j ∈ Finset.univ.erase i_last,
          (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).smulRight (EuclideanSpace.single j (1 : ℝ)) :=
      hsum.fderiv
    rw [hfeq]
    simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      _root_.neg_apply]
    rfl
  have hL₀_inj : Function.Injective L₀ := by
    intro v₁ v₂ hv
    have hv0 : L₀ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
    set w := v₁ - v₂
    have hw_ne : ∀ j : Fin n, j ≠ i_last → w (σ j) = 0 := fun j hj ↦ by
      have hcoord : (L₀ w) j = 0 := by rw [hv0]; rfl
      rw [hL₀_eval w] at hcoord
      have hsum_j : (∑ m ∈ Finset.univ.erase i_last,
          w (σ m) • EuclideanSpace.single m (1 : ℝ)) j = w (σ j) := by
        rw [Hg, Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [hmj.symm]
        · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim
      have hfirst : ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) j = 0 := by
        simp [hj]
      change ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) j +
        (∑ m ∈ Finset.univ.erase i_last, w (σ m) • EuclideanSpace.single m (1 : ℝ)) j = 0 at hcoord
      rw [hfirst, zero_add, hsum_j] at hcoord
      exact hcoord
    have hw_other : ∀ m : Fin n, m ≠ k₀ → w m = 0 := fun m hm ↦ by
      have hne : σ.symm m ≠ i_last := by
        intro heq
        have : m = σ i_last := (Equiv.symm_apply_eq σ).mp heq
        rw [show σ i_last = k₀ from Equiv.swap_apply_right k₀ i_last] at this
        exact hm this
      simpa using hw_ne (σ.symm m) hne
    have hw_last : (L₀ w) i_last = 0 := by rw [hv0]; rfl
    rw [hL₀_eval w] at hw_last
    have hsum0 : (∑ m ∈ Finset.univ.erase i_last,
        w (σ m) • EuclideanSpace.single m (1 : ℝ)) i_last = 0 := by
      rw [Hg]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : m ≠ i_last := (Finset.mem_erase.mp hm).1
      simp [hne.symm]
    change ((-fderiv ℝ φ x₀ w) • EuclideanSpace.single i_last (1 : ℝ)) i_last +
      (∑ m ∈ Finset.univ.erase i_last, w (σ m) • EuclideanSpace.single m (1 : ℝ)) i_last = 0
      at hw_last
    rw [hsum0, add_zero, PiLp.smul_apply, smul_eq_mul, Kh] at hw_last
    simp only [↓reduceIte, mul_one, neg_eq_zero] at hw_last
    have hinner : fderiv ℝ φ x₀ w = gradient φ x₀ k₀ * w k₀ := by
      rw [← Le, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      rw [Finset.sum_eq_single k₀]
      · ring
      · intro m _ hmk; rw [hw_other m hmk, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
    rw [hinner] at hw_last
    have hwk₀ : w k₀ = 0 := (mul_eq_zero.mp hw_last).resolve_left hk₀
    (first | ext m | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro m; try ext))
    by_cases hm : m = k₀
    · subst hm; exact hwk₀
    · exact hw_other m hm
  have hL₀_surj : Function.Surjective L₀ :=
    LinearMap.injective_iff_surjective.mp hL₀_inj
  let eL₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofBijective L₀ (LinearMap.ker_eq_bot.mpr hL₀_inj)
      (LinearMap.range_eq_top.mpr hL₀_surj)
  have hΦ_fderiv : HasFDerivAt Φ (eL₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      x₀ := (hΦ_cd.differentiable (by simp) x₀).hasFDerivAt
  let e := hΦ_cd.contDiffAt.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  have he_coe : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = Φ :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΦ_cd.contDiffAt hΦ_fderiv (by simp)
  have hx₀_src : x₀ ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_cd.contDiffAt hΦ_fderiv (by simp)
  have h0_tgt : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := by
    rw [← hΦ_x₀, ← he_coe]
    exact e.map_source hx₀_src
  have h_inv_nhds : {x : EuclideanSpace ℝ (Fin n) |
      ∃ eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ Φ x} ∈
      𝓝 x₀ := by
    have hcont_fd : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv (by simp)
    have h0_mem : {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
        ∃ eL : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = f} ∈
        𝓝 (fderiv ℝ Φ x₀) := by
      have hfd_eq : fderiv ℝ Φ x₀ = (eL₀ : _ →L[ℝ] _) := hΦ_fderiv.fderiv
      rw [hfd_eq]
      exact eL₀.nhds
    exact hcont_fd.continuousAt.preimage_mem_nhds h0_mem
  obtain ⟨U_inv, hU_inv_sub, hU_inv_open, hx₀_inv⟩ := _root_.mem_nhds_iff.mp h_inv_nhds
  let G_x : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ V ∩ U ∩ U_inv
  have hGx_open : IsOpen G_x :=
    ((e.open_source.inter hV_open).inter hU).inter hU_inv_open
  have hx₀_Gx : x₀ ∈ G_x := ⟨⟨⟨hx₀_src, hx₀_V⟩, hx₀.1⟩, hx₀_inv⟩
  let G_y : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' G_x
  have hGy_open : IsOpen G_y := e.isOpen_inter_preimage_symm hGx_open
  have h0_Gy : (0 : EuclideanSpace ℝ (Fin n)) ∈ G_y := by
    refine ⟨h0_tgt, ?_⟩
    have hsym0 : e.symm 0 = x₀ := by
      rw [← hΦ_x₀, ← he_coe, e.left_inv hx₀_src]
    change e.symm 0 ∈ G_x
    rw [hsym0]
    exact hx₀_Gx
  obtain ⟨ρ, hρ_pos, hball_Gy⟩ := Metric.isOpen_iff.mp hGy_open 0 h0_Gy
  let R : ℝ := ρ / 2
  have hR_pos : 0 < R := half_pos hρ_pos
  have h2R_sub : ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ⊆ G_y := by
    have : 2 * R = ρ := by dsimp only [R]; ring
    rw [this]; exact hball_Gy
  have hsym_Q : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      e.symm y ∈ Q ↔ 0 < y i_last := by
    intro y hy
    have hyG := h2R_sub hy
    have hxV : e.symm y ∈ V := hyG.2.1.1.2
    have hφ_eq : -φ (e.symm y) = y i_last := by
      have h1 : Φ (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hyG.1
      rw [← hΦ_coord_last, h1]
    constructor
    · intro hQ_mem
      have hlt : φ (e.symm y) < 0 := by
        have hmem : e.symm y ∈ V ∩ {x | φ x < 0} := hVQ ▸ ⟨hxV, hQ_mem⟩
        exact hmem.2
      linarith
    · intro hpos
      have hlt : φ (e.symm y) < 0 := by linarith
      have hmem : e.symm y ∈ V ∩ Q := hVQ.symm ▸ ⟨hxV, hlt⟩
      exact hmem.2
  have hsym_cl : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      e.symm y ∈ closure Q ↔ 0 ≤ y i_last := by
    intro y hy
    have hyG := h2R_sub hy
    have hxV : e.symm y ∈ V := hyG.2.1.1.2
    have hφ_eq : -φ (e.symm y) = y i_last := by
      have h1 : Φ (e.symm y) = y := by rw [← he_coe]; exact e.right_inv hyG.1
      rw [← hΦ_coord_last, h1]
    constructor
    · intro hcl
      by_contra hneg
      push Not at hneg
      have hpos_φ : 0 < φ (e.symm y) := by linarith
      let W := V ∩ {x | 0 < φ x}
      have hW_open : IsOpen W := hV_open.inter (isOpen_lt continuous_const hφ_cd.continuous)
      have hxW : e.symm y ∈ W := ⟨hxV, hpos_φ⟩
      obtain ⟨z, hzW, hzQ⟩ := _root_.mem_closure_iff.mp hcl W hW_open hxW
      have hz_mem : z ∈ V ∩ Q := ⟨hzW.1, hzQ⟩
      rw [hVQ] at hz_mem
      have h1 : 0 < φ z := hzW.2
      have h2 : φ z < 0 := hz_mem.2
      linarith
    · intro hnn
      rw [_root_.mem_closure_iff]
      intro W hW_open hxW
      have hcont_symm : ContinuousAt e.symm y := e.continuousOn_invFun.continuousAt
        (e.open_target.mem_nhds hyG.1)
      have hnhds : e.symm ⁻¹' W ∩ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ∈ 𝓝 y :=
        Filter.inter_mem (hcont_symm.preimage_mem_nhds (hW_open.mem_nhds hxW))
          (isOpen_ball.mem_nhds hy)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let y' := y + (δ / 2) • EuclideanSpace.single i_last (1 : ℝ)
      have hy'_ball : y' ∈ ball y δ := by
        rw [mem_ball, dist_eq_norm]
        dsimp only [y']
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos),
          PiLp.norm_single, norm_one, mul_one]
        linarith
      have hy'_mem := hδ_sub hy'_ball
      have hy'_pos : 0 < y' i_last := by
        dsimp only [y']
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Kh]
        simp only [↓reduceIte, mul_one]
        linarith
      exact ⟨e.symm y', hy'_mem.1, (hsym_Q y' hy'_mem.2).mpr hy'_pos⟩
  refine ⟨{
    e := e
    R := R
    hR := hR_pos
    x₀_mem := hx₀_src
    toFun_x₀ := by rw [he_coe]; exact hΦ_x₀
    toFun_cd := by rw [he_coe]; exact hΦ_cd
    ball_sub_target := fun y hy ↦ (h2R_sub hy).1
    symm_maps_U := fun y hy ↦ (h2R_sub hy).2.1.2
    symm_cd := fun y hy ↦ by
      have hyG := h2R_sub hy
      obtain ⟨eL, heL⟩ := hU_inv_sub hyG.2.2
      have hfd : HasFDerivAt e (eL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (e.symm y) := by
        rw [he_coe, heL]
        exact (hΦ_cd.differentiable (by simp) _).hasFDerivAt
      exact e.contDiffAt_symm hyG.1 hfd (by rw [he_coe]; exact hΦ_cd.contDiffAt)
    symm_mem_Q_iff := hsym_Q
    symm_mem_closure_iff := hsym_cl
    symm_mem_frontier_iff := fun y hy ↦ by
      rw [frontier, hQ_open.interior_eq, Set.mem_sdiff, hsym_cl y hy, hsym_Q y hy]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1,
        fun h ↦ ⟨h.ge, by linarith⟩⟩
  }⟩
end N1
section Nc
lemma Ky {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : B7 hn Q U x₀) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R), ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (Gk C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) f) :=
  J8 C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) fun y hy ↦
    hf y (closedBall_subset_ball (by linarith [C.hR]) hy)
def Ll {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Gk C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) C.e.symm
def Bu {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀)
    (y : EuclideanSpace ℝ (Fin n)) (k i : Fin n) : ℝ :=
  (fderiv ℝ C.e (Ll C y) (EuclideanSpace.single i 1)) k
lemma Gg {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R) :
    Ll C y = C.e.symm y :=
  F5 C.R ((3 / 2) * C.R) C.hR (by linarith [C.hR]) C.e.symm hy
lemma N5 {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀) :
    ContDiff ℝ ∞ (Ll C) :=
  Ky C C.symm_cd
lemma Ox {hn : 0 < n} {Q U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (C : B7 hn Q U x₀) (k i : Fin n) :
    ContDiff ℝ ∞ (fun y ↦ Bu C y k i) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ C.e) := C.toFun_cd.fderiv_right (m := ∞) (by simp)
  have hev : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ C.e x (EuclideanSpace.single i 1)) :=
    hfd.clm_apply contDiff_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hev).comp (N5 C)
end Nc
end Jq.Analysis.Cs
end
end
end Dp
section De
section
noncomputable section
namespace A2.PDE
open Filter Function Metric Set Topology MeasureTheory
open scoped ContDiff NNReal Interval
variable {n : ℕ}
section Qn
end Qn
section Qx
def lastIdx (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
@[simp]
lemma K2 (hn : 0 < n) : (lastIdx hn : ℕ) = n - 1 := by simp [lastIdx]
end Qx
end A2.PDE
end
end
end De
section B5
section
noncomputable section
namespace A2.PDE
open Set Metric Function Filter Topology A2 Ah Ac
open scoped NNReal BoundedContinuousFunction
variable {n : ℕ}
section K6
end K6
section Ly
lemma Dt {α : ℝ≥0} (hα : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (w : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖Aw w‖ ≤ τ * ‖w‖ ∧
    ‖Ap hα w‖ + ‖Aj hα w‖ ≤
      24 * τ ^ ((1 - (α : ℝ)) / 2) * ‖w‖ := by
  have hval : ‖Aw w‖ ≤ τ * ‖w‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := A4 hτ.le (Aw w) x)
      (f' := fun s ↦ A4 hτ.le (An w) x s)
      (s := Icc (0 : ℝ) τ) (C := ‖w‖)
      (fun s hs ↦ by
        have hd := w.Cn x ⟨s, hs⟩
        simpa only [Bc, projIcc_of_mem hτ.le hs, Da] using hd)
      (fun s hs ↦ by
        rw [Bc]; change ‖An w (Af x (projIcc 0 τ hτ.le s))‖ ≤ ‖w‖
        exact ((An w).norm_apply_le _).trans (Kq w))
      (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.le) t.2
    rw [Bn hτ.le (Aw w) x t,
      Bn hτ.le (Aw w) x ⟨0, left_mem_Icc.mpr hτ.le⟩,
      Da, Da, hw0 x, sub_zero, sub_zero,
      Real.norm_of_nonneg t.2.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg w)).trans_eq (mul_comm _ _))
  refine ⟨hval, ?_⟩
  let ε : ℝ := Real.sqrt τ
  have hε : 0 < ε := Real.sqrt_pos.mpr hτ
  have hε1 : ε ≤ 1 := Real.sqrt_le_one.mpr hτ1
  have habs := C8 hα w hε hε1
  have hpow1 : ε ^ (1 - (α : ℝ)) = τ ^ ((1 - (α : ℝ)) / 2) := by
    dsimp only [ε]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; congr 1; ring
  have hpow2 : ε ^ (-(1 + (α : ℝ))) * τ = τ ^ ((1 - (α : ℝ)) / 2) := by
    dsimp only [ε]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    conv_lhs => rhs; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc ‖Ap hα w‖ + ‖Aj hα w‖
      ≤ 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖Aw w‖ := habs
    _ ≤ 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * ε ^ (-(1 + (α : ℝ))) * (τ * ‖w‖) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ 17 * ε ^ (-(1 + (α : ℝ))))) _
    _ = 7 * ε ^ (1 - (α : ℝ)) * ‖w‖ + 17 * (ε ^ (-(1 + (α : ℝ))) * τ) * ‖w‖ := by ring
    _ = 24 * τ ^ ((1 - (α : ℝ)) / 2) * ‖w‖ := by rw [hpow1, hpow2]; ring
end Ly
end A2.PDE
end
end
end B5
section D3
section
open Finset Real
namespace A2
def C7 (t : ℝ) : ℝ :=
  smoothTransition (t + 1) - smoothTransition t
lemma Fb (t : ℝ) : C7 t = smoothTransition (t + 1) - smoothTransition t :=
  (rfl)
lemma Lm {k : ℕ∞} : ContDiff ℝ k C7 :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub smoothTransition.contDiff
lemma Jb (t : ℝ) : 0 ≤ C7 t :=
  sub_nonneg.2 (smoothTransition.monotone (by linarith))
lemma Mi (t : ℝ) : C7 t ≤ 1 := by
  have h₁ := smoothTransition.le_one (t + 1)
  have h₀ := smoothTransition.nonneg t
  rw [Fb]
  linarith
lemma E0 {t : ℝ} (ht : 1 ≤ |t|) : C7 t = 0 := by
  rcases le_abs'.1 ht with ht | ht
  · rw [Fb, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Fb, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le ht, sub_self]
lemma Hn {t : ℝ} (ht : C7 t ≠ 0) : |t| < 1 :=
  lt_of_not_ge fun h ↦ ht (E0 h)
lemma Ko (t : ℝ) {k : ℤ}
    (hk : k ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) : C7 (t - k) = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hk
  refine E0 ?_
  rcases lt_or_gt_of_ne hk.1 with h | h
  · have : (k : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    have := Int.floor_le t
    rw [le_abs]
    left
    linarith
  · have : (⌊t⌋ : ℝ) + 2 ≤ k := by
      have : ⌊t⌋ + 2 ≤ k := by omega
      exact_mod_cast this
    have := Int.lt_floor_add_one t
    rw [le_abs]
    right
    linarith
lemma L8 (t : ℝ) :
    ∑ k ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), C7 (t - k) = 1 := by
  rw [sum_pair (by omega)]
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) + 1 = t - ⌊t⌋ := by push_cast; ring
  rw [Fb, Fb, e, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (x := t - ((⌊t⌋ + 1 : ℤ) : ℝ)) (by push_cast; linarith)]
  ring
def A6 {ι : Type*} (j : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (j i : ℝ)
@[simp]
lemma Nt {ι : Type*} (j : ι → ℤ) (i : ι) : A6 j i = j i :=
  (rfl)
variable (n : ℕ)
def Ay (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, C7 (x i)
variable {n}
lemma O3 (x : EuclideanSpace ℝ (Fin n)) :
    Ay n x = ∏ i, C7 (x i) :=
  (rfl)
lemma Eh {k : ℕ∞} : ContDiff ℝ k (Ay n) :=
  contDiff_prod fun i _ ↦ Lm.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
lemma Ns (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ Ay n x :=
  prod_nonneg fun _ _ ↦ Jb _
lemma Nr (x : EuclideanSpace ℝ (Fin n)) : Ay n x ≤ 1 :=
  Finset.prod_le_one (fun _ _ ↦ Jb _) fun _ _ ↦ Mi _
lemma Ij {x : EuclideanSpace ℝ (Fin n)}
    (hx : Ay n x ≠ 0) (i : Fin n) : |x i| < 1 :=
  Hn (prod_ne_zero_iff.1 hx i (mem_univ i))
lemma Jn {x : EuclideanSpace ℝ (Fin n)}
    (hx : Ay n x ≠ 0) : ‖x‖ < √n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact .inr hn
  left
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_lt_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  calc ∑ i, ‖x i‖ ^ 2 < ∑ _i : Fin n, (1 : ℝ) := by
        refine sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_lt_one_iff_abs_lt_one, abs_abs]
        exact Ij hx i
    _ = n := by simp
lemma G4 :
    tsupport (Ay n) ⊆ Metric.closedBall 0 √n := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  rcases Jn hx with h | rfl
  · exact h.le
  · simp [Subsingleton.elim x 0]
lemma Jr : HasCompactSupport (Ay n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 √n)
    (subset_tsupport _ |>.trans G4)
lemma Gr {x c : EuclideanSpace ℝ (Fin n)}
    (h : Ay n (x - c) ≠ 0) : x ∈ Metric.closedBall c √n := by
  have := G4 (subset_tsupport _ h)
  rwa [mem_closedBall_zero_iff, ← dist_eq_norm] at this
lemma L2 (x : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun j : Fin n → ℤ ↦ Ay n (x - A6 j)) 1 := by
  classical
  let t : Fin n → Finset ℤ := fun i ↦ {⌊x i⌋, ⌊x i⌋ + 1}
  have hsum : ∑ j ∈ Fintype.piFinset t, Ay n (x - A6 j) = 1 := by
    simp only [O3, PiLp.sub_apply, Nt]
    rw [← prod_univ_sum t fun i k ↦ C7 (x i - k)]
    exact prod_eq_one fun i _ ↦ L8 (x i)
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, j i ∉ t i := by simpa [Fintype.mem_piFinset] using hj
  exact prod_eq_zero (mem_univ i) (by simpa using Ko (x i) hi)
end A2
end
end D3
section B6
section
noncomputable section
namespace A2.PDE
open Filter Function Metric Set Topology A2 Ah Ac
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction
set_option synthInstance.maxSize 512 in
local instance Pg (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
set_option synthInstance.maxSize 512 in
local instance M6 (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
set_option synthInstance.maxSize 512 in
local instance Ph (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
set_option synthInstance.maxSize 512 in
local instance M7 (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
set_option synthInstance.maxSize 512 in
local instance Kz (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
set_option synthInstance.maxSize 512 in
local instance Jl (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
section Lk
set_option synthInstance.maxSize 512 in
lemma Dg {δ s A d val : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hs : 0 < s) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hlip : val ≤ A * s⁻¹ * d) (hsup : val ≤ 2 * A) :
    val ≤ 2 * A * s⁻¹ ^ δ * d ^ δ := by
  have hrpow_eq : (d / s) ^ δ = s⁻¹ ^ δ * d ^ δ := by
    rw [div_eq_mul_inv, Real.mul_rpow hd (inv_nonneg.mpr hs.le), mul_comm]
  rcases le_or_gt d s with hle | hgt
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [mul_zero] at hlip
      exact hlip.trans (by positivity)
    · have hfrac_pos : 0 < d / s := div_pos hd_pos hs
      have hfrac_le : d / s ≤ 1 := (div_le_one hs).mpr hle
      have hpow : d / s ≤ (d / s) ^ δ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le hδ₁
      calc val ≤ A * s⁻¹ * d := hlip
        _ = A * (d / s) := by rw [div_eq_mul_inv]; ring
        _ ≤ A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow hA
        _ ≤ 2 * A * (d / s) ^ δ := by
            have hnn : 0 ≤ (d / s) ^ δ := Real.rpow_nonneg hfrac_pos.le _
            nlinarith
        _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring
  · have hge : 1 ≤ d / s := (one_le_div hs).mpr hgt.le
    have hpow : 1 ≤ (d / s) ^ δ := Real.one_le_rpow hge hδ₀.le
    calc val ≤ 2 * A := hsup
      _ = 2 * A * 1 := by ring
      _ ≤ 2 * A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring
set_option synthInstance.maxSize 512 in
lemma Db (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (Ay n) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ (Ay n)) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Ay n))) x‖ ≤ B) := by
  have hcs : HasCompactSupport (Ay n) := Jr
  have hcd : ContDiff ℝ ∞ (Ay n) := Eh
  have h1_cd : ContDiff ℝ ∞ (fderiv ℝ (Ay n)) := hcd.fderiv_right (by simp)
  have h2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (Ay n))) := h1_cd.fderiv_right (by simp)
  have h3_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ (Ay n)))) :=
    h2_cd.fderiv_right (by simp)
  obtain ⟨B₁, hB₁⟩ := h1_cd.continuous.bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := h2_cd.continuous.bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := h3_cd.continuous.bounded_above_of_compact_support
    (((hcs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨max 1 (max B₁ (max B₂ B₃)), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₂ x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hB₃ x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
set_option synthInstance.maxSize 512 in
def Ak (n : ℕ) : ℝ :=
  Classical.choose (Db n)
set_option synthInstance.maxSize 512 in
lemma Bl (n : ℕ) : 1 ≤ Ak n :=
  (Classical.choose_spec (Db n)).1
set_option synthInstance.maxSize 512 in
lemma J4 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (Ay n) x‖ ≤ Ak n :=
  (Classical.choose_spec (Db n)).2.1 x
set_option synthInstance.maxSize 512 in
lemma Hz (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (Ay n)) x‖ ≤ Ak n :=
  (Classical.choose_spec (Db n)).2.2.1 x
set_option synthInstance.maxSize 512 in
lemma Jv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Ay n))) x‖ ≤ Ak n :=
  (Classical.choose_spec (Db n)).2.2.2 x
end Lk
section P4
variable {n : ℕ}
set_option synthInstance.maxSize 512 in
def D1 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F) :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y :=
  let gBCF : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ F p.1.space)
      (hF_cont.comp ((E7 (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtype_val)) M
      fun p ↦ hM p.1.space
  have hgH : HolderWith K α (gBCF : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ → Y) := by
    intro p q
    have h1 := hK p.1.space q.1.space
    have h2 : edist p.1.space q.1.space ≤ edist p q := by
      have hlip := If (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
      simpa using hlip
    have h3 : edist p.1.space q.1.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
      ENNReal.rpow_le_rpow h2 α.coe_nonneg
    exact h1.trans (by gcongr)
  Aa.Au gBCF hgH.memHolder
set_option synthInstance.maxSize 512 in
@[simp] lemma Cq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M) (hK : HolderWith K α F)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    D1 F M K hF_cont hM hK p = F p.1.space := by
  simp [D1]
set_option synthInstance.maxSize 512 in
lemma E6 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {τ : ℝ} (F : EuclideanSpace ℝ (Fin n) → Y) (M : ℝ) (K : ℝ≥0)
    (hM0 : 0 ≤ M) (hF_cont : Continuous F) (hM : ∀ x, ‖F x‖ ≤ M)
    (hK : HolderWith K α F) :
    ‖D1 (τ := τ) F M K hF_cont hM hK‖ ≤ M + K := by
  refine Aa.Ba hM0
    (fun p ↦ by rw [Cq]; exact hM _) fun p q ↦ ?_
  rw [Cq, Cq]
  have h1 := hK p.1.space q.1.space
  have h2 : edist p.1.space q.1.space ≤ edist p q := by
    simpa using If (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) p q
  have h3 : edist p.1.space q.1.space ^ (α : ℝ) ≤ edist p q ^ (α : ℝ) :=
    ENNReal.rpow_le_rpow h2 α.coe_nonneg
  exact h1.trans (by gcongr)
set_option synthInstance.maxSize 512 in
def Bd {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  Ac.mk
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
      (hcd.continuous.comp ((E7 (E := EuclideanSpace ℝ (Fin n))).comp
        continuous_subtype_val))
      1 fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space)
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.1.space)
      ((hcd.continuous_fderiv (by norm_num)).comp
        ((E7 (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtype_val))
      M fun p ↦ hD1 p.1.space)
    (D1 (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
      ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      hD2
      (Bb fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b))
    0
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
            (hcd.continuous.comp ((E7 (E := EuclideanSpace ℝ (Fin n))).comp
              continuous_subtype_val))
            1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space) (Af y t)) = ζ := by
        funext y; simp [Ax]
      rw [hfun]
      simpa [Ax] using (hcd.differentiable (by norm_num) x).hasFDerivAt)
    (fun t x ↦ by
      have hfun :
          (fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
            (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ fderiv ℝ ζ p.1.space)
            ((hcd.continuous_fderiv (by norm_num)).comp
              ((E7 (E := EuclideanSpace ℝ (Fin n))).comp continuous_subtype_val))
            M (fun p ↦ hD1 p.1.space) (Af y t)) = fderiv ℝ ζ := by
        funext y; simp [Ax]
      rw [hfun]
      have h := Cq (α := α) (τ := τ) (fderiv ℝ (fderiv ℝ ζ)) M ⟨M, hM⟩
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
        hD2 (Bb fun a b ↦ by rw [dist_eq_norm]; exact hH2 a b)
        (Af x t)
      simp only [Ax] at h
      erw [h]
      exact ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
    (fun x t ↦ by
      have hfun :
          A4 hτ.le
            (BoundedContinuousFunction.ofNormedAddCommGroup
              (fun p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦ ζ p.1.space)
              (hcd.continuous.comp ((E7 (E := EuclideanSpace ℝ (Fin n))).comp
                continuous_subtype_val))
              1 (fun p ↦ by simpa [Real.norm_eq_abs] using hζ p.1.space)) x =
            fun _ ↦ ζ x := by
        funext s; simp [Bc, Ax]
      rw [hfun]
      simpa using hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) τ) (ζ x))
set_option synthInstance.maxSize 512 in
@[simp] lemma Jd {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Bd hτ ζ M hM hcd hζ hD1 hD2 hH2 p = ζ p.1.space := by
  simp [Bd]
set_option synthInstance.maxSize 512 in
@[simp] lemma Ec {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Ag (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2) p = fderiv ℝ ζ p.1.space := by
  simp [Bd]
set_option synthInstance.maxSize 512 in
@[simp] lemma Kv {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    An (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2) = 0 := by
  simp [Bd]
set_option synthInstance.maxSize 512 in
lemma Gc {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖Ad (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 2 * M := by
  rw [Bd, C1]
  exact (E6 _ _ _ hM _ _ _).trans (by
    change M + M ≤ 2 * M; linarith)
set_option synthInstance.maxSize 512 in
lemma Ls {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖Bd hτ ζ M hM hcd hζ hD1 hD2 hH2‖ ≤ 1 + 3 * M := by
  have hval : ‖Aw (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 1 := by
    rw [Bd, Ki]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p ↦ by
      simpa [Real.norm_eq_abs] using hζ p.1.space
  have hgrad : ‖Ag (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ M := by
    rw [Bd, F0]
    exact (BoundedContinuousFunction.norm_le hM).mpr fun p ↦ by simpa using hD1 p.1.space
  have hhess := Gc hτ ζ M hM hcd hζ hD1 hD2 hH2
  have htd : ‖An (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ = 0 := by
    rw [Kv, norm_zero]
  rw [Ac.norm_eq]
  linarith
set_option synthInstance.maxSize 512 in
lemma E3 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖Ap hα₁.le (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤
      1 + 2 * max 1 M := by
  refine (Aa.Ba (M := 1)
    (K := ⟨2 * max 1 M, by positivity⟩) zero_le_one ?_ ?_).trans_eq (by rfl)
  · intro p
    simpa [Bk, Jd, Real.norm_eq_abs] using hζ p.1.space
  · refine Bb fun p q ↦ ?_
    simp only [Bk, Jd]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Hu p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖ζ p.1.space - ζ q.1.space‖ ≤ M * ‖p.1.space - q.1.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hcd.differentiable (by norm_num) x) (fun x _ ↦ hD1 x)
        (mem_univ q.1.space) (mem_univ p.1.space)
    have hlip : ‖ζ p.1.space - ζ q.1.space‖ ≤
        max 1 M * (1 : ℝ)⁻¹ * ‖p.1.space - q.1.space‖ := by
      rw [inv_one, mul_one]
      exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (norm_nonneg _))
    have hsup : ‖ζ p.1.space - ζ q.1.space‖ ≤ 2 * max 1 M := by
      rw [Real.norm_eq_abs]
      have h1 : |ζ p.1.space - ζ q.1.space| ≤ |ζ p.1.space| + |ζ q.1.space| := abs_sub _ _
      linarith [hζ p.1.space, hζ q.1.space, le_max_left 1 M]
    have hi := Dg (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos (by positivity) (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))
set_option synthInstance.maxSize 512 in
lemma Gb {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b,
      ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ)) :
    ‖Aj hα₁.le (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)‖ ≤ 3 * M := by
  refine (Aa.Ba (M := M)
    (K := ⟨2 * M, by positivity⟩) hM ?_ ?_).trans_eq (by change M + 2 * M = 3 * M; ring)
  · intro p
    simpa [A7, Ec] using hD1 p.1.space
  · refine Bb fun p q ↦ ?_
    simp only [A7, Ec]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Hu p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    have hmv : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤ M * ‖p.1.space - q.1.space‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (fun x _ ↦ hD2 x) (mem_univ q.1.space) (mem_univ p.1.space)
    have hlip : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤
        M * (1 : ℝ)⁻¹ * ‖p.1.space - q.1.space‖ := by
      simpa using hmv
    have hsup : ‖fderiv ℝ ζ p.1.space - fderiv ℝ ζ q.1.space‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hD1 p.1.space, hD1 q.1.space])
    have hi := Dg (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁.le) one_pos hM (norm_nonneg _) hlip hsup
    rw [inv_one, Real.one_rpow, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hsp_pow (by positivity))
end P4
end A2.PDE
end
end
end B6
section Ca
section
noncomputable section
namespace A2.PDE
open Filter Function Matrix Metric Set Topology Finset A2 Ah
  Ac
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
local instance Pw :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
local instance Ov :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance
private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := inferInstance
private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := inferInstance
local instance P0 : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
local instance O2 : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
local instance Og : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
local instance M8 : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  inferInstance
section Nj
def Du (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hlt : rIn < rOut) : ContDiffBump c :=
  ⟨rIn, rOut, hrIn, hlt⟩
def Ft {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) : EuclideanSpace ℝ (Fin n) → F :=
  fun x ↦ Du c rIn rOut hrIn hlt x • f x
lemma Ik {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall c rIn) :
    Ft c rIn rOut hrIn hlt f x = f x := by
  dsimp only [Ft]
  rw [(Du c rIn rOut hrIn hlt).one_of_mem_closedBall hx, one_smul]
lemma Ez {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (f : EuclideanSpace ℝ (Fin n) → F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball c rOut) :
    Ft c rIn rOut hrIn hlt f x = 0 := by
  dsimp only [Ft]
  have hle : (Du c rIn rOut hrIn hlt).rOut ≤ dist x c :=
    not_lt.mp (mem_ball.not.mp hx)
  rw [(Du c rIn rOut hrIn hlt).zero_of_le_dist hle, zero_smul]
lemma Jk {F : Type*} [AddCommGroup F] [Module ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn)
    (hlt : rIn < rOut) (f : EuclideanSpace ℝ (Fin n) → F) :
    HasCompactSupport (Ft c rIn rOut hrIn hlt f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c rOut) fun x hx ↦
    closedBall_subset_closedBall le_rfl <| by
      by_contra hnot
      exact hx (Ez c rIn rOut hrIn hlt f
        (fun hb ↦ hnot (ball_subset_closedBall hb)))
lemma Mc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : EuclideanSpace ℝ (Fin n)) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x ∈ ball c (2 * rOut), ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (Ft c rIn rOut hrIn hlt f) := by
  let χ := Du c rIn rOut hrIn hlt
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ ball c (2 * rOut)
  · exact χ.contDiff.contDiffAt.smul (hf x hx)
  · have hgt : rOut < dist x c := by
      have hge : 2 * rOut ≤ dist x c := not_lt.mp (by simpa [mem_ball] using hx); linarith
    have hev : Ft c rIn rOut hrIn hlt f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hgt] with z hz
      exact Ez c rIn rOut hrIn hlt f
        (fun hb ↦ (not_lt.mpr (mem_ball.mp hb).le) hz)
    exact contDiffAt_const.congr_of_eventuallyEq hev
end Nj
section Pb
def Cu (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ _ _ _
lemma Mm (n : ℕ) : ‖Cu n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun H A ↦ by
    simpa [Cu] using ContinuousLinearMap.opNorm_comp_le H A
def Dl (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).flip B).comp K)
    (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp) (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp)
    (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp) (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp)).mkContinuous₂ 1 fun K B ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      calc ‖K u (B v)‖ ≤ ‖K‖ * ‖u‖ * ‖B v‖ := K.le_opNorm₂ u (B v)
        _ ≤ ‖K‖ * ‖u‖ * (‖B‖ * ‖v‖) := by gcongr; exact B.le_opNorm v
        _ = 1 * ‖K‖ * ‖B‖ * ‖u‖ * ‖v‖ := by ring
lemma L4 (n : ℕ) : ‖Dl n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _
def F2 (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
         (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
           EuclideanSpace ℝ (Fin n)) ↦
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ L).comp T)
    (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp) (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp)
    (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp) (fun _ _ _ ↦ by (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; ext _) | (ext _ : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro _; try ext) | ext _ _); simp)).mkContinuous₂ 1 fun L T ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      calc ‖L (T u v)‖ ≤ ‖L‖ * ‖T u v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖T‖ * ‖u‖ * ‖v‖) := by gcongr; exact T.le_opNorm₂ u v
        _ = 1 * ‖L‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring
lemma Nw (n : ℕ) : ‖F2 n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _
lemma Bg (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∃ K₁ K₂ : ℝ, 1 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂) ∧
      (∀ a b, ‖Φ a - Φ b‖ ≤ K₁ * ‖a - b‖) := by
  have h1 := (hΦ_cd.fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
    (hΦ_cs.fderiv ℝ)
  have h2 := ((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).continuous.bounded_above_of_compact_support ((hΦ_cs.fderiv ℝ).fderiv ℝ)
  have h3 := (((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
      (((hΦ_cs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₃, hB₃⟩ := h3
  refine ⟨max 1 B₁, max 0 (max B₂ B₃), le_max_left _ _, le_max_left _ _,
    fun x ↦ (hB₁ x).trans (le_max_right _ _),
    fun x ↦ (hB₂ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x ↦ (hB₃ x).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun a b ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hΦ_cd.differentiable (by simp) x)
    (fun x _ ↦ (hB₁ x).trans (le_max_right _ _)) (mem_univ b) (mem_univ a)
def Ks {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  D1 (fderiv ℝ Φ) K₁ ⟨2 * (K₂ + 2 * K₁), by positivity⟩
    (hΦ_cd.continuous_fderiv (by simp)) hD1
    (Bb fun a b ↦ by
      rw [dist_eq_norm]
      have hmv : ‖fderiv ℝ Φ a - fderiv ℝ Φ b‖ ≤ K₂ * ‖a - b‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ (hΦ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
          (fun x _ ↦ hD2 x) (mem_univ b) (mem_univ a)
      have hsup : ‖fderiv ℝ Φ a - fderiv ℝ Φ b‖ ≤ 2 * K₁ :=
        (norm_sub_le _ _).trans (by linarith [hD1 a, hD1 b])
      have hi := Dg (show (0 : ℝ) < (α : ℝ) from hα₀) hα₁.le one_pos
        (by positivity : 0 ≤ K₂ + 2 * K₁) (norm_nonneg (a - b))
        (hmv.trans (by nlinarith [norm_nonneg (a - b)])) (hsup.trans (by linarith))
      rw [inv_one, Real.one_rpow, mul_one] at hi
      exact hi)
lemma Eb {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Ks hα₀ hα₁ Φ hΦ_cd hK₁ hK₂ hD1 hD2 τ p = fderiv ℝ Φ p.1.space :=
  Cq _ _ _ _ _ _ p
lemma Nu {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hD1 : ∀ x, ‖fderiv ℝ Φ x‖ ≤ K₁) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (τ : ℝ) :
    ‖Ks hα₀ hα₁ Φ hΦ_cd hK₁ hK₂ hD1 hD2 τ‖ ≤ 5 * K₁ + 2 * K₂ :=
  (E6 _ _ _ hK₁ _ _ _).trans_eq (by
    change K₁ + 2 * (K₂ + 2 * K₁) = 5 * K₁ + 2 * K₂; ring)
def Kt {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) :
    Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) :=
  D1 (fderiv ℝ (fderiv ℝ Φ)) K₂ ⟨2 * K₂, by positivity⟩
    ((hΦ_cd.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)) hD2
    (Bb fun a b ↦ by
      rw [dist_eq_norm]
      have hmv : ‖fderiv ℝ (fderiv ℝ Φ) a - fderiv ℝ (fderiv ℝ Φ) b‖ ≤ K₂ * ‖a - b‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ ((hΦ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
            (by simp)).differentiable (by simp) x)
          (fun x _ ↦ hD3 x) (mem_univ b) (mem_univ a)
      have hsup : ‖fderiv ℝ (fderiv ℝ Φ) a - fderiv ℝ (fderiv ℝ Φ) b‖ ≤ 2 * K₂ :=
        (norm_sub_le _ _).trans (by linarith [hD2 a, hD2 b])
      have hi := Dg (show (0 : ℝ) < (α : ℝ) from hα₀) hα₁.le one_pos hK₂
        (norm_nonneg (a - b)) (by simpa using hmv) hsup
      rw [inv_one, Real.one_rpow, mul_one] at hi
      exact hi)
lemma Hk {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Kt hα₀ hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ p = fderiv ℝ (fderiv ℝ Φ) p.1.space :=
  Cq _ _ _ _ _ _ p
lemma Nv {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hΦ_cd : ContDiff ℝ ∞ Φ)
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K₂)
    (hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x‖ ≤ K₂)
    (τ : ℝ) :
    ‖Kt hα₀ hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ‖ ≤ 3 * K₂ :=
  (E6 _ _ _ hK₂ _ _ _).trans_eq (by change K₂ + 2 * K₂ = 3 * K₂; ring)
def Ff (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) : ℝ≥0 :=
  ⟨(Bg Φ hΦ_cd hΦ_cs).choose,
    by linarith [(Bg Φ hΦ_cd hΦ_cs).choose_spec.choose_spec.1]⟩
lemma Qi (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) (τ : ℝ) :
    LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ) := by
  let hb := Bg Φ hΦ_cd hΦ_cs
  have hK₁ : 1 ≤ Ff Φ hΦ_cd hΦ_cs := by
    dsimp only [Ff]
    exact_mod_cast hb.choose_spec.choose_spec.1
  have hΦ_lip : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) Φ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      change ‖Φ a - Φ b‖ ≤
        (Bg Φ hΦ_cd hΦ_cs).choose * ‖a - b‖
      exact hb.choose_spec.choose_spec.2.2.2.2.2 a b
  simpa only [max_eq_left hK₁] using B3 (a := 0) (b := τ) hΦ_lip
lemma I7 {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.1.space)
    (hm : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y ↦ ((Aw v).compContinuous ⟨_, hm.continuous⟩) (Af y t))
      ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).Ao
          (Aa.Az _ hm (Aj hα₁.le v))
          d1).toBoundedContinuousFunction) (Af x t))
      x := by
  have h1 := (v.B2 t (Φ x)).comp x
    (hΦ_cd.differentiable (by simp) x).hasFDerivAt
  refine (h1.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [Bj]
  · (first | ext w | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro w; try ext))
    rw [Aa.coe_toBoundedContinuousFunction, ContinuousLinearMap.Bw,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      Aa.Bi, A7, hd1,
      Bj, Ax]
    rfl
lemma Fw {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.1.space)
    (hd2 : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.1.space)
    (hm : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).deriv₂
      (Ag v (Af (Φ x) t), fderiv ℝ Φ x)).comp
      (((Ad v (Af (Φ x) t)).comp (fderiv ℝ Φ x)).prod
        (fderiv ℝ (fderiv ℝ Φ) x)) =
    ((Dl n).Ao
        ((Cu n).Ao
          (Aa.Az _ hm (Ad v)) d1) d1 +
      (F2 n).Ao
        (Aa.Az _ hm (Aj hα₁.le v)) d2) (Af x t) := by
  (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro u; ext w) | (ext u : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro w; try ext) | ext u w)
  have hslp : A0 (a := 0) (b := τ) Φ (Af x t) = Af (Φ x) t := by
    apply Subtype.ext; apply Ah.ext <;> simp [Bj]
  have hrhs1 : ((Dl n).Ao
      ((Cu n).Ao
        (Aa.Az _ hm (Ad v)) d1) d1) (Af x t) u w =
      Ad v (Af (Φ x) t) (fderiv ℝ Φ x u) (fderiv ℝ Φ x w) := by
    rw [ContinuousLinearMap.Bw, ContinuousLinearMap.Bw]
    dsimp only [Dl, Cu]
    simp only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    rw [Aa.Bi, hslp, hd1 (Af x t), Ax]
  have hrhs2 : ((F2 n).Ao
      (Aa.Az _ hm (Aj hα₁.le v)) d2) (Af x t) u w =
      Ag v (Af (Φ x) t) (fderiv ℝ (fderiv ℝ Φ) x u w) := by
    rw [ContinuousLinearMap.Bw]
    dsimp only [F2]
    simp only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    rw [Aa.Bi, A7, hslp, hd2 (Af x t),
      Ax]
  rw [Aa.add_apply, _root_.add_apply, _root_.add_apply, hrhs1, hrhs2]
  change (Ag v (Af (Φ x) t)) ((fderiv ℝ (fderiv ℝ Φ) x) u w) +
      ((Ad v (Af (Φ x) t)).comp (fderiv ℝ Φ x) u) (fderiv ℝ Φ x w) =
    Ad v (Af (Φ x) t) (fderiv ℝ Φ x u) (fderiv ℝ Φ x w) +
      Ag v (Af (Φ x) t) (fderiv ℝ (fderiv ℝ Φ) x u w)
  rw [add_comm]; rfl
lemma Hh {α : ℝ≥0} (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (d1 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)))
    (hd1 : ∀ p, d1 p = fderiv ℝ Φ p.1.space)
    (hd2 : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.1.space)
    (hm : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ))
    (t : Icc (0 : ℝ) τ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y ↦ (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).Ao
          (Aa.Az _ hm (Aj hα₁.le v))
          d1).toBoundedContinuousFunction) (Af y t))
      (((Dl n).Ao
          ((Cu n).Ao
            (Aa.Az _ hm (Ad v)) d1) d1 +
        (F2 n).Ao
          (Aa.Az _ hm (Aj hα₁.le v)) d2) (Af x t))
      x := by
  have hdg : HasFDerivAt (fun y ↦ Ag v (Af (Φ y) t))
      ((Ad v (Af (Φ x) t)).comp (fderiv ℝ Φ x)) x :=
    (v.Bs t (Φ x)).comp x
      (hΦ_cd.differentiable (by simp) x).hasFDerivAt
  have hdf : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    ((hΦ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hcomp := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt_of_bilinear hdg hdf
  refine (hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv
    (Fw hα₁ Φ hΦ_cd hΦ_cs hτ v d1 d2 hd1 hd2 hm t x)
  (first | ext w | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro w; try ext))
  rw [Aa.coe_toBoundedContinuousFunction, ContinuousLinearMap.Bw,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    Aa.Bi, A7, hd1,
    Bj, Ax]
  rfl
def Bf {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  let hb := Bg Φ hΦ_cd hΦ_cs
  let hm := Qi Φ hΦ_cd hΦ_cs τ
  let d1 := Ks hα₀ hα₁ Φ hΦ_cd (by linarith [hb.choose_spec.choose_spec.1])
      hb.choose_spec.choose_spec.2.1 hb.choose_spec.choose_spec.2.2.1
      hb.choose_spec.choose_spec.2.2.2.1 τ
  let d2 := Kt hα₀ hα₁ Φ hΦ_cd hb.choose_spec.choose_spec.2.1
      hb.choose_spec.choose_spec.2.2.2.1 hb.choose_spec.choose_spec.2.2.2.2.1 τ
  let Dv_m := Aa.Az _ hm (Aj hα₁.le v)
  let D2v_m := Aa.Az _ hm (Ad v)
  let uVal := (Aw v).compContinuous ⟨_, hm.continuous⟩
  let uGrad := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).Ao Dv_m d1).toBoundedContinuousFunction
  let uHess := (Dl n).Ao
      ((Cu n).Ao D2v_m d1) d1 +
      (F2 n).Ao Dv_m d2
  let uTime := Aa.Az _ hm (An v)
  Ac.mk uVal uGrad uHess uTime
    (I7 hα₁ Φ hΦ_cd hΦ_cs hτ v d1
      (Eb hα₀ hα₁ Φ hΦ_cd _ _ _ _ τ) hm)
    (Hh hα₁ Φ hΦ_cd hΦ_cs hτ v d1 d2
      (Eb hα₀ hα₁ Φ hΦ_cd _ _ _ _ τ)
      (Hk hα₀ hα₁ Φ hΦ_cd _ _ _ τ) hm)
    (fun x t ↦ by
      have h := v.Cn (Φ x) t
      have hf : A4 hτ.le uVal x = A4 hτ.le (Aw v) (Φ x) := by
        funext s; simp [uVal, Bc, Bj]
      have hd : uTime (Af x t) = An v (Af (Φ x) t) := by
        dsimp only [uTime]; rw [Aa.Bi, Bj]
      rw [hf, hd]; exact h)
@[simp] lemma Gl {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p = v (A0 Φ p) := by
  change Aw (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p = Aw v (A0 Φ p)
  rw [Bf, Ki]; rfl
lemma Lu {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    An (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p =
      An v (A0 Φ p) := by
  rw [Bf, H0, Aa.Bi]
lemma G2 {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) (w : EuclideanSpace ℝ (Fin n)) :
    Ag (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p w =
      Ag v (A0 Φ p) (fderiv ℝ Φ p.1.space w) := by
  rw [Bf, F0]
  simp only [Aa.coe_toBoundedContinuousFunction, ContinuousLinearMap.Bw,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rw [Aa.Bi, A7, Eb]
lemma Io {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    Ad (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p u w =
      Ad v (A0 Φ p)
          (fderiv ℝ Φ p.1.space u) (fderiv ℝ Φ p.1.space w) +
        Ag v (A0 Φ p) (fderiv ℝ (fderiv ℝ Φ) p.1.space u w) := by
  rw [Bf, C1]
  dsimp only [Dl, Cu, F2]
  simp only [Aa.add_apply, ContinuousLinearMap.Bw, _root_.add_apply,
    LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [Aa.Bi, Aa.Bi,
    A7, Eb, Hk]
lemma Gs {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ) {K₁ D₁ : ℝ}
    (hK₁ : 1 ≤ K₁)
    (hm : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ))
    (d1 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1_eq : ∀ p, d1 p = fderiv ℝ Φ p.1.space) (hd1_le : ‖d1‖ ≤ D₁)
    (hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖Aa.Az (A0 (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖) :
    ‖Aj hα₁.le (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
      K₁ * D₁ * ‖Aj hα₁.le v‖ := by
  let Bcomp := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
  let Dv_m := Aa.Az (A0 (a := 0) (b := τ) Φ) hm
    (Aj hα₁.le v)
  have heq : Aj hα₁.le (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) =
      Bcomp.Ao Dv_m d1 := by
    (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; ext u) | (ext p : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro u; try ext) | ext p u); rw [A7, ContinuousLinearMap.Bw]
    change Ag (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v) p u = (Dv_m p).comp (d1 p) u
    rw [ContinuousLinearMap.comp_apply, Aa.Bi,
      A7, hd1_eq p]
    exact G2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p u
  rw [heq]
  have hclm : ‖Bcomp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun A B ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hDv_le : ‖Dv_m‖ ≤ K₁ * ‖Aj hα₁.le v‖ := hcomp_le _
  have hK₁_nn : 0 ≤ K₁ := by linarith [hK₁]
  calc ‖Bcomp.Ao Dv_m d1‖ ≤ ‖Bcomp‖ * ‖Dv_m‖ * ‖d1‖ := Bcomp.A3 _ _
    _ ≤ 1 * (K₁ * ‖Aj hα₁.le v‖) * D₁ :=
        mul_le_mul (mul_le_mul hclm hDv_le (norm_nonneg _) zero_le_one)
          hd1_le (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg hK₁_nn (norm_nonneg _)))
    _ = K₁ * D₁ * ‖Aj hα₁.le v‖ := by ring
set_option maxHeartbeats 1600000 in
lemma Gu {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ) {K₁ D₁ D₂ : ℝ}
    (hm : LipschitzWith (Ff Φ hΦ_cd hΦ_cs) (A0 (a := 0) (b := τ) Φ))
    (d1 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (d2 : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hd1_eq : ∀ p, d1 p = fderiv ℝ Φ p.1.space)
    (hd2_eq : ∀ p, d2 p = fderiv ℝ (fderiv ℝ Φ) p.1.space)
    (hd1_le : ‖d1‖ ≤ D₁) (hd2_le : ‖d2‖ ≤ D₂)
    (hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖Aa.Az (A0 (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖) :
    ‖Ad (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
      K₁ * D₁ ^ 2 * ‖Ad v‖ + K₁ * D₂ * ‖Aj hα₁.le v‖ := by
  let hsp := (Bg Φ hΦ_cd hΦ_cs).choose_spec.choose_spec
  have hd1_def : Ks hα₀ hα₁ Φ hΦ_cd (by linarith [hsp.1])
      hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 τ = d1 := by
    (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext)); rw [Eb, hd1_eq p]
  have hd2_def : Kt hα₀ hα₁ Φ hΦ_cd hsp.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 τ = d2 := by
    (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext)); rw [Hk, hd2_eq p]
  rw [Bf, C1, hd1_def, hd2_def]
  let Dv_m := Aa.Az (A0 (a := 0) (b := τ) Φ) hm
    (Aj hα₁.le v)
  let D2v_m := Aa.Az (A0 (a := 0) (b := τ) Φ) hm
    (Ad v)
  have hA2 :=
    (Dl n).A3 ((Cu n).Ao D2v_m d1) d1
  have hB := (F2 n).A3 Dv_m d2
  have hbL := Mm n
  have hbR := L4 n
  have hbP := Nw n
  have hDv_le : ‖Dv_m‖ ≤ K₁ * ‖Aj hα₁.le v‖ := hcomp_le _
  have hD2_le : ‖D2v_m‖ ≤ K₁ * ‖Ad v‖ := hcomp_le _
  have hD1_nn : 0 ≤ D₁ := (norm_nonneg d1).trans hd1_le
  have hK1_nn : 0 ≤ K₁ * ‖Ad v‖ := (norm_nonneg D2v_m).trans hD2_le
  have hK1v_nn : 0 ≤ K₁ * ‖Aj hα₁.le v‖ := (norm_nonneg Dv_m).trans hDv_le
  have h1 : ‖(Dl n).Ao ((Cu n).Ao D2v_m d1) d1‖ ≤
      K₁ * D₁ ^ 2 * ‖Ad v‖ := by
    calc _ ≤ ‖Dl n‖ * ‖(Cu n).Ao D2v_m d1‖ * ‖d1‖ := hA2
      _ ≤ 1 * (‖Cu n‖ * ‖D2v_m‖ * ‖d1‖) * D₁ := by
          gcongr; exact (Cu n).A3 D2v_m d1
      _ ≤ 1 * (1 * (K₁ * ‖Ad v‖) * D₁) * D₁ := by gcongr
      _ = K₁ * D₁ ^ 2 * ‖Ad v‖ := by ring
  have h2 : ‖(F2 n).Ao Dv_m d2‖ ≤ K₁ * D₂ * ‖Aj hα₁.le v‖ := by
    calc _ ≤ ‖F2 n‖ * ‖Dv_m‖ * ‖d2‖ := hB
      _ ≤ 1 * (K₁ * ‖Aj hα₁.le v‖) * D₂ := by gcongr
      _ = K₁ * D₂ * ‖Aj hα₁.le v‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)
set_option maxHeartbeats 1600000 in
lemma Kd {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∃ C_pb : ℝ, 0 < C_pb ∧ ∀ {τ : ℝ} (hτ : 0 < τ)
      (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ),
      ‖Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v‖ ≤ C_pb * ‖v‖ ∧
      ‖Ap hα₁.le (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ +
        ‖Aj hα₁.le (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤
        C_pb * (‖Ap hα₁.le v‖ + ‖Aj hα₁.le v‖) := by
  classical
  let hb := Bg Φ hΦ_cd hΦ_cs
  let K₁ : ℝ := hb.choose
  let K₂ : ℝ := hb.choose_spec.choose
  have hspec := hb.choose_spec.choose_spec
  have hK₁ : 1 ≤ K₁ := hspec.1
  have hK₂ : 0 ≤ K₂ := hspec.2.1
  have hD1 := hspec.2.2.1
  have hD2 := hspec.2.2.2.1
  have hD3 := hspec.2.2.2.2.1
  let D₁ := 5 * K₁ + 2 * K₂
  let D₂ := 3 * K₂
  have hD₁_pos : 0 < D₁ := by positivity
  let C_pb : ℝ := max (1 + 2 * K₁ + K₁ * D₁ ^ 2 + 24 * K₁ * D₂) (2 * K₁ * D₁ + 1)
  refine ⟨C_pb, by positivity, fun {τ} hτ v ↦ ?_⟩
  let hm := Qi Φ hΦ_cd hΦ_cs τ
  have hcomp_le : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y),
      ‖Aa.Az (A0 (a := 0) (b := τ) Φ) hm f‖ ≤ K₁ * ‖f‖ := by
    intro Y _ _ f
    have h1 := (Aa.Az (A0 (a := 0) (b := τ) Φ) hm).le_of_opNorm_le
      (Aa.Dx hm) f
    have hKcoe : ((Ff Φ hΦ_cd hΦ_cs : ℝ≥0) : ℝ) = K₁ := rfl
    have h2 : max (1 : ℝ) (((Ff Φ hΦ_cd hΦ_cs : ℝ≥0) : ℝ) ^ (α : ℝ)) ≤ K₁ := by
      rw [hKcoe]
      refine max_le hK₁ ?_
      exact (Real.rpow_le_rpow_of_exponent_le hK₁ (by exact_mod_cast hα₁.le)).trans_eq
        (Real.rpow_one K₁)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
  set w := Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v
  let d1 := Ks hα₀ hα₁ Φ hΦ_cd (by linarith) hK₂ hD1 hD2 τ
  let d2 := Kt hα₀ hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ
  have hd1_le : ‖d1‖ ≤ D₁ := Nu hα₀ hα₁ Φ hΦ_cd (by linarith) hK₂ hD1 hD2 τ
  have hd2_le : ‖d2‖ ≤ D₂ := Nv hα₀ hα₁ Φ hΦ_cd hK₂ hD2 hD3 τ
  have hval_le : ‖Aw w‖ ≤ ‖Aw v‖ := by
    change ‖Aw (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤ ‖Aw v‖
    rw [Bf, Ki]; exact BoundedContinuousFunction.norm_compContinuous_le _ _
  have hgrad_le : ‖Ag w‖ ≤ K₁ * ‖Ag v‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    change ‖Ag w p‖ ≤ _
    have hpt : Ag w p =
        (Ag v (A0 Φ p)).comp (fderiv ℝ Φ p.1.space) := by
      (first | ext u | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro u; try ext)); exact G2 hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v p u
    rw [hpt]
    calc ‖(Ag v (A0 Φ p)).comp (fderiv ℝ Φ p.1.space)‖
        ≤ ‖Ag v (A0 Φ p)‖ * ‖fderiv ℝ Φ p.1.space‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Ag v‖ * K₁ :=
          mul_le_mul ((Ag v).norm_coe_le_norm _) (hD1 _) (norm_nonneg _) (norm_nonneg _)
      _ = K₁ * ‖Ag v‖ := mul_comm _ _
  have htime_le : ‖An w‖ ≤ K₁ * ‖An v‖ := by
    change ‖An (Bf hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v)‖ ≤ _
    rw [Bf, H0]; exact hcomp_le (An v)
  have hDvh_24 : ‖Aj hα₁.le v‖ ≤ 24 * ‖v‖ := by
    have := Bh hα₁.le v
    linarith [norm_nonneg (Ap hα₁.le v)]
  have hhess_le : ‖Ad w‖ ≤
      K₁ * D₁ ^ 2 * ‖Ad v‖ + K₁ * D₂ * ‖Aj hα₁.le v‖ :=
    Gu hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v hm d1 d2
      (Eb hα₀ hα₁ Φ hΦ_cd _ _ _ _ τ) (Hk hα₀ hα₁ Φ hΦ_cd _ _ _ τ)
      hd1_le hd2_le hcomp_le
  have hlow_val : ‖Ap hα₁.le w‖ ≤ K₁ * ‖Ap hα₁.le v‖ := by
    have heq : Ap hα₁.le w =
        Aa.Az (A0 (a := 0) (b := τ) Φ) hm
          (Ap hα₁.le v) := by
      (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext)); dsimp only [w]
      rw [Bk, Gl,
        Aa.Bi, Bk]
    rw [heq]; exact hcomp_le _
  have hlow_grad : ‖Aj hα₁.le w‖ ≤ K₁ * D₁ * ‖Aj hα₁.le v‖ :=
    Gs hα₀ hα₁ Φ hΦ_cd hΦ_cs hτ v hK₁ hm d1
      (Eb hα₀ hα₁ Φ hΦ_cd _ _ _ _ τ) hd1_le hcomp_le
  constructor
  · have hnv := Ac.norm_eq v
    have hV_le : ‖Aw v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (Ag v), norm_nonneg (Ad v),
        norm_nonneg (An v)]
    have hG_le : ‖Ag v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (Aw v), norm_nonneg (Ad v),
        norm_nonneg (An v)]
    have hD2_le : ‖Ad v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (Aw v), norm_nonneg (Ag v),
        norm_nonneg (An v)]
    have hT_le : ‖An v‖ ≤ ‖v‖ := by
      linarith only [hnv, norm_nonneg (Aw v), norm_nonneg (Ag v),
        norm_nonneg (Ad v)]
    calc ‖w‖ = ‖Aw w‖ + ‖Ag w‖ + (‖Ad w‖ + ‖An w‖) :=
          Ac.norm_eq w
      _ ≤ ‖Aw v‖ + K₁ * ‖Ag v‖ +
            ((K₁ * D₁ ^ 2 * ‖Ad v‖ + K₁ * D₂ * ‖Aj hα₁.le v‖) +
              K₁ * ‖An v‖) :=
          add_le_add (add_le_add hval_le hgrad_le) (add_le_add hhess_le htime_le)
      _ ≤ ‖v‖ + K₁ * ‖v‖ + ((K₁ * D₁ ^ 2 * ‖v‖ + 24 * K₁ * D₂ * ‖v‖) + K₁ * ‖v‖) := by
          have h1 : K₁ * ‖Ag v‖ ≤ K₁ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hG_le (by linarith only [hK₁])
          have h2 : K₁ * D₁ ^ 2 * ‖Ad v‖ ≤ K₁ * D₁ ^ 2 * ‖v‖ :=
            mul_le_mul_of_nonneg_left hD2_le (by positivity)
          have h3 : K₁ * D₂ * ‖Aj hα₁.le v‖ ≤ 24 * K₁ * D₂ * ‖v‖ :=
            (mul_le_mul_of_nonneg_left hDvh_24 (by positivity)).trans_eq (by ring)
          have h4 : K₁ * ‖An v‖ ≤ K₁ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hT_le (by linarith only [hK₁])
          gcongr
      _ = (1 + 2 * K₁ + K₁ * D₁ ^ 2 + 24 * K₁ * D₂) * ‖v‖ := by ring
      _ ≤ C_pb * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · have h_nn : 0 ≤ K₁ * D₁ := by positivity
    have h_cb : K₁ ≤ C_pb := (le_mul_of_one_le_right (by linarith only [hK₁])
      (by change (1 : ℝ) ≤ 5 * K₁ + 2 * K₂; linarith only [hK₁, hK₂])).trans
      ((by linarith only [h_nn] : K₁ * D₁ ≤ 2 * K₁ * D₁ + 1).trans (le_max_right _ _))
    have h_cb2 : K₁ * D₁ ≤ C_pb :=
      (by linarith only [h_nn] : K₁ * D₁ ≤ 2 * K₁ * D₁ + 1).trans (le_max_right _ _)
    have hv_nn := norm_nonneg (Ap hα₁.le v)
    have hg_nn := norm_nonneg (Aj hα₁.le v)
    calc ‖Ap hα₁.le w‖ + ‖Aj hα₁.le w‖
        ≤ K₁ * ‖Ap hα₁.le v‖ + K₁ * D₁ * ‖Aj hα₁.le v‖ :=
          add_le_add hlow_val hlow_grad
      _ ≤ C_pb * ‖Ap hα₁.le v‖ + C_pb * ‖Aj hα₁.le v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h_cb hv_nn)
            (mul_le_mul_of_nonneg_right h_cb2 hg_nn)
      _ = C_pb * (‖Ap hα₁.le v‖ + ‖Aj hα₁.le v‖) := by ring
end Pb
section Ni
lemma F7 {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (v : Ac α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖(Ad v).toBoundedContinuousFunction‖ ≤ τ ^ ((α : ℝ) / 2) * ‖v‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
  let t₀ : Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ.le⟩
  have hslice0 : (fun y : EuclideanSpace ℝ (Fin n) ↦ v (Af y t₀)) = 0 := by
    funext y; exact hv0 y
  have hgrad0 : (fun y : EuclideanSpace ℝ (Fin n) ↦ Ag v (Af y t₀)) = 0 := by
    funext y
    rw [← (v.B2 t₀ y).fderiv, hslice0]
    simp
  have hd2_0 : Ad v (Af x t₀) = 0 := by
    rw [← (v.Bs t₀ x).fderiv, hgrad0]; simp
  have hh := (Ad v).holderWith (Af x t) (Af x t₀)
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
  have hreal : dist (Ad v (Af x t)) (Ad v (Af x t₀)) ≤
      (nnHolderNorm α (Ad v : _ → _) : ℝ) *
        dist (Af x t) (Af x t₀) ^ (α : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  rw [hd2_0, dist_zero_right] at hreal
  have hdist : dist (Af x t) (Af x t₀) ≤ τ ^ (1 / 2 : ℝ) := by
    have he := Fv (E := EuclideanSpace ℝ (Fin n)) (a := 0) (b := τ) x x t t₀
    rw [edist_self, zero_add, edist_dist, Subtype.edist_eq, edist_dist] at he
    have hdt : dist (t : ℝ) (t₀ : ℝ) ≤ τ := by
      rw [Real.dist_eq]; dsimp only [t₀]; rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
    have he_le : ENNReal.ofReal (dist (t : ℝ) (t₀ : ℝ) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (τ ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg hdt (by norm_num))
    rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at he_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (he.le.trans he_le)
  have hpow : dist (Af x t) (Af x t₀) ^ (α : ℝ) ≤ τ ^ ((α : ℝ) / 2) := by
    calc dist (Af x t) (Af x t₀) ^ (α : ℝ)
        ≤ (τ ^ (1 / 2 : ℝ)) ^ (α : ℝ) := Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
      _ = τ ^ ((1 / 2 : ℝ) * (α : ℝ)) := (Real.rpow_mul hτ.le _ _).symm
      _ = τ ^ ((α : ℝ) / 2) := by ring_nf
  have hnn : (nnHolderNorm α (Ad v : _ → _) : ℝ) ≤ ‖v‖ := by
    have h1 : (nnHolderNorm α (Ad v : _ → _) : ℝ) ≤
        ‖Ad v‖ := by
      simpa only [Aa.coe_toBoundedContinuousFunction] using
        (Ad v).Fp
    have hnv := Ac.norm_eq v
    have h2 : ‖Ad v‖ ≤ ‖v‖ := by
      linarith [hnv, norm_nonneg (Aw v), norm_nonneg (Ag v),
        norm_nonneg (An v)]
    exact h1.trans h2
  rw [Aa.toBoundedContinuousFunction_apply]
  exact (hreal.trans (mul_le_mul hnn hpow (Real.rpow_nonneg dist_nonneg _)
    (norm_nonneg v))).trans_eq (mul_comm _ _)
lemma Q3 {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α β : ℝ≥0} (hαβ : α ≤ β) (φ : Aa β X Y) :
    HolderWith ⟨2 * ‖φ‖, by positivity⟩ α (φ : X → Y) :=
  Bb fun p q ↦ by
    rcases le_or_gt (dist p q) 1 with hle | hgt
    · have hh := φ.holderWith p q
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : ‖φ p - φ q‖ ≤ (nnHolderNorm β (φ : X → Y) : ℝ) * dist p q ^ (β : ℝ) := by
        simpa [dist_eq_norm] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      have hpow : dist p q ^ (β : ℝ) ≤ dist p q ^ (α : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd0 | hdpos
        · rw [← hd0]
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ α by positivity) with hα0 | hαpos
          · rw [← hα0, Real.rpow_zero]; exact Real.zero_rpow_le_one _
          · rw [Real.zero_rpow hαpos.ne']
            exact le_of_eq (Real.zero_rpow (lt_of_lt_of_le hαpos (by exact_mod_cast hαβ)).ne')
        · exact Real.rpow_le_rpow_of_exponent_ge hdpos hle (by exact_mod_cast hαβ)
      have hnn : (nnHolderNorm β (φ : X → Y) : ℝ) ≤ ‖φ‖ := by
        simpa only [Aa.coe_toBoundedContinuousFunction] using φ.Fp
      calc ‖φ p - φ q‖ ≤ (nnHolderNorm β (φ : X → Y) : ℝ) * dist p q ^ (β : ℝ) := hreal
        _ ≤ ‖φ‖ * dist p q ^ (α : ℝ) :=
            mul_le_mul hnn hpow (Real.rpow_nonneg dist_nonneg _) (norm_nonneg φ)
        _ ≤ (2 * ‖φ‖) * dist p q ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [norm_nonneg φ])
              (Real.rpow_nonneg dist_nonneg _)
    · have h1 : 1 ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt.le α.coe_nonneg
      calc ‖φ p - φ q‖ ≤ ‖φ p‖ + ‖φ q‖ := norm_sub_le _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_apply_le p) (φ.norm_apply_le q)
        _ = 2 * ‖φ‖ * 1 := by ring
        _ ≤ (2 * ‖φ‖) * dist p q ^ (α : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
lemma Ga {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : ℝ≥0} (B : Y →L[ℝ] Z →L[ℝ] ℝ) {K_B : ℝ} (hKB : ‖B‖ ≤ K_B)
    (φ : Aa α X Y) (φ₀ : Y) (ζ : Aa α X ℝ) (M : Aa α X Z)
    {S : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hζ_le : ∀ p, ‖ζ p‖ ≤ 1) (hζ_supp : ∀ p ∉ S, ζ p = 0)
    (hφ_S : ∀ p ∈ S, ‖φ p - φ₀‖ ≤ δ) :
    ‖B.Ao (φ - Aa.const φ₀)
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M)‖ ≤
      K_B * (δ * (‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖) +
        ‖φ‖ * ‖M.toBoundedContinuousFunction‖) := by
  let L := φ - Aa.const φ₀
  have hKB_nn : 0 ≤ K_B := (norm_nonneg B).trans hKB
  have hG_base : ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M‖ ≤
      ‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖ := by
    have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ej ζ M
      (s := Set.univ) (δ := 1) (fun p _ ↦ by simpa using hζ_le p)
      (fun p hp ↦ (hp (mem_univ p)).elim)
    have hl : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Z)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by norm_num)
  have hG_bcf : ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao
      ζ M).toBoundedContinuousFunction‖ ≤ ‖M.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
    rw [Aa.coe_toBoundedContinuousFunction, ContinuousLinearMap.Bw,
      ContinuousLinearMap.lsmul_apply, norm_smul]
    have hM_le : ‖M p‖ ≤ ‖M.toBoundedContinuousFunction‖ := by
      simpa only [Aa.coe_toBoundedContinuousFunction] using
        M.toBoundedContinuousFunction.norm_coe_le_norm p
    exact (mul_le_mul (hζ_le p) hM_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG_zero : ∀ p ∉ S, ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M) p = 0 :=
    fun p hp ↦ by
      rw [ContinuousLinearMap.Bw, hζ_supp p hp,
        ContinuousLinearMap.lsmul_apply, zero_smul]
  have hL_semi : (nnHolderNorm α (L : _ → _) : ℝ) ≤ ‖φ‖ := by
    have hhold : HolderWith (nnHolderNorm α (φ : _ → _)) α (L : _ → _) := fun p q ↦ by
      simpa only [L, Aa.sub_apply, Aa.const_apply, edist_sub_right] using
        φ.holderWith p q
    exact (by exact_mod_cast hhold.nnholderNorm_le :
      (nnHolderNorm α (L : _ → _) : ℝ) ≤ (nnHolderNorm α (φ : _ → _) : ℝ)).trans
      (by simpa only [Aa.coe_toBoundedContinuousFunction] using φ.Fp)
  have hT := B.Ej L
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M) (s := S) (δ := (⟨δ, hδ⟩ : ℝ≥0))
    (fun p hp ↦ by
      dsimp only [L]; rw [Aa.sub_apply, Aa.const_apply]
      change ‖φ p - φ₀‖ ≤ (⟨δ, hδ⟩ : ℝ≥0); simpa only [NNReal.coe_mk] using hφ_S p hp)
    hG_zero
  calc ‖B.Ao L ((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M)‖
      ≤ ‖B‖ * ((⟨δ, hδ⟩ : ℝ≥0) * ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao ζ M‖ +
          (nnHolderNorm α (L : _ → _) : ℝ) * ‖((ContinuousLinearMap.lsmul ℝ ℝ (E := Z)).Ao
              ζ M).toBoundedContinuousFunction‖) := hT
    _ ≤ K_B * (δ * (‖M‖ + (nnHolderNorm α (ζ : _ → _) : ℝ) * ‖M.toBoundedContinuousFunction‖) +
          ‖φ‖ * ‖M.toBoundedContinuousFunction‖) :=
        mul_le_mul hKB (add_le_add (mul_le_mul_of_nonneg_left hG_base hδ)
          (mul_le_mul hL_semi hG_bcf (norm_nonneg _) (norm_nonneg _))) (by positivity) hKB_nn
lemma Hm {ι : Type*} {α : ℝ≥0} {τ : ℝ} {r : ℝ} (hr : 0 < r)
    (J : Finset ι) (g : ι → Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (S_set : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hsupp : ∀ j ∈ J, ∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.1.space ∉ S_set j → g j p = 0)
    (N_ov : ℕ)
    (hov : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - y‖ ≤ r →
      ∃ F : Finset ι, F ⊆ J ∧ F.card ≤ N_ov ∧ ∀ j ∈ J, (x ∈ S_set j ∨ y ∈ S_set j) → j ∈ F)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j ∈ J, ‖g j‖ ≤ M_H)
    (hbcf : ∀ j ∈ J, ‖(g j).toBoundedContinuousFunction‖ ≤ M_sup) :
    ‖∑ j ∈ J, g j‖ ≤ (N_ov : ℝ) * M_H + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_sup := by
  set Ssum : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := ∑ j ∈ J, g j
  have hpt : ∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ, ‖Ssum p‖ ≤ (N_ov : ℝ) * M_sup := by
    intro p
    obtain ⟨F, hFsub, hFcard, hFcov⟩ := hov p.1.space p.1.space (by simp [hr.le])
    rw [show Ssum p = ∑ j ∈ J, g j p from Aa.sum_apply J g p,
      (Finset.sum_subset hFsub fun j hj hjF ↦ hsupp j hj p fun hs ↦
        hjF (hFcov j hj (Or.inl hs))).symm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ F, ‖g j p‖
        ≤ ∑ _j ∈ F, M_sup := Finset.sum_le_sum fun j hj ↦ by
          rw [← Aa.coe_toBoundedContinuousFunction]
          exact ((g j).toBoundedContinuousFunction.norm_coe_le_norm p).trans (hbcf j (hFsub hj))
      _ = (F.card : ℝ) * M_sup := by simp
      _ ≤ (N_ov : ℝ) * M_sup := mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) hMsup
  have hhold : HolderWith
      ⟨(N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩
      α (Ssum : _ → _) := by
    refine Bb fun p q ↦ ?_
    rcases le_or_gt (dist p q) r with hle | hgt
    · have hsp0 : ‖p.1.space - q.1.space‖ ≤ dist p q := by
        simpa [Subtype.dist_eq, dist_eq_norm] using Hu p.1 q.1
      have hsp : ‖p.1.space - q.1.space‖ ≤ r := hsp0.trans hle
      obtain ⟨F, hFsub, hFcard, hFcov⟩ := hov p.1.space q.1.space hsp
      rw [show Ssum p = ∑ j ∈ J, g j p from Aa.sum_apply J g p,
        show Ssum q = ∑ j ∈ J, g j q from Aa.sum_apply J g q, ← Finset.sum_sub_distrib]
      have hred : ∑ j ∈ J, (g j p - g j q) = ∑ j ∈ F, (g j p - g j q) :=
        (Finset.sum_subset hFsub fun j hj hjF ↦ by
          rw [hsupp j hj p fun hs ↦ hjF (hFcov j hj (Or.inl hs)),
            hsupp j hj q fun hs ↦ hjF (hFcov j hj (Or.inr hs)), sub_self]).symm
      rw [hred]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ F, ‖g j p - g j q‖ ≤ M_H * dist p q ^ (α : ℝ) := fun j hj ↦ by
        have hh := (g j).holderWith p q
        rw [edist_dist, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
        have hreal : ‖g j p - g j q‖ ≤ (nnHolderNorm α (g j : _ → _) : ℝ) * dist p q ^ (α : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
        have hnn : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ M_H := by
          have h1 : (nnHolderNorm α (g j : _ → _) : ℝ) ≤ ‖g j‖ := by
            simpa only [Aa.coe_toBoundedContinuousFunction] using (g j).Fp
          exact h1.trans (hnorm j (hFsub hj))
        exact hreal.trans (mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _))
      calc ∑ j ∈ F, ‖g j p - g j q‖
          ≤ ∑ _j ∈ F, (M_H * dist p q ^ (α : ℝ)) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ) * (M_H * dist p q ^ (α : ℝ)) := by simp
        _ ≤ (N_ov : ℝ) * M_H * dist p q ^ (α : ℝ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (by positivity)
        _ ≤ ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup * dist p q ^ (α : ℝ) := by
              positivity
            linarith
    · have hpow : 1 ≤ r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ) := by
        have h1 : 1 ≤ (dist p q / r) ^ (α : ℝ) :=
          Real.one_le_rpow ((one_le_div hr).mpr hgt.le) α.coe_nonneg
        rwa [div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hr.le), mul_comm] at h1
      have htri : ‖Ssum p - Ssum q‖ ≤ 2 * (N_ov : ℝ) * M_sup :=
        (norm_sub_le _ _).trans (by linarith [hpt p, hpt q])
      calc ‖Ssum p - Ssum q‖ ≤ (2 * (N_ov : ℝ) * M_sup) * 1 := by linarith
        _ ≤ (2 * (N_ov : ℝ) * M_sup) * (r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by ring
        _ ≤ ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
            have hnn : 0 ≤ (N_ov : ℝ) * M_H * dist p q ^ (α : ℝ) := by positivity
            linarith
  exact (Aa.Ba (M := (N_ov : ℝ) * M_sup)
    (K := ⟨(N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩)
    (by positivity) hpt hhold).trans_eq (by
      change (N_ov : ℝ) * M_sup + ((N_ov : ℝ) * M_H + 2 * (N_ov : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) = _
      ring)
end Ni
end A2.PDE
end
end
end Ca
section Ce
section
noncomputable section
namespace A2.PDE
open Filter Function Metric Set Topology Finset
open Jq.Analysis.Cs
open scoped ContDiff
local instance Qz (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := Pg n
local instance Qf (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := M6 n
local instance Q0 (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := Ph n
local instance Qg (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := M7 n
local instance Pc (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := Kz n
local instance Od (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := Jl n
variable {n : ℕ}
section Nd
structure Al {n : ℕ} (hn : 0 < n)
    (Q : Set (EuclideanSpace ℝ (Fin n))) where
  idx : Finset (EuclideanSpace ℝ (Fin n))
  chart : ∀ k : EuclideanSpace ℝ (Fin n), k ∈ idx → B7 hn Q univ k
  rad : EuclideanSpace ℝ (Fin n) → ℝ
  rad_pos : ∀ k ∈ idx, 0 < rad k
  cover_frontier : frontier Q ⊆ ⋃ k ∈ idx, ball k (rad k)
  ball4_sub_source : ∀ k (hk : k ∈ idx), ball k (4 * rad k) ⊆ (chart k hk).e.source
  ball4_maps_halfR : ∀ k (hk : k ∈ idx),
    MapsTo (chart k hk).e (ball k (4 * rad k)) (ball 0 ((chart k hk).R / 2))
  rMax : ℝ
  r_max_pos : 0 < rMax
  four_sqrt_rmax_le_rad : ∀ k ∈ idx, 4 * rMax * Real.sqrt n ≤ rad k
  bndJ : ℝ
  bndK : ℝ
  one_le_M_J : 1 ≤ bndJ
  one_le_M_K : 1 ≤ bndK
  chartJ_norm_le : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
    (chart k hk).R, ‖∑ i : Fin n, ∑ p : Fin n, (Bu (chart k hk) y p i) ^ 2‖ ≤ bndJ ^ 2
  chartK_norm_le : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
    (chart k hk).R,
    ‖∑ m : Fin n, ∑ i : Fin n,
      ((fderiv ℝ (chart k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ bndK ^ 2
def Al.Br {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Ft k (2 * cov.rad k) (3 * cov.rad k)
    (by linarith [cov.rad_pos k hk]) (by linarith [cov.rad_pos k hk]) (cov.chart k hk).e
lemma Al.B0 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.Br k hk) :=
  Mc k (2 * cov.rad k) (3 * cov.rad k)
    (by linarith [cov.rad_pos k hk]) (by linarith [cov.rad_pos k hk])
    fun x _ ↦ (cov.chart k hk).toFun_cd.contDiffAt
lemma Al.Bp {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.Br k hk) :=
  Jk k (2 * cov.rad k) (3 * cov.rad k)
    (by linarith [cov.rad_pos k hk]) (by linarith [cov.rad_pos k hk]) _
lemma Al.Mu {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall k (2 * cov.rad k)) :
    cov.Br k hk x = (cov.chart k hk).e x :=
  Ik k (2 * cov.rad k) (3 * cov.rad k)
    (by linarith [cov.rad_pos k hk]) (by linarith [cov.rad_pos k hk]) _ hx
def Al.invMap {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Gk (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R) (cov.chart k hk).hR
    (by linarith [(cov.chart k hk).hR]) (cov.chart k hk).e.symm
lemma Al.Oy {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.invMap k hk) :=
  J8 (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R) (cov.chart k hk).hR
    (by linarith [(cov.chart k hk).hR]) fun y hy ↦
    (cov.chart k hk).symm_cd y (closedBall_subset_ball (by linarith [(cov.chart k hk).hR]) hy)
lemma Al.Ld {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.invMap k hk) :=
  J2 (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R)
    (cov.chart k hk).hR (by linarith [(cov.chart k hk).hR]) (cov.chart k hk).e.symm
lemma Al.P1 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R) :
    cov.invMap k hk y = (cov.chart k hk).e.symm y :=
  F5 (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R)
    (cov.chart k hk).hR (by linarith [(cov.chart k hk).hR]) _ hy
def Al.A1 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → ℝ :=
  Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
    (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])
lemma Al.O1 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((cov.chart k hk).R / 2)) :
    cov.A1 k hk y = 1 :=
  (Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
    (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])).one_of_mem_closedBall
      hy
lemma Al.Fd {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)} (hy : cov.A1 k hk y ≠ 0) :
    y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R := by
  have hlt : dist y 0 < (3 / 4 : ℝ) * (cov.chart k hk).R := by
    by_contra hle
    exact hy ((Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
      (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])).zero_of_le_dist
        (not_lt.mp hle))
  exact mem_closedBall.mpr (by linarith [(cov.chart k hk).hR])
lemma Al.Fu {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.A1 k hk) :=
  (Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
    (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])).contDiff
lemma Al.H5 {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cov.A1 k hk y :=
  (Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
    (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])).nonneg
lemma Al.H4 {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) (y : EuclideanSpace ℝ (Fin n)) :
    cov.A1 k hk y ≤ 1 :=
  (Du 0 ((cov.chart k hk).R / 2) ((3 / 4 : ℝ) * (cov.chart k hk).R)
    (by linarith [(cov.chart k hk).hR]) (by linarith [(cov.chart k hk).hR])).le_one
lemma Al.Kl {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.A1 k hk) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R) fun _ hy ↦
    cov.Fd k hk hy
lemma I6 (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : A8 Q) :
    Nonempty (Al hn Q) := by
  classical
  have hfr_comp : IsCompact (frontier Q) :=
    hQ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x₀ ∈ frontier Q, ∃ (C : B7 hn Q univ x₀) (ρ : ℝ), 0 < ρ ∧
      ball x₀ (4 * ρ) ⊆ C.e.source ∧
      MapsTo C.e (ball x₀ (4 * ρ)) (ball 0 (C.R / 2)) := by
    intro x₀ hx₀
    obtain ⟨C⟩ :=
      Mq hn hQ isOpen_univ (⟨mem_univ x₀, hx₀⟩ : x₀ ∈ univ ∩ frontier Q)
    have hcont : ContinuousAt C.e x₀ := C.toFun_cd.continuous.continuousAt
    have hnhds1 : C.e.source ∈ 𝓝 x₀ := C.e.open_source.mem_nhds C.x₀_mem
    have hnhds2 : C.e ⁻¹' ball 0 (C.R / 2) ∈ 𝓝 x₀ := by
      refine hcont.preimage_mem_nhds ?_
      rw [C.toFun_x₀]
      exact isOpen_ball.mem_nhds (mem_ball_self (half_pos C.hR))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨C, δ / 4, by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (hδsub (mem_ball.mpr (by linarith [mem_ball.mp hx]))).1
    · exact (hδsub (mem_ball.mpr (by linarith [mem_ball.mp hx]))).2
  choose ch rad hrad_pos hsrc hmaps using hloc
  obtain ⟨idx, hidx_sub, hcov⟩ := hfr_comp.elim_nhds_subcover
    (fun x₀ ↦ ball x₀ (if h : x₀ ∈ frontier Q then rad x₀ h else 1))
    fun x₀ hx₀ ↦ by
      simp only [hx₀, ↓reduceDIte]; exact isOpen_ball.mem_nhds (mem_ball_self (hrad_pos x₀ hx₀))
  let ch' : ∀ k : EuclideanSpace ℝ (Fin n), k ∈ idx → B7 hn Q univ k :=
    fun k hk ↦ ch k (hidx_sub k hk)
  let rad' : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ if h : k ∈ idx then rad k (hidx_sub k h) else 1
  have hrad'_pos : ∀ k ∈ idx, 0 < rad' k := fun k hk ↦ by
    simp only [rad', hk, ↓reduceDIte]; exact hrad_pos k (hidx_sub k hk)
  have hcov' : frontier Q ⊆ ⋃ k ∈ idx, ball k (rad' k) := fun x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨k, hk, by simpa only [rad', hk, ↓reduceDIte, hidx_sub k hk] using hxk⟩
  let r_min : ℝ := if hne : idx.Nonempty then idx.inf' hne rad' else 1
  have hr_min_pos : 0 < r_min := by
    dsimp only [r_min]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact hrad'_pos
    · exact one_pos
  have hr_min_le : ∀ k ∈ idx, r_min ≤ rad' k := fun k hk ↦ by
    have hne : idx.Nonempty := ⟨k, hk⟩
    dsimp only [r_min]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ hk
  let r_max : ℝ := r_min / (4 * (Real.sqrt n + 1))
  have hr_max_pos : 0 < r_max := by positivity
  have h4s_le : ∀ k ∈ idx, 4 * r_max * Real.sqrt n ≤ rad' k := fun k hk ↦ by
    have hsqrt : Real.sqrt n ≤ Real.sqrt n + 1 := le_add_of_nonneg_right zero_le_one
    have h1 : 4 * r_max * Real.sqrt n ≤ r_min := by
      dsimp only [r_max]
      calc 4 * (r_min / (4 * (Real.sqrt n + 1))) * Real.sqrt n
          = r_min * (Real.sqrt n / (Real.sqrt n + 1)) := by field_simp
        _ ≤ r_min * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr hsqrt) hr_min_pos.le
        _ = r_min := mul_one r_min
    exact h1.trans (hr_min_le k hk)
  have hJ_bd : ∀ k (hk : k ∈ idx), ∃ B : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (ch' k hk).R, ‖∑ i : Fin n, ∑ p : Fin n, (Bu (ch' k hk) y p i) ^ 2‖ ≤ B :=
    fun k hk ↦ (isCompact_closedBall 0 (ch' k hk).R).exists_bound_of_continuousOn <| by
      have h1 : ∀ i p, ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
          (Bu (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) := fun i p ↦
        ((Ox (ch' k hk) p i).continuous.pow 2).continuousOn
      have h2 : ∀ i, ContinuousOn (∑ p : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
          (Bu (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) := fun i ↦
        Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
          (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun p _ ↦ h1 i p
      have h3 : ContinuousOn (∑ i : Fin n, ∑ p : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
          (Bu (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) :=
        Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
          (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦ h2 i
      exact h3.congr (fun _ _ ↦ by simp only [Finset.sum_apply])
  have hK_bd : ∀ k (hk : k ∈ idx), ∃ B : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (ch' k hk).R, ‖∑ m : Fin n, ∑ i : Fin n,
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ B := fun k hk ↦ by
    refine (isCompact_closedBall 0 (ch' k hk).R).exists_bound_of_continuousOn ?_
    have h1 : ∀ m i : Fin n, ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) := fun m i ↦ by
      refine ContinuousOn.pow ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn ?_) 2
      have hcont : ContinuousOn (fderiv ℝ (ch' k hk).e.symm)
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R) := fun y hy ↦
        (((ch' k hk).symm_cd y ((ch' k hk).closedBall_sub_ball le_rfl hy)).fderiv_right
          (m := ∞) (by simp)).continuousAt.continuousWithinAt
      exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single m 1)).continuous.comp_continuousOn hcont
    have h2 : ∀ m : Fin n, ContinuousOn (∑ i : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) := fun m ↦
      Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦ h1 m i
    have h3 : ContinuousOn (∑ m : Fin n, ∑ i : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) :=
      Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun m _ ↦ h2 m
    exact h3.congr (fun _ _ ↦ by simp only [Finset.sum_apply])
  choose BJ hBJ using hJ_bd
  choose BK hBK using hK_bd
  let S_J : ℝ := if hne : idx.Nonempty then
    idx.sup' hne fun k ↦ if hk : k ∈ idx then max 0 (BJ k hk) else 0 else 0
  let S_K : ℝ := if hne : idx.Nonempty then
    idx.sup' hne fun k ↦ if hk : k ∈ idx then max 0 (BK k hk) else 0 else 0
  let M_J : ℝ := max 1 (Real.sqrt (max 0 S_J))
  let M_K : ℝ := max 1 (Real.sqrt (max 0 S_K))
  have hMJ_bd : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R,
      ‖∑ i : Fin n, ∑ p : Fin n, (Bu (ch' k hk) y p i) ^ 2‖ ≤ M_J ^ 2 := fun k hk y hy ↦ by
    have hne : idx.Nonempty := ⟨k, hk⟩
    have h1 := (hBJ k hk y hy).trans (le_max_right 0 (BJ k hk))
    have h2 : max 0 (BJ k hk) ≤ max 0 S_J := by
      have hle : max 0 (BJ k hk) ≤ S_J := by
        dsimp only [S_J]; simp only [hne, ↓reduceDIte]
        have hle' := Finset.le_sup' (fun k' ↦ if hk' : k' ∈ idx then max 0 (BJ k' hk') else 0) hk
        simpa only [hk, ↓reduceDIte] using hle'
      exact hle.trans (le_max_right 0 S_J)
    have hsq : (Real.sqrt (max 0 S_J)) ^ 2 ≤ M_J ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (max 0 S_J))) 2
    rw [Real.sq_sqrt (le_max_left 0 S_J)] at hsq
    exact (h1.trans h2).trans hsq
  have hMK_bd : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R,
      ‖∑ m : Fin n, ∑ i : Fin n,
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ M_K ^ 2 :=
    fun k hk y hy ↦ by
      have hne : idx.Nonempty := ⟨k, hk⟩
      have h1 := (hBK k hk y hy).trans (le_max_right 0 (BK k hk))
      have h2 : max 0 (BK k hk) ≤ max 0 S_K := by
        have hle : max 0 (BK k hk) ≤ S_K := by
          dsimp only [S_K]; simp only [hne, ↓reduceDIte]
          have hle' :=
            Finset.le_sup' (fun k' ↦ if hk' : k' ∈ idx then max 0 (BK k' hk') else 0) hk
          simpa only [hk, ↓reduceDIte] using hle'
        exact hle.trans (le_max_right 0 S_K)
      have hsq : (Real.sqrt (max 0 S_K)) ^ 2 ≤ M_K ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (max 0 S_K))) 2
      rw [Real.sq_sqrt (le_max_left 0 S_K)] at hsq
      exact (h1.trans h2).trans hsq
  refine ⟨⟨idx, ch', rad', hrad'_pos, hcov',
    fun k hk ↦ by simpa [ch', rad', hk] using hsrc k (hidx_sub k hk),
    fun k hk ↦ by simpa [ch', rad', hk] using hmaps k (hidx_sub k hk),
    r_max, hr_max_pos, h4s_le, M_J, M_K, le_max_left _ _, le_max_left _ _, hMJ_bd, hMK_bd⟩⟩
def Ai (r : ℝ) (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  r • A6 j
@[simp] lemma Pl (r : ℝ) (j : Fin n → ℤ) (i : Fin n) :
    Ai r j i = r * (j i : ℝ) := by
  simp [Ai]
def Aq (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Ay n (r⁻¹ • x - A6 j)
@[simp] lemma Qa (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    Aq r j x = Ay n (r⁻¹ • x - A6 j) := rfl
lemma F6 {r : ℝ} (hr : 0 < r) {j : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : Aq r j x ≠ 0) :
    ‖x - Ai r j‖ ≤ r * Real.sqrt n := by
  have hmem := Gr hx
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hrew : x - Ai r j = r • (r⁻¹ • x - A6 j) := by
    rw [Ai, smul_sub, smul_inv_smul₀ hr.ne']
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hmem hr.le
def Eo (n : ℕ) (r : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (⌊r⁻¹ * x i⌋ - (K : ℤ)) (⌊r⁻¹ * x i⌋ + (K : ℤ))
lemma L0 (n : ℕ) (r : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (Eo n r K x).card = (2 * K + 1) ^ n := by
  simp only [Eo, Fintype.card_piFinset]
  have hc : ∀ i : Fin n,
      (Finset.Icc (⌊r⁻¹ * x i⌋ - (K : ℤ)) (⌊r⁻¹ * x i⌋ + (K : ℤ))).card = 2 * K + 1 := fun i ↦ by
    rw [Int.card_Icc, show ⌊r⁻¹ * x i⌋ + (K : ℤ) + 1 - (⌊r⁻¹ * x i⌋ - (K : ℤ)) =
      ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  simp [hc]
lemma E1 {r R : ℝ} {K : ℕ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin n → ℤ}
    (hxj : ‖x - Ai r j‖ ≤ R) (hK : R / r + 1 ≤ K) :
    j ∈ Eo n r K x := by
  rw [Eo, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hcoord : |x i - r * (j i : ℝ)| ≤ R := by
    simpa [Ai, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - Ai r j) i).trans hxj
  have hdiv : |r⁻¹ * x i - (j i : ℝ)| ≤ R / r := by
    rw [show r⁻¹ * x i - (j i : ℝ) = r⁻¹ * (x i - r * (j i : ℝ)) by field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hr.le)
  rw [abs_le] at hdiv
  have hfl := Int.floor_le (r⁻¹ * x i)
  have hlt := Int.lt_floor_add_one (r⁻¹ * x i)
  constructor <;> [exact_mod_cast (by push_cast; linarith :
    ((⌊r⁻¹ * x i⌋ - (K : ℤ) : ℤ) : ℝ) ≤ (j i : ℝ));
    exact_mod_cast (by push_cast; linarith :
    (j i : ℝ) ≤ ((⌊r⁻¹ * x i⌋ + (K : ℤ) : ℤ) : ℝ))]
structure D4 {n : ℕ} (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (r : ℝ) (hr : 0 < r) (hrr : r ≤ cov.rMax) where
  intIdx : Finset (Fin n → ℤ)
  bdryIdx : Finset (Fin n → ℤ)
  disjoint_J : Disjoint intIdx bdryIdx
  witPt : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)
  p_pt_mem_cl : ∀ j ∈ intIdx ∪ bdryIdx, witPt j ∈ closure Q
  p_pt_dist : ∀ j ∈ intIdx ∪ bdryIdx, ‖witPt j - Ai r j‖ ≤ r * Real.sqrt n
  sum_eta_eq_one : ∀ x ∈ closure Q, ∑ j ∈ intIdx ∪ bdryIdx, Aq r j x = 1
  int_ball_sub_Q : ∀ j ∈ intIdx, closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ Q
  chartK : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)
  k_sel_mem : ∀ j ∈ bdryIdx, chartK j ∈ cov.idx
  bdry_ball_sub : ∀ j ∈ bdryIdx,
    closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆
      ball (chartK j) (2 * cov.rad (chartK j))
lemma Iw (n : ℕ) :
    ∃ N_ov : ℕ, 0 < N_ov ∧ ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)) → j ∈ F := by
  let K : ℕ := Nat.ceil (2 * Real.sqrt n + 2)
  let N_ov : ℕ := (2 * K + 1) ^ n
  refine ⟨N_ov, pow_pos (by omega) n, fun {r} hr J x y hxy ↦ ?_⟩
  let box := Eo n r K x
  refine ⟨J ∩ box, Finset.inter_subset_left, ?_, fun j hj hmem ↦ Finset.mem_inter.mpr ⟨hj, ?_⟩⟩
  · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (L0 n r K x)
  · have hdist : ‖x - Ai r j‖ ≤ r + 2 * r * Real.sqrt n := by
      rcases hmem with hx | hy
      · rw [mem_closedBall, dist_eq_norm] at hx; linarith [hr]
      · rw [mem_closedBall, dist_eq_norm] at hy
        calc ‖x - Ai r j‖
            ≤ ‖x - y‖ + ‖y - Ai r j‖ := by
              simpa [sub_eq_add_neg, add_assoc] using
                norm_add_le (x - y) (y - Ai r j)
          _ ≤ r + 2 * r * Real.sqrt n := add_le_add hxy hy
    have hK : (r + 2 * r * Real.sqrt n) / r + 1 ≤ (K : ℝ) := by
      rw [show (r + 2 * r * Real.sqrt n) / r + 1 = 2 * Real.sqrt n + 2 by field_simp; ring]
      exact Nat.le_ceil _
    exact E1 hr hdist hK
lemma J1 {n : ℕ} (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : A8 Q)
    (cov : Al hn Q) (r : ℝ) (hr : 0 < r) (hrr : r ≤ cov.rMax) :
    Nonempty (D4 hn cov r hr hrr) := by
  classical
  obtain ⟨R_Q, hRQ⟩ := hQ.isCompact_closure.isBounded.subset_closedBall 0
  let K : ℕ := Nat.ceil ((max R_Q 0 + r * Real.sqrt n) / r + 1)
  let J_all := (Eo n r K 0).filter fun j ↦
    (closedBall (Ai r j) (r * Real.sqrt n) ∩ closure Q).Nonempty
  have hmem_Jall : ∀ j : Fin n → ℤ, ∀ x ∈ closure Q, Aq r j x ≠ 0 → j ∈ J_all := by
    intro j x hx hne
    have hx_dist : ‖x - Ai r j‖ ≤ r * Real.sqrt n :=
      F6 hr hne
    have hx_RQ : ‖x‖ ≤ max R_Q 0 :=
      (by simpa [mem_closedBall_zero_iff] using hRQ hx : ‖x‖ ≤ R_Q).trans (le_max_left _ _)
    refine Finset.mem_filter.mpr
      ⟨?_, ⟨x, mem_closedBall.mpr (by simpa [dist_eq_norm] using hx_dist), hx⟩⟩
    have hc_le : ‖(0 : EuclideanSpace ℝ (Fin n)) - Ai r j‖ ≤
        max R_Q 0 + r * Real.sqrt n := by
      calc ‖(0 : EuclideanSpace ℝ (Fin n)) - Ai r j‖
          = ‖Ai r j‖ := by rw [zero_sub, norm_neg]
        _ = ‖x - (x - Ai r j)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - Ai r j‖ := norm_sub_le _ _
        _ ≤ max R_Q 0 + r * Real.sqrt n := add_le_add hx_RQ hx_dist
    exact E1 hr hc_le (Nat.le_ceil _)
  have hsum_one : ∀ x ∈ closure Q, ∑ j ∈ J_all, Aq r j x = 1 := fun x hx ↦
    (hasSum_sum_of_ne_finset_zero (s := J_all) (f := fun j ↦ Aq r j x) fun j hj ↦ by
      by_contra hne; exact hj (hmem_Jall j x hx hne)).unique (L2 (r⁻¹ • x))
  let J_int := J_all.filter fun j ↦ closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ Q
  let J_bdry := J_all.filter fun j ↦
    ¬(closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ Q)
  have hdisj : Disjoint J_int J_bdry := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : J_int ∪ J_bdry = J_all := by
    (first | ext j | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro j; try ext)); simp only [J_int, J_bdry, Finset.mem_union, Finset.mem_filter]; tauto
  have hex_fr : ∀ j ∈ J_bdry, ∃ b ∈ frontier Q,
      b ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) := by
    intro j hj
    obtain ⟨hj_all, hnot⟩ := Finset.mem_filter.mp hj
    obtain ⟨w, hw_ball, hw_cl⟩ := (Finset.mem_filter.mp hj_all).2
    have hw_big : w ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) :=
      closedBall_subset_closedBall (by nlinarith [Real.sqrt_nonneg n]) hw_ball
    by_cases hw_fr : w ∈ frontier Q
    · exact ⟨w, hw_fr, hw_big⟩
    · have hw_Q : w ∈ Q := by
        rw [← hQ.isOpen.interior_eq]; by_contra hni; exact hw_fr ⟨hw_cl, hni⟩
      obtain ⟨z, hz_ball, hz_nQ⟩ := not_subset.mp hnot
      by_contra hnone; push Not at hnone
      have hsub : closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆
          Q ∪ (closure Q)ᶜ := fun u hu ↦ by
        by_cases hu_cl : u ∈ closure Q
        · left; rw [← hQ.isOpen.interior_eq]; by_contra hni; exact hnone u ⟨hu_cl, hni⟩ hu
        · right; exact hu_cl
      have hconn : IsPreconnected (closedBall (Ai r j) (2 * r * Real.sqrt n)) :=
        (convex_closedBall _ _).isPreconnected
      rcases hconn.subset_or_subset hQ.isOpen isClosed_closure.isOpen_compl
        (Set.disjoint_compl_right_iff_subset.mpr subset_closure) hsub with hsubQ | hsubC
      · exact hz_nQ (hsubQ hz_ball)
      · exact (hsubC hw_big) (subset_closure hw_Q)
  choose p_fun hp_spec using fun j (hj : j ∈ J_all) ↦ (Finset.mem_filter.mp hj).2
  let p_pt : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j ∈ J_all then p_fun j hj else 0
  have hk_ex : ∀ j (hj : j ∈ J_bdry), ∃ k ∈ cov.idx,
      closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k) := by
    intro j hj
    obtain ⟨b, hb_fr, hb_ball⟩ := hex_fr j hj
    obtain ⟨k, hk, hb_k⟩ := mem_iUnion₂.mp (cov.cover_frontier hb_fr)
    refine ⟨k, hk, fun x hx ↦ mem_ball.mpr ?_⟩
    have hxb : dist x b ≤ 4 * r * Real.sqrt n := by
      calc dist x b ≤ dist x (Ai r j) + dist (Ai r j) b :=
            dist_triangle _ _ _
        _ ≤ 2 * r * Real.sqrt n + 2 * r * Real.sqrt n :=
            add_le_add (mem_closedBall.mp hx) (by rw [dist_comm]; exact mem_closedBall.mp hb_ball)
        _ = 4 * r * Real.sqrt n := by ring
    have h4r : 4 * r * Real.sqrt n ≤ cov.rad k := by
      have := cov.four_sqrt_rmax_le_rad k hk; nlinarith [Real.sqrt_nonneg n]
    have htri := dist_triangle x b k; linarith [mem_ball.mp hb_k]
  choose k_fun hk_mem hk_sub using hk_ex
  let k_sel : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j ∈ J_bdry then k_fun j hj else 0
  refine ⟨⟨J_int, J_bdry, hdisj, p_pt, fun j hj ↦ ?_, fun j hj ↦ ?_,
    fun x hx ↦ ?_, fun j hj ↦ (Finset.mem_filter.mp hj).2, k_sel, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩⟩
  · rw [hunion] at hj; simp only [p_pt, hj, ↓reduceDIte]; exact (hp_spec j hj).2
  · rw [hunion] at hj; simp only [p_pt, hj, ↓reduceDIte]
    simpa [mem_closedBall, dist_eq_norm] using (hp_spec j hj).1
  · rw [hunion]; exact hsum_one x hx
  · simp only [k_sel, hj, ↓reduceDIte]; exact hk_mem j hj
  · simp only [k_sel, hj, ↓reduceDIte]; exact hk_sub j hj
end Nd
section Witnesses
end Witnesses
end A2.PDE
end
end
end Ce
section B9
section
noncomputable section
namespace A2.PDE
open Filter Function Matrix Metric Set Topology Finset Ah Ac
open Jq.Analysis.Cs
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
section Ps
lemma G6 (r : ℝ) (j : Fin n → ℤ) :
    ContDiff ℝ ∞ (Aq r j) :=
  Eh.comp ((contDiff_id.const_smul r⁻¹).sub contDiff_const)
lemma Dj (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Aq r j x :=
  Ns _
lemma Di (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    Aq r j x ≤ 1 :=
  Nr _
lemma G1 (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (Aq r j) x =
      r⁻¹ • fderiv ℝ (Ay n) (r⁻¹ • x - A6 j) := by
  have hcd : ContDiff ℝ ∞ (Ay n) := Eh
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • y - A6 j)
      (r⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul r⁻¹).sub_const _
  have h2 : HasFDerivAt (Ay n)
      (fderiv ℝ (Ay n) (r⁻¹ • x - A6 j)) (r⁻¹ • x - A6 j) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (Aq r j)
      ((fderiv ℝ (Ay n) (r⁻¹ • x - A6 j)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ _)) x := h2.comp x h1
  rw [hcomp.fderiv]
  (first | ext v | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro v; try ext)); simp
lemma Et (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (Aq r j)) x =
      (r⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • x - A6 j) := by
  have hcd : ContDiff ℝ ∞ (Ay n) := Eh
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (Ay n)) := hcd.fderiv_right (by simp)
  have hfeq : fderiv ℝ (Aq r j) =
      fun y ↦ r⁻¹ • fderiv ℝ (Ay n) (r⁻¹ • y - A6 j) :=
    funext (G1 r j)
  rw [hfeq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • y - A6 j)
      (r⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul r⁻¹).sub_const _
  have h2 : HasFDerivAt (fderiv ℝ (Ay n))
      (fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • x - A6 j))
      (r⁻¹ • x - A6 j) := (hcd1.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ r⁻¹ • fderiv ℝ (Ay n) (r⁻¹ • y - A6 j))
      (r⁻¹ • ((fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • x - A6 j)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ _))) x := (h2.comp x h1).const_smul r⁻¹
  rw [hcomp.fderiv]
  (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro u; ext v) | (ext u : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro v; try ext) | ext u v); simp [sq, mul_assoc]
lemma Fy {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (Aq r j) x‖ ≤ Ak n * r⁻¹ := by
  rw [G1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (J4 n _) (inv_nonneg.mpr hr.le)
lemma Ds (r : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (Aq r j)) x‖ ≤ Ak n * r⁻¹ ^ 2 := by
  rw [Et]
  have hB : 0 ≤ Ak n := by linarith [Bl n]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (sq_nonneg _)) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hB (sq_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
  simp only [_root_.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg r⁻¹)]
  have hle := ((fderiv ℝ (fderiv ℝ (Ay n))
      (r⁻¹ • x - A6 j)).le_opNorm₂ u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Hz n _)
        (norm_nonneg u)) (norm_nonneg v))
  rw [Real.norm_eq_abs] at hle
  calc r⁻¹ ^ 2 * |fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • x - A6 j) u v|
      ≤ r⁻¹ ^ 2 * (Ak n * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = Ak n * r⁻¹ ^ 2 * ‖u‖ * ‖v‖ := by ring
lemma Hj {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (Aq r j)) a -
        fderiv ℝ (fderiv ℝ (Aq r j)) b‖ ≤
      Ak n * r⁻¹ ^ 3 * ‖a - b‖ := by
  have hB : 0 ≤ Ak n := by linarith [Bl n]
  rw [Et, Et]
  have hcd : ContDiff ℝ ∞ (Ay n) := Eh
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (Ay n)) := hcd.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (Ay n))) := hcd1.fderiv_right (by simp)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hcd2.differentiable (by simp) x)
    (fun x _ ↦ Jv n x)
    (mem_univ (r⁻¹ • b - A6 j)) (mem_univ (r⁻¹ • a - A6 j))
  have hdiff : (r⁻¹ • a - A6 j) - (r⁻¹ • b - A6 j) = r⁻¹ • (a - b) := by
    rw [sub_sub_sub_cancel_right, smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hmv
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hr.le) 3)) (norm_nonneg _))
    fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg (inv_nonneg.mpr hr.le) 3))
      (norm_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, ← mul_sub]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  have h1 : |fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • a - A6 j) u v -
      fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • b - A6 j) u v| ≤
      ‖fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • a - A6 j) -
        fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • b - A6 j)‖ * ‖u‖ * ‖v‖ := by
    simpa [Real.norm_eq_abs] using
      (fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • a - A6 j) -
        fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • b - A6 j)).le_opNorm₂ u v
  calc r⁻¹ ^ 2 * |fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • a - A6 j) u v -
        fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • b - A6 j) u v|
      ≤ r⁻¹ ^ 2 * (‖fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • a - A6 j) -
          fderiv ℝ (fderiv ℝ (Ay n)) (r⁻¹ • b - A6 j)‖ * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ r⁻¹ ^ 2 * ((Ak n * (r⁻¹ * ‖a - b‖)) * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmv (norm_nonneg u))
            (norm_nonneg v)) (sq_nonneg _)
    _ = Ak n * r⁻¹ ^ 3 * ‖a - b‖ * ‖u‖ * ‖v‖ := by ring
lemma Ii {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    |Aq r j a - Aq r j b| ≤
      2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
  have hB : 0 ≤ Ak n := by linarith [Bl n]
  have hlip : |Aq r j a - Aq r j b| ≤
      Ak n * r⁻¹ * ‖a - b‖ := by
    have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ (Aq r j) x := fun x _ ↦
      (G6 r j).differentiable (by simp) x
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
      (fun x _ ↦ Fy hr j x) (mem_univ b) (mem_univ a)
  have hsup : |Aq r j a - Aq r j b| ≤ 2 * Ak n := by
    have hB1 := Bl n
    rw [abs_le]
    constructor <;> linarith [Dj r j a, Di r j a,
      Dj r j b, Di r j b]
  exact Dg (by norm_num) (by norm_num) hr hB (norm_nonneg _) hlip hsup
lemma Hq {α : ℝ≥0} {τ : ℝ} (hτ : 0 < τ)
    (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ζ) (hζ : ∀ x, |ζ x| ≤ 1)
    (hD1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ M) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ M)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ ζ) a - fderiv ℝ (fderiv ℝ ζ) b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    Ad (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2) (Af x t) =
      fderiv ℝ (fderiv ℝ ζ) x := by
  have hfd := (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2).Bs t x
  have heq : (fun y ↦ Ag (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)
      (Af y t)) = fderiv ℝ ζ := by
    funext y; simp [Ec, Ax]
  have hfd2 : HasFDerivAt (fun y ↦ Ag (Bd hτ ζ M hM hcd hζ hD1 hD2 hH2)
      (Af y t)) (fderiv ℝ (fderiv ℝ ζ) x) x := by
    rw [heq]
    exact ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  exact hfd.unique hfd2
def Ae (n : ℕ) (r : ℝ) : ℝ :=
  2 * Ak n * (r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ))
lemma C9 {r : ℝ} (hr : 0 < r) : 0 ≤ Ae n r := by
  have hB := Bl n
  dsimp only [Ae]; positivity
def As {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  Bd hτ (Aq r j) (Ae n r) (C9 hr)
    ((G6 r j).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun x ↦ abs_le.mpr ⟨by linarith [Dj r j x],
      Di r j x⟩)
    (fun x ↦ (Fy hr j x).trans (by
      have hB : 0 ≤ Ak n := by linarith [Bl n]
      dsimp only [Ae]
      have h1 : r⁻¹ ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) :=
        (le_add_of_nonneg_right (sq_nonneg r⁻¹)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Ak n),
        mul_nonneg hB (inv_nonneg.mpr hr.le)]))
    (fun x ↦ (Ds r j x).trans (by
      have hB : 0 ≤ Ak n := by linarith [Bl n]
      dsimp only [Ae]
      have h1 : r⁻¹ ^ 2 ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) := by
        have hnn1 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
        have hnn2 : 0 ≤ r⁻¹ ^ (5 / 2 : ℝ) := Real.rpow_nonneg hnn1 _
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Ak n),
        mul_nonneg hB (sq_nonneg r⁻¹)]))
    (fun a b ↦ by
      have hB : 0 ≤ Ak n := by linarith [Bl n]
      have hsup : ‖fderiv ℝ (fderiv ℝ (Aq r j)) a -
          fderiv ℝ (fderiv ℝ (Aq r j)) b‖ ≤
          2 * (Ak n * r⁻¹ ^ 2) :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ (Aq r j)) a)
          (fderiv ℝ (fderiv ℝ (Aq r j)) b)).trans <|
          (add_le_add (Ds r j a)
            (Ds r j b)).trans_eq (by ring)
      have hlip : ‖fderiv ℝ (fderiv ℝ (Aq r j)) a -
          fderiv ℝ (fderiv ℝ (Aq r j)) b‖ ≤
          (Ak n * r⁻¹ ^ 2) * r⁻¹ * ‖a - b‖ := by
        simpa [pow_succ, mul_assoc] using Hj hr j a b
      have hi := Dg (by norm_num : (0 : ℝ) < (1 / 2 : ℝ≥0))
        (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) ≤ 1) hr (by positivity) (norm_nonneg (a - b)) hlip hsup
      have hpow : r⁻¹ ^ 2 * r⁻¹ ^ (1 / 2 : ℝ) = r⁻¹ ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_two r⁻¹, ← Real.rpow_add (inv_pos.mpr hr)]
        norm_num
      have hle : 2 * (Ak n * r⁻¹ ^ 2) * r⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) ≤
          Ae n r := by
        have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [hcoe, show 2 * (Ak n * r⁻¹ ^ 2) * r⁻¹ ^ (1 / 2 : ℝ) =
          2 * Ak n * (r⁻¹ ^ 2 * r⁻¹ ^ (1 / 2 : ℝ)) by ring, hpow]
        dsimp only [Ae]
        have h1 : r⁻¹ ^ (5 / 2 : ℝ) ≤ r⁻¹ + r⁻¹ ^ 2 + r⁻¹ ^ (5 / 2 : ℝ) :=
          le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact hi.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)))
@[simp]
lemma Cc {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    As hτ hr j p = Aq r j p.1.space := by
  simp [As]
@[simp]
lemma G3 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Ag (As hτ hr j) p = fderiv ℝ (Aq r j) p.1.space := by
  simp [As]
@[simp]
lemma Fn {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    Ad (As hτ hr j) (Af x t) =
      fderiv ℝ (fderiv ℝ (Aq r j)) x :=
  Hq hτ _ _ _ _ _ _ _ _ x t
@[simp]
lemma Gd {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    An (As hτ hr j) = 0 := by
  simp [As]
lemma Hc {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    ‖As hτ hr j‖ ≤ 1 + 3 * Ae n r := by
  simpa only [As] using Ls hτ _ _ _ _ _ _ _ _
lemma Im {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) :
    ‖Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j)‖ ≤
      1 + 2 * max 1 (Ae n r) := by
  simpa only [As] using
    E3 (by norm_num) (by norm_num) hτ _ _ _ _ _ _ _ _
lemma Gt {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (j : Fin n → ℤ) :
    ‖Aj (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j)‖ ≤
      3 * Ae n r := by
  simpa only [As] using
    Gb (by norm_num) (by norm_num) hτ _ _ _ _ _ _ _ _
lemma J3 {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ) :
    (nnHolderNorm (1 / 2 : ℝ≥0)
        (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j) :
          Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) : ℝ) ≤
      2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) := by
  have hhold : HolderWith ⟨2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ), by
      have hB : 0 ≤ Ak n := by linarith [Bl n]
      positivity⟩
      (1 / 2 : ℝ≥0)
      (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j) :
        Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    refine Bb fun p q ↦ ?_
    simp only [Bk, Cc, Real.norm_eq_abs]
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Hu p.1 q.1
    have hsp_pow : ‖p.1.space - q.1.space‖ ^ (1 / 2 : ℝ) ≤ dist p q ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsp (by norm_num)
    have hB : 0 ≤ Ak n := by linarith [Bl n]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe]
    exact (Ii hr j p.1.space q.1.space).trans
      (mul_le_mul_of_nonneg_left hsp_pow (by positivity))
  simpa using (show (nnHolderNorm (1 / 2 : ℝ≥0) _ : ℝ) ≤ _ from hhold.nnholderNorm_le)
end Ps
section Lv
lemma O4 (i j : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by simp
lemma J9 {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k :=
  map_sum (EuclideanSpace.proj k) f s
lemma Ok (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  (first | ext j | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro j; try ext)); rw [J9, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
lemma G9 {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : Al hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R)
    {lam Lam : ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hpar : A9 lam Lam A₀) :
    A9 (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2)
      (Matrix.of fun m l ↦ ∑ p : Fin n, ∑ q : Fin n,
        Bu (cov.chart k hk) y m p * A₀ p q * Bu (cov.chart k hk) y l q) := by
  let C := cov.chart k hk
  rcases (Ck.mp hpar) with ⟨hlam, hLam, hsymm, hquad⟩
  have hMJ1 := cov.one_le_M_J
  have hMK1 := cov.one_le_M_K
  have hlam_b : 0 < lam / cov.bndK ^ 2 := by positivity
  have hle_b : lam / cov.bndK ^ 2 ≤ Lam * cov.bndJ ^ 2 := by
    have h1 : lam / cov.bndK ^ 2 ≤ lam := div_le_self hlam.le (by nlinarith)
    have h2 : Lam ≤ Lam * cov.bndJ ^ 2 := le_mul_of_one_le_right (hlam.le.trans hLam) (by nlinarith)
    exact h1.trans (hLam.trans h2)
  refine Ck.mpr ⟨hlam_b, hle_b, ?_, fun ξ ↦ ?_⟩
  · (first | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro l; ext m) | (ext l : 1; (first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro m; try ext) | ext l m)
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq : A₀ q p = A₀ p q := congr_fun (congr_fun hsymm p) q
    rw [hpq]; ring
  · let η : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun p : Fin n ↦ ∑ m : Fin n, Bu C y m p * ξ m
    have hη_coord : ∀ p : Fin n, η p = ∑ m : Fin n, Bu C y m p * ξ m := fun p ↦ rfl
    have hq_eq : (∑ m : Fin n, ∑ l : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, Bu C y m p * A₀ p q * Bu C y l q) * ξ m * ξ l) =
        ∑ p : Fin n, ∑ q : Fin n, A₀ p q * η p * η q := by
      calc (∑ m, ∑ l, (∑ p, ∑ q, Bu C y m p * A₀ p q * Bu C y l q) * ξ m * ξ l)
          = ∑ m, ∑ l, ∑ p, ∑ q, A₀ p q * (Bu C y m p * ξ m) * (Bu C y l q * ξ l) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ m, ∑ p, ∑ l, ∑ q, A₀ p q * (Bu C y m p * ξ m) * (Bu C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ m, ∑ l, ∑ q, A₀ p q * (Bu C y m p * ξ m) * (Bu C y l q * ξ l) :=
            Finset.sum_comm
        _ = ∑ p, ∑ m, ∑ q, ∑ l, A₀ p q * (Bu C y m p * ξ m) * (Bu C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ m, ∑ l, A₀ p q * (Bu C y m p * ξ m) * (Bu C y l q * ξ l) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, A₀ p q * η p * η q := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hη_coord p, hη_coord q]
            have h1 : A₀ p q * (∑ m : Fin n, Bu C y m p * ξ m) =
                ∑ m : Fin n, A₀ p q * (Bu C y m p * ξ m) := Finset.mul_sum ..
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
    have hη_le : ‖η‖ ^ 2 ≤ cov.bndJ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hη_coord]
      have hsum_le : ∑ p : Fin n, (∑ m : Fin n, Bu C y m p * ξ m) ^ 2 ≤
          (∑ p : Fin n, ∑ m : Fin n, (Bu C y m p) ^ 2) * ∑ m : Fin n, (ξ m) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ Bu C y m p) (fun m ↦ ξ m)
      have hMJ_y : ∑ p : Fin n, ∑ m : Fin n, (Bu C y m p) ^ 2 ≤ cov.bndJ ^ 2 := by
        have h1 := cov.chartJ_norm_le k hk y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        change ∑ p : Fin n, ∑ m : Fin n, (Bu (cov.chart k hk) y m p) ^ 2 ≤ cov.bndJ ^ 2
        exact h1
      exact hsum_le.trans
        (mul_le_mul_of_nonneg_right hMJ_y (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hξ_le : ‖ξ‖ ^ 2 ≤ cov.bndK ^ 2 * ‖η‖ ^ 2 := by
      have hyb := C.closedBall_sub_ball le_rfl hy
      have hid : (fderiv ℝ C.e (C.e.symm y)).comp (fderiv ℝ C.e.symm y) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        have hev : (C.e ∘ C.e.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [isOpen_ball.mem_nhds hyb] with w hw; exact C.Qt hw
        have hcomp := fderiv_comp y (C.toFun_cd.differentiable (by simp) (C.e.symm y))
          ((C.symm_cd y hyb).differentiableAt (by simp))
        rw [← hcomp, hev.fderiv_eq, fderiv_id]
      have hJK_id : ∀ m' m : Fin n,
          ∑ p : Fin n, Bu C y m' p * (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p =
          if m' = m then 1 else 0 := fun m' m ↦ by
        have h1 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            EuclideanSpace.single m 1 := by
          simpa using congrArg (fun L ↦ L (EuclideanSpace.single m 1)) hid
        have h2 : fderiv ℝ C.e (C.e.symm y) (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) =
            ∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p •
              fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1) := by
          conv_lhs => rw [Ok (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1))]
          rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
        have hcoord := congr_fun (congr_arg WithLp.ofLp (h2.symm.trans h1)) m'
        change (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p •
            fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1)) m' =
            (EuclideanSpace.single m (1 : ℝ)) m' at hcoord
        rw [J9, O4] at hcoord
        simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
        rw [← hcoord]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hJ_eq : Bu C y m' p =
            (fderiv ℝ C.e (C.e.symm y) (EuclideanSpace.single p 1)) m' := by
          change (fderiv ℝ C.e (Ll C y) (EuclideanSpace.single p 1)) m' = _
          rw [Gg C hy]
        rw [hJ_eq, mul_comm]
      have hξ_eq : ∀ m : Fin n, ξ m =
          ∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p * η p := fun m ↦ by
        simp_rw [hη_coord, Finset.mul_sum]; rw [Finset.sum_comm]
        have hinner : ∀ m' : Fin n,
            (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p *
              (Bu C y m' p * ξ m')) = (if m' = m then 1 else 0) * ξ m' := fun m' ↦ by
          rw [← hJK_id m' m, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp_rw [hinner]; rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'; simp [hm']
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hξ_eq]
      have hsum_le : ∑ m : Fin n,
          (∑ p : Fin n, (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p * η p) ^ 2 ≤
          (∑ m : Fin n, ∑ p : Fin n,
            ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) ^ 2) *
            ∑ p : Fin n, (η p) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun m _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p ↦ (fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) (fun p ↦ η p)
      have hMK_y : ∑ m : Fin n, ∑ p : Fin n,
          ((fderiv ℝ C.e.symm y (EuclideanSpace.single m 1)) p) ^ 2 ≤ cov.bndK ^ 2 := by
        have h1 := cov.chartK_norm_le k hk y hy
        rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact hsum_le.trans
        (mul_le_mul_of_nonneg_right hMK_y (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [Matrix.of_apply]
    rw [hq_eq]; constructor
    · have h1 := (hquad η).1
      have h2 : lam / cov.bndK ^ 2 * ‖ξ‖ ^ 2 ≤ lam * ‖η‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact h2.trans h1
    · exact (hquad η).2.trans (by
        calc Lam * ‖η‖ ^ 2 ≤ Lam * (cov.bndJ ^ 2 * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hη_le (hlam.le.trans hLam)
          _ = Lam * cov.bndJ ^ 2 * ‖ξ‖ ^ 2 := by ring)
def D8 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let ψC2 := Bd hτ (cov.A1 k hk) M_ψ hMψ
    ((cov.Fu k hk).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun y ↦ abs_le.mpr ⟨by linarith [cov.H5 k hk y], cov.H4 k hk y⟩)
    hD1 hD2 hH2
  (ContinuousLinearMap.mul ℝ ℝ).Ao
    (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) ψC2)
    (Aa.Az (A0 (cov.invMap k hk))
      (B3 hinv_lip) g)
@[simp]
lemma Iu {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    D8 cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g p =
      cov.A1 k hk p.1.space * g (A0 (cov.invMap k hk) p) := by
  simp [D8]
lemma H8 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg0 : ∀ x ∈ frontier Q, g (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y (lastIdx hn) = 0) :
    D8 cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g
      (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
  rw [Iu, Ax, Bj]
  by_cases hψ : cov.A1 k hk y = 0
  · rw [hψ, zero_mul]
  · have hyR := cov.Fd k hk hψ
    have hfr : cov.invMap k hk y ∈ frontier Q := by
      rw [cov.P1 k hk hyR]
      have hy' : y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (K2 hn).symm
        rwa [hidx]
      exact ((cov.chart k hk).symm_mem_frontier_iff y
        ((cov.chart k hk).closedBall_sub_ball le_rfl hyR)).mpr hy'
    rw [hg0 _ hfr, mul_zero]
lemma Lf {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hKinv : 1 ≤ K_inv)
    (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ1 : 1 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ) :
    ‖D8 cov k hk hτ hinv_lip (by linarith only [hMψ1]) hD1 hD2 hH2 g‖ ≤
      (1 + 2 * M_ψ) * (K_inv : ℝ) * ‖g‖ := by
  dsimp only [D8]
  have hψ_le : ‖Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (Bd hτ (cov.A1 k hk) M_ψ (by linarith only [hMψ1])
        ((cov.Fu k hk).of_le (WithTop.coe_le_coe.mpr le_top))
        (fun y ↦ abs_le.mpr ⟨by linarith [cov.H5 k hk y], cov.H4 k hk y⟩)
        hD1 hD2 hH2)‖ ≤ 1 + 2 * M_ψ := by
    have h1 := E3 (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num) hτ (cov.A1 k hk) M_ψ (by linarith only [hMψ1])
      ((cov.Fu k hk).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun y ↦ abs_le.mpr ⟨by linarith [cov.H5 k hk y], cov.H4 k hk y⟩)
      hD1 hD2 hH2
    rwa [max_eq_right hMψ1] at h1
  have hg_le : ‖Aa.Az (A0 (cov.invMap k hk))
      (B3 hinv_lip) g‖ ≤ (K_inv : ℝ) * ‖g‖ := by
    have hL := Aa.Dx (α := (1 / 2 : ℝ≥0)) (Y := ℝ)
      (B3 (a := (0 : ℝ)) (b := τ) hinv_lip)
    have hK_r : max (1 : ℝ) (((max K_inv 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) ≤ (K_inv : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K_inv : ℝ) := by exact_mod_cast hKinv
      rw [max_eq_left hKinv]
      refine max_le hK1 ?_
      exact (Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)).trans_eq (Real.rpow_one _)
    calc ‖Aa.Az (A0 (cov.invMap k hk))
            (B3 hinv_lip) g‖
        ≤ max (1 : ℝ) (((max K_inv 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) * ‖g‖ :=
          (Aa.Az _ _).le_of_opNorm_le hL g
      _ ≤ (K_inv : ℝ) * ‖g‖ := mul_le_mul_of_nonneg_right hK_r (norm_nonneg g)
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).A3
    (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (Bd hτ (cov.A1 k hk) M_ψ (by linarith only [hMψ1])
        ((cov.Fu k hk).of_le (WithTop.coe_le_coe.mpr le_top))
        (fun y ↦ abs_le.mpr ⟨by linarith [cov.H5 k hk y], cov.H4 k hk y⟩)
        hD1 hD2 hH2))
    (Aa.Az (A0 (cov.invMap k hk))
      (B3 hinv_lip) g)
  have hnm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
      rw [one_mul]; exact (norm_mul_le a b)
  calc ‖(ContinuousLinearMap.mul ℝ ℝ).Ao _ _‖
      ≤ 1 * (1 + 2 * M_ψ) * ((K_inv : ℝ) * ‖g‖) :=
        hmul.trans (mul_le_mul (mul_le_mul hnm hψ_le (norm_nonneg _) zero_le_one) hg_le
          (norm_nonneg _) (by positivity))
    _ = (1 + 2 * M_ψ) * (K_inv : ℝ) * ‖g‖ := by ring
lemma Kc {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {τ : ℝ} (hτ : 0 < τ) {K_inv : ℝ≥0} (hinv_lip : LipschitzWith K_inv (cov.invMap k hk))
    {M_ψ : ℝ} (hMψ : 0 ≤ M_ψ) (hD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ)
    (hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ)
    (hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball k (2 * cov.rad k)) (t : Icc (0 : ℝ) τ) :
    D8 cov k hk hτ hinv_lip hMψ hD1 hD2 hH2 g
        (Af (cov.Br k hk x) t) =
      g (Af x t) := by
  rw [Iu, Ax, Bj]
  have hx2 : x ∈ closedBall k (2 * cov.rad k) := ball_subset_closedBall hx
  have hx4 : x ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hx
  have hfwd : cov.Br k hk x = (cov.chart k hk).e x := cov.Mu k hk hx2
  have hhalf : (cov.chart k hk).e x ∈ ball (0 : EuclideanSpace ℝ (Fin n))
      ((cov.chart k hk).R / 2) := cov.ball4_maps_halfR k hk hx4
  have hψ1 : cov.A1 k hk (cov.Br k hk x) = 1 := by
    rw [hfwd]; exact cov.O1 k hk (ball_subset_closedBall hhalf)
  have hinv_x : cov.invMap k hk (cov.Br k hk x) = x := by
    have hmemR :
        (cov.chart k hk).e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R :=
      closedBall_subset_closedBall (by linarith [(cov.chart k hk).hR])
        (ball_subset_closedBall hhalf)
    rw [hfwd, cov.P1 k hk hmemR]
    exact (cov.chart k hk).e.left_inv (cov.ball4_sub_source k hk hx4)
  rw [hψ1, one_mul, hinv_x]
lemma J0 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) :
    ∃ C_pb K_fwd K_inv M_ψ : ℝ, 1 ≤ C_pb ∧ 1 ≤ K_fwd ∧ 1 ≤ K_inv ∧ 1 ≤ M_ψ ∧
      (∀ k (hk : k ∈ cov.idx),
        (∀ {τ : ℝ} (hτ : 0 < τ) (v : Ac (1 / 2 : ℝ≥0)
            (EuclideanSpace ℝ (Fin n)) ℝ hτ),
          ‖Bf (by norm_num) (by norm_num) (cov.Br k hk)
            (cov.B0 k hk) (cov.Bp k hk) hτ v‖ ≤ C_pb * ‖v‖) ∧
        (∀ x, ‖fderiv ℝ (cov.Br k hk) x‖ ≤ K_fwd) ∧
        (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) x‖ ≤ K_fwd) ∧
        (∀ a b, ‖fderiv ℝ (cov.Br k hk) a - fderiv ℝ (cov.Br k hk) b‖ ≤
          K_fwd * ‖a - b‖) ∧
        (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.Br k hk)) b‖ ≤ K_fwd * ‖a - b‖) ∧
        (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
        (∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ) ∧
        (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ) ∧
        (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤
          M_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ))) := by
  classical
  have hα₀ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have h_k : ∀ k (hk : k ∈ cov.idx), ∃ c_pb k_fwd k_inv m_ψ : ℝ,
      1 ≤ c_pb ∧ 1 ≤ k_fwd ∧ 1 ≤ k_inv ∧ 1 ≤ m_ψ ∧
      (∀ {τ : ℝ} (hτ : 0 < τ) (v : Ac (1 / 2 : ℝ≥0)
          (EuclideanSpace ℝ (Fin n)) ℝ hτ),
        ‖Bf hα₀ hα₁ (cov.Br k hk)
          (cov.B0 k hk) (cov.Bp k hk) hτ v‖ ≤ c_pb * ‖v‖) ∧
      (∀ x, ‖fderiv ℝ (cov.Br k hk) x‖ ≤ k_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) x‖ ≤ k_fwd) ∧
      (∀ a b, ‖fderiv ℝ (cov.Br k hk) a - fderiv ℝ (cov.Br k hk) b‖ ≤
        k_fwd * ‖a - b‖) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.Br k hk)) b‖ ≤ k_fwd * ‖a - b‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ k_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ m_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ m_ψ) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤
        m_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ)) := fun k hk ↦ by
    obtain ⟨c_pb, hc_pos, hc⟩ := Kd hα₀ hα₁
      (cov.Br k hk) (cov.B0 k hk) (cov.Bp k hk)
    obtain ⟨K₁, K₂, hK1, hK2, hD1, hD2, hD3, _⟩ := Bg
      (cov.Br k hk) (cov.B0 k hk) (cov.Bp k hk)
    obtain ⟨L₁, _, hL1, _, _, _, _, hLlip⟩ := Bg
      (cov.invMap k hk) (cov.Oy k hk) (cov.Ld k hk)
    have hψcd := cov.Fu k hk
    have hψcs := cov.Kl k hk
    obtain ⟨B₁, hB1⟩ := (hψcd.fderiv_right (m := ∞)
      (by simp)).continuous.bounded_above_of_compact_support (hψcs.fderiv ℝ)
    obtain ⟨B₂, hB2⟩ := ((hψcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuous.bounded_above_of_compact_support ((hψcs.fderiv ℝ).fderiv ℝ)
    obtain ⟨B₃, hB3⟩ := ((hψcd.of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiff ℝ (3 : ℕ) _).continuous_iteratedFDeriv
      le_rfl).bounded_above_of_compact_support (hψcs.iteratedFDeriv 3)
    let k_fwd := max K₁ K₂
    let P₂ := max (max B₁ B₂) B₃
    let m_ψ := 2 * max 1 P₂
    have hD1_lip : ∀ a b, ‖fderiv ℝ (cov.Br k hk) a - fderiv ℝ (cov.Br k hk) b‖ ≤
        k_fwd * ‖a - b‖ := fun a b ↦
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ ((cov.B0 k hk).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) x)
        (fun x _ ↦ (hD2 x).trans (le_max_right K₁ K₂)) (mem_univ b) (mem_univ a))
    have hD2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.Br k hk)) b‖ ≤ k_fwd * ‖a - b‖ := fun a b ↦
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (((cov.B0 k hk).fderiv_right (m := ∞) (by simp)).fderiv_right
          (m := ∞) (by simp)).differentiable (by simp) x)
        (fun x _ ↦ (hD3 x).trans (le_max_right K₁ K₂)) (mem_univ b) (mem_univ a))
    have hPD1 : ∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ P₂ := fun y ↦
      (hB1 y).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hPD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ P₂ := fun y ↦
      (hB2 y).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hP2_hold : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
        fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤
        m_ψ * ‖a - b‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := fun a b ↦ by
      have hsup : ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ 2 * max 1 P₂ :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a)
          (fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b)).trans (by
          linarith [(hPD2 a).trans (le_max_right 1 P₂), (hPD2 b).trans (le_max_right 1 P₂)])
      have hlip : ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a -
          fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b‖ ≤ max 1 P₂ * (1 : ℝ)⁻¹ * ‖a - b‖ := by
        rw [inv_one, mul_one]
        have hmv : ‖iteratedFDeriv ℝ 2 (cov.A1 k hk) a -
            iteratedFDeriv ℝ 2 (cov.A1 k hk) b‖ ≤ max 1 P₂ * ‖a - b‖ := by
          refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ ↦ (hψcd.of_le (WithTop.coe_le_coe.mpr le_top) :
              ContDiff ℝ 3 _).differentiable_iteratedFDeriv
              (by norm_num) x)
            (fun x _ ↦ ?_) (mem_univ b) (mem_univ a)
          rw [norm_fderiv_iteratedFDeriv]
          exact (hB3 x).trans ((le_max_right _ _).trans (le_max_right 1 P₂))
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg u)) fun v ↦ ?_
        simp only [_root_.sub_apply]
        have heq_ab : fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a u v -
            fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b u v =
            (iteratedFDeriv ℝ 2 (cov.A1 k hk) a -
              iteratedFDeriv ℝ 2 (cov.A1 k hk) b) ![u, v] := by
          simp [_root_.iteratedFDeriv_two_apply]
        rw [heq_ab]
        have hle := ((iteratedFDeriv ℝ 2 (cov.A1 k hk) a -
          iteratedFDeriv ℝ 2 (cov.A1 k hk) b).le_opNorm ![u, v]).trans
          (mul_le_mul_of_nonneg_right hmv (by positivity))
        have hprod : ∏ i : Fin 2, ‖![u, v] i‖ = ‖u‖ * ‖v‖ := by
          simp [Fin.prod_univ_two]
        rw [hprod] at hle
        exact hle.trans_eq (by ring)
      simpa using Dg (by norm_num : (0 : ℝ) < (1 / 2 : ℝ≥0))
        (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) ≤ 1) one_pos (by positivity) (norm_nonneg (a - b))
        hlip hsup
    refine ⟨max 1 c_pb, k_fwd, L₁, m_ψ, le_max_left _ _, le_trans hK1 (le_max_left _ _),
      hL1, by dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂],
      fun {τ} hτ v ↦
        (hc hτ v).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)),
      fun x ↦ (hD1 x).trans (le_max_left _ _), fun x ↦ (hD2 x).trans (le_max_right _ _),
      hD1_lip, hD2_lip, hLlip,
      fun y ↦ (hPD1 y).trans (by
        dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂, le_max_right (1 : ℝ) P₂]),
      fun y ↦ (hPD2 y).trans (by
        dsimp [m_ψ]; linarith [le_max_left (1 : ℝ) P₂, le_max_right (1 : ℝ) P₂]),
      hP2_hold⟩
  choose c_pb k_fwd k_inv m_ψ hc1 hk1 hl1 hm1 hspec using h_k
  let C_pb : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then c_pb k hk else 1 else 1
  let K_fwd : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then k_fwd k hk else 1 else 1
  let K_inv : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then k_inv k hk else 1 else 1
  let M_ψ : ℝ := if hne : cov.idx.Nonempty then
    cov.idx.sup' hne fun k ↦ if hk : k ∈ cov.idx then m_ψ k hk else 1 else 1
  have hle_C : ∀ k (hk : k ∈ cov.idx), c_pb k hk ≤ C_pb := fun k hk ↦ by
    dsimp only [C_pb]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then c_pb k' hk' else 1) hk
  have hle_Kf : ∀ k (hk : k ∈ cov.idx), k_fwd k hk ≤ K_fwd := fun k hk ↦ by
    dsimp only [K_fwd]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then k_fwd k' hk' else 1) hk
  have hle_Ki : ∀ k (hk : k ∈ cov.idx), k_inv k hk ≤ K_inv := fun k hk ↦ by
    dsimp only [K_inv]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then k_inv k' hk' else 1) hk
  have hle_M : ∀ k (hk : k ∈ cov.idx), m_ψ k hk ≤ M_ψ := fun k hk ↦ by
    dsimp only [M_ψ]; simp only [show cov.idx.Nonempty from ⟨k, hk⟩, ↓reduceDIte]
    simpa only [hk, ↓reduceDIte] using Finset.le_sup'
      (fun k' ↦ if hk' : k' ∈ cov.idx then m_ψ k' hk' else 1) hk
  have hC1 : 1 ≤ C_pb := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hc1 k hk).trans (hle_C k hk)
    · simp [C_pb, hne]
  have hKf1 : 1 ≤ K_fwd := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hk1 k hk).trans (hle_Kf k hk)
    · simp [K_fwd, hne]
  have hKi1 : 1 ≤ K_inv := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hl1 k hk).trans (hle_Ki k hk)
    · simp [K_inv, hne]
  have hM1 : 1 ≤ M_ψ := by
    by_cases hne : cov.idx.Nonempty
    · obtain ⟨k, hk⟩ := hne; exact (hm1 k hk).trans (hle_M k hk)
    · simp [M_ψ, hne]
  refine ⟨C_pb, K_fwd, K_inv, M_ψ, hC1, hKf1, hKi1, hM1, fun k hk ↦ ?_⟩
  have hs := hspec k hk
  refine ⟨fun {τ} hτ v ↦ ?_,
    fun x ↦ (hs.2.1 x).trans (hle_Kf k hk), fun x ↦ (hs.2.2.1 x).trans (hle_Kf k hk),
    fun a b ↦ (hs.2.2.2.1 a b).trans (mul_le_mul_of_nonneg_right (hle_Kf k hk) (norm_nonneg _)),
    fun a b ↦ (hs.2.2.2.2.1 a b).trans (mul_le_mul_of_nonneg_right (hle_Kf k hk) (norm_nonneg _)),
    fun y₁ y₂ ↦
      (hs.2.2.2.2.2.1 y₁ y₂).trans (mul_le_mul_of_nonneg_right (hle_Ki k hk) (norm_nonneg _)),
    fun y ↦ (hs.2.2.2.2.2.2.1 y).trans (hle_M k hk),
    fun y ↦ (hs.2.2.2.2.2.2.2.1 y).trans (hle_M k hk),
    fun a b ↦ (hs.2.2.2.2.2.2.2.2 a b).trans
      (mul_le_mul_of_nonneg_right (hle_M k hk) (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have h1 := hs.1 hτ v
  convert h1.trans (mul_le_mul_of_nonneg_right (hle_C k hk) (norm_nonneg v))
end Lv
end A2.PDE
end
end
end B9
section Dr
section
noncomputable section
namespace Jq.Analysis.PDE.J6
open Filter Function Matrix Metric Set Topology Finset A2 A2.PDE
  Ah Ac
open Jq.Analysis.Cs
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
section Nh
set_option maxHeartbeats 1500000 in
lemma Df : (0 : ℝ≥0) < 1 / 2 := by norm_num
set_option maxHeartbeats 1500000 in
lemma Ix : (1 / 2 : ℝ≥0) < 1 := by norm_num
set_option maxHeartbeats 1500000 in
lemma Am : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
def Bm {α : ℝ≥0} {X : Type*} [MetricSpace X] (φ ψ : Aa α X ℝ) :
    Aa α X ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).Ao φ ψ
@[simp] lemma Ew {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (φ ψ : Aa α X ℝ) (x : X) : Bm φ ψ x = φ x * ψ x := by simp [Bm]
set_option maxHeartbeats 1500000 in
lemma Hd : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [one_mul]; exact norm_mul_le a b
set_option maxHeartbeats 1500000 in
lemma Cx {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (φ ψ : Aa α X ℝ) :
    ‖Bm φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ :=
  ((ContinuousLinearMap.mul ℝ ℝ).A3 φ ψ).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hd (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
def D9 {τ : ℝ} (i : Fin n)
    (G : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  Aa.Jf (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) G
@[simp] lemma H1 {τ : ℝ} (i : Fin n)
    (G : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    D9 i G p = G p (EuclideanSpace.single i 1) := by simp [D9]
set_option maxHeartbeats 1500000 in
lemma E2 (i : Fin n) :
    ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ 1 := by rw [PiLp.norm_single]; norm_num
set_option maxHeartbeats 1500000 in
lemma K3 {τ : ℝ} (i : Fin n)
    (G : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) : ‖D9 i G‖ ≤ ‖G‖ := by
  have hop : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      rw [one_mul, ContinuousLinearMap.apply_apply]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) (E2 i))
  exact ((Aa.Jf _).le_of_opNorm_le (Aa.Ob _) G).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg G)).trans_eq (one_mul _))
def Dh {τ : ℝ} (i l : Fin n)
    (H : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  Aa.Jf (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
    (Aa.Jf
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))) H)
@[simp] lemma Dn {τ : ℝ} (i l : Fin n)
    (H : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Dh i l H p = H p (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
  simp [Dh]
set_option maxHeartbeats 1500000 in
lemma K4 {τ : ℝ} (i l : Fin n)
    (H : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    ‖Dh i l H‖ ≤ ‖H‖ := by
  have hb : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ‖L (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)‖ ≤ ‖L‖ := fun L ↦
    calc ‖L (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)‖
        ≤ ‖L‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i 1‖ * ‖EuclideanSpace.single (𝕜 := ℝ) l 1‖ :=
          L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * 1 * 1 := by gcongr; exacts [E2 i, E2 l]
      _ = ‖L‖ := by ring
  have hw : HolderWith (nnHolderNorm (1 / 2 : ℝ≥0) (H : _ → _)) (1 / 2 : ℝ≥0)
      (Dh i l H : _ → _) := fun p q ↦ by
    have hp := H.holderWith p q
    rw [edist_dist, edist_dist] at hp ⊢
    refine (ENNReal.ofReal_le_ofReal ?_).trans hp
    rw [Real.dist_eq, dist_eq_norm, Dn, Dn]
    exact hb (H p - H q)
  refine (Aa.Ba (norm_nonneg H.toBoundedContinuousFunction)
    (fun p ↦ ?_) hw).trans ?_
  · rw [Dn]
    exact (hb (H p)).trans <| by
      simpa only [Aa.coe_toBoundedContinuousFunction] using
        H.toBoundedContinuousFunction.norm_coe_le_norm p
  · simpa only [Aa.coe_toBoundedContinuousFunction] using (Aa.norm_def H).symm.le
set_option maxHeartbeats 1500000 in
lemma Ml {τ : ℝ} (i l : Fin n)
    (H : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :
    ‖(Dh i l H).toBoundedContinuousFunction‖ ≤ ‖H.toBoundedContinuousFunction‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
  rw [Aa.coe_toBoundedContinuousFunction, Dn]
  have hcoe : ‖H p‖ ≤ ‖H.toBoundedContinuousFunction‖ := by
    simpa only [Aa.coe_toBoundedContinuousFunction] using
      H.toBoundedContinuousFunction.norm_coe_le_norm p
  calc ‖H p (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)‖
      ≤ ‖H p‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i 1‖ * ‖EuclideanSpace.single (𝕜 := ℝ) l 1‖ :=
        (H p).le_opNorm₂ _ _
    _ ≤ ‖H.toBoundedContinuousFunction‖ * 1 * 1 := by
        gcongr; exacts [E2 i, E2 l]
    _ = ‖H.toBoundedContinuousFunction‖ := by ring
def Hi {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X] (f : X → ℝ)
    {M H : ℝ} (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) : Aa α X ℝ :=
  let hw : HolderWith H.toNNReal α f := fun x y ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hhold x y)
  Aa.Au
    (BoundedContinuousFunction.ofNormedAddCommGroup f (hw.continuous hα) M fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbd x)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hw.memHolder)
@[simp] lemma Fe {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X]
    (f : X → ℝ) {M H : ℝ} (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) (x : X) :
    Hi hα f hH hbd hhold x = f x := by
  simp [Hi, Aa.B8]
set_option maxHeartbeats 1500000 in
lemma Jw {α : ℝ≥0} (hα : 0 < α) {X : Type*} [MetricSpace X] (f : X → ℝ)
    {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hbd : ∀ x, |f x| ≤ M)
    (hhold : ∀ x y, |f x - f y| ≤ H * dist x y ^ (α : ℝ)) :
    ‖Hi hα f hH hbd hhold‖ ≤ M + H := by
  have hw : HolderWith H.toNNReal α (Hi hα f hH hbd hhold : _ → _) := fun x y ↦ by
    rw [Fe, Fe, edist_dist, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hhold x y)
  refine (Aa.Ba hM (fun x ↦ by
    rw [Fe, Real.norm_eq_abs]; exact hbd x) hw).trans ?_
  rw [Real.coe_toNNReal H hH]
set_option maxHeartbeats 1500000 in
lemma Ih {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (f : E → ℝ)
    {M L : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |f x| ≤ M)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    ∀ p q : Ar (E := E) a b,
      |f p.1.space - f q.1.space| ≤ (2 * max M L) * dist p q ^ (α : ℝ) :=
  fun p q ↦ by
    have hsup : |f p.1.space - f q.1.space| ≤ 2 * max M L :=
      (abs_sub _ _).trans (by linarith [hbd p.1.space, hbd q.1.space, le_max_left M L])
    have hlip' : |f p.1.space - f q.1.space| ≤
        max M L * (1 : ℝ)⁻¹ * ‖p.1.space - q.1.space‖ := by
      rw [inv_one, mul_one]
      exact (hlip p.1.space q.1.space).trans
        (mul_le_mul_of_nonneg_right (le_max_right M L) (norm_nonneg _))
    have hi := Dg (show (0 : ℝ) < (α : ℝ) from hα₀)
      (show (α : ℝ) ≤ 1 from hα₁) one_pos (by positivity)
      (norm_nonneg (p.1.space - q.1.space)) hlip' hsup
    have hsp : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Hu p.1 q.1
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hsp α.coe_nonneg
    rw [show (1 : ℝ)⁻¹ ^ (α : ℝ) = 1 by simp, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
set_option maxHeartbeats 1500000 in
lemma Jx {τ : ℝ}
    (φ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (φ₀ : ℝ) (η M : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {S : Set (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hη_le : ∀ p, |η p| ≤ 1) (hη_supp : ∀ p ∉ S, η p = 0)
    (hφ_S : ∀ p ∈ S, |φ p - φ₀| ≤ δ) :
    ‖Bm (Aa.const φ₀ - φ) (Bm η M)‖ ≤
      δ * (‖M‖ + (nnHolderNorm (1 / 2 : ℝ≥0) (η : _ → _) : ℝ) *
          ‖M.toBoundedContinuousFunction‖) +
        ‖φ‖ * ‖M.toBoundedContinuousFunction‖ := by
  have heq : Bm (Aa.const φ₀ - φ) (Bm η M) =
      -((ContinuousLinearMap.mul ℝ ℝ).Ao (φ - Aa.const φ₀)
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).Ao η M)) := by (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext)); simp [Bm]
  rw [heq, norm_neg]
  exact (Ga (ContinuousLinearMap.mul ℝ ℝ) Hd
    φ φ₀ η M hδ (fun p ↦ by simpa [Real.norm_eq_abs] using hη_le p) hη_supp
    (fun p hp ↦ by simpa [Real.norm_eq_abs] using hφ_S p hp)).trans_eq (one_mul _)
set_option maxHeartbeats 1500000 in
lemma Hw {α : ℝ≥0} {τ : ℝ}
    (φ : Aa α (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p q : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |φ p - φ q| ≤ ‖φ‖ * dist p q ^ (α : ℝ) := by
  have hh := φ.holderWith p q
  rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have h2 : (nnHolderNorm α (φ : _ → _) : ℝ) ≤ ‖φ‖ := by
    simpa only [Aa.coe_toBoundedContinuousFunction] using φ.Fp
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))
set_option maxHeartbeats 1500000 in
lemma Gw {τ_max τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_max)
    (x p₀ : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    dist (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
        (Af p₀ ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
      ‖x - p₀‖ + Real.sqrt τ := by
  rw [Subtype.dist_eq, Ah.dist_eq, Ax, Ax,
    Gh, Gh, sub_zero, dist_eq_norm, abs_of_nonneg t.2.1]
  exact add_le_add le_rfl (by rw [Real.sqrt_le_sqrt_iff hτ.le]; exact t.2.2)
set_option maxHeartbeats 1500000 in
lemma I3 {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) (u : Ac α E F hab)
    {x : E} (hu : ∀ s : Icc a b, u (Af x s) = 0) (t : Icc a b) :
    An u (Af x t) = 0 := by
  have hd := u.Cn x t
  have hconst : HasDerivWithinAt (A4 hab.le (Aw u) x) (0 : F) (Icc a b) t.1 := by
    refine (hasDerivWithinAt_const t.1 (Icc a b) (0 : F)).congr (fun s hs ↦ ?_) ?_
    · rw [Bn hab.le (Aw u) x ⟨s, hs⟩, Da, hu ⟨s, hs⟩]
    · rw [Bn hab.le (Aw u) x t, Da, hu t]
  have huniq : UniqueDiffWithinAt ℝ (Icc a b) t.1 := (uniqueDiffOn_Icc hab) t.1 t.2
  have heq := huniq.eq hd hconst.hasFDerivWithinAt
  simpa using congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) heq
set_option maxHeartbeats 1500000 in
lemma It (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  (first | ext j | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro j; try ext))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
set_option maxHeartbeats 1500000 in
lemma Ea {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {E : Type*}
    [NormedAddCommGroup E] (f : ι₁ → ι₂ → E) {C : ℝ} (hf : ∀ i l, ‖f i l‖ ≤ C) :
    ‖∑ i : ι₁, ∑ l : ι₂, f i l‖ ≤ (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * C :=
  (norm_sum_le _ _).trans <| by
    calc ∑ i : ι₁, ‖∑ l : ι₂, f i l‖
        ≤ ∑ _i : ι₁, (Fintype.card ι₂ : ℝ) * C :=
          Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans <|
            (Finset.sum_le_sum fun l _ ↦ hf i l).trans_eq (by simp)
      _ = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) * C := by simp [mul_assoc]
set_option maxHeartbeats 1500000 in
lemma Ku {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {d : ℝ} (hd : 0 ≤ d) (hbound : d ≤ 3 * r * Real.sqrt n + Real.sqrt τ) :
    d ^ (1 / 2 : ℝ) ≤ (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ) := by
  have h1 := (Real.rpow_le_rpow hd hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (Real.rpow_add_le_add_rpow (by positivity) (Real.sqrt_nonneg τ) (by norm_num) (by norm_num))
  have h2 : (3 * r * Real.sqrt n) ^ (1 / 2 : ℝ) =
      (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [show 3 * r * Real.sqrt n = (3 * Real.sqrt n) * r by ring,
      Real.mul_rpow (by positivity) hr.le]
  have h3 : (Real.sqrt τ) ^ (1 / 2 : ℝ) = τ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; norm_num
  linarith
set_option maxHeartbeats 1500000 in
lemma Ht {τ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (φ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (φ₀ : Fin n → Fin n → ℝ)
    (ηH : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    {S : Set (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)}
    {C_φ C_r C_τ K_M V : ℝ} (hCφ : 0 ≤ C_φ) (hCr : 0 ≤ C_r) (hCτ : 0 ≤ C_τ)
    (hV : 0 ≤ V)
    (hφ_n : ∀ i l, ‖φ i l‖ ≤ C_φ) (hφ₀_bd : ∀ i l, |φ₀ i l| ≤ C_φ)
    (hη_abs : ∀ p, |ηH p| ≤ 1) (hη_supp : ∀ p ∉ S, ηH p = 0)
    (hη_nn : (nnHolderNorm (1 / 2 : ℝ≥0) (ηH : _ → _) : ℝ) ≤
      2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ))
    (hφ_S : ∀ i l, ∀ p ∈ S, |φ i l p - φ₀ i l| ≤ C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ))
    (hM_n : ∀ i l, ‖M i l‖ ≤ K_M * V)
    (hM_bcf : ∀ i l, ‖(M i l).toBoundedContinuousFunction‖ ≤ τ ^ (1 / 4 : ℝ) * V) :
    let err₁ := ∑ i : Fin n, ∑ l : Fin n, Bm (Aa.const (φ₀ i l) - φ i l)
      (Bm ηH (M i l))
    ‖err₁‖ ≤ ((n : ℝ) ^ 2 * C_r * K_M * r ^ (1 / 2 : ℝ) +
        (n : ℝ) ^ 2 * (2 * Ak n * C_r +
          C_τ * (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + C_φ) *
          τ ^ (1 / 4 : ℝ)) * V ∧
      ‖err₁.toBoundedContinuousFunction‖ ≤
        (n : ℝ) ^ 2 * (2 * C_φ) * τ ^ (1 / 4 : ℝ) * V := by
  intro err₁
  have hB_nn : 0 ≤ Ak n := by linarith [Bl n]
  have hτ_le1 : τ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hτ.le hτ1 (by norm_num)
  have hrr : r ^ (1 / 2 : ℝ) * r⁻¹ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow hr.le (inv_nonneg.mpr hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow]
  refine ⟨?_, ?_⟩
  · have hterm : ∀ i l : Fin n,
        ‖Bm (Aa.const (φ₀ i l) - φ i l) (Bm ηH (M i l))‖ ≤
          (C_r * K_M * r ^ (1 / 2 : ℝ) +
            (2 * Ak n * C_r +
              C_τ * (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + C_φ) *
              τ ^ (1 / 4 : ℝ)) * V := fun i l ↦ by
      have hm := Jx (φ i l) (φ₀ i l) ηH (M i l) (S := S)
        (δ := C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) (by positivity) hη_abs hη_supp
        (hφ_S i l)
      have hM1 : ‖M i l‖ + (nnHolderNorm (1 / 2 : ℝ≥0) (ηH : _ → _) : ℝ) *
          ‖(M i l).toBoundedContinuousFunction‖ ≤
          (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V := by
        have h1 := mul_le_mul hη_nn (hM_bcf i l) (norm_nonneg _) (by positivity)
        linarith [hM_n i l]
      have hlt : K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ) ≤
          K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hτ_le1 (by positivity :
          0 ≤ 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ))
        linarith
      have h1 : (C_r * r ^ (1 / 2 : ℝ)) *
          (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V =
          C_r * K_M * r ^ (1 / 2 : ℝ) * V +
            2 * Ak n * C_r * (r ^ (1 / 2 : ℝ) * r⁻¹ ^ (1 / 2 : ℝ)) *
              τ ^ (1 / 4 : ℝ) * V := by ring
      have hcross : (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
          ((K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) ≤
          C_r * K_M * r ^ (1 / 2 : ℝ) * V +
            (2 * Ak n * C_r +
              C_τ * (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ))) *
              τ ^ (1 / 4 : ℝ) * V := by
        rw [show (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
            ((K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) =
            (C_r * r ^ (1 / 2 : ℝ)) *
              (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V +
            C_τ * (K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) *
              τ ^ (1 / 4 : ℝ) * V by ring, h1, hrr, mul_one]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt hCτ)
          (mul_nonneg (Real.rpow_nonneg hτ.le (1 / 4 : ℝ)) hV)
        linarith
      have hφ_t : ‖φ i l‖ * ‖(M i l).toBoundedContinuousFunction‖ ≤ C_φ * τ ^ (1 / 4 : ℝ) * V :=
        (mul_le_mul (hφ_n i l) (hM_bcf i l) (norm_nonneg (M i l).toBoundedContinuousFunction)
          hCφ).trans_eq (by ring)
      calc ‖Bm (Aa.const (φ₀ i l) - φ i l) (Bm ηH (M i l))‖
          ≤ (C_r * r ^ (1 / 2 : ℝ) + C_τ * τ ^ (1 / 4 : ℝ)) *
              ((K_M + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) * τ ^ (1 / 4 : ℝ)) * V) +
              C_φ * τ ^ (1 / 4 : ℝ) * V :=
            hm.trans (add_le_add (mul_le_mul_of_nonneg_left hM1 (by positivity)) hφ_t)
        _ ≤ _ := by linarith
    simpa [err₁, Fintype.card_fin, sq] using
      (Ea _ hterm).trans_eq (by simp [Fintype.card_fin]; ring)
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [Aa.coe_toBoundedContinuousFunction]
    simp only [err₁, Aa.sum_apply, Ew, Aa.sub_apply,
      Aa.const_apply]
    have hterm : ∀ i l : Fin n,
        ‖(φ₀ i l - φ i l p) * (ηH p * M i l p)‖ ≤ 2 * C_φ * τ ^ (1 / 4 : ℝ) * V := fun i l ↦ by
      have ha1 : |φ i l p| ≤ C_φ := by
        have h1 : |φ i l p| = ‖φ i l p‖ := (Real.norm_eq_abs _).symm
        rw [h1]; exact ((φ i l).norm_apply_le p).trans (hφ_n i l)
      have hdiff : |φ₀ i l - φ i l p| ≤ 2 * C_φ := (abs_sub _ _).trans (by linarith [hφ₀_bd i l])
      have hm_abs : |M i l p| ≤ τ ^ (1 / 4 : ℝ) * V := by
        have h1 : |M i l p| = ‖(M i l).toBoundedContinuousFunction p‖ := by
          rw [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs]
        rw [h1]; exact ((M i l).toBoundedContinuousFunction.norm_coe_le_norm p).trans (hM_bcf i l)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |φ₀ i l - φ i l p| * (|ηH p| * |M i l p|)
          ≤ (2 * C_φ) * (1 * (τ ^ (1 / 4 : ℝ) * V)) :=
            mul_le_mul hdiff (mul_le_mul (hη_abs p) hm_abs (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = 2 * C_φ * τ ^ (1 / 4 : ℝ) * V := by ring
    simpa [Fintype.card_fin, sq] using
      (Ea (fun i l ↦ (φ₀ i l - φ i l p) * (ηH p * M i l p)) hterm).trans_eq
        (by simp [Fintype.card_fin]; ring)
end Nh
section Oh
set_option maxHeartbeats 1500000 in
lemma En {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (Ai r j) (2 * r * Real.sqrt n)) :
    Aq r j x = 0 ∧
      fderiv ℝ (Aq r j) x = 0 ∧
      fderiv ℝ (fderiv ℝ (Aq r j)) x = 0 := by
  have hgt : r * Real.sqrt n < ‖x - Ai r j‖ := by
    have hge : 2 * r * Real.sqrt n < ‖x - Ai r j‖ := by
      simpa [mem_closedBall, dist_eq_norm] using hx
    have hnn : 0 ≤ r * Real.sqrt n := by positivity
    linarith
  have hev : Aq r j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) |
        r * Real.sqrt n < ‖y - Ai r j‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [hopen.mem_nhds hgt] with y hy
    by_contra hne
    exact not_le.mpr hy (F6 hr hne)
  refine ⟨hev.eq_of_nhds, ?_, ?_⟩
  · rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  · have hev1 : fderiv ℝ (Aq r j) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy]; exact fderiv_const_apply 0
    rw [hev1.fderiv_eq]; exact fderiv_const_apply 0
set_option maxHeartbeats 1500000 in
lemma Fh {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ) :
    ∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
      Ap Am (As hτ hr j) p = 0 ∧
      (∀ i, D9 i (Aj Am (As hτ hr j)) p = 0) ∧
      (∀ i l, Dh i l (Ad (As hτ hr j)) p = 0) := by
  intro p hp
  obtain ⟨hη0, hD10, hD20⟩ := En hr j hp
  refine ⟨by simp only [Bk, Cc, hη0],
    fun i ↦ by
      simp only [H1, A7, G3, hD10,
        _root_.zero_apply],
    fun i l ↦ ?_⟩
  obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
  simp only [Dn, Fn]
  simp only [Ax] at hD20
  simp only [hD20, _root_.zero_apply]
set_option maxHeartbeats 1500000 in
lemma Hr {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖Ap Am v‖ ≤ 24 * τ ^ (1 / 4 : ℝ) * ‖v‖ ∧
    (∀ i : Fin n, ‖D9 i (Aj Am v)‖ ≤
      24 * τ ^ (1 / 4 : ℝ) * ‖v‖) ∧
    (∀ i l : Fin n, ‖Dh i l (Ad v)‖ ≤ ‖v‖) ∧
    (∀ i l : Fin n, ‖(Dh i l (Ad v)).toBoundedContinuousFunction‖ ≤
      τ ^ (1 / 4 : ℝ) * ‖v‖) := by
  have hlow := Dt Am
    hτ hτ1 v hv0
  have hcoe : (1 - ((1 / 2 : ℝ≥0) : ℝ)) / 2 = 1 / 4 := by norm_num
  rw [hcoe] at hlow
  refine ⟨by linarith [hlow.2, norm_nonneg (Aj Am v)],
    fun i ↦ (K3 i _).trans
      (by linarith [hlow.2, norm_nonneg (Ap Am v)]),
    fun i l ↦ (K4 i l _).trans (Gv v),
    fun i l ↦ (Ml i l _).trans (by
      simpa only [show ((1 / 2 : ℝ≥0) : ℝ) / 2 = (1 / 4 : ℝ) by norm_num] using
        F7 hτ v hv0)⟩
set_option maxHeartbeats 1500000 in
lemma H9 {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ) :
    ‖Ap Am (As hτ hr j)‖ ≤
        1 + 2 * max 1 (Ae n r) ∧
    (∀ i, ‖D9 i (Aj Am (As hτ hr j))‖ ≤
        3 * Ae n r) ∧
    (∀ i l, ‖Dh i l (Ad (As hτ hr j))‖ ≤
        1 + 3 * Ae n r) ∧
    (nnHolderNorm (1 / 2 : ℝ≥0)
        (Ap Am (As hτ hr j) : _ → _) : ℝ) ≤
      2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ) := by
  refine ⟨Im hτ hr j,
    fun i ↦ (K3 i _).trans (Gt hτ hr j),
    fun i l ↦ (K4 i l _).trans ?_,
    J3 hτ hr j⟩
  have hnv := Ac.norm_eq (As hτ hr j)
  have hle := Hc hτ hr j
  have h1 : ‖Ad (As hτ hr j)‖ ≤ ‖As hτ hr j‖ := by
    linarith only [hnv, norm_nonneg (Aw (As hτ hr j)),
      norm_nonneg (Ag (As hτ hr j)),
      norm_nonneg (An (As hτ hr j))]
  exact h1.trans hle
set_option maxHeartbeats 1500000 in
lemma Go {τ r : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (aτ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖aτ i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖bτ i‖) ≤ M_b)
    (hc_bd : ‖cτ‖ ≤ M_c) (j : Fin n → ℤ)
    (w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    let ηC2 := As hτ hr j
    let ηH := Ap Am ηC2
    let Dη := fun i ↦ D9 i (Aj Am ηC2)
    let D2η := fun i l ↦ Dh i l (Ad ηC2)
    let Dw := fun i ↦ D9 i (Aj Am w)
    let wH := Ap Am w
    ‖-(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
          (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)) -
        (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)) -
        Bm cτ (Bm ηH wH)‖ ≤
      ((n : ℝ) ^ 2 * M_a0 * 24 *
          (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 *
          (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
  intro ηC2 ηH Dη D2η Dw wH
  obtain ⟨hwH_n, hDw_n, _, _⟩ := Hr hτ hτ1 w hw0
  obtain ⟨hη_n, hDη_n, hD2η_n, _⟩ := H9 hτ hr j
  have hDB_nn : 0 ≤ Ae n r := C9 hr
  have ha_t : ‖∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
      (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)‖ ≤
      (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    have hterm : ∀ i l : Fin n,
        ‖Bm (aτ i l) (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)‖ ≤
          M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) *
            τ ^ (1 / 4 : ℝ) * ‖w‖ := fun i l ↦ by
      have h1a : ‖Bm (Dη i) (Dw l)‖ ≤
          (3 * Ae n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (Cx _ _).trans
          (mul_le_mul (hDη_n i) (hDw_n l) (norm_nonneg (Dw l)) (mul_nonneg (by norm_num) hDB_nn))
      have h1b : ‖Bm (Dη l) (Dw i)‖ ≤
          (3 * Ae n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (Cx _ _).trans
          (mul_le_mul (hDη_n l) (hDw_n i) (norm_nonneg (Dw i)) (mul_nonneg (by norm_num) hDB_nn))
      have h2 : ‖Bm (D2η i l) wH‖ ≤
          (1 + 3 * Ae n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (Cx _ _).trans (mul_le_mul (hD2η_n i l) hwH_n (norm_nonneg wH) (by positivity))
      have h12 : ‖Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH‖ ≤
          24 * (6 * Ae n r + (1 + 3 * Ae n r)) *
            τ ^ (1 / 4 : ℝ) * ‖w‖ :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
      exact (Cx _ _).trans
        ((mul_le_mul (ha_bd i l) h12
          (norm_nonneg (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH))
          hMa0).trans_eq (by ring))
    simpa [Fintype.card_fin, sq] using
      (Ea _ hterm).trans_eq (by simp [Fintype.card_fin]; ring)
  have hb_t : ‖∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)‖ ≤
      M_b * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin n, ‖Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)‖ ≤
        ‖bτ i‖ * (24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) *
          τ ^ (1 / 4 : ℝ) * ‖w‖) := fun i ↦ by
      have h1 : ‖Bm ηH (Dw i)‖ ≤
          (1 + 2 * max 1 (Ae n r)) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (Cx _ _).trans (mul_le_mul hη_n (hDw_n i) (norm_nonneg (Dw i)) (by positivity))
      have h2 : ‖Bm (Dη i) wH‖ ≤
          (3 * Ae n r) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖) :=
        (Cx _ _).trans
          (mul_le_mul (hDη_n i) hwH_n (norm_nonneg wH) (mul_nonneg (by norm_num) hDB_nn))
      exact (Cx _ _).trans
        (mul_le_mul le_rfl ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (norm_nonneg _))
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hb_bd (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (by linarith [hDB_nn, le_max_left 1 (Ae n r)]))
      (Real.rpow_nonneg hτ.le _)) (norm_nonneg w))).trans_eq (by ring)
  have hc_t : ‖Bm cτ (Bm ηH wH)‖ ≤
      M_c * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) *
        τ ^ (1 / 4 : ℝ) * ‖w‖ := by
    have h1 := (Cx ηH wH).trans
      (mul_le_mul hη_n hwH_n (norm_nonneg wH) (by positivity))
    have h2 : ‖Bm cτ (Bm ηH wH)‖ ≤
        M_c * ((1 + 2 * max 1 (Ae n r)) * (24 * τ ^ (1 / 4 : ℝ) * ‖w‖)) :=
      (Cx cτ (Bm ηH wH)).trans (mul_le_mul hc_bd h1 (norm_nonneg _) hMc)
    have h3 : 1 + 2 * max 1 (Ae n r) ≤
        1 + 2 * max 1 (Ae n r) + 3 * Ae n r :=
      le_add_of_nonneg_right (by positivity)
    exact (h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3 (by positivity)) hMc)).trans_eq (by ring)
  have htri : ‖-(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
          (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)) -
        (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)) -
        Bm cτ (Bm ηH wH)‖ ≤
      ‖∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
          (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)‖ +
        ‖∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)‖ +
        ‖Bm cτ (Bm ηH wH)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    simpa only [norm_neg] using norm_sub_le (-(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
      (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)))
      (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH))
  linarith
set_option maxHeartbeats 1500000 in
lemma Px {τ : ℝ} (hτ : 0 < τ)
    (aτ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A₀ : Fin n → Fin n → ℝ)
    (ηC2 v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g err₁ err₂ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (hv_pde : Av Am (fun i l ↦ Aa.const (A₀ i l))
      0 0 v = g)
    (hη_dt : An ηC2 p = 0)
    (herr₁_eq : err₁ p = ∑ i : Fin n, ∑ l : Fin n, (A₀ i l - aτ i l p) *
      (Aw ηC2 p * (Ad v p (EuclideanSpace.single i 1))
        (EuclideanSpace.single l 1)))
    (herr₂_eq : err₂ p =
      -(∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (Ag ηC2 p (EuclideanSpace.single i 1) *
          Ag v p (EuclideanSpace.single l 1) +
        Ag ηC2 p (EuclideanSpace.single l 1) *
          Ag v p (EuclideanSpace.single i 1) +
        (Ad ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * Aw v p)) -
      (∑ i : Fin n, bτ i p * (Aw ηC2 p * Ag v p (EuclideanSpace.single i 1) +
        Ag ηC2 p (EuclideanSpace.single i 1) * Aw v p)) -
      cτ p * (Aw ηC2 p * Aw v p)) :
    (Av Am aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).A5 Am ηC2 v) -
      Bm (Ap Am ηC2) g) p = (err₁ + err₂) p := by
  have hv_p := congrArg (fun φ : Aa _ _ _ ↦ φ p) hv_pde
  rw [Bq] at hv_p
  simp only [Aa.const_apply, Pi.zero_apply, Aa.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at hv_p
  have hmain : Aw ηC2 p * (∑ i : Fin n, ∑ l : Fin n, A₀ i l *
        (Ad v p (EuclideanSpace.single i 1)) (EuclideanSpace.single l 1)) -
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p * (Aw ηC2 p *
        (Ad v p (EuclideanSpace.single i 1)) (EuclideanSpace.single l 1)) =
      err₁ p := by
    rw [herr₁_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS_a3 : ((∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (Ag ηC2 p (EuclideanSpace.single i 1) *
          Ag v p (EuclideanSpace.single l 1)) +
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (Ag ηC2 p (EuclideanSpace.single l 1) *
          Ag v p (EuclideanSpace.single i 1))) +
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        ((Ad ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * Aw v p)) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l p *
        (Ag ηC2 p (EuclideanSpace.single i 1) *
          Ag v p (EuclideanSpace.single l 1) +
        Ag ηC2 p (EuclideanSpace.single l 1) *
          Ag v p (EuclideanSpace.single i 1) +
        (Ad ηC2 p (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * Aw v p) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hS_b : (∑ i : Fin n, bτ i p * (Aw ηC2 p *
        Ag v p (EuclideanSpace.single i 1)) +
      ∑ i : Fin n, bτ i p * (Ag ηC2 p (EuclideanSpace.single i 1) *
        Aw v p)) =
      ∑ i : Fin n, bτ i p * (Aw ηC2 p * Ag v p (EuclideanSpace.single i 1) +
        Ag ηC2 p (EuclideanSpace.single i 1) * Aw v p) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have h_assoc : ∀ A B C D : ℝ, ((A + B) + (C + D)) = A + ((B + C) + D) := fun _ _ _ _ ↦ by ring
  have h_alg : ∀ x0 x1 x2 x3 x4 x5 x6 : ℝ,
      x0 * x1 - (x2 + x3 + x4 + x5) - x0 * (x1 - x6) = (x0 * x6 - x2) + (-x3 - x4 - x5) :=
    fun _ _ _ _ _ _ _ ↦ by ring
  rw [Aa.sub_apply, Bq, Ew, ← hv_p,
    Bk]
  simp only [ContinuousLinearMap.Dm,
    ContinuousLinearMap.Cz,
    ContinuousLinearMap.Ch,
    ContinuousLinearMap.Bv, ContinuousLinearMap.mul_apply',
    hη_dt, zero_mul, add_zero, mul_add, Finset.sum_add_distrib, Aa.add_apply]
  rw [h_assoc (∑ i, ∑ l, aτ i l p * (Aw ηC2 p * _)), hS_a3, hS_b, ← hmain, herr₂_eq]
  exact h_alg _ _ _ _ _ _ _
set_option maxHeartbeats 1500000 in
lemma Np {τ_max τ r : ℝ} (hτ_max : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_le : τ ≤ τ_max) (hr : 0 < r)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - Ai r j‖ ≤ r * Real.sqrt n)
    (v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hv_pde : Av (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun i l ↦ Aa.const
        (a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)))
      0 0 v = g) :
    ∃ err : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) → err p = 0) ∧
      (Av (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          (fun i l ↦ At hτ_le (a i l))
          (fun i ↦ At hτ_le (b i))
          (At hτ_le c)
          ((ContinuousLinearMap.mul ℝ ℝ).A5 (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (As hτ hr j) v) -
        Bm (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j)) g = err) ∧
      ‖err‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        ((n : ℝ) ^ 2 * (2 * Ak n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
            M_a0 * (1 + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
          (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          τ ^ (1 / 4 : ℝ)) * ‖v‖ ∧
      ‖err.toBoundedContinuousFunction‖ ≤
        ((n : ℝ) ^ 2 * (2 * M_a0) +
          (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hτ1 : τ ≤ 1 := hτ_le.trans hτ_max
  let ηC2 := As hτ hr j
  let ηH := Ap Am ηC2
  let aτ := fun i l ↦ At hτ_le (a i l)
  let bτ := fun i ↦ At hτ_le (b i)
  let cτ := At hτ_le c
  let D2v := fun i l ↦ Dh i l (Ad v)
  let Dv := fun i ↦ D9 i (Aj Am v)
  let vH := Ap Am v
  let Dη := fun i ↦ D9 i (Aj Am ηC2)
  let D2η := fun i l ↦ Dh i l (Ad ηC2)
  let A₀ := fun i l ↦ a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
  let err₁ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ i : Fin n, ∑ l : Fin n, Bm (Aa.const (A₀ i l) - aτ i l) (Bm ηH (D2v i l))
  let err₂ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    -(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
        (Bm (Dη i) (Dv l) + Bm (Dη l) (Dv i) + Bm (D2η i l) vH)) -
      (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dv i) + Bm (Dη i) vH)) -
      Bm cτ (Bm ηH vH)
  have haτ_n : ∀ i l, ‖aτ i l‖ ≤ M_a0 := fun i l ↦
    (Cl hτ_le (a i l)).trans (ha_bd i l)
  have hbτ_n : (∑ i : Fin n, ‖bτ i‖) ≤ M_b :=
    (Finset.sum_le_sum fun i _ ↦ Cl hτ_le (b i)).trans hb_bd
  have hcτ_n : ‖cτ‖ ≤ M_c := (Cl hτ_le c).trans hc_bd
  have herr2_n := Go hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMc
    haτ_n hbτ_n hcτ_n j v hv0
  obtain ⟨_, _, hD2_n, hD2_bcf⟩ := Hr hτ hτ1 v hv0
  obtain ⟨_, _, _, hη_nn⟩ := H9 hτ hr j
  have ha_diff : ∀ i l, ∀ p ∈ {p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ |
        p.1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)},
      |aτ i l p - A₀ i l| ≤
        M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + M_a0 * τ ^ (1 / 4 : ℝ) := by
    intro i l p hp
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    change (Af x t).1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) at hp
    rw [Ax, mem_closedBall, dist_eq_norm] at hp
    have hxp : ‖x - p_j‖ ≤ 3 * r * Real.sqrt n := calc
      ‖x - p_j‖ ≤ ‖x - Ai r j‖ + ‖Ai r j - p_j‖ := by
        simpa [sub_eq_add_neg, add_assoc] using
          norm_add_le (x - Ai r j) (Ai r j - p_j)
      _ ≤ 2 * r * Real.sqrt n + r * Real.sqrt n := by
          rw [norm_sub_rev (Ai r j) p_j]; exact add_le_add hp hpj
      _ = 3 * r * Real.sqrt n := by ring
    have hdist : dist (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
        (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
        3 * r * Real.sqrt n + Real.sqrt τ :=
      (Gw hτ hτ_le x p_j t).trans (add_le_add hxp le_rfl)
    have hd := Hw (a i l) (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
      (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    simp only [F3, A₀, aτ]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe] at hd
    exact (hd.trans (mul_le_mul (ha_bd i l) (Ku hτ hr dist_nonneg hdist)
      (Real.rpow_nonneg dist_nonneg _) hMa0)).trans_eq (by ring)
  obtain ⟨herr1_n, herr1_sup⟩ := Ht hτ hτ1 hr aτ A₀ ηH D2v
    (S := {p | p.1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)})
    (C_φ := M_a0) (C_r := M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) (C_τ := M_a0) (K_M := 1)
    hMa0 (by positivity) hMa0 (norm_nonneg v) haτ_n
    (fun i l ↦ by simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l))
    (fun p ↦ by
      simp only [ηH, ηC2, Bk, Cc]
      exact abs_le.mpr ⟨by linarith [Dj r j p.1.space],
        Di r j p.1.space⟩)
    (fun p hp ↦ (Fh hτ hr j p hp).1) hη_nn ha_diff
    (fun i l ↦ (hD2_n i l).trans_eq (one_mul _).symm) hD2_bcf
  refine ⟨err₁ + err₂, fun p hp ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨hηp, hD1p, hD2p⟩ := Fh hτ hr j p hp
    simp [err₁, err₂, ηH, Dη, D2η, ηC2, hηp, hD1p, hD2p]
  · (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext))
    refine Px hτ aτ bτ cτ A₀ ηC2 v g err₁ err₂ p hv_pde
      (by simp [ηC2, Gd])
      (by simp only [err₁, Aa.sum_apply, Ew, Aa.sub_apply,
        Aa.const_apply, ηH, D2v, Bk, Dn])
      (by simp only [err₂, Aa.sub_apply, Aa.neg_apply, Aa.sum_apply,
        Aa.add_apply, Ew, ηH, Dη, D2η, Dv, vH, Bk,
        A7, H1, Dn])
  · exact ((norm_add_le err₁ err₂).trans (add_le_add herr1_n herr2_n)).trans_eq (by ring)
  · have hadd : (err₁ + err₂).toBoundedContinuousFunction =
        err₁.toBoundedContinuousFunction + err₂.toBoundedContinuousFunction := by
      (first | ext x | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro x; try ext))
      simp only [BoundedContinuousFunction.add_apply, Aa.coe_toBoundedContinuousFunction,
        Aa.add_apply]
    have hsup : ‖(err₁ + err₂).toBoundedContinuousFunction‖ ≤
        ‖err₁.toBoundedContinuousFunction‖ + ‖err₂.toBoundedContinuousFunction‖ := by
      rw [hadd]; exact norm_add_le _ _
    exact (hsup.trans (add_le_add herr1_sup
      (err₂.norm_toBoundedContinuousFunction_le.trans herr2_n))).trans_eq (by ring)
set_option maxHeartbeats 1500000 in
lemma Pd {τ : ℝ} (hτ : 0 < τ)
    (aτ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (ηC2 w v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (g : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (J_mat : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (H_vec : Fin n → Fin n → Fin n →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (D2v_m : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (Dv_m : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (a_eff : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (A_flat : Fin n → Fin n → ℝ)
    (err₁ err_hess err₂ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (hη_dt : An ηC2 (Af x t) = 0)
    (hw_dt : An w (Af x t) = An v (Af y t))
    (hD2_exp : ∀ i l : Fin n,
      Ad w (Af x t) (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
        (∑ m : Fin n, ∑ q : Fin n,
          J_mat m i (Af x t) * J_mat q l (Af x t) * D2v_m m q (Af x t)) +
        ∑ m : Fin n, H_vec i l m (Af x t) * Dv_m m (Af x t))
    (hcomm : ∑ m : Fin n, ∑ q : Fin n, a_eff m q (Af x t) * D2v_m m q (Af x t) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) * ∑ m : Fin n, ∑ q : Fin n,
        J_mat m i (Af x t) * J_mat q l (Af x t) * D2v_m m q (Af x t))
    (hD2m_eq : ∀ m q, D2v_m m q (Af x t) =
      Ad v (Af y t) (EuclideanSpace.single m 1) (EuclideanSpace.single q 1))
    (hv_p : An v (Af y t) - ∑ m : Fin n, ∑ q : Fin n, A_flat m q *
      (Ad v (Af y t) (EuclideanSpace.single m 1))
        (EuclideanSpace.single q 1) = g (Af x t))
    (herr₁_eq : err₁ (Af x t) = ∑ m : Fin n, ∑ q : Fin n,
      (A_flat m q - a_eff m q (Af x t)) * (Aw ηC2 (Af x t) * D2v_m m q (Af x t)))
    (herr_hess_eq : err_hess (Af x t) = -(∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
      (Aw ηC2 (Af x t) * ∑ m : Fin n, H_vec i l m (Af x t) * Dv_m m (Af x t))))
    (herr₂_eq : err₂ (Af x t) =
      -(∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
        (Ag ηC2 (Af x t) (EuclideanSpace.single i 1) *
          Ag w (Af x t) (EuclideanSpace.single l 1) +
        Ag ηC2 (Af x t) (EuclideanSpace.single l 1) *
          Ag w (Af x t) (EuclideanSpace.single i 1) +
        (Ad ηC2 (Af x t) (EuclideanSpace.single i 1))
          (EuclideanSpace.single l 1) * Aw w (Af x t))) -
      (∑ i : Fin n, bτ i (Af x t) *
        (Aw ηC2 (Af x t) * Ag w (Af x t) (EuclideanSpace.single i 1) +
        Ag ηC2 (Af x t) (EuclideanSpace.single i 1) * Aw w (Af x t))) -
      cτ (Af x t) * (Aw ηC2 (Af x t) * Aw w (Af x t))) :
    (Av Am aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).A5 Am ηC2 w) -
      Bm (Ap Am ηC2) g) (Af x t) =
      (err₁ + err_hess + err₂) (Af x t) := by
  have hmain : Aw ηC2 (Af x t) * (∑ m : Fin n, ∑ q : Fin n, A_flat m q *
      Ad v (Af y t) (EuclideanSpace.single m 1)
        (EuclideanSpace.single q 1)) -
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) * (Aw ηC2 (Af x t) *
        ∑ m : Fin n, ∑ q : Fin n, J_mat m i (Af x t) * J_mat q l (Af x t) *
          D2v_m m q (Af x t)) = err₁ (Af x t) := by
    have hmul : ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) * (Aw ηC2 (Af x t) *
        ∑ m : Fin n, ∑ q : Fin n, J_mat m i (Af x t) * J_mat q l (Af x t) *
          D2v_m m q (Af x t)) =
        Aw ηC2 (Af x t) * ∑ m : Fin n, ∑ q : Fin n,
          a_eff m q (Af x t) * D2v_m m q (Af x t) := by
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hmul, herr₁_eq]
    simp_rw [← hD2m_eq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [Aa.sub_apply, Bq, Ew, ← hv_p,
    Bk]
  simp only [ContinuousLinearMap.Dm,
    ContinuousLinearMap.Cz,
    ContinuousLinearMap.Ch,
    ContinuousLinearMap.Bv,
    ContinuousLinearMap.mul_apply', hη_dt, hw_dt, zero_mul, add_zero]
  simp_rw [hD2_exp, mul_add, Finset.sum_add_distrib]
  simp only [Aa.add_apply]
  rw [herr_hess_eq, herr₂_eq, ← hmain]
  have hb_eq : (∑ i : Fin n, bτ i (Af x t) *
        (Aw ηC2 (Af x t) * Ag w (Af x t) (EuclideanSpace.single i 1)) +
      ∑ i : Fin n, bτ i (Af x t) *
        (Ag ηC2 (Af x t) (EuclideanSpace.single i 1) * Aw w (Af x t))) =
      ∑ i : Fin n, bτ i (Af x t) *
        (Aw ηC2 (Af x t) * Ag w (Af x t) (EuclideanSpace.single i 1) +
          Ag ηC2 (Af x t) (EuclideanSpace.single i 1) * Aw w (Af x t)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have ha_eq : ((∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
          (Ag ηC2 (Af x t) (EuclideanSpace.single i 1) *
            Ag w (Af x t) (EuclideanSpace.single l 1)) +
        ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
          (Ag ηC2 (Af x t) (EuclideanSpace.single l 1) *
            Ag w (Af x t) (EuclideanSpace.single i 1))) +
        ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
          (Ad ηC2 (Af x t) (EuclideanSpace.single i 1)
            (EuclideanSpace.single l 1) * Aw w (Af x t))) =
      ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) *
        (Ag ηC2 (Af x t) (EuclideanSpace.single i 1) *
          Ag w (Af x t) (EuclideanSpace.single l 1) +
        Ag ηC2 (Af x t) (EuclideanSpace.single l 1) *
          Ag w (Af x t) (EuclideanSpace.single i 1) +
        Ad ηC2 (Af x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) * Aw w (Af x t)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [← hb_eq, ← ha_eq]
  ring
set_option maxHeartbeats 1500000 in
lemma N4 {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (j : Fin n → ℤ)
    (aτ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ g err : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ)
    (herr_z : err (Af x t) = 0) (hη0 : Aq r j x = 0)
    (hD10 : fderiv ℝ (Aq r j) x = 0)
    (hD20 : fderiv ℝ (fderiv ℝ (Aq r j)) x = 0) :
    (Av Am aτ bτ cτ
        ((ContinuousLinearMap.mul ℝ ℝ).A5 Am
          (As hτ hr j) w) -
      Bm (Ap Am (As hτ hr j)) g) (Af x t) =
      err (Af x t) := by
  have hηx : Aw (As hτ hr j) (Af x t) = 0 := by
    rw [Da, Cc, Ax, hη0]
  rw [herr_z, Aa.sub_apply, Bq, Ew]
  simp [ContinuousLinearMap.Dm,
    ContinuousLinearMap.Cz,
    ContinuousLinearMap.Ch,
    ContinuousLinearMap.Bv,
    Gd, G3, Fn,
    Aa.zero_apply, Bk, hηx, hD10, hD20]
set_option maxHeartbeats 1500000 in
lemma Gz {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {r : ℝ} (hr : 0 < r) (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - Ai r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k)) :
    ∀ m' i', Bu (cov.chart k hk) ((cov.chart k hk).e p_j) m' i' =
      fderiv ℝ (cov.Br k hk) p_j (EuclideanSpace.single i' 1) m' := by
  let C := cov.chart k hk
  have hp_b2 : p_j ∈ ball k (2 * cov.rad k) := hball (mem_closedBall.mpr
    (by rw [dist_eq_norm]; linarith [hpj, show 0 ≤ r * Real.sqrt n by positivity]))
  have hp_b4 : p_j ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hp_b2
  have hfev : cov.Br k hk =ᶠ[𝓝 p_j] C.e :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp_b2) fun z hz ↦
      cov.Mu k hk (ball_subset_closedBall hz)
  have hpsi : Ll C (C.e p_j) = p_j := by
    rw [Gg C (ball_subset_closedBall
      (ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hp_b4)))]
    exact C.e.left_inv (cov.ball4_sub_source k hk hp_b4)
  intro m' i'
  change (fderiv ℝ C.e (Ll C (C.e p_j)) (EuclideanSpace.single i' 1)) m' = _
  rw [hpsi, hfev.fderiv_eq]
set_option maxHeartbeats 1500000 in
lemma Mb {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {K_fwd : ℝ} (hKfwd1 : 1 ≤ K_fwd)
    (hD1_lip : ∀ a b, ‖fderiv ℝ (cov.Br k hk) a - fderiv ℝ (cov.Br k hk) b‖ ≤
      K_fwd * ‖a - b‖)
    {τ_max τ r : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    {M_a0 : ℝ} (hMa0 : 0 ≤ M_a0) (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - Ai r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k))
    (J_mat : Fin n → Fin n →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hJ_eval : ∀ m i p, J_mat m i p = (fderiv ℝ (cov.Br k hk) p.1.space
      (EuclideanSpace.single i 1)) m)
    (hJ_bd : ∀ m i p, |J_mat m i p| ≤ K_fwd) :
    ∀ m q, ∀ p ∈ {p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ |
        p.1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)},
      |(∑ i : Fin n, ∑ l : Fin n, Bm (J_mat m i) (Bm (At hτ_le (a i l))
          (J_mat q l))) p -
        (∑ i : Fin n, ∑ l : Fin n, Bu (cov.chart k hk) ((cov.chart k hk).e p_j) m i *
          a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
          Bu (cov.chart k hk) ((cov.chart k hk).e p_j) q l)| ≤
        (n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) * τ ^ (1 / 4 : ℝ) := by
  let Φ := cov.Br k hk; let C := cov.chart k hk
  have hJ_pj : ∀ m' i', J_mat m' i' (Af p_j ⟨0, left_mem_Icc.mpr hτ.le⟩) =
      Bu C (C.e p_j) m' i' := fun m' i' ↦ by
    rw [hJ_eval, Ax, Gz cov k hk hr p_j j hpj hball m' i']
  intro m q p hp
  obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
  change (Af x t).1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) at hp
  rw [Ax, mem_closedBall, dist_eq_norm] at hp
  have hxp : ‖x - p_j‖ ≤ 3 * r * Real.sqrt n :=
    ((norm_add_le (x - Ai r j) (Ai r j - p_j)).trans'
      (by simp [sub_eq_add_neg, add_assoc])).trans
      (by rw [norm_sub_rev (Ai r j) p_j]; linarith)
  have hxp_pow : ‖x - p_j‖ ≤ (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    have h1 : ‖x - p_j‖ ≤ (3 * r * Real.sqrt n) ^ (1 / 2 : ℝ) := hxp.trans <| by
      rcases eq_or_lt_of_le (by positivity : 0 ≤ 3 * r * Real.sqrt n) with h0 | hpos
      · rw [← h0]; norm_num
      · conv_lhs => rw [← Real.rpow_one (3 * r * Real.sqrt n)]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hr1 (by norm_num)
    exact h1.trans_eq (by
      rw [show 3 * r * Real.sqrt n = (3 * Real.sqrt n) * r by ring,
        Real.mul_rpow (by positivity) hr.le])
  have hdist : dist (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
      (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) ≤
      3 * r * Real.sqrt n + Real.sqrt τ :=
    (Gw hτ hτ_le x p_j t).trans (add_le_add hxp le_rfl)
  have ha_d : ∀ i l, |a i l (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩) -
        a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)| ≤
      M_a0 * ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ)) := fun i l ↦ by
    have hd := Hw (a i l) (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
      (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hd
    exact hd.trans (mul_le_mul (ha_bd i l) (Ku hτ hr dist_nonneg hdist)
      (Real.rpow_nonneg dist_nonneg _) hMa0)
  have hJ_d : ∀ m' i', |J_mat m' i' (Af x t) - Bu C (C.e p_j) m' i'| ≤
      K_fwd * ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) := fun m' i' ↦ by
    rw [← hJ_pj m' i', hJ_eval, hJ_eval, Ax, Ax]
    have h1 : |(fderiv ℝ Φ x (EuclideanSpace.single i' 1) -
        fderiv ℝ Φ p_j (EuclideanSpace.single i' 1)) m'| ≤
        ‖(fderiv ℝ Φ x - fderiv ℝ Φ p_j) (EuclideanSpace.single i' 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        (fderiv ℝ Φ x (EuclideanSpace.single i' 1) - fderiv ℝ Φ p_j (EuclideanSpace.single i' 1))
        m'
    exact (h1.trans (((fderiv ℝ Φ x - fderiv ℝ Φ p_j).le_opNorm _).trans (by
      simpa [PiLp.norm_single] using hD1_lip x p_j))).trans
      (mul_le_mul_of_nonneg_left hxp_pow (by positivity))
  have hterm : ∀ i l : Fin n,
      |J_mat m i (Af x t) * (a i l (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩) *
            J_mat q l (Af x t)) -
          Bu C (C.e p_j) m i *
            a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            Bu C (C.e p_j) q l| ≤
        3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_fwd ^ 2 * M_a0 * τ ^ (1 / 4 : ℝ) := fun i l ↦ by
    set x₁ := J_mat m i (Af x t)
    set y₁ := a i l (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩)
    set z₁ := J_mat q l (Af x t)
    set x₀ := Bu C (C.e p_j) m i
    set y₀ := a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)
    set z₀ := Bu C (C.e p_j) q l
    have hy₁ : |y₁| ≤ M_a0 := by
      simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
    have hy₀ : |y₀| ≤ M_a0 := by
      simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
    have hx₀ : |x₀| ≤ K_fwd := by
      simp only [x₀]
      rw [← hJ_pj m i]
      exact hJ_bd m i _
    have hsplit : x₁ * (y₁ * z₁) - x₀ * y₀ * z₀ =
        (x₁ - x₀) * (y₁ * z₁) + x₀ * (y₁ - y₀) * z₁ + x₀ * y₀ * (z₁ - z₀) := by ring
    rw [hsplit]
    have h1 : |(x₁ - x₀) * (y₁ * z₁)| ≤
        K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (hJ_d m i) (mul_le_mul hy₁ (hJ_bd q l (Af x t))
        (abs_nonneg _) hMa0) (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : |x₀ * (y₁ - y₀) * z₁| ≤ K_fwd ^ 2 * M_a0 *
        ((3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) + τ ^ (1 / 4 : ℝ)) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hx₀ (ha_d i l) (abs_nonneg _) (by positivity))
        (hJ_bd q l (Af x t)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |x₀ * y₀ * (z₁ - z₀)| ≤
        K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hx₀ hy₀ (abs_nonneg _) (by positivity)) (hJ_d q l)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hadd12 : |(x₁ - x₀) * (y₁ * z₁) + x₀ * (y₁ - y₀) * z₁ + x₀ * y₀ * (z₁ - z₀)| ≤
        |(x₁ - x₀) * (y₁ * z₁)| + |x₀ * (y₁ - y₀) * z₁| + |x₀ * y₀ * (z₁ - z₀)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [hadd12, h1, h2, h3]
  simp only [Aa.sum_apply, Ew, F3]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |∑ l : Fin n, _ - ∑ l : Fin n, _|
      ≤ ∑ i : Fin n, ∑ l : Fin n, |J_mat m i (Af x t) *
          (a i l (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_le⟩) * J_mat q l (Af x t)) -
          Bu C (C.e p_j) m i *
            a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            Bu C (C.e p_j) q l| := Finset.sum_le_sum fun i _ ↦ by
              rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) *
          r ^ (1 / 2 : ℝ) + K_fwd ^ 2 * M_a0 * τ ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i l
    _ = _ := by simp [sq]; ring
set_option maxHeartbeats 1500000 in
lemma Ol {τ r C_pb : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (aτ : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (bτ : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (cτ : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖aτ i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖bτ i‖) ≤ M_b)
    (hc_bd : ‖cτ‖ ≤ M_c) (j : Fin n → ℤ)
    (v w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw_norm : ‖w‖ ≤ C_pb * ‖v‖) :
    let ηC2 := As hτ hr j
    let ηH := Ap Am ηC2
    let Dη := fun i ↦ D9 i (Aj Am ηC2)
    let D2η := fun i l ↦ Dh i l (Ad ηC2)
    let Dw := fun i ↦ D9 i (Aj Am w)
    let wH := Ap Am w
    ‖-(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
          (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)) -
        (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)) -
        Bm cτ (Bm ηH wH)‖ ≤
      ((n : ℝ) ^ 2 * M_a0 * 24 *
          (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 *
          (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
        C_pb * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hDB_nn : 0 ≤ Ae n r := C9 hr
  have hcoeff_nn : 0 ≤ ((n : ℝ) ^ 2 * M_a0 * 24 *
        (6 * Ae n r + (1 + 3 * Ae n r)) +
      (M_b + M_c) * 24 *
        (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
      τ ^ (1 / 4 : ℝ) :=
    mul_nonneg (add_nonneg
      (mul_nonneg (by positivity) (by linarith [hDB_nn]))
      (mul_nonneg (by positivity) (by linarith [hDB_nn, le_max_left 1 (Ae n r)])))
      (Real.rpow_nonneg hτ.le _)
  exact ((Go hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMc
    ha_bd hb_bd hc_bd j w hw0).trans
    (mul_le_mul_of_nonneg_left hw_norm hcoeff_nn)).trans_eq (by ring)
set_option maxHeartbeats 1500000 in
lemma Oo {τ : ℝ} {M1 M2 M3 M : ℝ} (hM : M1 + M2 + M3 = M)
    (e1 e2 e3 : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (h1 : ‖e1.toBoundedContinuousFunction‖ ≤ M1) (h2 : ‖e2‖ ≤ M2) (h3 : ‖e3‖ ≤ M3) :
    ‖(e1 + e2 + e3).toBoundedContinuousFunction‖ ≤ M := by
  have hnn : 0 ≤ M1 + M2 + M3 := by
    linarith [norm_nonneg e1.toBoundedContinuousFunction, norm_nonneg e2, norm_nonneg e3]
  refine ((BoundedContinuousFunction.norm_le hnn).mpr fun z ↦ ?_).trans_eq hM
  have hb : ∀ (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      ‖f z‖ ≤ ‖f.toBoundedContinuousFunction‖ := fun f ↦ by
    simpa [Aa.coe_toBoundedContinuousFunction] using
      f.toBoundedContinuousFunction.norm_coe_le_norm z
  rw [Aa.coe_toBoundedContinuousFunction, Aa.add_apply, Aa.add_apply]
  exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hb e1) ((hb e2).trans e2.norm_toBoundedContinuousFunction_le))
      ((hb e3).trans e3.norm_toBoundedContinuousFunction_le))).trans
    (add_le_add (add_le_add h1 h2) h3)
set_option maxHeartbeats 1500000 in
lemma My {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {K_fwd C_pb : ℝ} (hKfwd1 : 1 ≤ K_fwd)
    (hD1 : ∀ x, ‖fderiv ℝ (cov.Br k hk) x‖ ≤ K_fwd)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) x‖ ≤ K_fwd)
    (hD1_lip : ∀ a b, ‖fderiv ℝ (cov.Br k hk) a - fderiv ℝ (cov.Br k hk) b‖ ≤
      K_fwd * ‖a - b‖)
    (hD2_lip : ∀ a b, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a -
      fderiv ℝ (fderiv ℝ (cov.Br k hk)) b‖ ≤ K_fwd * ‖a - b‖)
    {τ_max τ r : ℝ} (hτ_max : τ_max ≤ 1) (hτ : 0 < τ) (hτ_le : τ ≤ τ_max)
    (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (M_a0 M_b M_c : ℝ) (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i l, ‖a i l‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    (p_j : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ)
    (hpj : ‖p_j - Ai r j‖ ≤ r * Real.sqrt n)
    (hball : closedBall (Ai r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k))
    (v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv0 : ∀ x, v (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (hw_norm : ‖Bf (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (cov.Br k hk)
      (cov.B0 k hk) (cov.Bp k hk) hτ v‖ ≤ C_pb * ‖v‖)
    (g g_tilde : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_tilde : ∀ x ∈ ball k (2 * cov.rad k), ∀ t : Icc (0 : ℝ) τ,
      g_tilde (Af (cov.Br k hk x) t) = g (Af x t))
    (hv_pde : ∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
      An v (Af y t) - ∑ m : Fin n, ∑ q : Fin n,
        (∑ i : Fin n, ∑ l : Fin n,
          Bu (cov.chart k hk) ((cov.chart k hk).e p_j) m i *
            a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
            Bu (cov.chart k hk) ((cov.chart k hk).e p_j) q l) *
          Ad v (Af y t)
            (EuclideanSpace.single m 1) (EuclideanSpace.single q 1) =
        g_tilde (Af y t)) :
    ∃ err : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) → err p = 0) ∧
      (∀ p : C5 Q τ,
        (Av (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            (fun i l ↦ At hτ_le (a i l)) (fun i ↦ At hτ_le (b i))
            (At hτ_le c)
            ((ContinuousLinearMap.mul ℝ ℝ).A5 (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
              (As hτ hr j) (Bf (by norm_num : (0 : ℝ≥0) < 1 / 2)
                (by norm_num : (1 / 2 : ℝ≥0) < 1) (cov.Br k hk)
                (cov.B0 k hk) (cov.Bp k hk) hτ v)) -
          Bm (Ap (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (As hτ hr j)) g) p.1 =
        err p.1) ∧
      ‖err‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * K_fwd *
          r ^ (1 / 2 : ℝ) +
        ((n : ℝ) ^ 2 * (2 * Ak n *
              ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
            (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
              (K_fwd + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) +
            (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
          (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
          ((n : ℝ) ^ 2 * M_a0 * 24 *
              (6 * Ae n r + (1 + 3 * Ae n r)) +
            (M_b + M_c) * 24 *
              (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) * C_pb) *
          τ ^ (1 / 4 : ℝ)) * ‖v‖ ∧
      ‖err.toBoundedContinuousFunction‖ ≤
        ((n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
          (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
          ((n : ℝ) ^ 2 * M_a0 * 24 *
              (6 * Ae n r + (1 + 3 * Ae n r)) +
            (M_b + M_c) * 24 *
              (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) * C_pb) *
          τ ^ (1 / 4 : ℝ) * ‖v‖ := by
  have hτ1 : τ ≤ 1 := hτ_le.trans hτ_max
  let Φ := cov.Br k hk
  let C := cov.chart k hk
  let w := Bf Df Ix Φ
    (cov.B0 k hk) (cov.Bp k hk) hτ v
  have hw0 : ∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun x ↦ by
    simp only [w, Gl, Bj]; exact hv0 (Φ x)
  let ηC2 := As hτ hr j
  let ηH := Ap Am ηC2
  let aτ := fun i l ↦ At hτ_le (a i l)
  let bτ := fun i ↦ At hτ_le (b i)
  let cτ := At hτ_le c
  let Dη := fun i ↦ D9 i (Aj Am ηC2)
  let D2η := fun i l ↦ Dh i l (Ad ηC2)
  let Dw := fun i ↦ D9 i (Aj Am w)
  let wH := Ap Am w
  have hm_fwd : LipschitzWith (max ⟨K_fwd, by linarith only [hKfwd1]⟩ 1)
      (A0 (a := 0) (b := τ) Φ) :=
    B3 (LipschitzWith.of_dist_le_mul fun a b ↦ by
      change dist (Φ a) (Φ b) ≤ K_fwd * dist a b
      simpa [dist_eq_norm, Φ] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ (cov.B0 k hk).differentiable (by simp) x)
        (fun x _ ↦ hD1 x) (mem_univ b) (mem_univ a))
  let D2v_m : Fin n → Fin n →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m q ↦ Aa.Az (A0 Φ) hm_fwd
      (Dh m q (Ad v))
  let Dv_m : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m ↦ Aa.Az (A0 Φ) hm_fwd
      (D9 m (Aj Am v))
  have hJ_bd : ∀ m i : Fin n, ∀ x, |fderiv ℝ Φ x (EuclideanSpace.single i 1) m| ≤ K_fwd :=
    fun m i x ↦ (PiLp.norm_apply_le _ m).trans <| ((fderiv ℝ Φ x).le_opNorm _).trans <| by
      simpa [PiLp.norm_single] using hD1 x
  have hJ_lip : ∀ m i : Fin n, ∀ x y,
      |fderiv ℝ Φ x (EuclideanSpace.single i 1) m -
          fderiv ℝ Φ y (EuclideanSpace.single i 1) m| ≤ K_fwd * ‖x - y‖ := fun m i x y ↦
    ((PiLp.norm_apply_le ((fderiv ℝ Φ x - fderiv ℝ Φ y) (EuclideanSpace.single i 1)) m).trans <|
      ((fderiv ℝ Φ x - fderiv ℝ Φ y).le_opNorm _).trans <| by
        simpa [PiLp.norm_single] using hD1_lip x y)
  let J_mat : Fin n → Fin n →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun m i ↦ Hi Df
      (fun p ↦ (fderiv ℝ Φ p.1.space (EuclideanSpace.single i 1)) m)
      (by positivity) (fun p ↦ hJ_bd m i p.1.space)
      (Ih Df Am
        (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.single i 1) m)
        (by linarith only [hKfwd1]) (hJ_bd m i) (hJ_lip m i))
  have hH_bd : ∀ i l m : Fin n, ∀ x,
      |fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m| ≤
        K_fwd := fun i l m x ↦
    (PiLp.norm_apply_le _ m).trans <| ((fderiv ℝ (fderiv ℝ Φ) x).le_opNorm₂ _ _).trans <| by
      simpa [PiLp.norm_single] using hD2 x
  have hH_lip : ∀ i l m : Fin n, ∀ x y,
      |fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m -
          fderiv ℝ (fderiv ℝ Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) m| ≤
        K_fwd * ‖x - y‖ := fun i l m x y ↦
    ((PiLp.norm_apply_le ((fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) m).trans <|
      ((fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y).le_opNorm₂ _ _).trans
        (by simpa [PiLp.norm_single] using hD2_lip x y))
  let H_vec : Fin n → Fin n → Fin n →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    fun i l m ↦ Hi Df
      (fun p ↦ (fderiv ℝ (fderiv ℝ Φ) p.1.space (EuclideanSpace.single i 1)
        (EuclideanSpace.single l 1)) m) (by positivity) (fun p ↦ hH_bd i l m p.1.space)
      (Ih Df Am
        (fun x ↦ fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) m)
        (by linarith only [hKfwd1]) (hH_bd i l m) (hH_lip i l m))
  let a_eff := fun m q ↦ ∑ i : Fin n, ∑ l : Fin n, Bm (J_mat m i) (Bm (aτ i l) (J_mat q l))
  let A_flat := fun m q ↦ ∑ i : Fin n, ∑ l : Fin n,
    Bu C (C.e p_j) m i * a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
      Bu C (C.e p_j) q l
  let err₁ := ∑ m : Fin n, ∑ q : Fin n,
    Bm (Aa.const (A_flat m q) - a_eff m q) (Bm ηH (D2v_m m q))
  let err_hess := -(∑ i : Fin n, ∑ l : Fin n,
    Bm (aτ i l) (Bm ηH (∑ m : Fin n, Bm (H_vec i l m) (Dv_m m))))
  let err₂ := -(∑ i : Fin n, ∑ l : Fin n, Bm (aτ i l)
      (Bm (Dη i) (Dw l) + Bm (Dη l) (Dw i) + Bm (D2η i l) wH)) -
    (∑ i : Fin n, Bm (bτ i) (Bm ηH (Dw i) + Bm (Dη i) wH)) - Bm cτ (Bm ηH wH)
  have haτ_n : ∀ i l, ‖aτ i l‖ ≤ M_a0 := fun i l ↦
    (Cl hτ_le (a i l)).trans (ha_bd i l)
  have hbτ_n : (∑ i : Fin n, ‖bτ i‖) ≤ M_b :=
    (Finset.sum_le_sum fun i _ ↦ Cl hτ_le (b i)).trans hb_bd
  have hcτ_n : ‖cτ‖ ≤ M_c := (Cl hτ_le c).trans hc_bd
  have hJ_n : ∀ m i, ‖J_mat m i‖ ≤ 3 * K_fwd := fun m i ↦
    (Jw Df _ (by linarith only [hKfwd1]) (by positivity) _ _).trans
      (by linarith [max_self K_fwd])
  have hH_n : ∀ i l m, ‖H_vec i l m‖ ≤ 3 * K_fwd := fun i l m ↦
    (Jw Df _ (by linarith only [hKfwd1]) (by positivity) _ _).trans
      (by linarith [max_self K_fwd])
  have hclip_le : max (1 : ℝ)
      (((max ⟨K_fwd, by linarith only [hKfwd1]⟩ 1 : ℝ≥0) : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ)) ≤ K_fwd := by
    have hK_nn : (1 : ℝ≥0) ≤ ⟨K_fwd, by linarith only [hKfwd1]⟩ := by exact_mod_cast hKfwd1
    rw [max_eq_left hK_nn]
    exact max_le hKfwd1
      ((Real.rpow_le_rpow_of_exponent_le hKfwd1 (by norm_num)).trans_eq (Real.rpow_one _))
  obtain ⟨_, hDv_n, hD2_n, hD2_bcf⟩ := Hr hτ hτ1 v hv0
  have hD2m_n : ∀ m q, ‖D2v_m m q‖ ≤ K_fwd * ‖v‖ := fun m q ↦
    ((Aa.Az _ hm_fwd).le_of_opNorm_le
      (Aa.Dx (α := (1 / 2 : ℝ≥0)) (Y := ℝ) hm_fwd) _).trans
      (mul_le_mul hclip_le (hD2_n m q) (norm_nonneg _) (by positivity))
  have hD2m_bcf : ∀ m q, ‖(D2v_m m q).toBoundedContinuousFunction‖ ≤ τ ^ (1 / 4 : ℝ) * ‖v‖ :=
    fun m q ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ by
      rw [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs]
      have h1 : |Dh m q (Ad v) (A0 Φ p)| ≤
          ‖(Dh m q (Ad v)).toBoundedContinuousFunction‖ := by
        simpa only [Aa.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
          (Dh m q (Ad v)).toBoundedContinuousFunction.norm_coe_le_norm
            (A0 Φ p)
      simpa only [D2v_m, Aa.Bi] using h1.trans (hD2_bcf m q)
  have hDvm_n : ∀ m, ‖Dv_m m‖ ≤ K_fwd * (24 * τ ^ (1 / 4 : ℝ) * ‖v‖) := fun m ↦
    ((Aa.Az _ hm_fwd).le_of_opNorm_le
      (Aa.Dx (α := (1 / 2 : ℝ≥0)) (Y := ℝ) hm_fwd) _).trans
      (mul_le_mul hclip_le (hDv_n m) (norm_nonneg _) (by positivity))
  obtain ⟨hη_n, _, _, hη_nn⟩ := H9 hτ hr j
  have hDB_nn : 0 ≤ Ae n r := C9 hr
  have herr2_n : ‖err₂‖ ≤ ((n : ℝ) ^ 2 * M_a0 * 24 *
      (6 * Ae n r + (1 + 3 * Ae n r)) + (M_b + M_c) * 24 *
        (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
      C_pb * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
    have hw_norm' : ‖w‖ ≤ C_pb * ‖v‖ := by dsimp only [w, Φ]; convert hw_norm
    exact Ol hτ hτ1 hr aτ bτ cτ M_a0 M_b M_c hMa0 hMb hMc haτ_n hbτ_n hcτ_n j v w
      hw0 hw_norm'
  have herr_hess_n : ‖err_hess‖ ≤ (n : ℝ) ^ 3 * M_a0 *
      (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) * τ ^ (1 / 4 : ℝ) * ‖v‖ := by
    dsimp only [err_hess]; rw [norm_neg]
    have hterm : ∀ i l : Fin n,
        ‖Bm (aτ i l) (Bm ηH (∑ m : Fin n, Bm (H_vec i l m) (Dv_m m)))‖ ≤
          (n : ℝ) * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) *
            τ ^ (1 / 4 : ℝ) * ‖v‖ := fun i l ↦ by
      have h1 : ∀ m : Fin n, ‖Bm (H_vec i l m) (Dv_m m)‖ ≤
          72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖ := fun m ↦
        (Cx _ _).trans <| (mul_le_mul (hH_n i l m) (hDvm_n m) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hs : ‖∑ m : Fin n, Bm (H_vec i l m) (Dv_m m)‖ ≤
          (n : ℝ) * (72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖) :=
        (norm_sum_le _ _).trans <| ((Finset.sum_le_sum fun m _ ↦ h1 m).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      have hηs : ‖Bm ηH (∑ m : Fin n, Bm (H_vec i l m) (Dv_m m))‖ ≤
          (1 + 2 * max 1 (Ae n r)) *
            ((n : ℝ) * (72 * K_fwd ^ 2 * τ ^ (1 / 4 : ℝ) * ‖v‖)) :=
        (Cx ηH _).trans (mul_le_mul hη_n hs (norm_nonneg _)
          (by linarith [hDB_nn, le_max_left 1 (Ae n r)]))
      exact ((Cx (aτ i l) _).trans
        (mul_le_mul (haτ_n i l) hηs (norm_nonneg _) hMa0)).trans_eq (by ring)
    have hsum := Ea
      (fun i l : Fin n ↦ Bm (aτ i l) (Bm ηH (∑ m : Fin n, Bm (H_vec i l m) (Dv_m m)))) hterm
    rw [Fintype.card_fin] at hsum; exact hsum.trans_eq (by ring)
  have ha_eff_n : ∀ m q, ‖a_eff m q‖ ≤ (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0) := fun m q ↦ by
    have hterm : ∀ i l : Fin n, ‖Bm (J_mat m i) (Bm (aτ i l) (J_mat q l))‖ ≤
        9 * K_fwd ^ 2 * M_a0 := fun i l ↦
      (Cx _ _).trans <| (mul_le_mul (hJ_n m i) ((Cx _ _).trans
        (mul_le_mul (haτ_n i l) (hJ_n q l) (norm_nonneg _) hMa0))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    simpa [Fintype.card_fin, sq] using Ea
      (fun i l : Fin n ↦ Bm (J_mat m i) (Bm (aτ i l) (J_mat q l))) hterm
  have ha_eff_diff := Mb cov k hk hKfwd1 hD1_lip hτ hτ_le hr hr1 a hMa0
    ha_bd p_j j hpj hball J_mat (fun m i p ↦ by simp [J_mat]; rfl) (fun m i p ↦ by
      simpa [J_mat] using hJ_bd m i p.1.space)
  have hAflat_bd : ∀ m q, |A_flat m q| ≤ (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0) := fun m q ↦ by
    have hterm : ∀ i l : Fin n, |Bu C (C.e p_j) m i *
        a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
          Bu C (C.e p_j) q l| ≤ 9 * K_fwd ^ 2 * M_a0 := fun i l ↦ by
      rw [Gz cov k hk hr p_j j hpj hball m i,
        Gz cov k hk hr p_j j hpj hball q l, abs_mul, abs_mul]
      have ha_p : |a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩)| ≤ M_a0 := by
        simpa [Real.norm_eq_abs] using ((a i l).norm_apply_le _).trans (ha_bd i l)
      have h0 : 0 ≤ K_fwd ^ 2 * M_a0 := by positivity
      calc _ ≤ K_fwd * M_a0 * K_fwd := mul_le_mul (mul_le_mul (hJ_bd m i p_j) ha_p
              (abs_nonneg _) (by positivity)) (hJ_bd q l p_j) (abs_nonneg _) (by positivity)
        _ = K_fwd ^ 2 * M_a0 := by ring
        _ ≤ 9 * K_fwd ^ 2 * M_a0 := by linarith
    have hsum := Ea (fun i l : Fin n ↦ Bu C (C.e p_j) m i *
      a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_le).le⟩) *
        Bu C (C.e p_j) q l) (fun i l ↦ by simpa [Real.norm_eq_abs] using hterm i l)
    rw [Real.norm_eq_abs] at hsum; simpa [Fintype.card_fin, sq] using hsum
  obtain ⟨herr1_n, herr1_sup⟩ := Ht hτ hτ1 hr a_eff A_flat ηH D2v_m
    (S := {p | p.1.space ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)})
    (C_φ := (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0))
    (C_r := (n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)))
    (C_τ := (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0)) (K_M := K_fwd)
    (by positivity) (by positivity) (by positivity) (norm_nonneg v) ha_eff_n hAflat_bd
    (fun p ↦ by
      simp only [ηH, ηC2, Bk, Cc]
      exact abs_le.mpr ⟨by linarith [Dj r j p.1.space],
        Di r j p.1.space⟩)
    (fun p hp ↦ (Fh hτ hr j p hp).1) hη_nn
    (fun m q p hp ↦ by simpa [a_eff, A_flat] using ha_eff_diff m q p hp) hD2m_n hD2m_bcf
  have herr_outside : ∀ p : Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
      (err₁ + err_hess + err₂) p = 0 := fun p hp ↦ by
    obtain ⟨hηp, hD1p, hD2p⟩ := Fh hτ hr j p hp
    simp [err₁, err_hess, err₂, ηH, Dη, D2η, ηC2, hηp, hD1p, hD2p]
  refine ⟨err₁ + err_hess + err₂, herr_outside, fun p ↦ ?_, ?_, ?_⟩
  · obtain ⟨p1, hp2⟩ := p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p1 := ⟨_, _, Be p1⟩
    by_cases hx_mem : x ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)
    · have hx_b2 : x ∈ ball k (2 * cov.rad k) := hball hx_mem
      have hx_b4 : x ∈ ball k (4 * cov.rad k) :=
        ball_subset_ball (by linarith [cov.rad_pos k hk]) hx_b2
      have hΦ_eq : Φ x = C.e x := cov.Mu k hk (ball_subset_closedBall hx_b2)
      have hy_2R : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
        ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hx_b4)
      have hy_nn : 0 ≤ (Φ x) (lastIdx hn) := by
        rw [hΦ_eq]
        have hx_cl : C.e.symm (C.e x) ∈ closure Q := by
          rw [C.e.left_inv (cov.ball4_sub_source k hk hx_b4)]; simpa [Ax] using hp2
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (K2 hn).symm
        rw [← hidx]; exact (C.symm_mem_closure_iff (C.e x) hy_2R).mp hx_cl
      have hv_p := hv_pde (Φ x) hy_nn t; rw [hg_tilde x hx_b2 t] at hv_p
      have hD2_exp : ∀ i l : Fin n, Ad w (Af x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1) = (∑ m : Fin n, ∑ q : Fin n,
          J_mat m i (Af x t) * J_mat q l (Af x t) * D2v_m m q (Af x t)) +
          ∑ m : Fin n, H_vec i l m (Af x t) * Dv_m m (Af x t) := fun i l ↦ by
        rw [Io]; simp only [Bj, Ax]
        have h1 : Ad v (Af (Φ x) t) (fderiv ℝ Φ x (EuclideanSpace.single i 1))
            (fderiv ℝ Φ x (EuclideanSpace.single l 1)) = ∑ m : Fin n, ∑ q : Fin n,
              J_mat m i (Af x t) * J_mat q l (Af x t) * D2v_m m q (Af x t) := by
          conv_lhs => rw [It (fderiv ℝ Φ x (EuclideanSpace.single i 1)),
            It (fderiv ℝ Φ x (EuclideanSpace.single l 1))]
          simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
            ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [J_mat, D2v_m, Fe, Ax,
            Aa.Bi, Bj, Dn]; ring
        have h2 : Ag v (Af (Φ x) t)
            (fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) =
            ∑ m : Fin n, H_vec i l m (Af x t) * Dv_m m (Af x t) := by
          conv_lhs => rw [It
            (fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))]
          simp only [map_sum, map_smul, smul_eq_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [H_vec, Dv_m, Fe, Ax,
            Aa.Bi, Bj, H1,
            A7]
        rw [h1, h2]
      have hcomm : ∑ m : Fin n, ∑ q : Fin n, a_eff m q (Af x t) * D2v_m m q (Af x t) =
          ∑ i : Fin n, ∑ l : Fin n, aτ i l (Af x t) * ∑ m : Fin n, ∑ q : Fin n,
            J_mat m i (Af x t) * J_mat q l (Af x t) * D2v_m m q (Af x t) := by
        simp only [a_eff, Aa.sum_apply, Ew, Finset.sum_mul]
        calc ∑ m, ∑ q, ∑ i, ∑ l, (J_mat m i (Af x t) *
              (aτ i l (Af x t) * J_mat q l (Af x t))) * D2v_m m q (Af x t)
            = ∑ m, ∑ i, ∑ q, ∑ l, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ q, ∑ l, _ := Finset.sum_comm
          _ = ∑ i, ∑ m, ∑ l, ∑ q, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ l, ∑ m, ∑ q, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
      refine Pd hτ aτ bτ cτ ηC2 w v g J_mat H_vec D2v_m Dv_m a_eff A_flat
        err₁ err_hess err₂ x (Φ x) t (by rw [Gd, Aa.zero_apply])
        (by rw [Lu, Bj]) hD2_exp hcomm
        (fun m q ↦ by simp [D2v_m]) hv_p
        (by simp only [err₁, Aa.sum_apply, Ew, Aa.sub_apply,
          Aa.const_apply, ηH, Bk])
        (by simp only [err_hess, Aa.neg_apply, Aa.sum_apply, Ew, ηH,
          Bk])
        (by simp only [err₂, Aa.sub_apply, Aa.neg_apply, Aa.sum_apply,
          Aa.add_apply, Ew, ηH, Dη, D2η, Dw, wH, Bk,
          A7, H1, Dn])
    · obtain ⟨hη0, hD10, hD20⟩ := En hr j hx_mem
      exact N4 hτ hr j aτ bτ cτ g (err₁ + err_hess + err₂) w x t
        (herr_outside (Af x t) (by simpa [Ax] using hx_mem)) hη0 hD10 hD20
  · exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [herr1_n, herr_hess_n, herr2_n])
  · exact Oo (by ring) err₁ err_hess err₂ herr1_sup herr_hess_n herr2_n
end Oh
end Jq.Analysis.PDE.J6
end
end
end Dr
section B1
section
noncomputable section
namespace A2.PDE
open Filter Function Matrix Metric Set Topology Finset Ah Ac
  Jq.Analysis.PDE.J6
open Jq.Analysis.Cs
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
set_option maxHeartbeats 1500000 in
lemma Df : (0 : ℝ≥0) < 1 / 2 := by norm_num
set_option maxHeartbeats 1500000 in
lemma Ix : (1 / 2 : ℝ≥0) < 1 := by norm_num
set_option maxHeartbeats 1500000 in
lemma Am : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
set_option maxHeartbeats 1500000 in
lemma Hd : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b ↦ by
    rw [one_mul]; exact norm_mul_le a b
set_option maxHeartbeats 1500000 in
lemma Jm (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    M.toQuadraticForm' ξ = ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j := by
  rw [Matrix.D0]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring
section Mx
set_option maxHeartbeats 1500000 in
lemma Jp {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {ι : Type*} (s : Finset ι) (f : ι → X →ᵇ Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, BoundedContinuousFunction.add_apply, ih]
set_option maxHeartbeats 1500000 in
lemma Oc {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ τ_max : ℝ} (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    {C_P : ℝ} (hCP_nn : 0 ≤ C_P)
    (hstep : ∀ g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ,
      (∀ x (hx : x ∈ frontier Q),
        g ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
          by simpa [Ax] using frontier_subset_closure hx⟩ = 0) →
      ∃ u : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
        (∀ x, u (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (Af x t) = 0) ∧
        ‖u‖ ≤ C_P * ‖g‖ ∧
        ‖C0 (Av Am
          (fun i j ↦ At hτ_tmax (a i j))
          (fun i ↦ At hτ_tmax (b i))
          (At hτ_tmax c) u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖)
    (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hf0 : ∀ x ∈ frontier Q, f (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (Af x t) = 0) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        An w (Af x t) -
          (∑ i : Fin n, ∑ j : Fin n,
              a i j (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_tmax⟩) *
                Ad w (Af x t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i : Fin n,
              b i (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_tmax⟩) *
                Ag w (Af x t) (EuclideanSpace.single i 1) +
            c (Af x ⟨t.1, t.2.1, t.2.2.trans hτ_tmax⟩) * w (Af x t)) =
          f (Af x t)) ∧
      ‖w‖ ≤ 2 * (C_P + 1) * ‖f‖ := by
  classical
  let L := Av (ht := hτ) Am
    (fun i j ↦ At hτ_tmax (a i j))
    (fun i ↦ At hτ_tmax (b i))
    (At hτ_tmax c)
  let fQ : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ := C0 f
  have hfQ_zero : ∀ x (hx : x ∈ frontier Q),
      fQ ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [Ax] using frontier_subset_closure hx⟩ = 0 := fun x hx ↦ by
    rw [Fr]; exact hf0 x hx
  have hstep_next : ∀ g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ,
      (∀ x (hx : x ∈ frontier Q),
        g ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
          by simpa [Ax] using frontier_subset_closure hx⟩ = 0) →
      ∃ p : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ ×
          Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ,
        (∀ x, p.1 (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.1 (Af x t) = 0) ∧
        ‖p.1‖ ≤ C_P * ‖g‖ ∧ p.2 = g - C0 (L p.1) ∧ ‖p.2‖ ≤ (1 / 2 : ℝ) * ‖g‖ ∧
        (∀ x (hx : x ∈ frontier Q),
          p.2 ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
            by simpa [Ax] using frontier_subset_closure hx⟩ = 0) := fun g hg0 ↦ by
    obtain ⟨u, hu_init, hu_bdy, hu_norm, hres⟩ := hstep g hg0
    refine ⟨(u, g - C0 (L u)), hu_init, hu_bdy, hu_norm, rfl, ?_, fun x hx ↦ ?_⟩
    · rw [norm_sub_rev]; exact hres
    · rw [Aa.sub_apply, hg0 x hx, zero_sub, neg_eq_zero, Fr,
        Bq]
      have hzero : (fun y ↦ u (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩)) = Function.const _ 0 :=
        funext hu_init
      have hd10 : ∀ i, Ag u (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩)
          (EuclideanSpace.single i 1) = 0 := fun i ↦ by
        rw [← u.fderiv_eq ⟨0, left_mem_Icc.mpr hτ.le⟩ x, hzero]; simp
      have hd20 : ∀ i l, Ad u (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩)
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) = 0 := fun i l ↦ by
        rw [← u.Jj ⟨0, left_mem_Icc.mpr hτ.le⟩ x, hzero]; simp
      simp [I3 hτ u (hu_bdy x hx) ⟨0, left_mem_Icc.mpr hτ.le⟩,
        hd10, hd20, hu_init x]
  let seq : ℕ → {p : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ ×
      Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ //
    (∀ x, p.1 (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
    (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, p.1 (Af x t) = 0) ∧
    (∀ x (hx : x ∈ frontier Q),
      p.2 ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [Ax] using frontier_subset_closure hx⟩ = 0)} :=
    Nat.rec ⟨((0 : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ), fQ),
      fun _ ↦ by simp,
      fun _ _ _ ↦ by simp, hfQ_zero⟩ fun _ prev ↦
      let h := hstep_next prev.1.2 prev.2.2.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.2.2.2⟩
  let uSeq : ℕ → Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
    fun m ↦ (seq (m + 1)).1.1
  let rSeq : ℕ → Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ := fun m ↦ (seq m).1.2
  have hr_bound : ∀ m, ‖rSeq m‖ ≤ (1 / 2 : ℝ) ^ m * ‖f‖ := fun m ↦ by
    induction m with
    | zero => simpa [rSeq, seq] using K5 f
    | succ k ih =>
        have hk := (hstep_next (seq k).1.2 (seq k).2.2.2).choose_spec.2.2.2.2.1
        change ‖rSeq (k + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖f‖
        calc ‖rSeq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖rSeq k‖ := hk
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖f‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖f‖ := by ring
  have hu_bound : ∀ m, ‖uSeq m‖ ≤ C_P * (1 / 2 : ℝ) ^ m * ‖f‖ := fun m ↦ by
    have hm := (hstep_next (seq m).1.2 (seq m).2.2.2).choose_spec.2.2.1
    change ‖((hstep_next (seq m).1.2 (seq m).2.2.2).choose).1‖ ≤ C_P * ‖rSeq m‖ at hm
    have hchoose : uSeq m = ((hstep_next (seq m).1.2 (seq m).2.2.2).choose).1 := rfl
    rw [hchoose]
    exact hm.trans ((mul_le_mul_of_nonneg_left (hr_bound m) hCP_nn).trans_eq (by ring))
  have hgeom : Summable (fun m : ℕ ↦ C_P * (1 / 2 : ℝ) ^ m * ‖f‖) :=
    ((summable_geometric_two).mul_left C_P).mul_right ‖f‖
  have hu_norm_sum : Summable (fun m : ℕ ↦ ‖uSeq m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_bound hgeom
  have hu_summable : Summable uSeq := Summable.of_norm_bounded hgeom hu_bound
  let w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ := ∑' m, uSeq m
  refine ⟨w, fun x ↦ ?_, fun x hx t ↦ ?_, fun x hx t ↦ ?_, ?_⟩
  · let ev : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩)).comp
        (Aw (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (hab := hτ))
    change ev w = 0
    rw [ev.map_tsum hu_summable]
    simp [ev, uSeq, (seq _).2.1 x]
  · let ev : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ (Af x t)).comp
        (Aw (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (hab := hτ))
    change ev w = 0
    rw [ev.map_tsum hu_summable]
    simp [ev, uSeq, (seq _).2.2.1 x hx t]
  · have hLw_sum : HasSum (fun m ↦ C0 (Q := Q) (L (uSeq m))) (C0 (Q := Q) (L w)) :=
      ((C0 (Q := Q)).comp L).hasSum hu_summable.hasSum
    have htele : ∀ N, ∑ m ∈ Finset.range N, C0 (Q := Q) (L (uSeq m)) = fQ - rSeq N :=
      fun N ↦ by
      have hstep_eq : ∀ m, C0 (Q := Q) (L (uSeq m)) = rSeq m - rSeq (m + 1) := fun m ↦ by
        have heq := (hstep_next (seq m).1.2 (seq m).2.2.2).choose_spec.2.2.2.1
        change rSeq (m + 1) = rSeq m - C0 (L (uSeq m)) at heq
        rw [heq]; abel
      simp_rw [hstep_eq]
      exact Finset.sum_range_sub' rSeq N
    have hr_tend : Tendsto (fun N ↦ fQ - rSeq N) atTop (𝓝 fQ) := by
      have hr0 : Tendsto rSeq atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ‖f‖) atTop (𝓝 0) := by
          have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using h0.mul_const ‖f‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
          (fun m ↦ norm_nonneg _) hr_bound
      simpa using tendsto_const_nhds.sub hr0
    have hL_tend : Tendsto (fun N ↦ fQ - rSeq N) atTop (𝓝 (C0 (Q := Q) (L w))) := by
      simp_rw [← htele]; exact hLw_sum.tendsto_sum_nat
    have hp := congrArg (fun φ : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ ↦
        φ ⟨Af x t, by simpa [Ax] using hx⟩) (tendsto_nhds_unique hL_tend hr_tend)
    rw [Fr, Fr] at hp
    simpa [L, Bq, F3] using hp
  · have t1 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, Aw (uSeq m)‖) atTop
        (𝓝 ‖Aw w‖) :=
      (continuous_norm.tendsto (Aw w)).comp
        (Aw.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t2 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, Ag (uSeq m)‖) atTop
        (𝓝 ‖Ag w‖) :=
      (continuous_norm.tendsto (Ag w)).comp
        (Ag.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t3 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, Ad (uSeq m)‖) atTop
        (𝓝 ‖Ad w‖) :=
      (continuous_norm.tendsto (Ad w)).comp
        (Ad.hasSum hu_summable.hasSum).tendsto_sum_nat
    have t4 : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, An (uSeq m)‖) atTop
        (𝓝 ‖An w‖) :=
      (continuous_norm.tendsto (An w)).comp
        (An.hasSum hu_summable.hasSum).tendsto_sum_nat
    have h_tend := (t1.add t2).add (t3.add t4)
    have hw_bd : ‖w‖ ≤ 2 * C_P * ‖f‖ := by
      rw [Ac.norm_eq w]
      refine le_of_tendsto h_tend (Eventually.of_forall fun N ↦ ?_)
      have h_sum_le :
          ‖∑ m ∈ Finset.range N, Aw (uSeq m)‖ +
            ‖∑ m ∈ Finset.range N, Ag (uSeq m)‖ +
            (‖∑ m ∈ Finset.range N, Ad (uSeq m)‖ +
              ‖∑ m ∈ Finset.range N, An (uSeq m)‖) ≤
            ∑ m ∈ Finset.range N, ‖uSeq m‖ := by
        have h1 := norm_sum_le (Finset.range N) fun m ↦ Aw (uSeq m)
        have h2 := norm_sum_le (Finset.range N) fun m ↦ Ag (uSeq m)
        have h3 := norm_sum_le (Finset.range N) fun m ↦ Ad (uSeq m)
        have h4 := norm_sum_le (Finset.range N) fun m ↦ An (uSeq m)
        have hsum : (∑ m ∈ Finset.range N, ‖Aw (uSeq m)‖) +
            (∑ m ∈ Finset.range N, ‖Ag (uSeq m)‖) +
            ((∑ m ∈ Finset.range N, ‖Ad (uSeq m)‖) +
              (∑ m ∈ Finset.range N, ‖An (uSeq m)‖)) =
            ∑ m ∈ Finset.range N, ‖uSeq m‖ := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ (Ac.norm_eq (uSeq m)).symm
        linarith
      have h_cmp : ∑ m ∈ Finset.range N, ‖uSeq m‖ ≤
          ∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖ :=
        Finset.sum_le_sum fun m _ ↦ hu_bound m
      have h_val : (∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖) ≤ 2 * C_P * ‖f‖ := by
        calc ∑ m ∈ Finset.range N, C_P * (1 / 2 : ℝ) ^ m * ‖f‖
            = C_P * ‖f‖ * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ C_P * ‖f‖ * 2 := by
              gcongr
              exact (summable_geometric_two.sum_le_tsum (Finset.range N)
                (fun _ _ ↦ by positivity)).trans_eq tsum_geometric_two
          _ = 2 * C_P * ‖f‖ := by ring
      exact (h_sum_le.trans h_cmp).trans h_val
    exact hw_bd.trans (by nlinarith [norm_nonneg f])
set_option maxHeartbeats 1500000 in
lemma Mo {c : ℝ} (hc : 0 ≤ c) :
    (1 / (16 * (c + 1) ^ 2)) ^ (1 / 2 : ℝ) = 1 / (4 * (c + 1)) := by
  rw [one_div, one_div, Real.inv_rpow (by positivity),
    show 16 * (c + 1) ^ 2 = (4 * (c + 1)) ^ 2 by ring,
    ← Real.rpow_two (4 * (c + 1)), ← Real.rpow_mul (by positivity)]
  norm_num
set_option maxHeartbeats 1500000 in
lemma Mt {c : ℝ} (hc : 0 ≤ c) :
    (1 / (256 * (c + 1) ^ 4)) ^ (1 / 4 : ℝ) = 1 / (4 * (c + 1)) := by
  rw [one_div, one_div, Real.inv_rpow (by positivity),
    show 256 * (c + 1) ^ 4 = (4 * (c + 1)) ^ 4 by ring,
    ← Real.rpow_natCast (4 * (c + 1)) 4, ← Real.rpow_mul (by positivity)]
  norm_num
set_option maxHeartbeats 1500000 in
lemma L1 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    {hrr : r ≤ cov.rMax} (P_part : D4 hn cov r hr hrr)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      A9 lam Lam (Matrix.of fun i j ↦ a i j (Af x t)))
    {C_pb K_fwd K_inv M_ψ : ℝ} (hCpb1 : 1 ≤ C_pb) (hKfwd1 : 1 ≤ K_fwd)
    (hKinv1 : 1 ≤ K_inv) (hMψ1 : 1 ≤ M_ψ)
    (hcov_pb : ∀ k (hk : k ∈ cov.idx) {τ' : ℝ} (hτ' : 0 < τ')
      (v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ'),
      ∃ (h₁ : (0 : ℝ≥0) < 1 / 2) (h₂ : (1 / 2 : ℝ≥0) < 1),
        ‖Bf h₁ h₂ (cov.Br k hk)
          (cov.B0 k hk) (cov.Bp k hk) hτ' v‖ ≤ C_pb * ‖v‖)
    (hcov_derivs : ∀ k (hk : k ∈ cov.idx),
      (∀ x, ‖fderiv ℝ (cov.Br k hk) x‖ ≤ K_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) x‖ ≤ K_fwd) ∧
      (∀ a' b', ‖fderiv ℝ (cov.Br k hk) a' - fderiv ℝ (cov.Br k hk) b'‖ ≤
        K_fwd * ‖a' - b'‖) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.Br k hk)) b'‖ ≤ K_fwd * ‖a' - b'‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b'‖ ≤
        M_ψ * ‖a' - b'‖ ^ ((1 / 2 : ℝ≥0) : ℝ)))
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_hs C_piece : ℝ} (hChs_pos : 0 < C_hs)
    (hChs_piece : C_hs * ((1 + 2 * M_ψ) * K_inv) ≤ C_piece)
    (hChs : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A9 (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2) A →
        ∀ (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (Af y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, w (Af y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', w (Af y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              An w (Af y t) -
                ∑ i, ∑ j, A i j *
                  Ad w (Af y t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (Af y t)) ∧
            ‖w‖ ≤ C_hs * ‖f‖)
    {K_bdry_tau K_bdry_sup : ℝ} (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hKbt_eq :
      (n : ℝ) ^ 2 * (2 * Ak n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          C_pb = K_bdry_tau)
    (hKbs_eq :
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          C_pb = K_bdry_sup)
    (g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ)
    (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob_n : ‖g_glob‖ ≤ ‖g‖)
    (hg_glob0 : ∀ x ∈ frontier Q, g_glob (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0)
    (j : Fin n → ℤ) (hj : j ∈ P_part.bdryIdx) :
    ∃ u_j : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (Af x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        (∀ p : C5 Q τ,
          (Av Am
              (fun i l ↦ At hτ_tmax (a i l))
              (fun i ↦ At hτ_tmax (b i))
              (At hτ_tmax c) u_j -
            Bm (Ap Am (As hτ hr j)) g_glob) p.1 =
          err_j p.1) ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
            K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ := by
  have hτ1 : τ ≤ 1 := hτ_tmax.trans hτ_max_le
  have hj_u : j ∈ P_part.intIdx ∪ P_part.bdryIdx := Finset.mem_union_right _ hj
  let k := P_part.chartK j
  have hk := P_part.k_sel_mem j hj
  have hkbd := hcov_derivs k hk
  let C := cov.chart k hk
  let p_j := P_part.witPt j
  have hpj_b2 : p_j ∈ ball k (2 * cov.rad k) := P_part.bdry_ball_sub j hj
    (mem_closedBall.mpr (by
      rw [dist_eq_norm]
      have hsq_nn : 0 ≤ r * Real.sqrt n := by positivity
      exact (P_part.p_pt_dist j hj_u).trans (by linarith)))
  have hpj_b4 : p_j ∈ ball k (4 * cov.rad k) :=
    ball_subset_ball (by linarith [cov.rad_pos k hk]) hpj_b2
  have hy_j : C.e p_j ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
    ball_subset_closedBall (ball_subset_ball (by linarith [C.hR])
      (cov.ball4_maps_halfR k hk hpj_b4))
  let A_0 := Matrix.of fun i l ↦
    a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)
  let A_flat := Matrix.of fun m q ↦ ∑ i : Fin n, ∑ l : Fin n,
    Bu C (C.e p_j) m i * A_0 i l * Bu C (C.e p_j) q l
  have hAflat_par := G9 cov k hk hy_j
    (ha_par p_j (P_part.p_pt_mem_cl j hj_u)
      ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)
  have hinv_lip : LipschitzWith ⟨K_inv, by linarith only [hKinv1]⟩ (cov.invMap k hk) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hkbd.2.2.2.2.1 y₁ y₂
  let g_tilde := D8 cov k hk hτ hinv_lip (by linarith only [hMψ1])
    hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob
  obtain ⟨v_j, hv_init, hv_bdy, hv_pde, hv_norm⟩ :=
    hChs hτ hτ1 A_flat hAflat_par g_tilde
      (H8 cov k hk hτ hinv_lip (by linarith only [hMψ1])
        hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob hg_glob0)
  have hv_n : ‖v_j‖ ≤ C_piece * ‖g‖ := by
    have hgf := Lf cov k hk hτ
      (by exact_mod_cast hKinv1 : (1 : ℝ≥0) ≤ ⟨K_inv, by linarith only [hKinv1]⟩)
      hinv_lip hMψ1 hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.2 g_glob
    calc ‖v_j‖ ≤ C_hs * ‖g_tilde‖ := hv_norm
      _ ≤ C_hs * ((1 + 2 * M_ψ) * K_inv * ‖g_glob‖) :=
          mul_le_mul_of_nonneg_left hgf hChs_pos.le
      _ ≤ C_hs * ((1 + 2 * M_ψ) * K_inv) * ‖g‖ := by
          have hnn : 0 ≤ (1 + 2 * M_ψ) * K_inv :=
            mul_nonneg (by linarith only [hMψ1]) (by linarith only [hKinv1])
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_glob_n hnn)
            hChs_pos.le).trans_eq (mul_assoc _ _ _).symm
      _ ≤ C_piece * ‖g‖ := mul_le_mul_of_nonneg_right hChs_piece (norm_nonneg g)
  obtain ⟨w_j, hw_j_eq⟩ : ∃ w_j : Ac (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, w_j = Bf Df Ix
      (cov.Br k hk) (cov.B0 k hk) (cov.Bp k hk) hτ
      v_j := ⟨_, rfl⟩
  have hw_n : ‖w_j‖ ≤ C_pb * ‖v_j‖ := by
    obtain ⟨h₁, h₂, hbd⟩ := hcov_pb k hk hτ v_j
    have hcongr : w_j = Bf h₁ h₂ (cov.Br k hk)
        (cov.B0 k hk) (cov.Bp k hk) hτ v_j := by
      rw [hw_j_eq, Subsingleton.elim Df h₁, Subsingleton.elim Ix h₂]
    rwa [hcongr]
  obtain ⟨err_j, herr_supp, herr_eq, herr_n, herr_sup⟩ := My cov k hk
    hKfwd1 hkbd.1 hkbd.2.1 hkbd.2.2.1 hkbd.2.2.2.1 hτ_max_le hτ hτ_tmax
    hr hr1 a b c M_a0 M_b M_c hMa0 hMb hMc ha_bd hb_bd hc_bd
    p_j j (P_part.p_pt_dist j hj_u)
    (P_part.bdry_ball_sub j hj) v_j hv_init (by rw [← hw_j_eq]; exact hw_n) g_glob g_tilde
    (fun x hx t ↦ Kc cov k hk hτ hinv_lip
      (by linarith only [hMψ1]) hkbd.2.2.2.2.2.1 hkbd.2.2.2.2.2.2.1
      hkbd.2.2.2.2.2.2.2 g_glob hx t)
    (fun y hy t ↦ by simpa [A_flat, A_0] using hv_pde y hy t)
  obtain ⟨u_j, hu_j_eq⟩ : ∃ u_j : Ac (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, u_j = (ContinuousLinearMap.mul ℝ ℝ).A5
      Am (As hτ hr j) w_j := ⟨_, rfl⟩
  refine ⟨u_j, err_j, fun x ↦ ?_, fun x hx t ↦ ?_, ?_, herr_supp, ?_, ?_, ?_⟩
  · rw [hu_j_eq, ContinuousLinearMap.Bv,
      ContinuousLinearMap.mul_apply', Cc, hw_j_eq, Gl,
      Bj, hv_init, mul_zero]
  · by_cases hmem : x ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)
    · have hx_b2 : x ∈ ball k (2 * cov.rad k) := P_part.bdry_ball_sub j hj hmem
      have hx_b4 : x ∈ ball k (4 * cov.rad k) :=
        ball_subset_ball (by linarith [cov.rad_pos k hk]) hx_b2
      have hy_b : C.e x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
        ball_subset_ball (by linarith [C.hR]) (cov.ball4_maps_halfR k hk hx_b4)
      have hlast : (C.e x) (lastIdx hn) = 0 := by
        have h := (C.symm_mem_frontier_iff (C.e x) hy_b).mp (by
          rwa [C.e.left_inv (cov.ball4_sub_source k hk hx_b4)])
        have hidx : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
          Fin.ext (K2 hn).symm
        rwa [← hidx]
      have hv0' : v_j (Af (cov.Br k hk x) t) = 0 := by
        rw [cov.Mu k hk (ball_subset_closedBall hx_b2)]; exact hv_bdy (C.e x) hlast t
      rw [hu_j_eq, ContinuousLinearMap.Bv,
        ContinuousLinearMap.mul_apply', Cc, hw_j_eq, Gl,
        Bj, hv0', mul_zero]
    · have h0 := (En hr j hmem).1
      rw [hu_j_eq, ContinuousLinearMap.Bv,
        ContinuousLinearMap.mul_apply', Cc, Ax, h0, zero_mul]
  · have h1 := ContinuousLinearMap.Ek
      (ContinuousLinearMap.mul ℝ ℝ) (hα := Am) (As hτ hr j) w_j
    rw [← hu_j_eq] at h1
    have hCpb_nn : 0 ≤ C_pb := by linarith [hCpb1]
    have hw_bd : ‖w_j‖ ≤ C_pb * (C_piece * ‖g‖) :=
      hw_n.trans (mul_le_mul_of_nonneg_left hv_n hCpb_nn)
    have hdb_le := Hc hτ hr j
    have ha2 : 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖As hτ hr j‖ ≤
        1200 * (1 + 3 * Ae n r) := by
      calc 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖As hτ hr j‖
          ≤ 1200 * 1 * ‖As hτ hr j‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left Hd (by norm_num)) (norm_nonneg _)
        _ = 1200 * ‖As hτ hr j‖ := by ring
        _ ≤ 1200 * (1 + 3 * Ae n r) :=
            mul_le_mul_of_nonneg_left hdb_le (by norm_num)
    have h0_nn : 0 ≤ 1200 * (1 + 3 * Ae n r) :=
      le_trans (mul_nonneg (by norm_num) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hdb_le (by norm_num))
    exact h1.trans <|
      ((mul_le_mul_of_nonneg_right ha2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hw_bd h0_nn)).trans_eq (by ring)
  · intro p
    have h := herr_eq p
    rwa [← hw_j_eq, ← hu_j_eq] at h
  · rw [hKbt_eq] at herr_n
    have hkb_nn : 0 ≤ (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_fwd))
          hMa0) (Real.rpow_nonneg (by positivity) _)))
        (by linarith [hKfwd1])) (Real.rpow_nonneg hr.le _))
        (mul_nonneg hKbt_nn (Real.rpow_nonneg hτ.le _))
    exact herr_n.trans ((mul_le_mul_of_nonneg_left hv_n hkb_nn).trans
      (le_of_eq (mul_assoc _ _ _).symm))
  · rw [hKbs_eq] at herr_sup
    have hkbs_nn : 0 ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) :=
      mul_nonneg hKbs_nn (Real.rpow_nonneg hτ.le _)
    exact herr_sup.trans ((mul_le_mul_of_nonneg_left hv_n hkbs_nn).trans
      (le_of_eq (mul_assoc _ _ _).symm))
set_option maxHeartbeats 1500000 in
lemma Me {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : A8 Q) (cov : Al hn Q)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r)
    {hrr : r ≤ cov.rMax} (P_part : D4 hn cov r hr hrr)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      A9 lam Lam (Matrix.of fun i j ↦ a i j (Af x t)))
    {C_pb : ℝ} (hCpb1 : 1 ≤ C_pb)
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_piece : ℝ} (hCpiece_pos : 0 < C_piece)
    (hCau_sol : ∀ (A_j : Matrix (Fin n) (Fin n) ℝ),
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A_j.toQuadraticForm' ξ) →
      (∀ ξ : EuclideanSpace ℝ (Fin n), A_j.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ∀ (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        ∃ v_j : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, v_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (Av Am (fun i j => Aa.const (A_j i j)) 0 0)
            v_j = g_glob ∧
          ‖v_j‖ ≤ C_piece * ‖g_glob‖)
    {K_int_tau K_int_sup : ℝ} (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKit_eq :
      (n : ℝ) ^ 2 * (2 * Ak n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) =
      K_int_tau)
    (hKis_eq :
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) =
      K_int_sup)
    (g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ)
    (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob_n : ‖g_glob‖ ≤ ‖g‖)
    (j : Fin n → ℤ) (hj : j ∈ P_part.intIdx) :
    ∃ u_j : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (Af x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        Av (ht := hτ) Am
            (fun i l ↦ At hτ_tmax (a i l))
            (fun i ↦ At hτ_tmax (b i))
            (At hτ_tmax c) u_j -
          Bm (Ap Am (As hτ hr j)) g_glob = err_j ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ := by
  have hj_u : j ∈ P_part.intIdx ∪ P_part.bdryIdx := Finset.mem_union_left _ hj
  let p_j := P_part.witPt j
  let A_j := Matrix.of fun i l =>
    a i l (Af p_j ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)
  have hAj (ξ : EuclideanSpace ℝ (Fin n)) :
      lam * ‖ξ‖ ^ 2 ≤ A_j.toQuadraticForm' ξ ∧ A_j.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := by
    rw [Jm]
    exact (Ck.mp (ha_par p_j (P_part.p_pt_mem_cl j hj_u)
      ⟨0, left_mem_Icc.mpr (hτ.trans_le hτ_tmax).le⟩)).2.2.2 ξ
  obtain ⟨v_j, hv0, hv_pde, hv_n0⟩ := hCau_sol A_j (fun ξ => (hAj ξ).1) (fun ξ => (hAj ξ).2) g_glob
  have hv_norm : ‖v_j‖ ≤ C_piece * ‖g‖ :=
    hv_n0.trans (mul_le_mul_of_nonneg_left hg_glob_n hCpiece_pos.le)
  obtain ⟨err_j, herr_supp, herr_eq, herr_n, herr_sup⟩ := Np hτ_max_le
    hτ hτ_tmax hr a b c M_a0 M_b M_c hMa0 hMc ha_bd hb_bd hc_bd p_j j
    (P_part.p_pt_dist j hj_u) v_j hv0 g_glob hv_pde
  let u_j := (ContinuousLinearMap.mul ℝ ℝ).A5 Am
    (As hτ hr j) v_j
  refine ⟨u_j, err_j, fun x ↦ by simp [u_j, hv0 x], fun x hx t ↦ ?_, ?_, herr_supp,
    herr_eq, ?_, ?_⟩
  · have hnot : x ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) := fun hm ↦
      Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hQ.isOpen)
        hx (P_part.int_ball_sub_Q j hj hm)
    have h0 := (En hr j hnot).1
    dsimp only [u_j]
    rw [ContinuousLinearMap.Bv,
      ContinuousLinearMap.mul_apply', Cc, Ax, h0, zero_mul]
  · have h1 := ContinuousLinearMap.Ek
      (ContinuousLinearMap.mul ℝ ℝ) (hα := Am) (As hτ hr j) v_j
    have hDB_nn : 0 ≤ Ae n r := C9 hr
    dsimp only [u_j]
    calc ‖(ContinuousLinearMap.mul ℝ ℝ).A5 Am
          (As hτ hr j) v_j‖
        ≤ 1200 * 1 * (1 + 3 * Ae n r) * (C_piece * ‖g‖) :=
          h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left Hd
            (by norm_num)) (Hc hτ hr j) (norm_nonneg _) (by norm_num))
            hv_norm (norm_nonneg _) (by positivity))
      _ = 1200 * (1 + 3 * Ae n r) * 1 * C_piece * ‖g‖ := by ring
      _ ≤ 1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖ := by
          have hnn : 0 ≤ 1200 * (1 + 3 * Ae n r) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpb1 hnn) hCpiece_pos.le)
            (norm_nonneg g)
  · rw [hKit_eq] at herr_n
    have hnn : 0 ≤ (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        K_int_tau * τ ^ (1 / 4 : ℝ) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 2) hMa0)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _))
        (mul_nonneg hKit_nn (Real.rpow_nonneg hτ.le _))
    exact herr_n.trans ((mul_le_mul_of_nonneg_left hv_norm hnn).trans_eq (mul_assoc _ _ _).symm)
  · rw [hKis_eq] at herr_sup
    have hnn : 0 ≤ K_int_sup * τ ^ (1 / 4 : ℝ) := mul_nonneg hKis_nn (Real.rpow_nonneg hτ.le _)
    exact herr_sup.trans ((mul_le_mul_of_nonneg_left hv_norm hnn).trans_eq (mul_assoc _ _ _).symm)
set_option maxHeartbeats 1500000 in
lemma Gx {τ : ℝ} {hτ : 0 < τ} {ι : Type*}
    (s : Finset ι)
    (u : (j : ι) → j ∈ s → Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    {S : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hS : S = ∑ j ∈ s.attach, u j.1 j.2) {M : ℝ} (hbd : ∀ j (hj : j ∈ s), ‖u j hj‖ ≤ M) :
    ‖Aw S‖ + ‖Ag S‖ + (‖Ad S‖ + ‖An S‖) ≤
      (s.card : ℝ) * M := by
  rw [hS, map_sum, map_sum, map_sum, map_sum]
  have ha := norm_sum_le s.attach fun j ↦ Aw (u j.1 j.2)
  have hb := norm_sum_le s.attach fun j ↦ Ag (u j.1 j.2)
  have hc := norm_sum_le s.attach fun j ↦ Ad (u j.1 j.2)
  have hd := norm_sum_le s.attach fun j ↦ An (u j.1 j.2)
  have hsum : (∑ j ∈ s.attach, ‖Aw (u j.1 j.2)‖) +
      (∑ j ∈ s.attach, ‖Ag (u j.1 j.2)‖) +
      ((∑ j ∈ s.attach, ‖Ad (u j.1 j.2)‖) +
        (∑ j ∈ s.attach, ‖An (u j.1 j.2)‖)) =
      ∑ j ∈ s.attach, ‖u j.1 j.2‖ := by
    have hnorm (j : { x // x ∈ s }) :
        ‖Aw (u j.1 j.2)‖ + ‖Ag (u j.1 j.2)‖ +
          (‖Ad (u j.1 j.2)‖ + ‖An (u j.1 j.2)‖) =
          ‖u j.1 j.2‖ :=
      (Ac.norm_eq (u j.1 j.2)).symm
    simp only [← Finset.sum_add_distrib, hnorm]
  have hsum_bd : (∑ j ∈ s.attach, ‖u j.1 j.2‖) ≤ (s.card : ℝ) * M :=
    (Finset.sum_le_sum fun j _ ↦ hbd j.1 j.2).trans_eq (by simp)
  exact ((add_le_add (add_le_add ha hb) (add_le_add hc hd)).trans_eq hsum).trans hsum_bd
set_option maxHeartbeats 1500000 in
lemma Lc {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : Al hn Q)
    (N_ov : ℕ) (hNov : ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)) → j ∈ F)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) {hrr : r ≤ cov.rMax}
    (P_part : D4 hn cov r hr hrr)
    {K_fwd M_a0 C_piece K_int_tau K_int_sup K_bdry_tau K_bdry_sup C_lead C_tau : ℝ}
    (hKfwd1 : 1 ≤ K_fwd) (hMa0 : 0 ≤ M_a0) (hCpiece_pos : 0 < C_piece)
    (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hClead_eq :
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece = C_lead)
    (hCtau_eq :
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece = C_tau)
    (hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4)
    (L : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ)
    (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hg_glob : ∀ p : C5 Q τ, g_glob p.1 = g p)
    (u_int : (j : Fin n → ℤ) → j ∈ P_part.intIdx →
      Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (err_int : (j : Fin n → ℤ) → j ∈ P_part.intIdx →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_int_supp : ∀ j (hj : j ∈ P_part.intIdx) p,
      p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
        err_int j hj p = 0)
    (hu_int_eq : ∀ j (hj : j ∈ P_part.intIdx),
      L (u_int j hj) - Bm (Ap Am (As hτ hr j)) g_glob =
        err_int j hj)
    (hu_int_n : ∀ j (hj : j ∈ P_part.intIdx),
      ‖err_int j hj‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
        K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (hu_int_sup : ∀ j (hj : j ∈ P_part.intIdx),
      ‖(err_int j hj).toBoundedContinuousFunction‖ ≤
        K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖)
    (u_bdry : (j : Fin n → ℤ) → j ∈ P_part.bdryIdx →
      Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (err_bdry : (j : Fin n → ℤ) → j ∈ P_part.bdryIdx →
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hu_bdry_supp : ∀ j (hj : j ∈ P_part.bdryIdx) p,
      p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
        err_bdry j hj p = 0)
    (hu_bdry_eq : ∀ j (hj : j ∈ P_part.bdryIdx) (p : C5 Q τ),
      (L (u_bdry j hj) - Bm (Ap Am (As hτ hr j)) g_glob) p.1 =
        err_bdry j hj p.1)
    (hu_bdry_n : ∀ j (hj : j ∈ P_part.bdryIdx),
      ‖err_bdry j hj‖ ≤
        ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
          K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (hu_bdry_sup : ∀ j (hj : j ∈ P_part.bdryIdx),
      ‖(err_bdry j hj).toBoundedContinuousFunction‖ ≤
        K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖)
    {U_int U_bdry u : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ}
    (hU_int_eq : U_int = ∑ j ∈ P_part.intIdx.attach, u_int j.1 j.2)
    (hU_bdry_eq : U_bdry = ∑ j ∈ P_part.bdryIdx.attach, u_bdry j.1 j.2)
    (hu_eq : u = U_int + U_bdry) :
    ‖C0 (L u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  classical
  let E_int : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ j ∈ P_part.intIdx, if hj : j ∈ P_part.intIdx then err_int j hj else 0
  let E_bdry : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    ∑ j ∈ P_part.bdryIdx, if hj : j ∈ P_part.bdryIdx then err_bdry j hj else 0
  have hres_eq : C0 (L u) - g = C0 (E_int + E_bdry) := by
    (first | ext p | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro p; try ext))
    rw [Aa.sub_apply, Fr, Fr]
    have hL_sum : L u =
        (∑ j ∈ P_part.intIdx.attach, L (u_int j.1 j.2)) +
          (∑ j ∈ P_part.bdryIdx.attach, L (u_bdry j.1 j.2)) := by
      rw [hu_eq, hU_int_eq, hU_bdry_eq, map_add, map_sum, map_sum]
    have hg_part : g p =
        (∑ j ∈ P_part.intIdx.attach,
            Bm (Ap Am (As hτ hr j.1)) g_glob p.1) +
          (∑ j ∈ P_part.bdryIdx.attach,
            Bm (Ap Am (As hτ hr j.1)) g_glob p.1) := by
      have hsum_bump := P_part.sum_eta_eq_one p.1.1.space p.2
      rw [Finset.sum_union P_part.disjoint_J] at hsum_bump
      have hgp : g_glob p.1 = g p := hg_glob p
      simp only [Ew, Bk, Cc, hgp,
        ← Finset.sum_mul,
        Finset.sum_attach P_part.intIdx (fun j ↦ Aq r j p.1.1.space),
        Finset.sum_attach P_part.bdryIdx (fun j ↦ Aq r j p.1.1.space),
        ← add_mul, hsum_bump, one_mul]
    rw [hL_sum, Aa.add_apply, Aa.sum_apply, Aa.sum_apply, hg_part]
    have h1 : (∑ j ∈ P_part.intIdx.attach, L (u_int j.1 j.2) p.1) -
        (∑ j ∈ P_part.intIdx.attach,
          Bm (Ap Am (As hτ hr j.1)) g_glob p.1) =
        E_int p.1 := by
      rw [← Finset.sum_sub_distrib]
      simp only [E_int, Aa.sum_apply]
      rw [← Finset.sum_attach P_part.intIdx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.2, ↓reduceDIte, ← hu_int_eq j.1 j.2, Aa.sub_apply]
    have h2 : (∑ j ∈ P_part.bdryIdx.attach, L (u_bdry j.1 j.2) p.1) -
        (∑ j ∈ P_part.bdryIdx.attach,
          Bm (Ap Am (As hτ hr j.1)) g_glob p.1) =
        E_bdry p.1 := by
      rw [← Finset.sum_sub_distrib]
      simp only [E_bdry, Aa.sum_apply]
      rw [← Finset.sum_attach P_part.bdryIdx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.2, ↓reduceDIte]
      exact hu_bdry_eq j.1 j.2 p
    rw [Aa.add_apply, ← h1, ← h2]; ring
  have hMintH : 0 ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
      K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg n) 2) hMa0)
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hr.le _))
      (mul_nonneg hKit_nn (Real.rpow_nonneg hτ.le _))) hCpiece_pos.le) (norm_nonneg g)
  have hMintSup : 0 ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hKis_nn (Real.rpow_nonneg hτ.le _))
      hCpiece_pos.le) (norm_nonneg g)
  have hEint_n := Hm (α := (1 / 2 : ℝ≥0)) hr P_part.intIdx
    (fun j ↦ if hj : j ∈ P_part.intIdx then err_int j hj else 0)
    (fun j ↦ closedBall (Ai r j) (2 * r * Real.sqrt n))
    (fun j hj p hp ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_supp j hj p hp)
    N_ov (fun x y hxy ↦ hNov hr P_part.intIdx x y hxy)
    (M_H := ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
      K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (M_sup := K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖) hMintH hMintSup
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_n j hj)
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_int_sup j hj)
  have hMbdryH : 0 ≤ ((n : ℝ) ^ 4 *
      (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) * K_fwd * r ^ (1 / 2 : ℝ) +
      K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg n) 4)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_fwd)) hMa0)
        (Real.rpow_nonneg (by positivity) _)))
      (by linarith [hKfwd1])) (Real.rpow_nonneg hr.le _))
      (mul_nonneg hKbt_nn (Real.rpow_nonneg hτ.le _))) hCpiece_pos.le) (norm_nonneg g)
  have hMbdrySup : 0 ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hKbs_nn (Real.rpow_nonneg hτ.le _))
      hCpiece_pos.le) (norm_nonneg g)
  have hEbdry_n := Hm (α := (1 / 2 : ℝ≥0)) hr P_part.bdryIdx
    (fun j ↦ if hj : j ∈ P_part.bdryIdx then err_bdry j hj else 0)
    (fun j ↦ closedBall (Ai r j) (2 * r * Real.sqrt n))
    (fun j hj p hp ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_supp j hj p hp)
    N_ov (fun x y hxy ↦ hNov hr P_part.bdryIdx x y hxy)
    (M_H := ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
      K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖)
    (M_sup := K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖) hMbdryH hMbdrySup
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_n j hj)
    (fun j hj ↦ by simp only [hj, ↓reduceDIte]; exact hu_bdry_sup j hj)
  rw [hres_eq]
  calc ‖C0 (E_int + E_bdry)‖ ≤ ‖E_int + E_bdry‖ := K5 _
    _ ≤ ‖E_int‖ + ‖E_bdry‖ := norm_add_le _ _
    _ ≤ (C_lead * r ^ (1 / 2 : ℝ) + C_tau * τ ^ (1 / 4 : ℝ)) * ‖g‖ := by
        have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        have hsum := add_le_add hEint_n hEbdry_n
        rw [hcoe] at hsum
        rw [← hClead_eq, ← hCtau_eq]
        exact hsum.trans_eq (by ring)
    _ ≤ (1 / 4 + 1 / 4) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hClead_r hCtau_tau) (norm_nonneg g)
    _ = (1 / 2 : ℝ) * ‖g‖ := by norm_num
set_option maxHeartbeats 1500000 in
lemma M0 {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : A8 Q) (hQ_ne : Q.Nonempty) (cov : Al hn Q)
    (N_ov : ℕ) (hNov : ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (Ai r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (Ai r j) (2 * r * Real.sqrt n)) → j ∈ F)
    {lam Lam τ_max τ r : ℝ} (hτ_max_le : τ_max ≤ 1)
    (hτ : 0 < τ) (hτ_tmax : τ ≤ τ_max) (hr : 0 < r) (hr1 : 3 * r * Real.sqrt n ≤ 1)
    {hrr : r ≤ cov.rMax} (P_part : D4 hn cov r hr hrr)
    (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
    (ha_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
      A9 lam Lam (Matrix.of fun i j ↦ a i j (Af x t)))
    {C_pb K_fwd K_inv M_ψ : ℝ} (hCpb1 : 1 ≤ C_pb) (hKfwd1 : 1 ≤ K_fwd)
    (hKinv1 : 1 ≤ K_inv) (hMψ1 : 1 ≤ M_ψ)
    (hcov_pb : ∀ k (hk : k ∈ cov.idx) {τ' : ℝ} (hτ' : 0 < τ')
      (v : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ'),
      ∃ (h₁ : (0 : ℝ≥0) < 1 / 2) (h₂ : (1 / 2 : ℝ≥0) < 1),
        ‖Bf h₁ h₂ (cov.Br k hk)
          (cov.B0 k hk) (cov.Bp k hk) hτ' v‖ ≤ C_pb * ‖v‖)
    (hcov_derivs : ∀ k (hk : k ∈ cov.idx),
      (∀ x, ‖fderiv ℝ (cov.Br k hk) x‖ ≤ K_fwd) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) x‖ ≤ K_fwd) ∧
      (∀ a' b', ‖fderiv ℝ (cov.Br k hk) a' - fderiv ℝ (cov.Br k hk) b'‖ ≤
        K_fwd * ‖a' - b'‖) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.Br k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.Br k hk)) b'‖ ≤ K_fwd * ‖a' - b'‖) ∧
      (∀ y₁ y₂, ‖cov.invMap k hk y₁ - cov.invMap k hk y₂‖ ≤ K_inv * ‖y₁ - y₂‖) ∧
      (∀ y, ‖fderiv ℝ (cov.A1 k hk) y‖ ≤ M_ψ) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) y‖ ≤ M_ψ) ∧
      (∀ a' b', ‖fderiv ℝ (fderiv ℝ (cov.A1 k hk)) a' -
        fderiv ℝ (fderiv ℝ (cov.A1 k hk)) b'‖ ≤
        M_ψ * ‖a' - b'‖ ^ ((1 / 2 : ℝ≥0) : ℝ)))
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMc : 0 ≤ M_c)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M_a0) (hb_bd : (∑ i : Fin n, ‖b i‖) ≤ M_b) (hc_bd : ‖c‖ ≤ M_c)
    {C_hs C_piece : ℝ} (hChs_pos : 0 < C_hs) (hCpiece_pos : 0 < C_piece)
    (hChs_piece : C_hs * ((1 + 2 * M_ψ) * K_inv) ≤ C_piece)
    (hChs : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A9 (lam / cov.bndK ^ 2) (Lam * cov.bndJ ^ 2) A →
        ∀ (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (Af y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, w (Af y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', w (Af y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              An w (Af y t) -
                ∑ i, ∑ j, A i j *
                  Ad w (Af y t)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                f (Af y t)) ∧
            ‖w‖ ≤ C_hs * ‖f‖)
    (hCau_sol : ∀ (A_j : Matrix (Fin n) (Fin n) ℝ),
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A_j.toQuadraticForm' ξ) →
      (∀ ξ : EuclideanSpace ℝ (Fin n), A_j.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ∀ (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        ∃ v_j : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, v_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (Av Am (fun i j => Aa.const (A_j i j)) 0 0)
            v_j = g_glob ∧
          ‖v_j‖ ≤ C_piece * ‖g_glob‖)
    {K_int_tau K_int_sup K_bdry_tau K_bdry_sup C_lead C_tau C_P : ℝ}
    (hKit_nn : 0 ≤ K_int_tau) (hKis_nn : 0 ≤ K_int_sup)
    (hKbt_nn : 0 ≤ K_bdry_tau) (hKbs_nn : 0 ≤ K_bdry_sup)
    (hKit_eq :
      (n : ℝ) ^ 2 * (2 * Ak n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) =
      K_int_tau)
    (hKis_eq :
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r) =
      K_int_sup)
    (hKbt_eq :
      (n : ℝ) ^ 2 * (2 * Ak n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          C_pb = K_bdry_tau)
    (hKbs_eq :
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) *
          C_pb = K_bdry_sup)
    (hClead_eq :
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece = C_lead)
    (hCtau_eq :
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece = C_tau)
    (hCP_eq : ((P_part.intIdx.card : ℝ) + (P_part.bdryIdx.card : ℝ)) *
      (1200 * (1 + 3 * Ae n r) * C_pb * C_piece) = C_P)
    (hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4)
    (g : Aa (1 / 2 : ℝ≥0) (C5 Q τ) ℝ)
    (hg0 : ∀ x (hx : x ∈ frontier Q),
      g ⟨Af x ⟨0, left_mem_Icc.mpr hτ.le⟩,
        by simpa [Ax] using frontier_subset_closure hx⟩ = 0) :
    ∃ u : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      (∀ x, u (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u (Af x t) = 0) ∧
      ‖u‖ ≤ C_P * ‖g‖ ∧
      ‖C0 (Av Am
        (fun i j ↦ At hτ_tmax (a i j))
        (fun i ↦ At hτ_tmax (b i))
        (At hτ_tmax c) u) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  classical
  let L : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ →L[ℝ]
      Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
    Av (ht := hτ) Am
      (fun i j ↦ At hτ_tmax (a i j))
      (fun i ↦ At hτ_tmax (b i))
      (At hτ_tmax c)
  let g_glob := Gq Df Am hQ_ne hτ g
  have hg_glob_n : ‖g_glob‖ ≤ ‖g‖ :=
    Lr Df Am hQ_ne hτ g
  have hg_glob0 : ∀ x ∈ frontier Q, g_glob (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 :=
    fun x hx ↦ by
      rw [Hl Df Am hQ_ne hτ g
        (by simpa [Ax] using frontier_subset_closure hx)]
      exact hg0 x hx
  have hint_j : ∀ j ∈ P_part.intIdx, ∃ u_j : Ac (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (Af x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        L u_j - Bm (Ap Am (As hτ hr j)) g_glob = err_j ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) +
          K_int_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_int_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    fun j hj ↦ Me hQ cov hτ_max_le hτ hτ_tmax hr P_part a b c ha_par hCpb1
      hMa0 hMc ha_bd hb_bd hc_bd hCpiece_pos hCau_sol hKit_nn hKis_nn hKit_eq hKis_eq
      g g_glob hg_glob_n j hj
  have hbdry_j : ∀ j ∈ P_part.bdryIdx, ∃ u_j : Ac (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∃ err_j : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        (∀ x, u_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
        (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, u_j (Af x t) = 0) ∧
        ‖u_j‖ ≤ 1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖ ∧
        (∀ p, p.1.space ∉ closedBall (Ai r j) (2 * r * Real.sqrt n) →
          err_j p = 0) ∧
        (∀ p : C5 Q τ, (L u_j - Bm (Ap Am (As hτ hr j))
          g_glob) p.1 = err_j p.1) ∧
        ‖err_j‖ ≤ ((n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
            K_fwd * r ^ (1 / 2 : ℝ) + K_bdry_tau * τ ^ (1 / 4 : ℝ)) * C_piece * ‖g‖ ∧
        ‖err_j.toBoundedContinuousFunction‖ ≤ K_bdry_sup * τ ^ (1 / 4 : ℝ) * C_piece * ‖g‖ :=
    fun j hj ↦ L1 cov hτ_max_le hτ hτ_tmax hr hr1 P_part a b c ha_par
      hCpb1 hKfwd1 hKinv1 hMψ1 hcov_pb hcov_derivs hMa0
      ((Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (b i)).trans hb_bd)
      hMc ha_bd hb_bd hc_bd hChs_pos hChs_piece hChs hKbt_nn hKbs_nn hKbt_eq hKbs_eq g g_glob
      hg_glob_n hg_glob0 j hj
  choose u_int err_int hu_int using hint_j
  choose u_bdry err_bdry hu_bdry using hbdry_j
  obtain ⟨U_int, hU_int_eq⟩ : ∃ U_int : Ac (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      U_int = ∑ j ∈ P_part.intIdx.attach, u_int j.1 j.2 := ⟨_, rfl⟩
  obtain ⟨U_bdry, hU_bdry_eq⟩ : ∃ U_bdry : Ac (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      U_bdry = ∑ j ∈ P_part.bdryIdx.attach, u_bdry j.1 j.2 := ⟨_, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u : Ac (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ, u = U_int + U_bdry := ⟨_, rfl⟩
  refine ⟨u, fun x ↦ ?_, fun x hx t ↦ ?_, ?_, ?_⟩
  · have h1 : U_int (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      rw [hU_int_eq, ← Ac.Da, map_sum, Jp,
        Finset.sum_eq_zero]
      intro j _; exact (hu_int j.1 j.2).1 x
    have h2 : U_bdry (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
      rw [hU_bdry_eq, ← Ac.Da, map_sum, Jp,
        Finset.sum_eq_zero]
      intro j _; exact (hu_bdry j.1 j.2).1 x
    rw [hu_eq, Ac.add_apply, h1, h2, add_zero]
  · have h1 : U_int (Af x t) = 0 := by
      rw [hU_int_eq, ← Ac.Da, map_sum, Jp,
        Finset.sum_eq_zero]
      intro j _; exact (hu_int j.1 j.2).2.1 x hx t
    have h2 : U_bdry (Af x t) = 0 := by
      rw [hU_bdry_eq, ← Ac.Da, map_sum, Jp,
        Finset.sum_eq_zero]
      intro j _; exact (hu_bdry j.1 j.2).2.1 x hx t
    rw [hu_eq, Ac.add_apply, h1, h2, add_zero]
  · have h1 : ‖Aw U_int‖ + ‖Ag U_int‖ +
        (‖Ad U_int‖ + ‖An U_int‖) ≤
        (P_part.intIdx.card : ℝ) *
          (1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖) :=
      Gx P_part.intIdx (fun j hj ↦ u_int j hj) hU_int_eq
        fun j hj ↦ (hu_int j hj).2.2.1
    have h2 : ‖Aw U_bdry‖ + ‖Ag U_bdry‖ +
        (‖Ad U_bdry‖ + ‖An U_bdry‖) ≤
        (P_part.bdryIdx.card : ℝ) *
          (1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖) :=
      Gx P_part.bdryIdx (fun j hj ↦ u_bdry j hj) hU_bdry_eq
        fun j hj ↦ (hu_bdry j hj).2.2.1
    rw [Ac.norm_eq u, hu_eq, map_add, map_add, map_add, map_add]
    have ha := norm_add_le (Aw U_int) (Aw U_bdry)
    have hb := norm_add_le (Ag U_int) (Ag U_bdry)
    have hc := norm_add_le (Ad U_int) (Ad U_bdry)
    have hd := norm_add_le (An U_int) (An U_bdry)
    have hsep : (‖Aw U_int‖ + ‖Aw U_bdry‖) +
          (‖Ag U_int‖ + ‖Ag U_bdry‖) +
          ((‖Ad U_int‖ + ‖Ad U_bdry‖) +
            (‖An U_int‖ + ‖An U_bdry‖)) =
        (‖Aw U_int‖ + ‖Ag U_int‖ +
            (‖Ad U_int‖ + ‖An U_int‖)) +
          (‖Aw U_bdry‖ + ‖Ag U_bdry‖ +
            (‖Ad U_bdry‖ + ‖An U_bdry‖)) := by
      rw [add_add_add_comm ‖Aw U_int‖ ‖Aw U_bdry‖,
        add_add_add_comm ‖Ad U_int‖ ‖Ad U_bdry‖,
        add_add_add_comm (‖Aw U_int‖ + ‖Ag U_int‖)
          (‖Aw U_bdry‖ + ‖Ag U_bdry‖)]
    calc ‖Aw U_int + Aw U_bdry‖ + ‖Ag U_int + Ag U_bdry‖ +
          (‖Ad U_int + Ad U_bdry‖ +
            ‖An U_int + An U_bdry‖)
        ≤ (‖Aw U_int‖ + ‖Aw U_bdry‖) +
            (‖Ag U_int‖ + ‖Ag U_bdry‖) +
            ((‖Ad U_int‖ + ‖Ad U_bdry‖) +
              (‖An U_int‖ + ‖An U_bdry‖)) :=
          add_le_add (add_le_add ha hb) (add_le_add hc hd)
      _ = (‖Aw U_int‖ + ‖Ag U_int‖ +
            (‖Ad U_int‖ + ‖An U_int‖)) +
          (‖Aw U_bdry‖ + ‖Ag U_bdry‖ +
            (‖Ad U_bdry‖ + ‖An U_bdry‖)) := hsep
      _ ≤ (P_part.intIdx.card : ℝ) *
            (1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖) +
          (P_part.bdryIdx.card : ℝ) *
            (1200 * (1 + 3 * Ae n r) * C_pb * C_piece * ‖g‖) := add_le_add h1 h2
      _ = C_P * ‖g‖ := by rw [← hCP_eq, ← add_mul, ← mul_assoc]
  · exact Lc cov N_ov hNov hτ hr P_part hKfwd1 hMa0 hCpiece_pos
      hKit_nn hKis_nn hKbt_nn hKbs_nn hClead_eq hCtau_eq hClead_r hCtau_tau L g g_glob
      (fun p ↦ Hl Df Am hQ_ne hτ g p.2)
      (fun j hj ↦ u_int j hj) (fun j hj ↦ err_int j hj)
      (fun j hj p hp ↦ (hu_int j hj).2.2.2.1 p hp)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.1)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.2.1)
      (fun j hj ↦ (hu_int j hj).2.2.2.2.2.2)
      (fun j hj ↦ u_bdry j hj) (fun j hj ↦ err_bdry j hj)
      (fun j hj p hp ↦ (hu_bdry j hj).2.2.2.1 p hp)
      (fun j hj p ↦ (hu_bdry j hj).2.2.2.2.1 p)
      (fun j hj ↦ (hu_bdry j hj).2.2.2.2.2.1)
      (fun j hj ↦ (hu_bdry j hj).2.2.2.2.2.2)
      hU_int_eq hU_bdry_eq hu_eq
set_option maxHeartbeats 1500000 in
lemma Ia (hn : 0 < n)
    (hsolve : Kj n (1 / 2 : ℝ≥0) (by norm_num))
    (hhalf : ∀ {lam Lam : ℝ}, 0 < lam → lam ≤ Lam → ∃ C_hs > 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A9 lam Lam A →
      ∀ (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ y, w (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (Af y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
            An w (Af y t) -
              ∑ i, ∑ j, A i j *
                Ad w (Af y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              f (Af y t)) ∧
          ‖w‖ ≤ C_hs * ‖f‖)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : A8 Q)
    {lam Lam τ_max : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hτ_max_pos : 0 < τ_max) (hτ_max_le : τ_max ≤ 1)
    {M_a0 M_b M_c : ℝ} (hMa0 : 0 ≤ M_a0) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) :
    ∃ (τ_var : ℝ), 0 < τ_var ∧ ∃ (hτ_var_le : τ_var ≤ τ_max) (C_var : ℝ), 0 < C_var ∧
      ∀
        (a : Fin n → Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
        (b : Fin n → Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ)
        (c : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ_max) ℝ),
        (∀ i j, ‖a i j‖ ≤ M_a0) → (∑ i, ‖b i‖) ≤ M_b → ‖c‖ ≤ M_c →
        (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ_max,
          A9 lam Lam (Matrix.of fun i j ↦ a i j (Af x t))) →
      ∀ {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ τ_var)
        (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ x ∈ frontier Q, f (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (Af x t) = 0) ∧
          (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
            An w (Af x t) -
              (∑ i : Fin n, ∑ j : Fin n,
                  a i j (Af x ⟨t.1, t.2.1, t.2.2.trans (hτ_le.trans hτ_var_le)⟩) *
                    Ad w (Af x t)
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                ∑ i : Fin n,
                  b i (Af x ⟨t.1, t.2.1, t.2.2.trans (hτ_le.trans hτ_var_le)⟩) *
                    Ag w (Af x t) (EuclideanSpace.single i 1) +
                c (Af x ⟨t.1, t.2.1, t.2.2.trans (hτ_le.trans hτ_var_le)⟩) *
                  w (Af x t)) =
              f (Af x t)) ∧
          ‖w‖ ≤ C_var * ‖f‖ := by
  classical
  by_cases hQ_ne : Q.Nonempty
  · obtain ⟨cov⟩ := I6 hn hQ
    obtain ⟨N_ov, _, hNov⟩ := Iw n
    obtain ⟨C_pb, K_fwd, K_inv, M_ψ, hCpb1, hKfwd1, hKinv1, hMψ1, hcov_bd⟩ :=
      J0 cov
    obtain ⟨C_cau, hCcau_pos, hCcau⟩ := @hsolve lam Lam hlam
    have hlam_b : 0 < lam / cov.bndK ^ 2 :=
      div_pos hlam (sq_pos_of_pos (by linarith [cov.one_le_M_K]))
    have hle_b : lam / cov.bndK ^ 2 ≤ Lam * cov.bndJ ^ 2 := by
      have h1 : lam / cov.bndK ^ 2 ≤ lam := div_le_self hlam.le (by nlinarith [cov.one_le_M_K])
      have h2 : Lam ≤ Lam * cov.bndJ ^ 2 :=
        le_mul_of_one_le_right (hlam.le.trans hLam) (by nlinarith [cov.one_le_M_J])
      exact h1.trans (hLam.trans h2)
    obtain ⟨C_hs, hChs_pos, hChs⟩ := hhalf hlam_b hle_b
    let C_piece : ℝ := max C_cau (C_hs * ((1 + 2 * M_ψ) * K_inv))
    have hCpiece_pos : 0 < C_piece := lt_of_lt_of_le hCcau_pos (le_max_left _ _)
    let C_lead : ℝ :=
      (N_ov : ℝ) * (n : ℝ) ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ) * C_piece +
      (N_ov : ℝ) * (n : ℝ) ^ 4 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) *
        K_fwd * C_piece
    have hClead_nn : 0 ≤ C_lead := by positivity
    let r : ℝ := min cov.rMax (min (1 / (3 * Real.sqrt n + 1)) (1 / (16 * (C_lead + 1) ^ 2)))
    have hr : 0 < r := by
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hrm : 0 < cov.rMax := cov.r_max_pos
      positivity
    have hrr : r ≤ cov.rMax := min_le_left _ _
    have hr1 : 3 * r * Real.sqrt n ≤ 1 := by
      have h1 : r ≤ 1 / (3 * Real.sqrt n + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      calc 3 * r * Real.sqrt n ≤ 3 * (1 / (3 * Real.sqrt n + 1)) * Real.sqrt n := by gcongr
        _ = (3 * Real.sqrt n) / (3 * Real.sqrt n + 1) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hClead_r : C_lead * r ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      have h1 : r ≤ 1 / (16 * (C_lead + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have hpow : r ^ (1 / 2 : ℝ) ≤ (1 / (16 * (C_lead + 1) ^ 2)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hr.le h1 (by norm_num)
      rw [Mo hClead_nn] at hpow
      calc C_lead * r ^ (1 / 2 : ℝ) ≤ C_lead * (1 / (4 * (C_lead + 1))) :=
            mul_le_mul_of_nonneg_left hpow hClead_nn
        _ = (1 / 4) * (C_lead / (C_lead + 1)) := by field_simp
        _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = 1 / 4 := mul_one _
    obtain ⟨P_part⟩ := J1 hn hQ cov r hr hrr
    have hDB_nn : 0 ≤ Ae n r := C9 hr
    have hB_nn : 0 ≤ Ak n := by linarith [Bl n]
    let K_int_tau : ℝ :=
      (n : ℝ) ^ 2 * (2 * Ak n * (M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ)) +
          M_a0 * (1 + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) + M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)
    let K_int_sup : ℝ :=
      (n : ℝ) ^ 2 * (2 * M_a0) +
        (n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
        (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)
    let K_bdry_tau : ℝ :=
      (n : ℝ) ^ 2 * (2 * Ak n *
            ((n : ℝ) ^ 2 * (3 * K_fwd ^ 2 * M_a0 * (3 * Real.sqrt n) ^ (1 / 2 : ℝ))) +
          (n : ℝ) ^ 2 * (K_fwd ^ 2 * M_a0) *
            (K_fwd + 2 * Ak n * r⁻¹ ^ (1 / 2 : ℝ)) +
          (n : ℝ) ^ 2 * (9 * K_fwd ^ 2 * M_a0)) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) * C_pb
    let K_bdry_sup : ℝ :=
      (n : ℝ) ^ 4 * (18 * K_fwd ^ 2 * M_a0) +
        (n : ℝ) ^ 3 * M_a0 * (1 + 2 * max 1 (Ae n r)) * (72 * K_fwd ^ 2) +
        ((n : ℝ) ^ 2 * M_a0 * 24 * (6 * Ae n r + (1 + 3 * Ae n r)) +
          (M_b + M_c) * 24 * (1 + 2 * max 1 (Ae n r) + 3 * Ae n r)) * C_pb
    have hKit_nn : 0 ≤ K_int_tau := by positivity
    have hKis_nn : 0 ≤ K_int_sup := by positivity
    have hKbt_nn : 0 ≤ K_bdry_tau := by positivity
    have hKbs_nn : 0 ≤ K_bdry_sup := by positivity
    let C_tau : ℝ :=
      ((N_ov : ℝ) * K_int_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_int_sup +
        (N_ov : ℝ) * K_bdry_tau + (N_ov : ℝ) * (1 + 2 * r⁻¹ ^ (1 / 2 : ℝ)) * K_bdry_sup) *
        C_piece
    let τ_var : ℝ := min τ_max (1 / (256 * (C_tau + 1) ^ 4))
    have hCtau_nn : 0 ≤ C_tau := by positivity
    have hτ_var_pos : 0 < τ_var := lt_min hτ_max_pos (by positivity)
    have hτ_var_le : τ_var ≤ τ_max := min_le_left _ _
    let C_P : ℝ := ((P_part.intIdx.card : ℝ) + (P_part.bdryIdx.card : ℝ)) *
      (1200 * (1 + 3 * Ae n r) * C_pb * C_piece)
    have hCP_nn : 0 ≤ C_P := by positivity
    refine ⟨τ_var, hτ_var_pos, hτ_var_le, 2 * (C_P + 1), by positivity, ?_⟩
    intro a b c ha_bd hb_bd hc_bd ha_par τ hτ hτ_le f hf0
    have hτ_tmax : τ ≤ τ_max := hτ_le.trans hτ_var_le
    have hτ1 : τ ≤ 1 := hτ_tmax.trans hτ_max_le
    have hCtau_tau : C_tau * τ ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have h1 : τ ≤ 1 / (256 * (C_tau + 1) ^ 4) := hτ_le.trans (min_le_right _ _)
      have hpow : τ ^ (1 / 4 : ℝ) ≤ (1 / (256 * (C_tau + 1) ^ 4)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hτ.le h1 (by norm_num)
      rw [Mt hCtau_nn] at hpow
      calc C_tau * τ ^ (1 / 4 : ℝ) ≤ C_tau * (1 / (4 * (C_tau + 1))) :=
            mul_le_mul_of_nonneg_left hpow hCtau_nn
        _ = (1 / 4) * (C_tau / (C_tau + 1)) := by field_simp
        _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = 1 / 4 := mul_one _
    have hCau_sol : ∀ (A_j : Matrix (Fin n) (Fin n) ℝ),
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A_j.toQuadraticForm' ξ) →
      (∀ ξ : EuclideanSpace ℝ (Fin n), A_j.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      ∀ (g_glob : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        ∃ v_j : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ x, v_j (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (Av Am (fun i j => Aa.const (A_j i j)) 0 0)
            v_j = g_glob ∧
          ‖v_j‖ ≤ C_piece * ‖g_glob‖ := by
      intro A_j hAj_low hAj_up g_glob
      obtain ⟨v_j, hv0, hv_pde, hv_norm⟩ := hCcau hτ hτ1 A_j hAj_low hAj_up g_glob
      exact ⟨v_j, hv0, hv_pde, hv_norm.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    refine Oc hτ hτ_tmax a b c hCP_nn (fun g hg0 ↦
      M0 hQ hQ_ne cov N_ov (fun {r0} hr' J x y hxy ↦ hNov hr' J x y hxy)
        hτ_max_le hτ hτ_tmax hr hr1 P_part a b c ha_par hCpb1 hKfwd1 hKinv1 hMψ1
        (fun k hk {τ0} hτ' v ↦ ⟨_, _, (hcov_bd k hk).1 hτ' v⟩)
        (fun k hk ↦ (hcov_bd k hk).2) hMa0 hMc ha_bd
        hb_bd hc_bd hChs_pos hCpiece_pos
        (le_max_right _ _) hChs hCau_sol hKit_nn hKis_nn hKbt_nn hKbs_nn
        rfl rfl rfl rfl rfl rfl rfl hClead_r hCtau_tau g hg0) f hf0
  · have hQ_emp : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQ_ne
    refine ⟨τ_max, hτ_max_pos, le_rfl, 1, zero_lt_one, fun _ _ _ _ _ _ _ {τ} hτ _ f _ ↦ ⟨0, ?_, ?_, ?_, ?_⟩⟩
    · intro x; simp
    · intro x hx _; simp [hQ_emp] at hx
    · intro x hx _; simp [hQ_emp] at hx
    · simp
end Mx
end A2.PDE
end
end
end B1
section K8
open Set A2
open A2.Ah A2.Ac
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Cf
def Es {E F : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] (τ M : ℝ)
    (f : E × ℝ → F) : Prop :=
  ∀ z w, z.2 ∈ Icc 0 τ → w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
lemma Es.mono {E F : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] {τ M M' : ℝ}
    {f : E × ℝ → F} (h : Es τ M f) (hM : M ≤ M') : Es τ M' f := fun z w hz hw =>
  ⟨(h z w hz hw).1.trans hM, (h z w hz hw).2.trans (mul_le_mul_of_nonneg_right hM
    (Real.rpow_nonneg (add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)) _))⟩
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma P6 {τ : ℝ} (x y : E) (t s : Icc (0 : ℝ) τ) :
    dist (Af x t) (Af y s) = dist x y + |(t : ℝ) - s| ^ (1 / 2 : ℝ) := by
  rw [Subtype.dist_eq, Ah.dist_eq, Ax, Ax, Gh,
    Gh, Real.sqrt_eq_rpow]
lemma D6 {τ : ℝ} (hτ : 0 < τ)
    (f : Aa (1 / 2 : ℝ≥0) (Ar (E := E) 0 τ) F) :
    Es τ ‖f‖ (fun z : E × ℝ => A4 hτ.le f z.1 z.2) := by
  intro z w hz hw
  have e1 : A4 hτ.le f z.1 z.2 = f (Af z.1 ⟨z.2, hz⟩) :=
    Bn hτ.le f z.1 ⟨z.2, hz⟩
  have e2 : A4 hτ.le f w.1 w.2 = f (Af w.1 ⟨w.2, hw⟩) :=
    Bn hτ.le f w.1 ⟨w.2, hw⟩
  change ‖A4 hτ.le f z.1 z.2‖ ≤ ‖f‖ ∧
    ‖A4 hτ.le f z.1 z.2 - A4 hτ.le f w.1 w.2‖ ≤ _
  rw [e1, e2]
  refine ⟨Aa.norm_apply_le _ _, ?_⟩
  have h := f.Oa.dist_le (Af z.1 ⟨z.2, hz⟩) (Af w.1 ⟨w.2, hw⟩)
  rw [P6, dist_eq_norm, coe_nnnorm] at h
  simpa using h
lemma Bt {τ M : ℝ} (hτ : 0 < τ) {f : E × ℝ → F}
    (hf : Es τ M f) :
    ∃ g : Aa (1 / 2 : ℝ≥0) (Ar (E := E) 0 τ) F,
      (∀ x (t : Icc (0 : ℝ) τ), g (Af x t) = f (x, t)) ∧ ‖g‖ ≤ 2 * M := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf (0, 0) (0, 0) h0 h0).1
  let g₀ : Ar (E := E) 0 τ → F := fun p =>
    f ((p : Ah E).space, (p : Ah E).time)
  have hH : HolderWith M.toNNReal (1 / 2 : ℝ≥0) g₀ := by
    intro p q
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (hf ((p : Ah E).space, (p : Ah E).time)
      ((q : Ah E).space, (q : Ah E).time)
      (Lq.mp p.2) (Lq.mp q.2)).2
    rw [Subtype.dist_eq, Ah.dist_eq, Real.sqrt_eq_rpow, dist_eq_norm,
      Real.coe_toNNReal _ hM]
    simpa using h
  have hc : Continuous g₀ := hH.continuous (by norm_num)
  have hb : ∀ p, ‖g₀ p‖ ≤ M := fun p =>
    (hf ((p : Ah E).space, (p : Ah E).time)
      ((p : Ah E).space, (p : Ah E).time)
      (Lq.mp p.2) (Lq.mp p.2)).1
  let g₁ : Ar (E := E) 0 τ →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup g₀ hc M hb
  refine ⟨Aa.Au g₁ ⟨_, hH⟩, fun x t => ?_, ?_⟩
  · change f ((Af x t : Ah E).space, (Af x t : Ah E).time) = _
    rw [Ax, Gh]
  · have h := Aa.Ba
      (f := Aa.Au g₁ ⟨_, hH⟩) hM hb hH
    rw [Real.coe_toNNReal _ hM] at h
    linarith
lemma N7 {τ : ℝ} (hτ : 0 < τ)
    (w : Ac (1 / 2 : ℝ≥0) E F hτ) :
    ∃ (v θ : E × ℝ → F) (g : E × ℝ → E →L[ℝ] F) (h : E × ℝ → E →L[ℝ] E →L[ℝ] F),
      Es τ (24 * ‖w‖) v ∧ Es τ (24 * ‖w‖) g ∧ Es τ (24 * ‖w‖) h ∧
      Es τ (24 * ‖w‖) θ ∧
      (∀ x (t : Icc (0 : ℝ) τ), v (x, t) = w (Af x t) ∧
        θ (x, t) = An w (Af x t) ∧ g (x, t) = Ag w (Af x t) ∧
        h (x, t) = Ad w (Af x t)) ∧
      ∀ x, ∀ t ∈ Icc 0 τ, HasFDerivAt (fun y => v (y, t)) (g (x, t)) x ∧
        HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
        HasDerivWithinAt (fun s => v (x, s)) (θ (x, t)) (Icc 0 τ) t := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hn := norm_nonneg w
  have hv : (⇑(Ap hα w) : Ar (E := E) 0 τ → F) = ⇑w :=
    funext (Bk hα w)
  have hg : (⇑(Aj hα w) : Ar (E := E) 0 τ → E →L[ℝ] F) =
      ⇑(Ag w) := funext (A7 hα w)
  have b1 := (D6 hτ (Ap hα w)).mono (Lg hα w)
  have b2 := (D6 hτ (Aj hα w)).mono
    (I1 hα w)
  have b3 := (D6 hτ (Ad w)).mono
    (show ‖Ad w‖ ≤ 24 * ‖w‖ by linarith [Gv w])
  have b4 := (D6 hτ (An w)).mono
    (show ‖An w‖ ≤ 24 * ‖w‖ by linarith [Kq w])
  rw [hv] at b1
  rw [hg] at b2
  refine ⟨_, _, _, _, b1, b2, b3, b4, fun x t => ⟨?_, ?_, ?_, ?_⟩, fun x t ht => ⟨?_, ?_, ?_⟩⟩
  · exact Bn hτ.le _ x t
  · exact Bn hτ.le _ x t
  · exact Bn hτ.le _ x t
  · exact Bn hτ.le _ x t
  · simpa only [Bc, projIcc_of_mem hτ.le ht] using w.B2 ⟨t, ht⟩ x
  · simpa only [Bc, projIcc_of_mem hτ.le ht] using
      w.Bs ⟨t, ht⟩ x
  · simpa only [Bc, projIcc_of_mem hτ.le ht] using w.Cn x ⟨t, ht⟩
lemma Ln {τ M : ℝ} (hτ : 0 < τ) {v θ : E × ℝ → F}
    {g : E × ℝ → E →L[ℝ] F} {h : E × ℝ → E →L[ℝ] E →L[ℝ] F}
    (hv : Es τ M v) (hg : Es τ M g) (hh : Es τ M h) (hθ : Es τ M θ)
    (hd : ∀ x, ∀ t ∈ Icc 0 τ, HasFDerivAt (fun y => v (y, t)) (g (x, t)) x ∧
        HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
        HasDerivWithinAt (fun s => v (x, s)) (θ (x, t)) (Icc 0 τ) t) :
    ∃ w : Ac (1 / 2 : ℝ≥0) E F hτ,
      (∀ x (t : Icc (0 : ℝ) τ), w (Af x t) = v (x, t) ∧
        An w (Af x t) = θ (x, t) ∧ Ag w (Af x t) = g (x, t) ∧
        Ad w (Af x t) = h (x, t)) ∧ ‖w‖ ≤ 8 * M := by
  obtain ⟨v', hv', nv⟩ := Bt hτ hv
  obtain ⟨g', hg', ng⟩ := Bt hτ hg
  obtain ⟨h', hh', nh⟩ := Bt hτ hh
  obtain ⟨θ', hθ', nθ⟩ := Bt hτ hθ
  have hx : ∀ (t : Icc (0 : ℝ) τ) x, HasFDerivAt
      (fun y ↦ v'.toBoundedContinuousFunction (Af y t))
      (g'.toBoundedContinuousFunction (Af x t)) x := fun t x => by
    simpa only [Aa.toBoundedContinuousFunction_apply, hv', hg'] using (hd x t t.2).1
  have hxx : ∀ (t : Icc (0 : ℝ) τ) x, HasFDerivAt
      (fun y ↦ g'.toBoundedContinuousFunction (Af y t)) (h' (Af x t)) x := fun t x => by
    simpa only [Aa.toBoundedContinuousFunction_apply, hg', hh'] using (hd x t t.2).2.1
  have ht : ∀ x (t : Icc (0 : ℝ) τ), HasDerivWithinAt
      (A4 hτ.le v'.toBoundedContinuousFunction x) (θ' (Af x t)) (Icc 0 τ) t := by
    intro x t
    have H := (hd x t t.2).2.2
    rw [← hθ' x t] at H
    refine H.congr (fun s hs => ?_) ?_
    · rw [Bc]
      simp only [projIcc_of_mem hτ.le hs, Aa.toBoundedContinuousFunction_apply]
      exact hv' x ⟨s, hs⟩
    · rw [Bn, Aa.toBoundedContinuousFunction_apply]
      exact hv' x t
  refine ⟨Ac.mk (hab := hτ) _ _ h' θ' hx hxx ht,
    fun x t => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mk_apply, Aa.toBoundedContinuousFunction_apply]
    exact hv' x t
  · rw [H0]
    exact hθ' x t
  · rw [F0, Aa.toBoundedContinuousFunction_apply]
    exact hg' x t
  · rw [C1]
    exact hh' x t
  · rw [norm_eq, Ki, F0, C1, H0]
    linarith [v'.norm_toBoundedContinuousFunction_le, g'.norm_toBoundedContinuousFunction_le]
def Pa {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ (w θ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
    Es τ K w ∧ Es τ K g ∧ Es τ K h ∧ Es τ K θ ∧
      ∀ x, w (x, 0) = 0 ∧ ∀ t ∈ Icc 0 τ, (x ∈ frontier W → w (x, t) = 0) ∧
      HasFDerivAt (fun y => w (y, t)) (g (x, t)) x ∧
      HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
      HasDerivWithinAt (fun s => w (x, s)) (θ (x, t)) (Icc 0 τ) t ∧ (x ∈ closure W →
      θ (x, t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        h (x, t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * g (x, t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (x, t)) = f (x, t))
def Oi {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) (l L δ : ℝ)
    (𝒜 : (EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) :
    Prop :=
  ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, Es τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    Pa W q τ f (C * M)
def O7 {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) {τ : ℝ}
    (hτ : 0 < τ) (f' : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (K : ℝ) : Prop :=
  ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
    (∀ x, w (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
    (∀ x ∈ frontier W, ∀ t : Icc (0 : ℝ) τ, w (Af x t) = 0) ∧
    (∀ x ∈ closure W, ∀ t : Icc (0 : ℝ) τ,
      An w (Af x t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        Ad w (Af x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * Ag w (Af x t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (Af x t)) = f' (Af x t)) ∧
    ‖w‖ ≤ K
lemma Na {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {τ C₀ M : ℝ}
    (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (hf : Es τ M f)
    (hf0 : ∀ x ∈ frontier W, f (x, 0) = 0)
    (H : ∀ f' : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ x ∈ frontier W, f' (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
      O7 W q hτ f' (C₀ * ‖f'‖)) :
    Pa W q τ f (48 * C₀ * M) := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  obtain ⟨f', hf', nf⟩ := Bt hτ hf
  obtain ⟨w, hw0, hwl, hwP, nw⟩ := H f' (fun x hx => (hf' x ⟨0, h0⟩).trans (hf0 x hx))
  obtain ⟨v, θ, g, h, bv, bg, bh, bθ, hid, hd⟩ := N7 hτ w
  have hb : 24 * ‖w‖ ≤ 48 * C₀ * M := by
    have := mul_le_mul_of_nonneg_left nf hC₀
    linarith
  refine ⟨v, θ, g, h, bv.mono hb, bg.mono hb, bh.mono hb, bθ.mono hb, fun x =>
    ⟨((hid x ⟨0, h0⟩).1).trans (hw0 x), fun t ht =>
      ⟨fun hx => ((hid x ⟨t, ht⟩).1).trans (hwl x hx _),
        (hd x t ht).1, (hd x t ht).2.1, (hd x t ht).2.2, fun hx => ?_⟩⟩⟩
  have e1 : v (x, t) = w (Af x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).1
  have e2 : θ (x, t) = An w (Af x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.1
  have e3 : g (x, t) = Ag w (Af x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.2.1
  have e4 : h (x, t) = Ad w (Af x ⟨t, ht⟩) := (hid x ⟨t, ht⟩).2.2.2
  rw [e1, e2, e3, e4]
  exact (hwP x hx ⟨t, ht⟩).trans (hf' x ⟨t, ht⟩)
lemma J7 {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {τ C : ℝ}
    (hτ : 0 < τ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (H : ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) M, Es τ M f →
      (∀ x ∈ frontier W, f (x, 0) = 0) → Pa W q τ f (C * M))
    (f' : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (hf0 : ∀ x ∈ frontier W, f' (Af x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    O7 W q hτ f' (8 * C * ‖f'‖) := by
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr hτ.le
  obtain ⟨v, θ, g, h, bv, bg, bh, bθ, hd⟩ := H _ _ (D6 hτ f')
    (fun x hx => (Bn hτ.le f' x ⟨0, h0⟩).trans (hf0 x hx))
  obtain ⟨w, hid, nw⟩ := Ln hτ bv bg bh bθ
    (fun x t ht => ⟨((hd x).2 t ht).2.1, ((hd x).2 t ht).2.2.1, ((hd x).2 t ht).2.2.2.1⟩)
  refine ⟨w, fun x => ((hid x ⟨0, h0⟩).1).trans (hd x).1,
    fun x hx t => ((hid x t).1).trans (((hd x).2 t t.2).1 hx), fun x hx t => ?_,
    nw.trans (le_of_eq (by ring))⟩
  obtain ⟨e1, e2, e3, e4⟩ := hid x t
  rw [e1, e2, e3, e4, ((hd x).2 t t.2).2.2.2.2 hx]
  exact Bn hτ.le f' x t
lemma Lh {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    M.toQuadraticForm' ξ = ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j := by
  rw [Matrix.D0]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring
lemma Nb {n : ℕ} (A D : Fin n → Fin n → ℝ) (hD : ∀ i j, D i j = D j i) :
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
lemma Ke {n : ℕ} (hn : 0 < n)
    (H : ∀ l L, 0 < l → l ≤ L → Oi (univ : Set (EuclideanSpace ℝ (Fin n))) l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0))) :
    A2.PDE.Kj n (1 / 2 : ℝ≥0) (by norm_num) := by
  intro lam Lam hlam
  by_cases hle : lam ≤ Lam
  · obtain ⟨C, hC, H'⟩ := H lam Lam hlam hle
    refine ⟨8 * C, by positivity, fun {τ} hτ hτ1 A hlo hup f' => ?_⟩
    have hquad (ξ : EuclideanSpace ℝ (Fin n)) :
        ∑ i, ∑ j, (A i j + A j i) / 2 * ξ i * ξ j = A.toQuadraticForm' ξ := by
      rw [Lh]
      simp only [mul_assoc]
      exact Nb A (fun i j => ξ i * ξ j) (fun i j => mul_comm _ _)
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
    obtain ⟨w, hw0, -, hwP, nw⟩ := J7 hτ q HP f'
      (fun x hx => absurd hx (by simp))
    refine ⟨w, hw0, ?_, nw⟩
    apply Aa.ext
    intro p
    obtain ⟨x, t, rfl⟩ : ∃ x t, Af x t = p := ⟨_, _, Be p⟩
    have hsymm : ∀ u₁ u₂, Ad w (Af x t) u₁ u₂ =
        Ad w (Af x t) u₂ u₁ := fun u₁ u₂ => by
      simpa [w.Jj t x] using
        ((w.Md t).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u₁ u₂
    have h2 := Nb A (fun i j => Ad w (Af x t)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fun i j => hsymm _ _)
    have h3 : An w (Af x t) - (∑ i, ∑ j, (A i j + A j i) / 2 *
        Ad w (Af x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i : Fin n, (0 : ℝ) * Ag w (Af x t) (EuclideanSpace.single i 1) +
        0 * w (Af x t)) = f' (Af x t) := hwP x (by simp) t
    rw [h2] at h3
    rw [Bq, ← h3]
    simp [Aa.const_apply, Aa.zero_apply]
  · refine ⟨1, one_pos, fun {τ} hτ hτ1 A hlo hup f' => absurd ?_ hle⟩
    have h1 := hlo (EuclideanSpace.single ⟨0, hn⟩ 1)
    have h2 := hup (EuclideanSpace.single ⟨0, hn⟩ 1)
    simp only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] at h1 h2
    exact h1.trans h2
open A2.PDE
lemma Kk {n : ℕ} (k : Fin n) :
    closure {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = {y | 0 ≤ y k} ∧
    frontier {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = {y | y k = 0} := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have ho : IsOpenMap p := p.isOpenMap (fun r => ⟨EuclideanSpace.single k r, by simp [p]⟩)
  have e : {y : EuclideanSpace ℝ (Fin n) | 0 < y k} = p ⁻¹' Ioi 0 := by
    (first | ext y | ((first | apply Aa.ext | apply Ac.ext | apply CkHolderSpace.ext); intro y; try ext))
    simp [p]
  rw [e, ← ho.preimage_closure_eq_closure_preimage p.continuous,
    ← ho.preimage_frontier_eq_frontier_preimage p.continuous, closure_Ioi, frontier_Ioi]
  constructor <;> (ext y; simp [p])
lemma No {n : ℕ} (hn : 0 < n)
    (HH : ∀ l L, 0 < l → l ≤ L → ∀ k : Fin n, (k : ℕ) + 1 = n →
      Oi {y : EuclideanSpace ℝ (Fin n) | 0 < y k} l L 1
        (fun q => ∃ A, ∀ z, q z = (A, 0, 0)))
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_hs > 0, ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A9 lam Lam A →
      ∀ (f : Aa (1 / 2 : ℝ≥0) (Ar (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
        (∀ y, y (lastIdx hn) = 0 → f (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
        ∃ w : Ac (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
          (∀ y, w (Af y ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
          (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ, w (Af y t) = 0) ∧
          (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ,
            An w (Af y t) -
              ∑ i, ∑ j, A i j *
                Ad w (Af y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              f (Af y t)) ∧
          ‖w‖ ≤ C_hs * ‖f‖ := by
  obtain ⟨hcl, hfr⟩ := Kk (lastIdx hn)
  obtain ⟨C, hC, H⟩ := HH lam Lam hlam hLam (lastIdx hn) (by rw [K2]; omega)
  refine ⟨8 * C, by positivity, fun {τ} hτ hτ1 A hA f' hf'0 => ?_⟩
  let q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    fun _ => (A, 0, 0)
  have hq𝒜 : ∃ B, ∀ z, q z = (B, 0, 0) := ⟨A, fun _ => rfl⟩
  obtain ⟨-, -, hAs, hAb⟩ := Ck.mp hA
  have hell : ∀ x ∈ closure {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastIdx hn)},
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
          ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 :=
    fun x _ t _ => ⟨fun i j => (Matrix.IsSymm.apply hAs i j).symm, hAb⟩
  obtain ⟨w, hw0, hwl, hwP, nw⟩ := J7 hτ q (H q hq𝒜 hell τ hτ hτ1) f'
    (fun x hx => hf'0 x (by rw [hfr] at hx; exact hx))
  refine ⟨w, hw0, fun y hy t => hwl y (by rw [hfr]; exact hy) t, fun y hy t => ?_, nw⟩
  have h3 : An w (Af y t) - (∑ i, ∑ j, A i j *
      Ad w (Af y t) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      ∑ i : Fin n, (0 : ℝ) * Ag w (Af y t) (EuclideanSpace.single i 1) +
      0 * w (Af y t)) = f' (Af y t) := hwP y (by rw [hcl]; exact hy) t
  rw [← h3]
  simp
lemma Es.of_le {E F G : Type} [PseudoMetricSpace E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {τ K : ℝ} {q : E × ℝ → G} (h : Es τ K q) (φ : G → F)
    (hφ : ∀ a b, φ a - φ b = φ (a - b)) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Es τ K (fun z => φ (q z)) := fun z w hz hw =>
  ⟨(hn _).trans (h z w hz hw).1, by
    change ‖φ (q z) - φ (q w)‖ ≤ _
    rw [hφ]
    exact (hn _).trans (h z w hz hw).2⟩
lemma P7 {n : ℕ} (hn : 0 < n)
    (HF : ∀ l L, 0 < l → l ≤ L → Oi (univ : Set (EuclideanSpace ℝ (Fin n))) l L 1
      (fun q => ∃ A, ∀ z, q z = (A, 0, 0)))
    (_HH : ∀ l L, 0 < l → l ≤ L → ∀ k : Fin n, (k : ℕ) + 1 = n →
      Oi {y : EuclideanSpace ℝ (Fin n) | 0 < y k} l L 1
        (fun q => ∃ A, ∀ z, q z = (A, 0, 0)))
    (U : Set (OMA.S_mo_455308.Point n)) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hB : OMA.S_mo_455308.SmoothBoundary U) (l L K : ℝ) (hl : 0 < l) (hL : l ≤ L) :
    ∃ δ > 0, δ ≤ 1 ∧ Oi (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℝ (Fin n))) l L δ
      (fun q => Es 1 K q) := by
  have hQ : A8 (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℝ (Fin n))) :=
    In hU hUb hB
  have _hhalf := @No n hn _HH
  obtain ⟨δ, hδ, hδ1, C, hC, H⟩ := Ia hn
    (Ke hn HF) _hhalf hQ hl hL one_pos le_rfl
    (M_a0 := 2 * |K|) (M_b := n * (2 * |K|)) (M_c := 2 * |K|)
    (by positivity) (by positivity) (by positivity)
  refine ⟨δ, hδ, hδ1, 48 * C, by positivity, ?_⟩
  intro q hqB hell τ hτ hτδ f M hf hf0
  have hK : K ≤ |K| := le_abs_self K
  choose a ha na using fun i j => Bt one_pos
    (hqB.of_le (fun v => v.1 i j) (fun _ _ => rfl) (fun v =>
      (norm_le_pi_norm (v.1 i) j).trans ((norm_le_pi_norm v.1 i).trans (norm_fst_le v))))
  choose b hb nb using fun i => Bt one_pos
    (hqB.of_le (fun v => v.2.1 i) (fun _ _ => rfl) (fun v =>
      (norm_le_pi_norm v.2.1 i).trans ((norm_fst_le v.2).trans (norm_snd_le v))))
  obtain ⟨c, hc, nc⟩ := Bt one_pos
    (hqB.of_le (fun v => v.2.2) (fun _ _ => rfl) (fun v =>
      (norm_snd_le v.2).trans (norm_snd_le v)))
  have hbsum : ∑ i, ‖b i‖ ≤ n * (2 * |K|) := by
    calc ∑ i, ‖b i‖ ≤ ∑ _i : Fin n, 2 * |K| :=
          Finset.sum_le_sum fun i _ => (nb i).trans (by linarith)
      _ = n * (2 * |K|) := by simp
  have hE : ∀ x ∈ closure (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℝ (Fin n))),
      ∀ t : Icc (0 : ℝ) 1,
        A9 l L (Matrix.of fun i j => a i j (Af x t)) :=
    fun x hx t => Ck.mpr ⟨hl, hL,
      Matrix.IsSymm.ext fun i j => by
        simp only [Matrix.of_apply, ha]
        exact (hell x hx t t.2).1 j i,
      fun ξ => by
        simp only [Matrix.of_apply, ha]
        exact (hell x hx t t.2).2 ξ⟩
  refine Na hτ hC.le q f hf hf0 (fun f' hf'0 => ?_)
  obtain ⟨w, hw0, hwl, hwP, nw⟩ := H a b c (fun i j => (na i j).trans (by linarith)) hbsum
    (nc.trans (by linarith)) hE hτ hτδ f' hf'0
  refine ⟨w, hw0, hwl, fun x hx t => ?_, nw⟩
  have h := hwP x hx t
  simp only [ha, hb, hc] at h
  exact h
end OMA.Cf
end K8
section O8
open Set A2
open A2.Ah A2.Ac
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Cf
open OMA.S_mo_455308
lemma Q8 : OMA.R_mo_455308_R2_H1_R1.H3 := by
  intro n hn B hB G hG HF HH U hU hUb hBd l L K hl hL
  have hB' : ∀ {F : Type} [NormedAddCommGroup F] (τ M : ℝ)
      (f : EuclideanSpace ℝ (Fin n) × ℝ → F), B τ M f ↔ Es τ M f := fun τ M f => hB _ τ M f
  have hG' : ∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ Oi W l L δ 𝒜 := fun W l L δ 𝒜 =>
    (hG W l L δ 𝒜).trans (by simp only [hB']; exact Iff.rfl)
  obtain ⟨δ, hδ, hδ1, H⟩ := P7 hn
    (fun l L hl hL => (hG' _ _ _ _ _).mp (HF l L hl hL))
    (fun l L hl hL k hk => (hG' _ _ _ _ _).mp (HH l L hl hL k hk)) U hU hUb hBd l L K hl hL
  refine ⟨δ, hδ, hδ1, (hG' _ _ _ _ _).mpr ?_⟩
  simp only [hB']
  exact H
end OMA.Cf
end O8
end
theorem OMA.solution : OMA.R_mo_455308_R2_H1_R1.H3 := OMA.Cf.Q8
