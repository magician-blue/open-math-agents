import OMAReductions.R_mo_455308_R2

/-!
# Short-time Schauder existence: three model problems

Reduction of step `mo-455308.R2.H1` (short-time solvability of the Dirichlet problem in parabolic
Hölder classes, with whole-space jets). `main` extends the Hölder coefficients and the forcing to the
whole space, calls the domain solver on short slabs and translates the solution back.

* `H1`: the frozen heat inverse (constant coefficients on the whole space).
* `H2`: the half-space model problem with zero lateral data, given `H1`.
* `H3`: the parametrix on a smooth bounded domain with Hölder coefficients, given `H1` and `H2`.

Reference: Ladyzhenskaya, Solonnikov, Ural'tseva, Linear and Quasi-linear Equations of Parabolic
Type, Ch. IV §§4–7.
-/

-- Credit: @magician-blue
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/MetricSpace/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Basic.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Normed.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Two.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/SpaceTime/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/Interpolation.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Normed/Operator/Holder.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Holder/Bilinear.lean
-- Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/Parabolic/Holder/CompSpatial.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/SmoothDomain.lean
-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicContinuationProof/SlabExtension.lean

namespace OMA.R_mo_455308_R2_H1_R1

open OMA.S_mo_455308 Set

/-- Frozen heat inverse: constant coefficients on the whole space, times `τ ≤ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ B : ∀ {F : Type} [NormedAddCommGroup F], ℝ → ℝ → (EuclideanSpace ℝ (Fin n) × ℝ → F) → Prop,
  (∀ (F : Type) [NormedAddCommGroup F] τ M (f : _ → F), B τ M f ↔ ∀ z w, z.2 ∈ Icc 0 τ →
    w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) →
  ∀ G : Set (EuclideanSpace ℝ (Fin n)) → ℝ → ℝ → ℝ →
    ((EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) → Prop,
  (∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, B τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    ∃ (w θ : _ → ℝ) (g : _ → _ →L[ℝ] ℝ) (h : _ → _ →L[ℝ] _ →L[ℝ] ℝ), B τ (C * M) w ∧ B τ (C * M) g ∧ B τ (C * M) h ∧ B τ (C * M) θ ∧
      ∀ x, w (x, 0) = 0 ∧ ∀ t ∈ Icc 0 τ, (x ∈ frontier W → w (x, t) = 0) ∧
      HasFDerivAt (fun y => w (y, t)) (g (x, t)) x ∧
      HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
      HasDerivWithinAt (fun s => w (x, s)) (θ (x, t)) (Icc 0 τ) t ∧ (x ∈ closure W →
      θ (x, t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        h (x, t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * g (x, t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (x, t)) = f (x, t))) →
  ∀ l L, 0 < l → l ≤ L → G univ l L 1 fun q => ∃ A, ∀ z, q z = (A, 0, 0)

/-- Half-space model problem, given the frozen heat inverse. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ B : ∀ {F : Type} [NormedAddCommGroup F], ℝ → ℝ → (EuclideanSpace ℝ (Fin n) × ℝ → F) → Prop,
  (∀ (F : Type) [NormedAddCommGroup F] τ M (f : _ → F), B τ M f ↔ ∀ z w, z.2 ∈ Icc 0 τ →
    w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) →
  ∀ G : Set (EuclideanSpace ℝ (Fin n)) → ℝ → ℝ → ℝ →
    ((EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) → Prop,
  (∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, B τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    ∃ (w θ : _ → ℝ) (g : _ → _ →L[ℝ] ℝ) (h : _ → _ →L[ℝ] _ →L[ℝ] ℝ), B τ (C * M) w ∧ B τ (C * M) g ∧ B τ (C * M) h ∧ B τ (C * M) θ ∧
      ∀ x, w (x, 0) = 0 ∧ ∀ t ∈ Icc 0 τ, (x ∈ frontier W → w (x, t) = 0) ∧
      HasFDerivAt (fun y => w (y, t)) (g (x, t)) x ∧
      HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
      HasDerivWithinAt (fun s => w (x, s)) (θ (x, t)) (Icc 0 τ) t ∧ (x ∈ closure W →
      θ (x, t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        h (x, t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * g (x, t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (x, t)) = f (x, t))) →
  (∀ l L, 0 < l → l ≤ L → G univ l L 1 fun q => ∃ A, ∀ z, q z = (A, 0, 0)) →
  ∀ l L, 0 < l → l ≤ L → ∀ k : Fin n, k + 1 = n →
    G {y | 0 < y k} l L 1 fun q => ∃ A, ∀ z, q z = (A, 0, 0)

/-- Domain parametrix: variable Hölder coefficients on a smooth bounded domain, short time, given
the two constant-coefficient model problems. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ B : ∀ {F : Type} [NormedAddCommGroup F], ℝ → ℝ → (EuclideanSpace ℝ (Fin n) × ℝ → F) → Prop,
  (∀ (F : Type) [NormedAddCommGroup F] τ M (f : _ → F), B τ M f ↔ ∀ z w, z.2 ∈ Icc 0 τ →
    w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) →
  ∀ G : Set (EuclideanSpace ℝ (Fin n)) → ℝ → ℝ → ℝ →
    ((EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) → Prop,
  (∀ W l L δ 𝒜, G W l L δ 𝒜 ↔ ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, B τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    ∃ (w θ : _ → ℝ) (g : _ → _ →L[ℝ] ℝ) (h : _ → _ →L[ℝ] _ →L[ℝ] ℝ), B τ (C * M) w ∧ B τ (C * M) g ∧ B τ (C * M) h ∧ B τ (C * M) θ ∧
      ∀ x, w (x, 0) = 0 ∧ ∀ t ∈ Icc 0 τ, (x ∈ frontier W → w (x, t) = 0) ∧
      HasFDerivAt (fun y => w (y, t)) (g (x, t)) x ∧
      HasFDerivAt (fun y => g (y, t)) (h (x, t)) x ∧
      HasDerivWithinAt (fun s => w (x, s)) (θ (x, t)) (Icc 0 τ) t ∧ (x ∈ closure W →
      θ (x, t) - (∑ i, ∑ j, (q (x, t)).1 i j *
        h (x, t) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (q (x, t)).2.1 i * g (x, t) (EuclideanSpace.single i 1) +
        (q (x, t)).2.2 * w (x, t)) = f (x, t))) →
  (∀ l L, 0 < l → l ≤ L → G univ l L 1 fun q => ∃ A, ∀ z, q z = (A, 0, 0)) →
  (∀ l L, 0 < l → l ≤ L → ∀ k : Fin n, k + 1 = n →
    G {y | 0 < y k} l L 1 fun q => ∃ A, ∀ z, q z = (A, 0, 0)) →
  ∀ U : Set (Point n), IsOpen U → Bornology.IsBounded U → SmoothBoundary U →
  ∀ l L K, 0 < l → l ≤ L → ∃ δ > 0, δ ≤ 1 ∧ G (WithLp.ofLp ⁻¹' U) l L δ fun q => B 1 K q

end OMA.R_mo_455308_R2_H1_R1

noncomputable section

section ImportedMo455308Progress
open Set Filter
open scoped ContDiff Topology Matrix Pointwise
namespace OMA.Mo455308
open OMA.S_mo_455308
variable {n : ℕ}
private abbrev Slab (U : Set (Point n)) (a b : ℝ) := closure U ×ˢ Icc a b
private theorem euclidean_parabolic_bounds {S : Set (Point n × ℝ)} {A : Coefficients n}
    (hK : IsCompact S) (hpar : UniformlyParabolic A S)
    (hsym : ∀ i j, A.a i j = A.a j i) (hA : ∀ i j, ContinuousOn (A.a i j) S) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ z ∈ S,
      (Matrix.of fun i j => A.a i j z).IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A.a i j z * ξ i * ξ j ∧
        ∑ i, ∑ j, A.a i j z * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := by
  obtain ⟨θ, hθ, hθA⟩ := hpar
  choose M hM using fun i j => hK.exists_bound_of_continuousOn (hA i j)
  let C := ∑ i, ∑ j, |M i j|
  have hC (z : Point n × ℝ) (hz : z ∈ S) (i j : Fin n) : |A.a i j z| ≤ C := by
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
private noncomputable def parabolicModulus (p q : Point n × ℝ) : ℝ :=
  dist p.1 q.1 ^ (1 / 2 : ℝ) + dist p.2 q.2 ^ (1 / 4 : ℝ)
private def ParabolicHolderOn {E : Type*} [PseudoMetricSpace E]
    (U : Set (Point n)) (a b : ℝ) (f : Point n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Slab U a b, ∀ w ∈ Slab U a b,
    dist (f z) (f w) ≤ K * parabolicModulus z w
namespace ParabolicHolderOn
private theorem continuousOn {E : Type*} [PseudoMetricSpace E] {U : Set (Point n)} {a b : ℝ}
    {f : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) : ContinuousOn f (Slab U a b) := by
  obtain ⟨K, _, hK⟩ := hf
  intro z hz
  have hC : Continuous (fun w => K * parabolicModulus w z) := by
    unfold parabolicModulus
    exact continuous_const.mul
      (((continuous_fst.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)).add
       ((continuous_snd.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)))
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := z)) ε hε
  refine ⟨δ, hδ, fun w hw hd => (hK w hw z hz).trans_lt ?_⟩
  have hz0 : K * parabolicModulus z z = 0 := by
    simp [parabolicModulus]
  exact (le_abs_self _).trans_lt (by simpa only [hz0, Real.dist_eq, sub_zero] using h hd)
end ParabolicHolderOn
private structure ParabolicJet (n : ℕ) where
  value : ScalarField n
  gradient : Point n × ℝ → Point n →L[ℝ] ℝ
  hessian : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ
  time : ScalarField n
namespace ParabolicJet
variable {U : Set (Point n)} {a b c : ℝ}
private structure Regular (u : ParabolicJet n) (U : Set (Point n)) (a b : ℝ) : Prop where
  value_holder : ParabolicHolderOn U a b u.value
  gradient_holder : ParabolicHolderOn U a b u.gradient
  hessian_holder : ParabolicHolderOn U a b u.hessian
  time_holder : ParabolicHolderOn U a b u.time
  dx : ∀ z ∈ Slab U a b,
    HasFDerivWithinAt (fun x => u.value (x, z.2)) (u.gradient z) (closure U) z.1
  dxx : ∀ z ∈ Slab U a b,
    HasFDerivWithinAt (fun x => u.gradient (x, z.2)) (u.hessian z) (closure U) z.1
  dt : ∀ z ∈ Slab U a b,
    HasDerivWithinAt (fun t => u.value (z.1, t)) (u.time z) (Icc a b) z.2
end ParabolicJet
namespace ParabolicJet
variable {U : Set (Point n)} {a b : ℝ}
end ParabolicJet
section
open Function
open scoped NNReal
section
variable {E : Type*} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]
end
end
namespace SpatialContDiffOn
variable {S : Set (Point n)} {I : Set ℝ} {k : ℕ} {f g : ScalarField n}
end SpatialContDiffOn
namespace ParabolicJet
variable {U : Set (Point n)} {a b : ℝ} {u : ParabolicJet n}
variable {I : Set ℝ} {k : ℕ}
end ParabolicJet
section
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
end
section
open MeasureTheory
end
section
open Function ContinuousLinearMap
section SpatialSlices
variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
end SpatialSlices
section SpatialDerivatives
variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
end SpatialDerivatives
section SpatialJetPullback
open ContinuousLinearMap
end SpatialJetPullback
end
section SpacetimeDeformation
variable {n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
end SpacetimeDeformation
open ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace ContDiff Topology
noncomputable section Transposition
variable {V X : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
end Transposition
noncomputable section TimeTranslation
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end TimeTranslation
open MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section L2Translation
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
end L2Translation
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff
noncomputable section L2WeightedForm
variable {Z E : Type*} [MeasurableSpace Z] (μ : Measure Z)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end L2WeightedForm
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap Set TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section EnergyGraph
variable {n : ℕ}
end EnergyGraph
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal
noncomputable section EnergySolver
variable {n : ℕ}
end EnergySolver
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section EnergyWeakGradient
variable {n : ℕ}
end EnergyWeakGradient
end OMA.Mo455308
noncomputable section
namespace EulerLpConvergence
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end EulerLpConvergence
end
noncomputable section
namespace EulerLpConvergence
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)
end EulerLpConvergence
end
namespace OMA.Mo455308
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff ENNReal
noncomputable section L2TranslationDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
end L2TranslationDerivative
end OMA.Mo455308
namespace OMA.Mo455308
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
end OMA.Mo455308
namespace OMA.Mo455308
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ContDiff
end OMA.Mo455308
namespace OMA.Mo455308
open OMA.S_mo_455308 Matrix
open scoped InnerProductSpace Matrix
noncomputable section EnergyCoefficients
variable {n : ℕ}
end EnergyCoefficients
end OMA.Mo455308
namespace OMA.Mo455308
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section EnergyWeakPDE
variable {n : ℕ}
end EnergyWeakPDE
end OMA.Mo455308
namespace OMA.Mo455308
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology ENNReal Distributions
noncomputable section EnergySupport
variable {n : ℕ}
end EnergySupport
end OMA.Mo455308
namespace OMA.Mo455308
open Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section CausalTransposition
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
end CausalTransposition
end OMA.Mo455308
namespace OMA.Mo455308
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section EnergyPast
variable {n : ℕ}
end EnergyPast
end OMA.Mo455308
namespace OMA.Mo455308
open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions
noncomputable section EnergyCausal
variable {n : ℕ}
end EnergyCausal
end OMA.Mo455308
end ImportedMo455308Progress
section ImportedTaucetiAnalysisPdeParabolicSpacetimeBasic
section
noncomputable section
open Set Metric
open scoped NNReal
namespace TauCeti
private abbrev ParabolicTime : Type := Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)
private abbrev ParabolicSpaceTime (E : Type*) : Type _ := WithLp 1 (E × ParabolicTime)
namespace ParabolicSpaceTime
variable {E : Type*}
private def ofCoords (x : E) (t : ℝ) : ParabolicSpaceTime E :=
  WithLp.toLp 1 (x, Snowflaking.toSnowflaking t)
private def space (p : ParabolicSpaceTime E) : E := p.fst
private def time (p : ParabolicSpaceTime E) : ℝ := p.snd.ofSnowflaking
@[simp]
private theorem space_ofCoords (x : E) (t : ℝ) : (ofCoords x t).space = x := (rfl)
@[simp]
private theorem time_ofCoords (x : E) (t : ℝ) : (ofCoords x t).time = t := (rfl)
@[simp]
private theorem ofCoords_space_time (p : ParabolicSpaceTime E) : ofCoords p.space p.time = p := (rfl)
private def slab (a b : ℝ) : Set (ParabolicSpaceTime E) := time ⁻¹' Icc a b
@[simp]
private theorem mem_slab {a b : ℝ} {p : ParabolicSpaceTime E} : p ∈ slab a b ↔ p.time ∈ Icc a b :=
  Iff.rfl
private def slabMk {a b : ℝ} (x : E) (t : Icc a b) : slab (E := E) a b :=
  ⟨ofCoords x t, t.2⟩
@[simp]
private theorem space_slabMk {a b : ℝ} (x : E) (t : Icc a b) :
    (slabMk x t : ParabolicSpaceTime E).space = x :=
  (rfl)
@[simp]
private theorem time_slabMk {a b : ℝ} (x : E) (t : Icc a b) :
    (slabMk x t : ParabolicSpaceTime E).time = t :=
  (rfl)
private def slabTime {a b : ℝ} (p : slab (E := E) a b) : Icc a b :=
  ⟨(p : ParabolicSpaceTime E).time, p.2⟩
@[simp]
private theorem coe_slabTime {a b : ℝ} (p : slab (E := E) a b) :
    (slabTime p : ℝ) = (p : ParabolicSpaceTime E).time :=
  (rfl)
@[simp]
private theorem slabTime_slabMk {a b : ℝ} (x : E) (t : Icc a b) : slabTime (slabMk x t) = t :=
  (rfl)
@[simp]
private theorem slabMk_space_slabTime {a b : ℝ} (p : slab (E := E) a b) :
    slabMk (p : ParabolicSpaceTime E).space (slabTime p) = p :=
  (rfl)
@[simp]
private theorem inclusion_slabMk {a b a' b' : ℝ} (h : slab (E := E) a' b' ⊆ slab a b) (x : E)
    (t : Icc a' b') :
    inclusion h (slabMk x t) = slabMk x ⟨t, by simpa using h (slabMk x t).2⟩ :=
  (rfl)
private def slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    slab (E := E') a b :=
  slabMk (f (p : ParabolicSpaceTime E).space) (slabTime p)
@[simp]
private theorem slabSpaceMap_slabMk {E' : Type*} {a b : ℝ} (f : E → E') (x : E) (t : Icc a b) :
    slabSpaceMap f (slabMk x t) = slabMk (f x) t :=
  (rfl)
@[simp]
private theorem slabTime_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    slabTime (slabSpaceMap f p) = slabTime p :=
  (rfl)
@[simp]
private theorem space_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    (slabSpaceMap f p : ParabolicSpaceTime E').space = f (p : ParabolicSpaceTime E).space :=
  (rfl)
@[simp]
private theorem time_slabSpaceMap {E' : Type*} {a b : ℝ} (f : E → E') (p : slab (E := E) a b) :
    (slabSpaceMap f p : ParabolicSpaceTime E').time = (p : ParabolicSpaceTime E).time :=
  (rfl)
@[simp]
private theorem slabSpaceMap_id {a b : ℝ} : slabSpaceMap (a := a) (b := b) (id : E → E) = id :=
  (rfl)
@[simp]
private theorem slabSpaceMap_slabSpaceMap {E' E'' : Type*} {a b : ℝ} (f : E' → E'') (g : E → E')
    (p : slab (E := E) a b) : slabSpaceMap f (slabSpaceMap g p) = slabSpaceMap (f ∘ g) p :=
  (rfl)
section PseudoEMetricSpace
variable [PseudoEMetricSpace E]
private theorem edist_ofCoords (x y : E) (t s : ℝ) :
    edist (ofCoords x t) (ofCoords y s) = edist x y + edist t s ^ (1 / 2 : ℝ) := by
  rw [WithLp.prod_edist_eq_add (by simp)]
  simp [ofCoords, Snowflaking.edist_def]
private theorem edist_slabMk {a b : ℝ} (x y : E) (t s : Icc a b) :
    edist (slabMk x t) (slabMk y s) = edist x y + edist t s ^ (1 / 2 : ℝ) :=
  edist_ofCoords x y t s
private theorem edist_slabMk_same_space_rpow {a b : ℝ} (x : E) (t s : Icc a b) (α : ℝ≥0) :
    edist (slabMk x t) (slabMk x s) ^ (α : ℝ) = edist t s ^ ((α / 2 : ℝ≥0) : ℝ) := by
  rw [edist_slabMk, edist_self, zero_add, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring
private theorem lipschitzWith_slabSpaceMap {E' : Type*} [PseudoEMetricSpace E'] {a b : ℝ} {K : ℝ≥0}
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
private theorem dist_ofCoords (x y : E) (t s : ℝ) :
    dist (ofCoords x t) (ofCoords y s) = dist x y + √|t - s| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [ofCoords, Real.sqrt_eq_rpow, Real.dist_eq]
private theorem dist_eq (p q : ParabolicSpaceTime E) :
    dist p q = dist p.space q.space + √|p.time - q.time| := by
  simpa using dist_ofCoords p.space q.space p.time q.time
@[simp]
private theorem dist_ofCoords_ofCoords_same_time (x y : E) (t : ℝ) :
    dist (ofCoords x t) (ofCoords y t) = dist x y := by
  simp [dist_ofCoords]
@[simp]
private theorem dist_ofCoords_ofCoords_same_space (x : E) (t s : ℝ) :
    dist (ofCoords x t) (ofCoords x s) = √|t - s| := by
  simp [dist_ofCoords]
end PseudoMetricSpace
section TopologicalSpace
variable [TopologicalSpace E]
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
private lemma ENNReal.iInf_rpow_of_nonneg {ι : Sort*} [Nonempty ι] {r : ℝ} (hr : 0 ≤ r)
    (f : ι → ℝ≥0∞) : (⨅ i, f i) ^ r = ⨅ i, f i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · exact (ENNReal.orderIsoRpow r hr).map_iInf f
variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
  {C r : ℝ≥0} {f : X → Y} {s : Set X}
private theorem HolderOnWith.of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)
private theorem HolderOnWith.of_dist_lt_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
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
private theorem HolderOnWith.of_le_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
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
private theorem le_mul_edist_rpow_iff {X : Type*} [MetricSpace X] {r : ℝ≥0} {a C : ℝ≥0∞}
    {x y : X} (hxy : x ≠ y) :
    a ≤ C * edist x y ^ (r : ℝ) ↔ a / edist x y ^ (r : ℝ) ≤ C :=
  (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.2 hxy) (edist_ne_top x y)).ne'
    (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_ne_top x y))).symm
private theorem eHolderNorm_le_iff {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] {r : ℝ≥0}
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
private theorem edist_le_eHolderNorm_mul {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y] (r : ℝ≥0)
    (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eHolderNorm r f * edist x y ^ (r : ℝ) :=
  eHolderNorm_le_iff.1 le_rfl x y
private theorem MemHolder.eHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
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
private theorem MemHolder.nnHolderNorm_comp_le {X' X Z : Type*} [PseudoEMetricSpace X']
    [PseudoEMetricSpace X] [PseudoEMetricSpace Z] {α β : ℝ≥0} {f : X → Z} (hf : MemHolder α f)
    {g : X' → X} (hg : MemHolder β g) :
    nnHolderNorm (α * β) (f ∘ g) ≤ nnHolderNorm α f * nnHolderNorm β g ^ (α : ℝ) := by
  have hf' : (nnHolderNorm α f : ℝ≥0∞) = eHolderNorm α f :=
    ENNReal.coe_toNNReal hf.eHolderNorm_ne_top
  have hg' : (nnHolderNorm β g : ℝ≥0∞) = eHolderNorm β g :=
    ENNReal.coe_toNNReal hg.eHolderNorm_ne_top
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, hf', hg']
  exact coe_nnHolderNorm_le_eHolderNorm.trans (hf.eHolderNorm_comp_le hg)
private theorem nnHolderNorm_smul {X Y 𝕜 : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedRing 𝕜]
    [Module 𝕜 Y] [NormSMulClass 𝕜 Y] {r : ℝ≥0} (c : 𝕜) (f : X → Y) :
    nnHolderNorm r (c • f) = ‖c‖₊ * nnHolderNorm r f := by
  rw [nnHolderNorm, nnHolderNorm, eHolderNorm_smul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
namespace TauCeti
end TauCeti
end
end ImportedTaucetiTopologyMetricspaceHolder
section ImportedTaucetiAnalysisHolderInterpolation
section
open Set
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace HolderOnWith
private theorem norm_image_sub_sub_le_of_hasFDerivWithinAt {s : Set E} {g : E → F}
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
private theorem norm_apply_le_of_hasFDerivWithinAt {s : Set E} {g : E → F} {g' : E → E →L[ℝ] F}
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
private theorem norm_le_of_hasFDerivAt {g : E → F} {g' : E → E →L[ℝ] F} {H α : ℝ≥0}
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
private theorem holderOnWith_Icc_of_hasFDerivAt_of_hasDerivWithinAt {u : E → ℝ → F}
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
private def holderNorm (α : ℝ≥0) (f : X →ᵇ Y) : ℝ := ‖f‖ + nnHolderNorm α (f : X → Y)
private theorem holderNorm_def (α : ℝ≥0) (f : X →ᵇ Y) :
    holderNorm α f = ‖f‖ + nnHolderNorm α (f : X → Y) := by
  rfl
@[simp]
private theorem holderNorm_zero (α : ℝ≥0) : holderNorm α (0 : X →ᵇ Y) = 0 := by
  simp [holderNorm_def]
private theorem holderNorm_nonneg {α : ℝ≥0} (f : X →ᵇ Y) : 0 ≤ holderNorm α f :=
  add_nonneg (norm_nonneg f) NNReal.zero_le_coe
private theorem norm_le_holderNorm {α : ℝ≥0} (f : X →ᵇ Y) :
    ‖f‖ ≤ holderNorm α f :=
  le_add_of_nonneg_right NNReal.zero_le_coe
private theorem nnHolderNorm_le_holderNorm {α : ℝ≥0} (f : X →ᵇ Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ holderNorm α f :=
  le_add_of_nonneg_left (norm_nonneg f)
private theorem holderNorm_add_le {α : ℝ≥0} (f g : X →ᵇ Y)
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
private theorem holderNorm_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {α : ℝ≥0} (c : 𝕜) (f : X →ᵇ Y) :
    holderNorm α (c • f) = ‖c‖ * holderNorm α f := by
  have hsup : ‖c • f‖ = ‖c‖ * ‖f‖ := by
    simp only [BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.smul_apply, norm_smul,
      ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
  have hcoe : (⇑(c • f) : X → Y) = c • (f : X → Y) := rfl
  simp only [holderNorm_def, hsup, hcoe, nnHolderNorm_smul, NNReal.coe_mul,
    coe_nnnorm, mul_add]
variable (𝕜 : Type*) [SeminormedRing 𝕜] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y]
private def holderSubmodule (α : ℝ≥0) : Submodule 𝕜 (X →ᵇ Y) where
  carrier := {f | MemHolder α (f : X → Y)}
  zero_mem' := memHolder_zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => hf.smul
variable {𝕜}
@[simp]
private theorem mem_holderSubmodule_iff {α : ℝ≥0} (f : X →ᵇ Y) :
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
private structure HolderSpace where
  toHolderSubmodule : holderSubmodule (X := X) (Y := Y) ℝ α
namespace HolderSpace
variable {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private instance : CoeFun (HolderSpace α X Y) fun _ ↦ X → Y := ⟨fun f ↦ f.1.1⟩
private def toBoundedContinuousFunction (f : HolderSpace α X Y) : X →ᵇ Y := f.1.1
private def ofBoundedContinuousFunction (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y)) :
    HolderSpace α X Y :=
  ⟨⟨f, (mem_holderSubmodule_iff f).mpr hf⟩⟩
@[simp]
private theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : X →ᵇ Y)
    (hf : MemHolder α (f : X → Y)) :
    (ofBoundedContinuousFunction f hf).toBoundedContinuousFunction = f := (rfl)
@[simp]
private theorem toBoundedContinuousFunction_apply (f : HolderSpace α X Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := (rfl)
@[simp]
private theorem coe_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    (f.toBoundedContinuousFunction : X → Y) = f :=
  (rfl)
@[simp]
private theorem ofBoundedContinuousFunction_apply (f : X →ᵇ Y) (hf : MemHolder α (f : X → Y))
    (x : X) : ofBoundedContinuousFunction f hf x = f x := (rfl)
private theorem continuous (f : HolderSpace α X Y) : Continuous (f : X → Y) := by
  simpa using f.toBoundedContinuousFunction.continuous
private theorem memHolder (f : HolderSpace α X Y) :
    MemHolder α (f.toBoundedContinuousFunction : X → Y) :=
  (mem_holderSubmodule_iff f.toHolderSubmodule.1).mp f.toHolderSubmodule.2
@[simp]
private theorem ofBoundedContinuousFunction_toBoundedContinuousFunction (f : HolderSpace α X Y) :
    ofBoundedContinuousFunction f.toBoundedContinuousFunction f.memHolder = f :=
  (rfl)
private theorem ext {f g : HolderSpace α X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      congr 1
      apply Subtype.ext
      ext x
      exact h x
private instance : Zero (HolderSpace α X Y) := ⟨⟨0⟩⟩
private instance : Add (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
private instance : Neg (HolderSpace α X Y) := ⟨fun f ↦ ⟨-f.1⟩⟩
private instance : Sub (HolderSpace α X Y) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
private instance : SMul ℝ (HolderSpace α X Y) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
private instance : SMul ℕ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
private instance : SMul ℤ (HolderSpace α X Y) := ⟨fun n f ↦ ⟨n • f.1⟩⟩
@[simp] private theorem toBoundedContinuousFunction_zero :
    (0 : HolderSpace α X Y).toBoundedContinuousFunction = 0 := (rfl)
@[simp] private theorem toBoundedContinuousFunction_add (f g : HolderSpace α X Y) :
    (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction := (rfl)
@[simp] private theorem toBoundedContinuousFunction_neg (f : HolderSpace α X Y) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := (rfl)
@[simp] private theorem toBoundedContinuousFunction_sub (f g : HolderSpace α X Y) :
    (f - g).toBoundedContinuousFunction = f.toBoundedContinuousFunction -
      g.toBoundedContinuousFunction := (rfl)
@[simp] private theorem toBoundedContinuousFunction_smul (c : ℝ) (f : HolderSpace α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := (rfl)
@[simp] private theorem toBoundedContinuousFunction_nsmul (n : ℕ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp] private theorem toBoundedContinuousFunction_zsmul (n : ℤ) (f : HolderSpace α X Y) :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := (rfl)
@[simp]
private theorem zero_apply (x : X) : (0 : HolderSpace α X Y) x = 0 := (rfl)
@[simp]
private theorem add_apply (f g : HolderSpace α X Y) (x : X) : (f + g) x = f x + g x := (rfl)
@[simp]
private theorem sub_apply (f g : HolderSpace α X Y) (x : X) : (f - g) x = f x - g x := (rfl)
@[simp]
private theorem smul_apply (c : ℝ) (f : HolderSpace α X Y) (x : X) : (c • f) x = c • f x := (rfl)
@[simp]
private theorem neg_apply (f : HolderSpace α X Y) (x : X) : (-f) x = -f x := (rfl)
@[simp]
private theorem nsmul_apply (n : ℕ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)
@[simp]
private theorem zsmul_apply (n : ℤ) (f : HolderSpace α X Y) (x : X) : (n • f) x = n • f x := (rfl)
private theorem holderWith (f : HolderSpace α X Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) := by
  simpa only [coe_toBoundedContinuousFunction] using f.memHolder.holderWith
private theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : HolderSpace α X Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
private instance : AddCommGroup (HolderSpace α X Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_zero
    toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun f n ↦ toBoundedContinuousFunction_nsmul n f)
    (fun f n ↦ toBoundedContinuousFunction_zsmul n f)
private instance : Module ℝ (HolderSpace α X Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := toBoundedContinuousFunction_zero
       map_add' := toBoundedContinuousFunction_add } : HolderSpace α X Y →+ (X →ᵇ Y))
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul
private instance instNorm : Norm (HolderSpace α X Y) where
  norm f := holderNorm α f.toBoundedContinuousFunction
private theorem norm_eq_holderNorm (f : HolderSpace α X Y) :
    ‖f‖ = holderNorm α f.toBoundedContinuousFunction := (rfl)
private theorem norm_def (f : HolderSpace α X Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ +
      nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) := by
  rw [norm_eq_holderNorm, holderNorm_def]
private instance instNormedAddCommGroup : NormedAddCommGroup (HolderSpace α X Y) :=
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
private instance instNormedSpace : NormedSpace ℝ (HolderSpace α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul]
      exact (holderNorm_smul c f.toBoundedContinuousFunction).le }
private theorem norm_toBoundedContinuousFunction_le (f : HolderSpace α X Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  norm_le_holderNorm f.toBoundedContinuousFunction
private theorem norm_apply_le (f : HolderSpace α X Y) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  simpa using (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    f.norm_toBoundedContinuousFunction_le
private theorem norm_le_of_norm_le_of_holderWith {f : HolderSpace α X Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) (hK : HolderWith K α f) : ‖f‖ ≤ M + K := by
  rw [norm_def]
  gcongr
  · exact (BoundedContinuousFunction.norm_le hM0).mpr fun x ↦ by simpa using hM x
  · simpa using hK.nnholderNorm_le
private theorem nnHolderNorm_le (f : HolderSpace α X Y) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → Y) : ℝ) ≤ ‖f‖ :=
  nnHolderNorm_le_holderNorm f.toBoundedContinuousFunction
private theorem holderWith_nnnorm (f : HolderSpace α X Y) : HolderWith ‖f‖₊ α f :=
  f.holderWith.mono f.nnHolderNorm_le
private def const (c : Y) : HolderSpace α X Y :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) memHolder_const
@[simp]
private theorem toBoundedContinuousFunction_const (c : Y) :
    (const (α := α) (X := X) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const X c := (rfl)
@[simp]
private theorem const_apply (c : Y) (x : X) : const (α := α) c x = c := (rfl)
private theorem norm_const_le (c : Y) : ‖const (α := α) (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, toBoundedContinuousFunction_const]
  have h : nnHolderNorm α ((BoundedContinuousFunction.const X c) : X → Y) = 0 :=
    nnHolderNorm_const X α c
  rw [h, NNReal.coe_zero, add_zero]
  exact BoundedContinuousFunction.norm_const_le c
@[simp]
private theorem norm_const [Nonempty X] (c : Y) : ‖const (α := α) (X := X) c‖ = ‖c‖ := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ((const (α := α) c).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (const c).norm_toBoundedContinuousFunction_le
@[simp]
private theorem const_zero : const (α := α) (X := X) (0 : Y) = 0 :=
  HolderSpace.ext fun _ => rfl
@[simp]
private theorem const_add (c d : Y) :
    const (α := α) (X := X) (c + d) = const c + const d := by
  apply toBoundedContinuousFunction_injective
  ext x
  simp
@[simp]
private theorem const_smul (c : ℝ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  apply toBoundedContinuousFunction_injective
  ext x
  simp
section compLipschitz
variable {X' : Type*} [MetricSpace X'] {K : ℝ≥0}
private def compLipschitzL (g : X' → X) (hg : LipschitzWith K g) :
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
private theorem compLipschitzL_apply (hg : LipschitzWith K g) (f : HolderSpace α X Y) (x : X') :
    compLipschitzL g hg f x = f (g x) := (rfl)
@[simp]
private theorem compLipschitzL_id (hg : LipschitzWith K (id : X → X)) :
    compLipschitzL (α := α) (Y := Y) id hg = ContinuousLinearMap.id ℝ (HolderSpace α X Y) := by
  exact ContinuousLinearMap.ext fun _ => HolderSpace.ext fun _ => rfl
@[simp]
private theorem toBoundedContinuousFunction_compLipschitzL (hg : LipschitzWith K g)
    (f : HolderSpace α X Y) : (compLipschitzL g hg f).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction.compContinuous ⟨g, hg.continuous⟩ := (rfl)
private theorem norm_compLipschitzL_le (hg : LipschitzWith K g) :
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
private def spaceEHolderNorm [PseudoEMetricSpace E] (α : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ t : Icc a b, eHolderNorm α fun x => v (slabMk x t)
private def timeEHolderNorm (γ : ℝ≥0) (v : slab (E := E) a b → F) : ℝ≥0∞ :=
  ⨆ x : E, eHolderNorm γ fun t : Icc a b => v (slabMk x t)
private theorem spaceEHolderNorm_le_iff [MetricSpace E] {α : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    spaceEHolderNorm α v ≤ C ↔ ∀ (t : Icc a b) (x y : E),
      edist (v (slabMk x t)) (v (slabMk y t)) ≤ C * edist x y ^ (α : ℝ) := by
  simp only [spaceEHolderNorm, iSup_le_iff, eHolderNorm_le_iff]
private theorem timeEHolderNorm_le_iff {γ : ℝ≥0} {v : slab (E := E) a b → F} {C : ℝ≥0∞} :
    timeEHolderNorm γ v ≤ C ↔ ∀ (x : E) (t s : Icc a b),
      edist (v (slabMk x t)) (v (slabMk x s)) ≤ C * edist t s ^ (γ : ℝ) := by
  simp only [timeEHolderNorm, iSup_le_iff, eHolderNorm_le_iff]
variable [MetricSpace E]
private theorem spaceEHolderNorm_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    spaceEHolderNorm α v ≤ eHolderNorm α v := by
  refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
  simpa [edist_slabMk] using edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk y t)
private theorem timeEHolderNorm_div_two_le_eHolderNorm (α : ℝ≥0) (v : slab (E := E) a b → F) :
    timeEHolderNorm (α / 2) v ≤ eHolderNorm α v := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  rw [← edist_slabMk_same_space_rpow x t s]
  exact edist_le_eHolderNorm_mul α v (slabMk x t) (slabMk x s)
private theorem eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm (α : ℝ≥0)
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
private theorem timeEHolderNorm_le_timeEHolderNorm_add_spaceEHolderNorm (α : ℝ≥0)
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
private theorem timeEHolderNorm_le_eHolderNorm_add_eHolderNorm (α : ℝ≥0)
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
private def timeExtension (hab : a ≤ b) (f : slab (E := E) a b → F) (x : E) (t : ℝ) : F :=
  f (slabMk x (projIcc a b hab t))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem timeExtension_def (hab : a ≤ b) (f : slab (E := E) a b → F) (x : E) :
    timeExtension hab f x = fun t ↦ f (slabMk x (projIcc a b hab t)) := (rfl)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp]
private theorem timeExtension_add (hab : a ≤ b) (f g : slab (E := E) a b → F) :
    timeExtension hab (f + g) = timeExtension hab f + timeExtension hab g := by
  funext x t
  simp only [timeExtension_def, Pi.add_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
private theorem timeExtension_smul (hab : a ≤ b) (c : ℝ) (f : slab (E := E) a b → F) :
    timeExtension hab (c • f) = c • timeExtension hab f := by
  funext x t
  simp only [timeExtension_def, Pi.smul_apply]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
@[simp]
private theorem timeExtension_of_mem (hab : a ≤ b) (f : slab (E := E) a b → F)
    (x : E) (t : Icc a b) : timeExtension hab f x t = f (slabMk x t) := by
  simp [timeExtension, projIcc_of_mem hab t.2]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem timeExtension_space_slabTime (hab : a ≤ b) (f : slab (E := E) a b → F) :
    (fun p : slab (E := E) a b ↦
      timeExtension hab f (p : ParabolicSpaceTime E).space (slabTime p)) = f :=
  funext fun p ↦ by rw [timeExtension_of_mem, slabMk_space_slabTime]
variable (α E F) in
private def _root_.TauCeti.ParabolicC2HolderSpace (hab : a < b) : Type _ :=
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
private instance : NormedAddCommGroup (ParabolicC2HolderSpace α E F hab) := by
  unfold ParabolicC2HolderSpace
  infer_instance
private instance : NormedSpace ℝ (ParabolicC2HolderSpace α E F hab) := by
  unfold ParabolicC2HolderSpace
  infer_instance
private def toJetL : ParabolicC2HolderSpace α E F hab →L[ℝ] Jet α E F a b :=
  (by unfold ParabolicC2HolderSpace; exact Submodule.subtypeL _)
private def valueL : ParabolicC2HolderSpace α E F hab →L[ℝ] (slab (E := E) a b →ᵇ F) :=
  valueJetL.comp toJetL
private def spatialFDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    (slab (E := E) a b →ᵇ (E →L[ℝ] F)) := spatialJetL.comp toJetL
private def spatialSecondFDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) := secondJetL.comp toJetL
private def timeDerivL : ParabolicC2HolderSpace α E F hab →L[ℝ]
    HolderSpace α (slab (E := E) a b) F := timeJetL.comp toJetL
private instance : CoeFun (ParabolicC2HolderSpace α E F hab) fun _ ↦ slab (E := E) a b → F :=
  ⟨fun f ↦ valueL f⟩
@[simp]
private theorem valueL_apply (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    valueL f p = f p := (rfl)
private theorem add_apply (f g : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (f + g) p = f p + g p := by
  simpa only [valueL_apply, BoundedContinuousFunction.add_apply] using
    congrArg (fun g : slab (E := E) a b →ᵇ F ↦ g p) (valueL.map_add f g)
private theorem smul_apply (c : ℝ) (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (c • f) p = c • f p := by
  simpa only [valueL_apply, BoundedContinuousFunction.smul_apply] using
    congrArg (fun g : slab (E := E) a b →ᵇ F ↦ g p) (valueL.map_smul c f)
private theorem hasSpatialFDerivAt (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ f (slabMk y t)) (spatialFDerivL f (slabMk x t)) x := f.2.1 t x
private theorem hasSpatialSecondFDerivAt (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) : HasFDerivAt (fun y ↦ spatialFDerivL f (slabMk y t))
      (spatialSecondFDerivL f (slabMk x t)) x := f.2.2.1 t x
private theorem hasTimeDerivWithinAt (f : ParabolicC2HolderSpace α E F hab) (x : E) (t : Icc a b) :
    HasDerivWithinAt (timeExtension hab.le f x) (timeDerivL f (slabMk x t)) (Icc a b) t :=
  f.2.2.2 x t
@[simp]
private theorem fderiv_eq (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fun y ↦ f (slabMk y t)) x = spatialFDerivL f (slabMk x t) :=
  (f.hasSpatialFDerivAt t x).fderiv
@[simp]
private theorem fderiv_spatialFDeriv_eq (f : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (x : E) : fderiv ℝ (fun y ↦ spatialFDerivL f (slabMk y t)) x =
      spatialSecondFDerivL f (slabMk x t) := (f.hasSpatialSecondFDerivAt t x).fderiv
@[simp]
private theorem fderiv_fderiv_eq (f : ParabolicC2HolderSpace α E F hab) (t : Icc a b) (x : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ f (slabMk y t)) x = spatialSecondFDerivL f (slabMk x t) := by
  have hx : fderiv ℝ (fun y ↦ f (slabMk y t)) =
      fun y ↦ spatialFDerivL f (slabMk y t) := funext (f.fderiv_eq t)
  rw [hx, f.fderiv_spatialFDeriv_eq]
@[simp]
private theorem derivWithin_eq (f : ParabolicC2HolderSpace α E F hab) (x : E) (t : Icc a b) :
    derivWithin (timeExtension hab.le f x) (Icc a b) t = timeDerivL f (slabMk x t) :=
  (f.hasTimeDerivWithinAt x t).derivWithin (uniqueDiffOn_Icc hab t t.2)
section Locality
variable {f g : ParabolicC2HolderSpace α E F hab} {U : Set (slab (E := E) a b)}
end Locality
private def mk (u : slab (E := E) a b →ᵇ F) (ux : slab (E := E) a b →ᵇ (E →L[ℝ] F))
    (uxx : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F))
    (ut : HolderSpace α (slab (E := E) a b) F)
    (hx : ∀ t x, HasFDerivAt (fun y ↦ u (slabMk y t)) (ux (slabMk x t)) x)
    (hxx : ∀ t x, HasFDerivAt (fun y ↦ ux (slabMk y t)) (uxx (slabMk x t)) x)
    (ht : ∀ x (t : Icc a b), HasDerivWithinAt (timeExtension hab.le u x)
      (ut (slabMk x t)) (Icc a b) t) : ParabolicC2HolderSpace α E F hab :=
  ⟨WithLp.toLp 1 (WithLp.toLp 1 (u, ux), WithLp.toLp 1 (uxx, ut)), hx, hxx, ht⟩
@[simp]
private theorem valueL_mk (u ux uxx ut hx hxx ht) :
    valueL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = u := (rfl)
private theorem mk_apply (u ux uxx ut hx hxx ht) (p : slab (E := E) a b) :
    mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht p = u p := by
  rw [← valueL_apply, valueL_mk]
@[simp]
private theorem spatialFDerivL_mk (u ux uxx ut hx hxx ht) :
    spatialFDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ux :=
  (rfl)
@[simp]
private theorem spatialSecondFDerivL_mk (u ux uxx ut hx hxx ht) :
    spatialSecondFDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) =
      uxx := (rfl)
@[simp]
private theorem timeDerivL_mk (u ux uxx ut hx hxx ht) :
    timeDerivL (mk (α := α) (E := E) (F := F) (hab := hab) u ux uxx ut hx hxx ht) = ut := (rfl)
private theorem ext {f g : ParabolicC2HolderSpace α E F hab} (h : ∀ p, f p = g p) : f = g := by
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
private theorem norm_eq (f : ParabolicC2HolderSpace α E F hab) :
    ‖f‖ = ‖valueL f‖ + ‖spatialFDerivL f‖ +
      (‖spatialSecondFDerivL f‖ + ‖timeDerivL f‖) := by
  rw [← norm_toJet f]
  simp only [WithLp.prod_norm_eq_add (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by norm_num),
    Real.rpow_one, ENNReal.toReal_one, one_div_one]
  rfl
private theorem norm_def (f : ParabolicC2HolderSpace α E F hab) :
    ‖f‖ = ‖valueL f‖ + ‖spatialFDerivL f‖ +
      (‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _)) +
      (‖(timeDerivL f).toBoundedContinuousFunction‖ +
        nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)) := by
  rw [norm_eq, HolderSpace.norm_def, HolderSpace.norm_def]
  ring
private theorem norm_valueL_le (f : ParabolicC2HolderSpace α E F hab) : ‖valueL f‖ ≤ ‖f‖ := by
  rw [norm_eq]
  linarith [norm_nonneg (spatialFDerivL f), norm_nonneg (spatialSecondFDerivL f),
    norm_nonneg (timeDerivL f)]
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
private theorem timeEHolderNorm_le_of_timeEHolderNorm_le [PseudoMetricSpace F]
    {v : slab (E := E) a b → F} {β γ K D δ : ℝ≥0} (h : timeEHolderNorm β v ≤ K)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hγ : γ ≤ β) (hδ : 0 < δ) :
    timeEHolderNorm γ v ≤ ↑(K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) := by
  refine timeEHolderNorm_le_iff.2 fun x => ?_
  have hx : HolderOnWith K β (fun t => v (slabMk x t)) univ :=
    fun t _ s _ => timeEHolderNorm_le_iff.1 h x t s
  exact fun t s => HolderOnWith.of_le_of_dist_le (fun _ ht _ hs _ => hx.dist_le ht hs)
    (fun _ _ _ _ => hD _ _) hγ hδ t (mem_univ t) s (mem_univ s)
private theorem eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le [MetricSpace E]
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
private theorem timeEHolderNorm_one_le_of_hasDerivWithinAt {w wₜ : E → ℝ → F} {C : ℝ≥0}
    (hw : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (w y) (wₜ y t) (Icc a b) t)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖wₜ y t‖ ≤ C) :
    timeEHolderNorm 1
        (fun p : slab (E := E) a b => w (p : ParabolicSpaceTime E).space (slabTime p)) ≤ C := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  have hlip := ((convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hw x)
    fun t ht => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hC x t ht).to_restrict
  simpa only [space_slabMk, slabTime_slabMk, Set.domRestrict_apply] using holderWith_one.2 hlip t s
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem spaceEHolderNorm_one_le_of_hasFDerivAt {w : E → ℝ → F} {w' : E → ℝ → E →L[ℝ] F}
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
private theorem eHolderNorm_add_eHolderNorm_le {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hα : α ≤ 1) (hε : 0 < ε)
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
private theorem norm_spatialFDerivL_le (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) :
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
private theorem memHolder_valueL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    MemHolder α (valueL f : slab (E := E) a b → F) := by
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_self_add.trans h).trans_lt ENNReal.coe_lt_top)
private theorem memHolder_spatialFDerivL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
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
private def valueHolderL (hα : α ≤ 1) :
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
private def spatialFDerivHolderL (hα : α ≤ 1) :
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
private theorem toBoundedContinuousFunction_valueHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (valueHolderL hα f).toBoundedContinuousFunction = valueL f := by
  simp [valueHolderL]
@[simp]
private theorem valueHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : valueHolderL hα f p = f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply, toBoundedContinuousFunction_valueHolderL,
    valueL_apply]
@[simp]
private theorem toBoundedContinuousFunction_spatialFDerivHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (spatialFDerivHolderL hα f).toBoundedContinuousFunction = spatialFDerivL f := by
  simp [spatialFDerivHolderL]
@[simp]
private theorem spatialFDerivHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : spatialFDerivHolderL hα f p = spatialFDerivL f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_spatialFDerivHolderL]
end ParabolicC2HolderSpace
end TauCeti
end
end
end ImportedTaucetiAnalysisPdeParabolicHolderInterpolation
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
private theorem holderOnWith_comp₂ (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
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
private theorem holderWith_comp₂ (B : E →SL[σ₁₃] F →SL[σ₂₃] G)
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
private def compHolder₂ (B : E →L[ℝ] F →L[ℝ] G) :
    HolderSpace α X E →L[ℝ] HolderSpace α X F →L[ℝ] HolderSpace α X G :=
  (holderBilinearLinear B).mkContinuous₂ ‖B‖ (norm_holderBilinear_le B)
@[simp]
private theorem compHolder₂_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : HolderSpace α X E) (g : HolderSpace α X F) (x : X) :
    B.compHolder₂ f g x = B (f x) (g x) := by
  simp [compHolder₂, holderBilinearLinear, holderBilinear_apply]
private theorem norm_compHolder₂_le (B : E →L[ℝ] F →L[ℝ] G) :
    ‖B.compHolder₂ (α := α) (X := X)‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _
private theorem norm_compHolder₂_apply_le (B : E →L[ℝ] F →L[ℝ] G) (f : HolderSpace α X E)
    (g : HolderSpace α X F) : ‖B.compHolder₂ f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
  (B.compHolder₂.le_opNorm₂ f g).trans (by gcongr; exact B.norm_compHolder₂_le)
private theorem norm_id_compHolder₂_apply_le (f : HolderSpace α X (F →L[ℝ] G)) (g : HolderSpace α X F) :
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] G)).compHolder₂ f g‖ ≤ ‖f‖ * ‖g‖ :=
  (norm_compHolder₂_apply_le _ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg f) ContinuousLinearMap.norm_id_le) (norm_nonneg g))
@[simp]
private theorem norm_compHolder₂ [Nonempty X] (B : E →L[ℝ] F →L[ℝ] G) :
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
private theorem compHolder₂_flip (B : E →L[ℝ] F →L[ℝ] G) :
    B.flip.compHolder₂ (α := α) (X := X) = B.compHolder₂.flip := by
  ext f g : 2
  apply HolderSpace.ext
  intro x
  simp
@[simp]
private theorem compHolder₂_const (B : E →L[ℝ] F →L[ℝ] G) (e : E) (f : F) :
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
private def compSpatialL (e : E →L[ℝ] E') :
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
private theorem compSpatialL_apply (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) : compSpatialL α F hab e u p = u (slabSpaceMap e p) := by
  rw [compSpatialL_eq_compSpatial, compSpatial_apply]
@[simp]
private theorem spatialFDerivL_compSpatialL (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) :
    spatialFDerivL (compSpatialL α F hab e u) p = (spatialFDerivL u (slabSpaceMap e p)).comp e := by
  rw [compSpatialL_eq_compSpatial, compSpatial, spatialFDerivL_mk]
  simp
@[simp]
private theorem spatialSecondFDerivL_compSpatialL (e : E →L[ℝ] E')
    (u : ParabolicC2HolderSpace α E' F hab) (p : slab (E := E) a b) :
    spatialSecondFDerivL (compSpatialL α F hab e u) p =
      (spatialSecondFDerivL u (slabSpaceMap e p)).bilinearComp e e := by
  rw [compSpatialL_eq_compSpatial, compSpatial, spatialSecondFDerivL_mk]
  ext v w
  simp
@[simp]
private theorem timeDerivL_compSpatialL (e : E →L[ℝ] E') (u : ParabolicC2HolderSpace α E' F hab)
    (p : slab (E := E) a b) :
    timeDerivL (compSpatialL α F hab e u) p = timeDerivL u (slabSpaceMap e p) := by
  rw [compSpatialL_eq_compSpatial, compSpatial, timeDerivL_mk, HolderSpace.compLipschitzL_apply]
@[simp]
private theorem compSpatialL_id (u : ParabolicC2HolderSpace α E F hab) :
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
private def IsUniformlyParabolicMatrix (lam₀ Lam₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2
private theorem isUniformlyParabolicMatrix_iff {lam₀ Lam₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyParabolicMatrix lam₀ Lam₀ A ↔
      0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ A.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  rw [IsUniformlyParabolicMatrix]
end MatrixPartialAndParabolicity
section ParabolicHolderAndCompatibility
variable {n : ℕ}
end ParabolicHolderAndCompatibility
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularitySmoothdomain
section ImportedMo455308Taucetiadapter
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal
namespace OMA.Mo455308
open OMA.S_mo_455308
variable {n : ℕ} {a b : ℝ}
private theorem parabolicHolderOn_timeExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a ≤ b) (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := Point n) a b) E)
    (U : Set (Point n)) :
    ParabolicHolderOn U a b (fun z => timeExtension hab f z.1 z.2) := by
  refine ⟨‖f‖, norm_nonneg _, ?_⟩
  intro z hz w hw
  have hz' : z.2 ∈ Icc a b := hz.2
  have hw' : w.2 ∈ Icc a b := hw.2
  simp only [timeExtension_of_mem hab f z.1 ⟨z.2, hz'⟩, timeExtension_of_mem hab f w.1 ⟨w.2, hw'⟩]
  have hd := f.holderWith_nnnorm.dist_le (slabMk z.1 ⟨z.2, hz'⟩) (slabMk w.1 ⟨w.2, hw'⟩)
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
  have hdist : dist (slabMk z.1 ⟨z.2, hz'⟩) (slabMk w.1 ⟨w.2, hw'⟩) =
      dist z.1 w.1 + dist z.2 w.2 ^ (1 / 2 : ℝ) := by
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
    simp [Real.dist_eq, Real.sqrt_eq_rpow]
  change dist (slabMk z.1 ⟨z.2, hz'⟩) (slabMk w.1 ⟨w.2, hw'⟩) ^ (↑(1 / 2 : ℝ≥0) : ℝ) ≤
    dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ)
  rw [hdist, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  calc
    _ ≤ dist z.1 w.1 ^ (1 / 2 : ℝ) + (dist z.2 w.2 ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_add_le_add_rpow dist_nonneg (Real.rpow_nonneg dist_nonneg _) (by norm_num) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul dist_nonneg]; norm_num
private noncomputable def ParabolicJet.ofTauCeti (hab : a < b)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (Point n) ℝ hab) : ParabolicJet n where
  value z := timeExtension hab.le u z.1 z.2
  gradient z := timeExtension hab.le (spatialFDerivL u) z.1 z.2
  hessian z := timeExtension hab.le (spatialSecondFDerivL u) z.1 z.2
  time z := timeExtension hab.le (timeDerivL u) z.1 z.2
private theorem ParabolicJet.regular_ofTauCeti (hab : a < b)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (Point n) ℝ hab) (U : Set (Point n)) :
    (ofTauCeti hab u).Regular U a b := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hvalue : (fun z => timeExtension hab.le (valueHolderL hα u) z.1 z.2) =
      (ofTauCeti hab u).value := by
    funext z
    simp [ofTauCeti, timeExtension_def, valueHolderL_apply]
  have hgrad : (fun z => timeExtension hab.le (spatialFDerivHolderL hα u) z.1 z.2) =
      (ofTauCeti hab u).gradient := by
    funext z
    simp [ofTauCeti, timeExtension_def, spatialFDerivHolderL_apply]
  refine ⟨hvalue ▸ parabolicHolderOn_timeExtension hab.le (valueHolderL hα u) U,
    hgrad ▸ parabolicHolderOn_timeExtension hab.le (spatialFDerivHolderL hα u) U,
    parabolicHolderOn_timeExtension (E := Point n →L[ℝ] (Point n →L[ℝ] ℝ))
      hab.le (spatialSecondFDerivL u) U,
    parabolicHolderOn_timeExtension hab.le (timeDerivL u) U, ?_, ?_, ?_⟩
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasFDerivWithinAt (fun x => timeExtension hab.le u x t)
      (timeExtension hab.le (spatialFDerivL u) z.1 t) (closure U) z.1
    simp only [timeExtension_of_mem]
    exact (u.hasSpatialFDerivAt t z.1).hasFDerivWithinAt
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasFDerivWithinAt (fun x => timeExtension hab.le (spatialFDerivL u) x t)
      (timeExtension hab.le (spatialSecondFDerivL u) z.1 t) (closure U) z.1
    simp only [timeExtension_of_mem]
    exact (u.hasSpatialSecondFDerivAt t z.1).hasFDerivWithinAt
  · intro z hz
    let t : Icc a b := ⟨z.2, hz.2⟩
    change HasDerivWithinAt (timeExtension hab.le u z.1)
      (timeExtension hab.le (timeDerivL u) z.1 t) (Icc a b) t
    rw [timeExtension_of_mem]
    exact u.hasTimeDerivWithinAt z.1 t
end OMA.Mo455308
end ImportedMo455308Taucetiadapter
section ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofSlabextension
section
noncomputable section
namespace TauCeti.PDE
open Filter Function Metric Set Topology Finset ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction
variable {n : ℕ}
private theorem pcHolderWith_of_norm_sub_le_rpow {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} {f : X → Y} {C : ℝ≥0}
    (h : ∀ a b, ‖f a - f b‖ ≤ (C : ℝ) * dist a b ^ (α : ℝ)) : HolderWith C α f := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h a b)
section SlabRestrictionAndExtension
private abbrev QSlab (Q : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Type :=
  {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ // p.1.space ∈ closure Q}
private lemma abs_min_sub_min_le (M x y : ℝ) : |min M x - min M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [min_eq_right hx, min_eq_right hy]
private lemma abs_max_sub_max_le (M x y : ℝ) : |max M x - max M y| ≤ |x - y| := by
  rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hx, max_eq_right hy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · simp [max_eq_left hx, max_eq_left hy]
private lemma abs_clamp_sub_le (M x y : ℝ) :
    |max (-M) (min M x) - max (-M) (min M y)| ≤ |x - y| :=
  (abs_max_sub_max_le (-M) (min M x) (min M y)).trans (abs_min_sub_min_le M x y)
private def mcshaneQSlabFun {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} (h : HolderSpace α (QSlab Q τ) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) : ℝ :=
  let M : ℝ := ‖h.toBoundedContinuousFunction‖
  let K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  max (-M) (min M (⨅ q : QSlab Q τ, h q + K * dist p q.1 ^ (α : ℝ)))
private lemma mcshaneQSlab_bddBelow {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    BddBelow (Set.range fun q : QSlab Q τ ↦
      h q + (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ) *
        dist p q.1 ^ (α : ℝ)) := by
  refine ⟨-‖h.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq : |h q| ≤ ‖h.toBoundedContinuousFunction‖ := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm q
  have h1 := (abs_le.mp hq).1
  have h2 : 0 ≤ (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ) *
      dist p q.1 ^ (α : ℝ) := by positivity
  linarith
private lemma mcshaneQSlabFun_eq_of_mem {α : ℝ≥0} (hα₀ : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    mcshaneQSlabFun h p = h ⟨p, hp⟩ := by
  have : Nonempty (QSlab Q τ) :=
    ⟨⟨slabMk hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [space_slabMk] using subset_closure hQ_ne.some_mem⟩⟩
  set M := ‖h.toBoundedContinuousFunction‖
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  have hinf_eq : (⨅ q : QSlab Q τ, h q + K * dist p q.1 ^ (α : ℝ)) = h ⟨p, hp⟩ := by
    apply le_antisymm
    · refine (ciInf_le (mcshaneQSlab_bddBelow h p) ⟨p, hp⟩).trans_eq ?_
      rw [dist_self, Real.zero_rpow (by exact_mod_cast hα₀.ne'), mul_zero, add_zero]
    · refine le_ciInf fun q ↦ ?_
      have hh := h.holderWith ⟨p, hp⟩ q
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : dist (h ⟨p, hp⟩) (h q) ≤ K * dist p q.1 ^ (α : ℝ) := by
        simpa [HolderSpace.coe_toBoundedContinuousFunction, Subtype.dist_eq, K] using
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      rw [Real.dist_eq] at hreal
      linarith [(abs_le.mp hreal).2]
  have hp_bd : |h ⟨p, hp⟩| ≤ M := by
    simpa only [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs] using
      h.toBoundedContinuousFunction.norm_coe_le_norm ⟨p, hp⟩
  have hle := (abs_le.mp hp_bd).1
  have hri := (abs_le.mp hp_bd).2
  dsimp only [mcshaneQSlabFun]
  rw [hinf_eq, min_eq_right hri, max_eq_right hle]
private lemma abs_mcshaneQSlabFun_le {α : ℝ≥0} {Q : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |mcshaneQSlabFun h p| ≤ ‖h.toBoundedContinuousFunction‖ := by
  have hM : 0 ≤ ‖h.toBoundedContinuousFunction‖ := norm_nonneg _
  dsimp only [mcshaneQSlabFun]
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)
private lemma holderWith_mcshaneQSlabFun {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ)) α
      (mcshaneQSlabFun h) := by
  have : Nonempty (QSlab Q τ) :=
    ⟨⟨slabMk hQ_ne.some ⟨0, left_mem_Icc.mpr hτ.le⟩,
      by simpa [space_slabMk] using subset_closure hQ_ne.some_mem⟩⟩
  set K : ℝ := (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ) : ℝ)
  have hraw : ∀ p₁ p₂,
      (⨅ q : QSlab Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) ≤
        (⨅ q : QSlab Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ)) + K * dist p₁ p₂ ^ (α : ℝ) := by
    intro p₁ p₂
    have h1 : ∀ q : QSlab Q τ,
        (⨅ r : QSlab Q τ, h r + K * dist p₁ r.1 ^ (α : ℝ)) - K * dist p₁ p₂ ^ (α : ℝ) ≤
          h q + K * dist p₂ q.1 ^ (α : ℝ) := fun q ↦ by
      have hc := ciInf_le (mcshaneQSlab_bddBelow h p₁) q
      have htri : dist p₁ q.1 ^ (α : ℝ) ≤ dist p₁ p₂ ^ (α : ℝ) + dist p₂ q.1 ^ (α : ℝ) :=
        (Real.rpow_le_rpow dist_nonneg (dist_triangle p₁ p₂ q.1) α.coe_nonneg).trans
          (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hα₀.le (by exact_mod_cast hα₁))
      have hK : 0 ≤ K := NNReal.coe_nonneg _
      nlinarith
    linarith [le_ciInf h1]
  refine pcHolderWith_of_norm_sub_le_rpow fun p₁ p₂ ↦ ?_
  rw [Real.norm_eq_abs]
  have h2 := hraw p₂ p₁
  rw [dist_comm p₂ p₁] at h2
  have habs_raw :
      |(⨅ q : QSlab Q τ, h q + K * dist p₁ q.1 ^ (α : ℝ)) -
          (⨅ q : QSlab Q τ, h q + K * dist p₂ q.1 ^ (α : ℝ))| ≤
        K * dist p₁ p₂ ^ (α : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith [hraw p₁ p₂], by linarith⟩
  exact (abs_clamp_sub_le _ _ _).trans habs_raw
private def mcshaneQSlabExt {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  let hK := holderWith_mcshaneQSlabFun hα₀ hα₁ hQ_ne hτ h
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (mcshaneQSlabFun h) (hK.continuous hα₀)
      ‖h.toBoundedContinuousFunction‖ fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_mcshaneQSlabFun_le h p)
    hK.memHolder
private theorem mcshaneQSlabExt_def {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h p = mcshaneQSlabFun h p :=
  rfl
@[simp]
private theorem mcshaneQSlabExt_apply_mem {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ}
    (hp : p.1.space ∈ closure Q) :
    mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h p = h ⟨p, hp⟩ := by
  rw [mcshaneQSlabExt_def, mcshaneQSlabFun_eq_of_mem hα₀ hQ_ne hτ h hp]
private theorem norm_mcshaneQSlabExt_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ_ne : Q.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (h : HolderSpace α (QSlab Q τ) ℝ) :
    ‖mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h‖ ≤ ‖h‖ := by
  have hK : HolderWith (nnHolderNorm α (h.toBoundedContinuousFunction : QSlab Q τ → ℝ)) α
      (mcshaneQSlabExt hα₀ hα₁ hQ_ne hτ h :
        slab (E := EuclideanSpace ℝ (Fin n)) 0 τ → ℝ) := by
    intro p q
    simpa only [mcshaneQSlabExt_def] using holderWith_mcshaneQSlabFun hα₀ hα₁ hQ_ne hτ h p q
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _) (fun p ↦ by
    rw [Real.norm_eq_abs, mcshaneQSlabExt_def]; exact abs_mcshaneQSlabFun_le h p) hK).trans_eq ?_
  exact (HolderSpace.norm_def h).symm
end SlabRestrictionAndExtension
end TauCeti.PDE
end
end
end ImportedPaperlibAnalysisNonlinearparabolicregularityParaboliccontinuationproofSlabextension
section ImportedMo455308Holderinput
open Set TauCeti
open TauCeti.ParabolicSpaceTime
open scoped NNReal ENNReal
namespace OMA.Mo455308
open OMA.S_mo_455308
variable {n : ℕ}
private theorem exists_translated_holder_extension {U : Set (Point n)} (hU : U.Nonempty) {a b : ℝ} (hab : a ≤ b)
    {F : ScalarField n} (hF : ParabolicHolderOn U a b F)
    {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ z ∈ closure U ×ˢ Icc a b, ‖F z‖ ≤ M) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let Q := e ⁻¹' U
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r τ : ℝ), 0 < τ →
      ∃ h : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
        ‖h‖ ≤ B ∧ ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
          h (slabMk x t) = F (e x, projIcc a b hab (r + t)) := by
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
  let g (p : TauCeti.PDE.QSlab Q τ) : ℝ := F (e p.1.1.space, clip p.1.1.time)
  have hmem (p : TauCeti.PDE.QSlab Q τ) :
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
      rw [Subtype.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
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
  let gH := HolderSpace.ofBoundedContinuousFunction gB hgh.memHolder
  let h := TauCeti.PDE.mcshaneQSlabExt hα hα' hQ hτ gH
  have hnorm : ‖gH‖ ≤ M + C := HolderSpace.norm_le_of_norm_le_of_holderWith hM
    (fun p => hFM _ (hmem p)) hgh
  refine ⟨h, (TauCeti.PDE.norm_mcshaneQSlabExt_le hα hα' hQ hτ gH).trans hnorm, ?_⟩
  intro x hx t
  exact TauCeti.PDE.mcshaneQSlabExt_apply_mem hα hα' hQ hτ gH (p := slabMk x t) hx
end OMA.Mo455308
end ImportedMo455308Holderinput
section ImportedMo455308R2Bridge
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Mo455308
private def PlainB {E F : Type} [PseudoMetricSpace E] [NormedAddCommGroup F] (τ M : ℝ)
    (f : E × ℝ → F) : Prop :=
  ∀ z w, z.2 ∈ Icc 0 τ → w.2 ∈ Icc 0 τ → ‖f z‖ ≤ M ∧
    ‖f z - f w‖ ≤ M * (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
private theorem dist_slabMk' {τ : ℝ} (x y : E) (t s : Icc (0 : ℝ) τ) :
    dist (slabMk x t) (slabMk y s) = dist x y + |(t : ℝ) - s| ^ (1 / 2 : ℝ) := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, space_slabMk, time_slabMk,
    time_slabMk, Real.sqrt_eq_rpow]
private theorem plainB_of_holderSpace {τ : ℝ} (hτ : 0 < τ)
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
private theorem exists_holderSpace_of_plainB {τ M : ℝ} (hτ : 0 < τ) {f : E × ℝ → F}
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
private theorem exists_c2_of_plain_jets {τ M : ℝ} (hτ : 0 < τ) {v θ : E × ℝ → F}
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
private def PlainSol {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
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
private def PlainG {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) (l L δ : ℝ)
    (𝒜 : (EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Prop) :
    Prop :=
  ∃ C > (0 : ℝ), ∀ q, 𝒜 q →
    (∀ x ∈ closure W, ∀ t ∈ Icc (0 : ℝ) 1, (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
        ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2) →
    ∀ τ, 0 < τ → τ ≤ δ → ∀ (f : _ → ℝ) M, PlainB τ M f → (∀ x ∈ frontier W, f (x, 0) = 0) →
    PlainSol W q τ f (C * M)
private def BundledSol {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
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
private theorem bundledSol_of_plain {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} {τ C : ℝ}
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
open TauCeti.PDE
private theorem norm_tuple_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (v : (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (h1 : ∀ i j, ‖v.1 i j‖ ≤ R) (h2 : ∀ i, ‖v.2.1 i‖ ≤ R) (h3 : ‖v.2.2‖ ≤ R) : ‖v‖ ≤ R := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hR).mpr fun i => (pi_norm_le_iff_of_nonneg hR).mpr (h1 i))
    (max_le ((pi_norm_le_iff_of_nonneg hR).mpr h2) h3)
private theorem tuple_plainB {n : ℕ} {Mₐ Mᵦ M_c : ℝ} (h01 : (0 : ℝ) < 1)
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
    (ha : ∀ i j, ‖a i j‖ ≤ Mₐ) (hb : ∑ i, ‖b i‖ ≤ Mᵦ) (hc : ‖c‖ ≤ M_c)
    (hMa : 0 ≤ Mₐ) (hMb : 0 ≤ Mᵦ) (hMc : 0 ≤ M_c) :
    PlainB 1 (Mₐ + Mᵦ + M_c) (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
      ((fun i j => timeExtension h01.le (a i j) z.1 z.2,
        fun i => timeExtension h01.le (b i) z.1 z.2,
        timeExtension h01.le c z.1 z.2) : (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ)) := by
  intro z w hz hw
  have hb' (i : Fin n) : ‖b i‖ ≤ Mᵦ :=
    (Finset.single_le_sum (f := fun i => ‖b i‖) (fun k _ => norm_nonneg _)
      (Finset.mem_univ i)).trans hb
  set D : ℝ := (dist z.1 w.1 + |z.2 - w.2| ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hD
  have hD0 : 0 ≤ D := Real.rpow_nonneg (add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)) _
  have A1 (i j) := plainB_of_holderSpace h01 (a i j) z w hz hw
  have B1 (i) := plainB_of_holderSpace h01 (b i) z w hz hw
  have C1 := plainB_of_holderSpace h01 c z w hz hw
  refine ⟨norm_tuple_le (by positivity) _ (fun i j => (A1 i j).1.trans (by linarith [ha i j]))
    (fun i => (B1 i).1.trans (by linarith [hb' i])) (C1.1.trans (by linarith)), ?_⟩
  refine norm_tuple_le (by positivity) _ (fun i j => (A1 i j).2.trans ?_)
    (fun i => (B1 i).2.trans ?_) (C1.2.trans ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith [ha i j]) hD0
  · exact mul_le_mul_of_nonneg_right (by linarith [hb' i]) hD0
  · exact mul_le_mul_of_nonneg_right (by linarith) hD0
private theorem uniform_of_plain_domain {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam Mₐ Mᵦ M_c : ℝ} (hMa : 0 ≤ Mₐ) (hMb : 0 ≤ Mᵦ) (hMc : 0 ≤ M_c)
    (H : ∃ δ > 0, δ ≤ 1 ∧ PlainG Q lam Lam δ (fun q => PlainB 1 (Mₐ + Mᵦ + M_c) q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (hδ : δ ≤ 1),
      ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
          (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
        (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ)
        (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 1) ℝ),
        (∀ i j, ‖a i j‖ ≤ Mₐ) → (∑ i, ‖b i‖) ≤ Mᵦ → ‖c‖ ≤ M_c →
        (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) 1,
          IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j => a i j (slabMk x t))) →
        ∀ {τ : ℝ} (hτ : 0 < τ) (hτδ : τ ≤ δ)
          (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
          (∀ x ∈ frontier Q, f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) →
          ∃ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
            (∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) ∧
            (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0) ∧
            ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
              let p := slabMk x t
              let q := slabMk x (⟨t.1, t.2.1, t.2.2.trans (hτδ.trans hδ)⟩ : Icc (0 : ℝ) 1)
              timeDerivL w p -
                ((∑ i, ∑ j, a i j q * spatialSecondFDerivL w p
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
                  (∑ i, b i q * spatialFDerivL w p (EuclideanSpace.single i 1)) + c q * w p) =
                f p := by
  obtain ⟨δ, hδ, hδ1, C, hC, H'⟩ := H
  have h01 : (0 : ℝ) < 1 := one_pos
  refine ⟨δ, hδ, hδ1, fun a b c ha hb hc hell {τ} hτ hτδ f' hf'0 => ?_⟩
  let q : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ := fun z =>
    (fun i j => timeExtension h01.le (a i j) z.1 z.2,
      fun i => timeExtension h01.le (b i) z.1 z.2, timeExtension h01.le c z.1 z.2)
  have hq : PlainB 1 (Mₐ + Mᵦ + M_c) q := tuple_plainB h01 a b c ha hb hc hMa hMb hMc
  have hell' : ∀ x ∈ closure Q, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i j, (q (x, t)).1 i j = (q (x, t)).1 j i) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ∧
          ∑ i, ∑ j, (q (x, t)).1 i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := by
    intro x hx t ht
    obtain ⟨-, -, hs, hb'⟩ := isUniformlyParabolicMatrix_iff.mp (hell x hx ⟨t, ht⟩)
    have e (i j : Fin n) : (q (x, t)).1 i j = a i j (slabMk x ⟨t, ht⟩) :=
      timeExtension_of_mem h01.le (a i j) x ⟨t, ht⟩
    simp only [e]
    exact ⟨fun i j => (Matrix.IsSymm.apply hs i j).symm, hb'⟩
  obtain ⟨w, hw0, hwl, hwP, -⟩ := bundledSol_of_plain hτ q (H' q hq hell' τ hτ hτδ) f' hf'0
  refine ⟨w, hw0, hwl, fun x hx t => ?_⟩
  have h := hwP x hx t
  have ht1 : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2.1, t.2.2.trans (hτδ.trans hδ1)⟩
  have e1 (i j : Fin n) : (q (x, (t : ℝ))).1 i j = a i j (slabMk x ⟨t, ht1⟩) :=
    timeExtension_of_mem h01.le (a i j) x ⟨t, ht1⟩
  have e2 (i : Fin n) : (q (x, (t : ℝ))).2.1 i = b i (slabMk x ⟨t, ht1⟩) :=
    timeExtension_of_mem h01.le (b i) x ⟨t, ht1⟩
  have e3 : (q (x, (t : ℝ))).2.2 = c (slabMk x ⟨t, ht1⟩) :=
    timeExtension_of_mem h01.le c x ⟨t, ht1⟩
  simp only [e1, e2, e3] at h
  exact h
end OMA.Mo455308
end ImportedMo455308R2Bridge
section ImportedH2Leaf
open Set TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal ContDiff BoundedContinuousFunction
namespace OMA.Mo455308
open OMA.S_mo_455308
variable {n : ℕ}
private def PlainHolder₁ {E : Type} [PseudoMetricSpace E] (Q : Set (Point n × ℝ))
    (f : Point n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
    dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))
private def PlainSolution₁ (W U : Set (Point n)) (a b : ℝ) (A : Coefficients n)
    (F v : ScalarField n) : Prop :=
  ∃ (τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) (Q : Set (Point n × ℝ)),
    Q = W ×ˢ Icc a b ∧ PlainHolder₁ Q v ∧ PlainHolder₁ Q g ∧ PlainHolder₁ Q h ∧ PlainHolder₁ Q τ ∧
    (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0
private theorem exists_plain_solution_of_euclidean {l r : ℝ} (hlr : l < r) (U : Set (Point n))
    (A : Coefficients n) (G : ScalarField n)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (sub_pos.mpr hlr))
    (hP : ∀ x ∈ closure U, ∀ t : Icc (0 : ℝ) (r - l),
      let p := slabMk ((EuclideanSpace.equiv (Fin n) ℝ).symm x) t
      timeDerivL u p -
        ((∑ i, ∑ j, A.a i j (x, l + t) * spatialSecondFDerivL u p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) -
        (∑ i, A.b i (x, l + t) * spatialFDerivL u p (EuclideanSpace.single i 1)) -
        A.c (x, l + t) * u p) = G (x, l + t))
    (hlat : ∀ x ∈ frontier U, ∀ t : Icc (0 : ℝ) (r - l),
      u (slabMk ((EuclideanSpace.equiv (Fin n) ℝ).symm x) t) = 0)
    (hinit : ∀ x : Point n, u (slabMk ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
      ⟨0, left_mem_Icc.mpr (sub_pos.mpr hlr).le⟩) = 0) :
    ∃ w, PlainSolution₁ univ U l r A G w := by
  have hτ : 0 < r - l := sub_pos.mpr hlr
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let v := compSpatialL (1 / 2 : ℝ≥0) ℝ hτ e u
  let J := ParabolicJet.ofTauCeti hτ v
  have he (i : Fin n) : e (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  have hval (x : Point n) (t : Icc (0 : ℝ) (r - l)) : J.value (x, t) = u (slabMk (e x) t) := by
    change timeExtension hτ.le v x t = _
    simp [v, slabSpaceMap_slabMk]
  have hgrad (x : Point n) (t : Icc (0 : ℝ) (r - l)) (i : Fin n) :
      J.gradient (x, t) (Pi.single i 1) =
        spatialFDerivL u (slabMk (e x) t) (EuclideanSpace.single i 1) := by
    change timeExtension hτ.le (spatialFDerivL v) x t (Pi.single i 1) = _
    simp [v, slabSpaceMap_slabMk, he]
  have hhess (x : Point n) (t : Icc (0 : ℝ) (r - l)) (j i : Fin n) :
      J.hessian (x, t) (Pi.single j 1) (Pi.single i 1) =
        spatialSecondFDerivL u (slabMk (e x) t) (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1) := by
    change timeExtension hτ.le (spatialSecondFDerivL v) x t (Pi.single j 1) (Pi.single i 1) = _
    simp [v, slabSpaceMap_slabMk, he]
  have htime (x : Point n) (t : Icc (0 : ℝ) (r - l)) :
      J.time (x, t) = timeDerivL u (slabMk (e x) t) := by
    change timeExtension hτ.le (timeDerivL v) x t = _
    simp [v, slabSpaceMap_slabMk]
  have hreg := ParabolicJet.regular_ofTauCeti hτ v univ
  let sh (z : Point n × ℝ) : Point n × ℝ := (z.1, z.2 - l)
  have ht (t : ℝ) (ht : t ∈ Icc l r) : t - l ∈ Icc 0 (r - l) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  have hz (z : Point n × ℝ) (hz : z ∈ (univ : Set (Point n)) ×ˢ Icc l r) :
      sh z ∈ closure (univ : Set (Point n)) ×ˢ Icc 0 (r - l) :=
    ⟨subset_closure (mem_univ _), ht z.2 hz.2⟩
  have hholder {E : Type} [PseudoMetricSpace E] {g : Point n × ℝ → E}
      (hg : ParabolicHolderOn univ 0 (r - l) g) :
      PlainHolder₁ ((univ : Set (Point n)) ×ˢ Icc l r) (g ∘ sh) := by
    obtain ⟨K, hK, h⟩ := hg
    refine ⟨K, hK, fun z hz₁ w hz₂ => ?_⟩
    have H := h _ (hz z hz₁) _ (hz w hz₂)
    change dist (g (sh z)) (g (sh w)) ≤
      K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))
    change _ ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist (z.2 - l) (w.2 - l) ^ (1 / 4 : ℝ)) at H
    simpa only [dist_sub_right] using H
  refine ⟨J.value ∘ sh, J.time ∘ sh, J.gradient ∘ sh, J.hessian ∘ sh, _, rfl,
    hholder hreg.value_holder, hholder hreg.gradient_holder, hholder hreg.hessian_holder,
    hholder hreg.time_holder, ⟨‖timeDerivL u‖, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz'
    have h := htime z.1 ⟨z.2 - l, ht z.2 hz'.2⟩
    change |J.time (z.1, z.2 - l)| ≤ _
    rw [h, ← Real.norm_eq_abs]
    exact HolderSpace.norm_apply_le _ _
  · intro z hz'
    refine ⟨(hreg.dx _ (hz z hz')).mono subset_closure, (hreg.dxx _ (hz z hz')).mono subset_closure,
      ?_, ?_⟩
    · have H := HasDerivWithinAt.comp z.2 (hreg.dt _ (hz z hz'))
        ((hasDerivAt_id z.2).sub_const l).hasDerivWithinAt (fun t => ht t)
      simpa only [sh, Function.comp_def, id_eq, mul_one] using H
    · intro hx
      obtain ⟨x, t⟩ := z
      have H := hP x hx ⟨t - l, ht t hz'.2⟩
      change J.time (x, t - l) + (-(∑ i, ∑ j, A.a i j (x, t) *
        J.hessian (x, t - l) (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i (x, t) * J.gradient (x, t - l) (Pi.single i 1)) +
        A.c (x, t) * J.value (x, t - l)) = G (x, t)
      have e1 : l + (t - l) = t := by ring
      simp only [e1] at H
      rw [hval x ⟨t - l, ht t hz'.2⟩, htime x ⟨t - l, ht t hz'.2⟩]
      simp only [hgrad x ⟨t - l, ht t hz'.2⟩, hhess x ⟨t - l, ht t hz'.2⟩]
      dsimp [e] at H ⊢
      linarith only [H]
  · exact fun x hx t ht' => (hval x ⟨t - l, ht t ht'⟩).trans (hlat x hx _)
  · intro x _
    have h := (hval x ⟨0, left_mem_Icc.mpr hτ.le⟩).trans (hinit x)
    simpa only [sh, Function.comp_apply, sub_self] using h
private theorem short_time_whole_space (hn : 0 < n)
    {U : Set (Point n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hB : SmoothBoundary U)
    {a b : ℝ} (hab : a < b) (A : Coefficients n)
    (hpar : UniformlyParabolic A (closure U ×ˢ Icc a b))
    (hsym : ∀ i j, A.a i j = A.a j i) (ha : ∀ i j, ParabolicHolderOn U a b (A.a i j))
    (hb : ∀ i, ParabolicHolderOn U a b (A.b i)) (hc : ParabolicHolderOn U a b A.c)
    (hdom : ∀ l L K : ℝ, 0 < l → l ≤ L → ∃ δ > 0, δ ≤ 1 ∧
      PlainG (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℝ (Fin n))) l L δ
        (fun q => PlainB 1 K q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : ScalarField n, PlainHolder₁ (closure U ×ˢ Icc l s) G →
      (∀ x ∈ frontier U, G (x, l) = 0) → ∃ w, PlainSolution₁ univ U l s A G w := by
  classical
  by_cases hUne : U.Nonempty
  swap
  · have hU₀ := Set.not_nonempty_iff_eq_empty.mp hUne
    subst hU₀
    exact ⟨1, one_pos, fun l s _ _ _ _ G _ _ => ⟨0, 0, 0, 0, _, rfl, ⟨0, le_rfl, by simp⟩,
      ⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩, ⟨0, by simp⟩,
      fun z _ => ⟨hasFDerivWithinAt_const _ _ _, hasFDerivWithinAt_const _ _ _,
        hasDerivWithinAt_const _ _ _, by simp⟩, by simp, by simp⟩⟩
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let Q := e ⁻¹' U
  have hecl (x : EuclideanSpace ℝ (Fin n)) : x ∈ closure Q ↔ e x ∈ closure U := by
    change x ∈ closure (e.toHomeomorph ⁻¹' U) ↔ _
    rw [← e.toHomeomorph.preimage_closure]
    rfl
  have hefr (x : EuclideanSpace ℝ (Fin n)) : x ∈ frontier Q ↔ e x ∈ frontier U := by
    change x ∈ frontier (e.toHomeomorph ⁻¹' U) ↔ _
    rw [← e.toHomeomorph.preimage_frontier]
    rfl
  have hK : IsCompact (closure U ×ˢ Icc a b) := hUb.isCompact_closure.prod isCompact_Icc
  obtain ⟨lam, Lam, hlam, hLam, hEll⟩ :=
    euclidean_parabolic_bounds hK hpar hsym (fun i j => (ha i j).continuousOn)
  have extend {a' b' : ℝ} (hab' : a' ≤ b') {G : ScalarField n} (hG : ParabolicHolderOn U a' b' G) :=
    let hK' : IsCompact (closure U ×ˢ Icc a' b') := hUb.isCompact_closure.prod isCompact_Icc
    let ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hG.continuousOn
    exists_translated_holder_extension hUne hab' hG
      (le_max_left 0 C) (fun z hz => (hC z hz).trans (le_max_right 0 C))
  choose Ma hMa extA using fun i j => extend hab.le (ha i j)
  choose Mb hMb extB using fun i => extend hab.le (hb i)
  obtain ⟨Mc, hMc, extC⟩ := extend hab.le hc
  let Mₐ := ∑ i, ∑ j, Ma i j
  let Mᵦ := ∑ i, Mb i
  have Mₐ_nn : 0 ≤ Mₐ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMa i j
  have Mᵦ_nn : 0 ≤ Mᵦ := Finset.sum_nonneg fun i _ => hMb i
  have hMa' (i j : Fin n) : Ma i j ≤ Mₐ :=
    (Finset.single_le_sum (f := Ma i) (fun k _ => hMa i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hMa k l) (Finset.mem_univ i))
  obtain ⟨δ, hδ, hδ1, H⟩ := uniform_of_plain_domain (Q := Q) Mₐ_nn Mᵦ_nn hMc
    (hdom lam Lam (Mₐ + Mᵦ + Mc) hlam hLam)
  refine ⟨δ, hδ, fun l r hl hlr hr hsize G hG' hG0 => ?_⟩
  have hG : ParabolicHolderOn U l r G := hG'
  let τ := r - l
  have hτ : 0 < τ := sub_pos.mpr hlr
  choose aa haa EA using fun i j => extA i j l 1 zero_lt_one
  choose bb hbb EB using fun i => extB i l 1 zero_lt_one
  obtain ⟨cc, hcc, EC⟩ := extC l 1 zero_lt_one
  obtain ⟨_, _, extG⟩ := extend hlr.le hG
  obtain ⟨f, _, EF⟩ := extG l τ hτ
  have hclip (t : Icc (0 : ℝ) τ) : l + (t : ℝ) ∈ Icc a b :=
    ⟨hl.trans (le_add_of_nonneg_right t.2.1), (show l + (t : ℝ) ≤ r by linarith [t.2.2]).trans hr⟩
  have hfa (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ frontier Q) :
      f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
    rw [EF x (frontier_subset_closure hx)]
    simp only [add_zero, projIcc_of_mem hlr.le (left_mem_Icc.mpr hlr.le), Subtype.coe_mk]
    exact hG0 _ ((hefr x).mp hx)
  have hell (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Q) (t : Icc (0 : ℝ) 1) :
      TauCeti.PDE.IsUniformlyParabolicMatrix lam Lam (Matrix.of fun i j => aa i j (slabMk x t)) := by
    have hp := hEll (e x, projIcc a b hab.le (l + t)) ⟨(hecl x).mp hx, (projIcc a b hab.le (l + t)).2⟩
    have heq : (Matrix.of fun i j => aa i j (slabMk x t)) =
        Matrix.of fun i j => A.a i j (e x, projIcc a b hab.le (l + t)) := by
      ext i j
      exact EA i j x hx t
    rw [heq, TauCeti.PDE.isUniformlyParabolicMatrix_iff]
    exact ⟨hlam, hLam, hp⟩
  obtain ⟨w, hw₀, hwLat, hwP⟩ := H aa (fun i => -bb i) (-cc)
    (fun i j => (haa i j).trans (hMa' i j))
    (by simpa only [norm_neg] using Finset.sum_le_sum (fun i _ => hbb i))
    (by simpa only [norm_neg] using hcc) hell hτ hsize f hfa
  have hpde (x : Point n) (hx : x ∈ closure U) (t : Icc (0 : ℝ) τ) :
      let p := slabMk (e.symm x) t
      timeDerivL w p -
        ((∑ i, ∑ j, A.a i j (x, l + t) * spatialSecondFDerivL w p
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) -
        (∑ i, A.b i (x, l + t) * spatialFDerivL w p (EuclideanSpace.single i 1)) -
        A.c (x, l + t) * w p) = G (x, l + t) := by
    let y := e.symm x
    have hy : y ∈ closure Q := (hecl y).mpr (by simpa [y])
    let t' : Icc (0 : ℝ) 1 := ⟨t, t.2.1, t.2.2.trans (hsize.trans hδ1)⟩
    have h := hwP y hy t
    change timeDerivL w (slabMk y t) -
      ((∑ i, ∑ j, aa i j (slabMk y t') * spatialSecondFDerivL w (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, (-bb i) (slabMk y t') * spatialFDerivL w (slabMk y t) (EuclideanSpace.single i 1)) +
      (-cc) (slabMk y t') * w (slabMk y t)) = f (slabMk y t) at h
    simp only [HolderSpace.neg_apply, EA _ _ y hy t', EB _ y hy t', EC y hy t',
      show (t' : ℝ) = t from rfl, EF y hy t,
      projIcc_of_mem hab.le (hclip t), projIcc_of_mem hlr.le
        (show l + (t : ℝ) ∈ Icc l r from ⟨le_add_of_nonneg_right t.2.1, by linarith [t.2.2]⟩),
      Subtype.coe_mk] at h
    rw [show (EuclideanSpace.equiv (Fin n) ℝ) y = x from e.apply_symm_apply x] at h
    have hswap :
        (∑ i, ∑ j, A.a i j (x, l + t) * spatialSecondFDerivL w (slabMk y t)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i, ∑ j, A.a i j (x, l + t) * spatialSecondFDerivL w (slabMk y t)
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    simp only [hswap, neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]
  exact exists_plain_solution_of_euclidean hlr U A G w hpde
    (fun x hx t => hwLat (e.symm x) ((hefr _).mpr (by simpa)) t)
    (fun x => hw₀ (e.symm x))
private theorem h1_final' (h1 : OMA.R_mo_455308_R2_H1_R1.H1) (h2 : OMA.R_mo_455308_R2_H1_R1.H2)
    (h3 : OMA.R_mo_455308_R2_H1_R1.H3) (n : ℕ) (hn : 0 < n)
    (H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop)
    (hH : ∀ (E : Type) [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
      H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
        dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ)))
    (S : Set (Point n) → Set (Point n) → ℝ → ℝ → Coefficients n → ScalarField n → ScalarField n → Prop)
    (hS : ∀ W U a b A F v, S W U a b A F v ↔ ∃ (τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
      (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) (Q : Set (Point n × ℝ)),
      Q = W ×ˢ Icc a b ∧ H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧ (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
      (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
        HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
        HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
        (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
          (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0)
    (U : Set (Point n)) (a b : ℝ) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hB : SmoothBoundary U) (hab : a < b) (A : Coefficients n) (Q : Set (Point n × ℝ))
    (hQ : Q = closure U ×ˢ Icc a b) (hpar : UniformlyParabolic A Q)
    (hsym : ∀ i j, A.a i j = A.a j i) (ha : ∀ i j, H Q (A.a i j)) (hb : ∀ i, H Q (A.b i))
    (hc : H Q A.c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : ScalarField n, H (closure U ×ˢ Icc l s) G → (∀ x ∈ frontier U, G (x, l) = 0) →
      ∃ w, S univ U l s A G w := by
  subst hQ
  have hH' : ∀ {E : Type} [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
      H Q f ↔ PlainHolder₁ Q f := fun Q f => hH _ Q f
  have hS' : ∀ W U a b A F v, S W U a b A F v ↔ PlainSolution₁ W U a b A F v := by
    intro W U a b A F v
    rw [hS]
    simp only [PlainSolution₁, hH']
  have HF := h1 n hn (fun τ M f => PlainB τ M f) (fun F _ τ M f => Iff.rfl) PlainG
    (fun W l L δ 𝒜 => Iff.rfl)
  have HH := h2 n hn (fun τ M f => PlainB τ M f) (fun F _ τ M f => Iff.rfl) PlainG
    (fun W l L δ 𝒜 => Iff.rfl) HF
  have HD := h3 n hn (fun τ M f => PlainB τ M f) (fun F _ τ M f => Iff.rfl) PlainG
    (fun W l L δ 𝒜 => Iff.rfl) HF HH
  obtain ⟨δ, hδ, hs⟩ := short_time_whole_space hn hU hUb hB hab A hpar hsym
    (fun i j => (hH' _ _).mp (ha i j)) (fun i => (hH' _ _).mp (hb i)) ((hH' _ _).mp hc)
    (HD U hU hUb hB)
  refine ⟨δ, hδ, fun l s hl hls hsb hsz G hG hG0 => ?_⟩
  obtain ⟨w, hw⟩ := hs l s hl hls hsb hsz G ((hH' _ _).mp hG) hG0
  exact ⟨w, (hS' _ _ _ _ _ _ _).mpr hw⟩
end OMA.Mo455308
end ImportedH2Leaf

end

namespace OMA.R_mo_455308_R2_H1_R1

theorem main : H1 → H2 → H3 → OMA.R_mo_455308_R2.H1 :=
  OMA.Mo455308.h1_final'

end OMA.R_mo_455308_R2_H1_R1
