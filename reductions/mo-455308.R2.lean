import OMAStatements.S_mo_455308

/-!
# Smooth parabolic Dirichlet problems: Schauder existence and higher regularity

The proof of `main` does the part of the argument that is independent of the solver: uniqueness,
the equivalence of compatibility with the vanishing of the boundary jets, the Taylor lifting of the
initial jets, the extension in time, and the passage to symmetric nondivergence form with a
forcing that vanishes near the initial time.

* `H1` is Schauder existence in parabolic Hölder classes (exponents `1/2` and `1/4`).
* `H2` is higher regularity up to the lateral boundary for such a solution, given the solvability.

Reference: Ladyzhenskaya, Solonnikov, Ural'tseva, Linear and Quasi-linear Equations of Parabolic
Type, Ch. IV §5, Theorems 5.2 and 5.3.
-/

namespace OMA.R_mo_455308_R2

open OMA.S_mo_455308 Set
open scoped ContDiff

/-- Short-time Schauder existence with a global extension. `H Q f` is parabolic Hölder continuity
on `Q` (exponents `1/2` in space, `1/4` in time). `S W U a b A F v` says that `v` has a gradient
`g`, a Hessian `h` and a bounded time derivative `τ`, all Hölder on `W × [a, b]`, that the
equation holds on `closure U × [a, b]`, and that `v` vanishes on the lateral boundary and at
time `a`. For Hölder coefficients on `closure U × [a, b]` there is `δ > 0` such that on every time
interval of length at most `δ` the Dirichlet problem with zero data has such a solution on the
whole space (`W = univ`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop,
  (∀ (E : Type) [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
    H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
      dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))) →
  ∀ S : Set (Point n) → Set (Point n) → ℝ → ℝ → Coefficients n → ScalarField n → ScalarField n → Prop,
  (∀ W U a b A F v, S W U a b A F v ↔ ∃ (τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) (Q : Set (Point n × ℝ)),
    Q = W ×ˢ Icc a b ∧ H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧ (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0) →
  ∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U → a < b →
  ∀ (A : Coefficients n) (Q : Set (Point n × ℝ)), Q = closure U ×ˢ Icc a b →
  UniformlyParabolic A Q → (∀ i j, A.a i j = A.a j i) →
  (∀ i j, H Q (A.a i j)) → (∀ i, H Q (A.b i)) → H Q A.c →
  ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
    ∀ G : ScalarField n, H (closure U ×ˢ Icc l s) G → (∀ x ∈ frontier U, G (x, l) = 0) →
    ∃ w, S univ U l s A G w

/-- Higher regularity. With `H` and `S` as in `H1`: a Hölder solution `v` on `closure U × [a, b]`
(`W = closure U`) whose coefficients and forcing are `C^(m+1)` on the closed slab is `C^m` on
`closure U × (a, b)`, up to the lateral boundary, provided the short-time problems of `H1` are
solvable for these coefficients. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop,
  (∀ (E : Type) [PseudoMetricSpace E] (Q : Set (Point n × ℝ)) (f : Point n × ℝ → E),
    H Q f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
      dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))) →
  ∀ S : Set (Point n) → Set (Point n) → ℝ → ℝ → Coefficients n → ScalarField n → ScalarField n → Prop,
  (∀ W U a b A F v, S W U a b A F v ↔ ∃ (τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) (Q : Set (Point n × ℝ)),
    Q = W ×ˢ Icc a b ∧ H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧ (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0) →
  ∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U →
  ∀ (m : ℕ) (r : ℕ∞ω) A F v Q, r = ((m + 1 : ℕ) : ℕ∞ω) → Q = closure U ×ˢ Icc a b →
  S (closure U) U a b A F v → (∀ i j, A.a i j = A.a j i) → UniformlyParabolic A Q →
  (∀ i j, ContDiffOn ℝ r (A.a i j) Q) → (∀ i, ContDiffOn ℝ r (A.b i) Q) →
  ContDiffOn ℝ r A.c Q → ContDiffOn ℝ r F Q →
  (∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
    ∀ G : ScalarField n, H (closure U ×ˢ Icc l s) G → (∀ x ∈ frontier U, G (x, l) = 0) →
    ∃ w, S univ U l s A G w) →
  ContDiffOn ℝ (m : ℕ∞ω) v (closure U ×ˢ Ioo a b)

end OMA.R_mo_455308_R2

open Set Filter
open scoped ContDiff Topology Matrix Pointwise

namespace OMA.Mo455308

open OMA.S_mo_455308

variable {n : ℕ}

private abbrev Slab (U : Set (Point n)) (a b : ℝ) := closure U ×ˢ Icc a b

private abbrev Cylinder (U : Set (Point n)) (T : ℝ) := Slab U 0 T

private theorem cylinder_closure {U : Set (Point n)} {a b : ℝ} (hab : a < b) :
    closure (U ×ˢ Ioo a b) = Slab U a b := by
  rw [closure_prod_eq, closure_Ioo hab.ne]

/-- Inward directions from a defining function span the tangent cone at the boundary. -/
private theorem uniqueDiffOn_space {U : Set (Point n)}
    (hU : IsOpen U) (hB : SmoothBoundary U) : UniqueDiffOn ℝ (closure U) := by
  intro x hx
  by_cases hxu : x ∈ U
  · exact ((hU.uniqueDiffOn (𝕜 := ℝ)) x hxu).closure
  have hxf : x ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨hx, hxu⟩
  obtain ⟨V, ρ, hV, hxV, hρ, hρx, hL, hside⟩ := hB x hxf
  let L := fderiv ℝ ρ x
  have hin (v : Point n) (hv : L v < 0) : v ∈ tangentConeAt ℝ U x := by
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

private noncomputable def partialWithin (S : Set (Point n × ℝ))
    (e : Point n × ℝ) (u : ScalarField n) : ScalarField n :=
  fun z => fderivWithin ℝ u S z e

private theorem partial_smooth {S : Set (Point n × ℝ)} {u : ScalarField n}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ ∞ u S) (e : Point n × ℝ) :
    ContDiffOn ℝ ∞ (partialWithin S e u) S :=
  (hu.fderivWithin hS (by simp)).clm_apply contDiffOn_const

private noncomputable def jet (S : Set (Point n × ℝ)) (k : ℕ)
    (u : ScalarField n) : ScalarField n :=
  (partialWithin S (0, 1))^[k] u

private theorem jet_smooth {S : Set (Point n × ℝ)} {u : ScalarField n}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ ∞ u S) (k : ℕ) :
    ContDiffOn ℝ ∞ (jet S k u) S := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [jet, Function.iterate_succ_apply']
    exact partial_smooth hS ih _

private theorem smooth_time {U : Set (Point n)} {T : ℝ} {u : ScalarField n}
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T)) {x : Point n} (hx : x ∈ closure U) :
    ContDiffOn ℝ ∞ (fun t => u (x, t)) (Icc 0 T) :=
  hu.comp (contDiff_prodMk_right x).contDiffOn (fun _ ht => ⟨hx, ht⟩)

private theorem smooth_space {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hu : ContDiffOn ℝ ∞ u (Slab U a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x => u (x, t)) (closure U) :=
  hu.comp (contDiff_prodMk_left t).contDiffOn (fun _ hx => ⟨hx, ht⟩)

private theorem partial_time {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hab : a < b) (hu : ContDiffOn ℝ ∞ u (Slab U a b))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc a b) :
    partialWithin (Slab U a b) (0, 1) u (x, t) =
      derivWithin (fun s => u (x, s)) (Icc a b) t := by
  have h := (hu.differentiableOn (by simp) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hi : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (h.comp_hasDerivWithinAt t hi.hasDerivWithinAt
    (fun _ hs => ⟨hx, hs⟩)).derivWithin (uniqueDiffOn_Icc hab t ht) |>.symm

private theorem partial_spaceWithin {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hC : UniqueDiffOn ℝ (closure U)) (hu : DifferentiableOn ℝ u (Slab U a b))
    (d : Point n) {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc a b) :
    partialWithin (Slab U a b) (d, 0) u (x, t) =
      fderivWithin ℝ (fun y => u (y, t)) (closure U) x d := by
  have h := (hu (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have hm : MapsTo (fun y => (y, t)) (closure U) (Slab U a b) := fun _ hy => ⟨hy, ht⟩
  have hc := (h.comp x hi.hasFDerivWithinAt hm).fderivWithin (hC x hx)
  change fderivWithin ℝ (fun y => u (y, t)) (closure U) x = _ at hc
  simp [partialWithin, hc]

private theorem partial_space {U : Set (Point n)} {T : ℝ} {u : ScalarField n}
    (hU : IsOpen U) (hC : UniqueDiffOn ℝ (closure U))
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T)) (i : Fin n)
    {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    partialWithin (Cylinder U T) (Pi.single i 1, 0) u (x, t) =
      dx i (fun y => u (y, t)) x := by
  rw [partial_spaceWithin hC (hu.differentiableOn (by simp)) _ (subset_closure hx) ht,
    fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure), dx]

private theorem jet_time {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hab : a < b) (hS : UniqueDiffOn ℝ (Slab U a b))
    (hu : ContDiffOn ℝ ∞ u (Slab U a b)) {x : Point n} (hx : x ∈ closure U) (k : ℕ) :
    EqOn (fun t => jet (Slab U a b) k u (x, t))
      (iteratedDerivWithin k (fun t => u (x, t)) (Icc a b)) (Icc a b) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t ht
    rw [jet, Function.iterate_succ_apply', iteratedDerivWithin_succ]
    exact (partial_time hab (jet_smooth hS hu k) hx ht).trans
      (derivWithin_congr ih (ih ht))

private theorem jet_time_apply {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hab : a < b) (hS : UniqueDiffOn ℝ (Slab U a b))
    (hu : ContDiffOn ℝ ∞ u (Slab U a b)) {x : Point n} (hx : x ∈ closure U)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    jet (Slab U a b) k u (x, t) = iteratedDerivWithin k (fun s => u (x, s)) (Icc a b) t :=
  jet_time hab hS hu hx k ht

private theorem partial_comm {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hU : IsOpen U) (hab : a < b) (hS : UniqueDiffOn ℝ (Slab U a b))
    (hu : ContDiffOn ℝ ∞ u (Slab U a b)) (e d : Point n × ℝ) :
    EqOn (partialWithin (Slab U a b) e (partialWithin (Slab U a b) d u))
      (partialWithin (Slab U a b) d (partialWithin (Slab U a b) e u)) (Slab U a b) := by
  intro z hz
  have hdense : z ∈ closure (interior (Slab U a b)) := by
    rw [← cylinder_closure hab] at hz
    exact closure_mono (interior_maximal
      (Set.prod_mono subset_closure Ioo_subset_Icc_self) (hU.prod isOpen_Ioo)) hz
  have hsym := (hu z hz).isSymmSndFDerivWithinAt
    (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) :
      minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω)) hS hdense hz
  have hf := (hu.fderivWithin hS (m := ∞) (by simp)).differentiableOn (by simp) z hz
  have eval (v₁ v₂ : Point n × ℝ) :
      partialWithin (Slab U a b) v₁ (partialWithin (Slab U a b) v₂ u) z =
      fderivWithin ℝ (fderivWithin ℝ u (Slab U a b)) (Slab U a b) z v₁ v₂ := by
    unfold partialWithin
    rw [fderivWithin_clm_apply (hS z hz) hf (differentiableWithinAt_const v₂)]
    simp [fderivWithin_const_apply]
  rw [eval, eval]
  exact hsym.eq e d

private theorem partial_congr {S : Set (Point n × ℝ)} {f g : ScalarField n}
    (h : EqOn f g S) (e : Point n × ℝ) :
    EqOn (partialWithin S e f) (partialWithin S e g) S := by
  intro z hz
  simp only [partialWithin, fderivWithin_congr' h hz]

private theorem jet_partial {U : Set (Point n)} {a b : ℝ} {u : ScalarField n}
    (hU : IsOpen U) (hab : a < b) (hS : UniqueDiffOn ℝ (Slab U a b))
    (hu : ContDiffOn ℝ ∞ u (Slab U a b)) (e : Point n × ℝ) (k : ℕ) :
    EqOn (jet (Slab U a b) k (partialWithin (Slab U a b) e u))
      (partialWithin (Slab U a b) e (jet (Slab U a b) k u)) (Slab U a b) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    simp only [jet, Function.iterate_succ_apply']
    exact (partial_congr ih _).trans (partial_comm hU hab hS (jet_smooth hS hu k) _ _)

private theorem partial_split {S : Set (Point n × ℝ)} {u : ScalarField n}
    (z d : Point n × ℝ) :
    partialWithin S d u z =
      partialWithin S (d.1, 0) u z + d.2 * partialWithin S (0, 1) u z := by
  have h : d = (d.1, 0) + d.2 • (0, 1) := by ext <;> simp
  change fderivWithin ℝ u S z d = _
  calc
    _ = fderivWithin ℝ u S z ((d.1, 0) + d.2 • (0, 1)) := congrArg _ h
    _ = _ := by rw [map_add, map_smul]; rfl

private theorem matching_partial_jets {U : Set (Point n)} {a b c : ℝ} {f g : ScalarField n}
    (hU : IsOpen U) (hC : UniqueDiffOn ℝ (closure U)) (hab : a < b) (hbc : b < c)
    (hf : ContDiffOn ℝ ∞ f (Slab U a b)) (hg : ContDiffOn ℝ ∞ g (Slab U b c))
    {m j : ℕ} (hj : j < m)
    (hm : ∀ i ≤ m, ∀ x ∈ closure U, jet (Slab U a b) i f (x, b) =
      jet (Slab U b c) i g (x, b)) (d : Point n × ℝ) {x : Point n} (hx : x ∈ closure U) :
    jet (Slab U a b) j (partialWithin (Slab U a b) d f) (x, b) =
      jet (Slab U b c) j (partialWithin (Slab U b c) d g) (x, b) := by
  have hL : UniqueDiffOn ℝ (Slab U a b) := hC.prod (uniqueDiffOn_Icc hab)
  have hR : UniqueDiffOn ℝ (Slab U b c) := hC.prod (uniqueDiffOn_Icc hbc)
  have hbL : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hbR : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
  rw [jet_partial hU hab hL hf d j ⟨hx, hbL⟩, jet_partial hU hbc hR hg d j ⟨hx, hbR⟩]
  rw [partial_split (x, b) d, partial_split (x, b) d,
    partial_spaceWithin hC ((jet_smooth hL hf j).differentiableOn (by simp)) d.1 hx hbL,
    partial_spaceWithin hC ((jet_smooth hR hg j).differentiableOn (by simp)) d.1 hx hbR,
    fderivWithin_congr' (hm j hj.le) hx]
  have h := hm (j + 1) (Nat.succ_le_of_lt hj) x hx
  simpa only [jet, Function.iterate_succ_apply'] using
    congrArg (fun v => fderivWithin ℝ (fun y => jet (Slab U b c) j g (y, b)) (closure U) x d.1 +
      d.2 * v) h

/-- Smooth fields on adjacent closed slabs give a field of class `C^m` when their time
derivatives of orders zero through `m` agree along the common slice. -/
private theorem contDiffOn_time_glue {U : Set (Point n)} {a b c : ℝ}
    (hU : IsOpen U) (hC : UniqueDiffOn ℝ (closure U)) (hab : a < b) (hbc : b < c)
    (m : ℕ) {f g : ScalarField n} (hf : ContDiffOn ℝ ∞ f (Slab U a b))
    (hg : ContDiffOn ℝ ∞ g (Slab U b c))
    (hm : ∀ j ≤ m, ∀ x ∈ closure U, jet (Slab U a b) j f (x, b) =
      jet (Slab U b c) j g (x, b)) :
    ContDiffOn ℝ (m : ℕ∞ω) (fun z => if z.2 ≤ b then f z else g z) (Slab U a c) := by
  let L := Slab U a b
  let R := Slab U b c
  let S := Slab U a c
  have hUnion : L ∪ R = S := by
    change closure U ×ˢ Icc a b ∪ closure U ×ˢ Icc b c = _
    rw [← prod_union, Icc_union_Icc_eq_Icc hab.le hbc.le]
  have hL : UniqueDiffOn ℝ L := hC.prod (uniqueDiffOn_Icc hab)
  have hR : UniqueDiffOn ℝ R := hC.prod (uniqueDiffOn_Icc hbc)
  have hS : UniqueDiffOn ℝ S := hC.prod (uniqueDiffOn_Icc (hab.trans hbc))
  induction m generalizing f g with
  | zero =>
    let w : ScalarField n := fun z => if z.2 ≤ b then f z else g z
    have hl : EqOn w f L := fun z hz => if_pos hz.2.2
    have hr : EqOn w g R := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact (if_pos le_rfl).trans (hm 0 le_rfl x hx)
      · exact if_neg ht'.not_ge
    change ContDiffOn ℝ (0 : ℕ∞ω) w S
    rw [contDiffOn_zero, ← hUnion]
    exact (hf.continuousOn.congr hl).union_of_isClosed (hg.continuousOn.congr hr)
      (isClosed_closure.prod isClosed_Icc) (isClosed_closure.prod isClosed_Icc)
  | succ m ih =>
    let w : ScalarField n := fun z => if z.2 ≤ b then f z else g z
    have hl : EqOn w f L := fun z hz => if_pos hz.2.2
    have hr : EqOn w g R := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact (if_pos le_rfl).trans (hm 0 (Nat.zero_le _) x hx)
      · exact if_neg ht'.not_ge
    have hl' (z : Point n × ℝ) (hz : z ∈ L) :
        HasFDerivWithinAt w (fderivWithin ℝ f L z) L z :=
      ((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).congr hl (hl hz)
    have hr' (z : Point n × ℝ) (hz : z ∈ R) :
        HasFDerivWithinAt w (fderivWithin ℝ g R z) R z :=
      ((hg.differentiableOn (by simp) z hz).hasFDerivWithinAt).congr hr (hr hz)
    have hderiv (z : Point n × ℝ) (hz : z ∈ S) :
        HasFDerivWithinAt w (if z.2 ≤ b then fderivWithin ℝ f L z else fderivWithin ℝ g R z) S z := by
      rcases lt_trichotomy z.2 b with hlt | heq | hgt
      · rw [if_pos hlt.le]
        apply (hl' z ⟨hz.1, hz.2.1, hlt.le⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin (s := S),
          mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds hlt)] with y hy hyt
        exact ⟨hy.1, hy.2.1, (show y.2 < b from hyt).le⟩
      · have hzL : z ∈ L := ⟨hz.1, hz.2.1, heq.le⟩
        have hzR : z ∈ R := ⟨hz.1, heq.ge, hz.2.2⟩
        have hEq : fderivWithin ℝ f L z = fderivWithin ℝ g R z := by
          apply ContinuousLinearMap.ext
          intro d
          have hz' : (z.1, b) = z := Prod.ext rfl heq.symm
          have h := matching_partial_jets hU hC hab hbc hf hg (j := 0) (Nat.zero_lt_succ m)
            hm d hz.1
          simpa only [jet, Function.iterate_zero, id_eq, partialWithin, hz'] using h
        rw [if_pos heq.le, ← hUnion]
        exact (hl' z hzL).union (hEq.symm ▸ hr' z hzR)
      · rw [if_neg hgt.not_ge]
        apply (hr' z ⟨hz.1, hgt.le, hz.2.2⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin (s := S),
          mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds hgt)] with y hy hyt
        exact ⟨hy.1, (show b < y.2 from hyt).le, hy.2.2⟩
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply hS]
    refine ⟨fun z hz => (hderiv z hz).differentiableWithinAt, by simp, fun d => ?_⟩
    apply (ih (partial_smooth hL hf d) (partial_smooth hR hg d) ?_).congr
    · intro z hz
      rw [(hderiv z hz).fderivWithin (hS z hz)]
      by_cases h : z.2 ≤ b <;> simp [h, partialWithin]
    · intro j hj x hx
      exact matching_partial_jets hU hC hab hbc hf hg (Nat.lt_succ_of_le hj) hm d hx

private def freeze (s : ℝ) (u : ScalarField n) : ScalarField n :=
  fun z => u (z.1, s)

private theorem freeze_smooth {U : Set (Point n)} {T s : ℝ} {u : ScalarField n}
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T)) (hs : s ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (freeze s u) (Cylinder U T) :=
  (smooth_space hu hs).comp contDiffOn_fst (fun _ hz => hz.1)

private theorem freeze_congr {U : Set (Point n)} {T s : ℝ} {f g : ScalarField n}
    (h : EqOn f g (Cylinder U T)) (hs : s ∈ Icc 0 T) :
    EqOn (freeze s f) (freeze s g) (Cylinder U T) :=
  fun _ hz => h ⟨hz.1, hs⟩

private noncomputable abbrev spacePart (S : Set (Point n × ℝ)) (i : Fin n) :=
  partialWithin S (Pi.single i 1, 0)

private theorem spacePart_freeze {U : Set (Point n)} {T s : ℝ} {u : ScalarField n}
    (hC : UniqueDiffOn ℝ (closure U)) (hu : ContDiffOn ℝ ∞ u (Cylinder U T))
    (hs : s ∈ Icc 0 T) (i : Fin n) :
    EqOn (spacePart (Cylinder U T) i (freeze s u))
      (freeze s (spacePart (Cylinder U T) i u)) (Cylinder U T) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  exact (partial_spaceWithin hC ((freeze_smooth hu hs).differentiableOn (by simp)) _ hx ht).trans
    (partial_spaceWithin hC (hu.differentiableOn (by simp)) _ hx hs).symm

private theorem jet_congr {S : Set (Point n × ℝ)} {f g : ScalarField n}
    (h : EqOn f g S) (k : ℕ) : EqOn (jet S k f) (jet S k g) S := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [jet, Function.iterate_succ_apply']
    exact partial_congr ih _

private theorem finite_le_smooth (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)

private theorem jet_add {U : Set (Point n)} {T : ℝ} {a b : ScalarField n}
    (hT : 0 < T) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (ha : ContDiffOn ℝ ∞ a (Cylinder U T)) (hb : ContDiffOn ℝ ∞ b (Cylinder U T))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    jet (Cylinder U T) k (a + b) (x, t) =
      jet (Cylinder U T) k a (x, t) + jet (Cylinder U T) k b (x, t) := by
  rw [jet_time_apply (u := a + b) hT hS (ha.add hb) hx k ht,
    jet_time_apply hT hS ha hx k ht, jet_time_apply hT hS hb hx k ht]
  exact iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hT)
    ((smooth_time ha hx).of_le (finite_le_smooth k) t ht)
    ((smooth_time hb hx).of_le (finite_le_smooth k) t ht)

private theorem jet_sub {U : Set (Point n)} {T : ℝ} {a b : ScalarField n}
    (hT : 0 < T) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (ha : ContDiffOn ℝ ∞ a (Cylinder U T)) (hb : ContDiffOn ℝ ∞ b (Cylinder U T))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    jet (Cylinder U T) k (a - b) (x, t) =
      jet (Cylinder U T) k a (x, t) - jet (Cylinder U T) k b (x, t) := by
  rw [jet_time_apply (u := a - b) hT hS (ha.sub hb) hx k ht,
    jet_time_apply hT hS ha hx k ht, jet_time_apply hT hS hb hx k ht]
  exact iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hT)
    ((smooth_time ha hx).of_le (finite_le_smooth k) t ht)
    ((smooth_time hb hx).of_le (finite_le_smooth k) t ht)

private theorem jet_succ {S : Set (Point n × ℝ)} {u : ScalarField n} (k : ℕ) :
    jet S k (partialWithin S (0, 1) u) = jet S (k + 1) u :=
  (Function.iterate_succ_apply (partialWithin S (0, 1)) k u).symm

private theorem jet_const_time_product {U : Set (Point n)} {T : ℝ} {a w : ScalarField n}
    (hT : 0 < T) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (ha : ContDiffOn ℝ ∞ a (Cylinder U T)) (hw : ContDiffOn ℝ ∞ w (Cylinder U T))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    jet (Cylinder U T) k (a * w) (x, t) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * jet (Cylinder U T) (k - j)
        (a * freeze t (jet (Cylinder U T) j w)) (x, t) := by
  rw [mul_comm a w, jet_time_apply (u := w * a) hT hS (hw.mul ha) hx k ht]
  have hsW := smooth_time hw hx
  have hsA := smooth_time ha hx
  change iteratedDerivWithin k ((fun s => w (x, s)) * (fun s => a (x, s))) (Icc 0 T) t = _
  rw [iteratedDerivWithin_mul ht (uniqueDiffOn_Icc hT)
    ((hsW.of_le (finite_le_smooth k)) t ht) ((hsA.of_le (finite_le_smooth k)) t ht)]
  apply Finset.sum_congr rfl
  intro j _
  rw [jet_time_apply (u := a * freeze t (jet (Cylinder U T) j w)) hT hS
      (ha.mul (freeze_smooth (jet_smooth hS hw j) ht)) hx _ ht]
  change _ = _ * iteratedDerivWithin _ (fun s => a (x, s) *
    jet (Cylinder U T) j w (x, t)) (Icc 0 T) t
  rw [iteratedDerivWithin_mul_const_field, jet_time_apply hT hS hw hx j ht]
  ring

private theorem jet_sum {U : Set (Point n)} {T : ℝ} {ι : Type*} {I : Finset ι}
    {w : ι → ScalarField n} (hT : 0 < T) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (hw : ∀ i ∈ I, ContDiffOn ℝ ∞ (w i) (Cylinder U T))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    jet (Cylinder U T) k (fun z => ∑ i ∈ I, w i z) (x, t) =
      ∑ i ∈ I, jet (Cylinder U T) k (w i) (x, t) := by
  rw [jet_time_apply hT hS (ContDiffOn.sum hw) hx k ht]
  rw [iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Icc hT)
    (fun i hi => ((smooth_time (hw i hi) hx).of_le (finite_le_smooth k)) t ht)]
  exact Finset.sum_congr rfl (fun i hi => (jet_time hT hS (hw i hi) hx k ht).symm)

private noncomputable def spaceDerivative (S : Set (Point n × ℝ))
    (directions : List (Fin n)) (u : ScalarField n) : ScalarField n :=
  directions.foldr (spacePart S) u

private theorem spaceDerivative_smooth {S : Set (Point n × ℝ)} {u : ScalarField n}
    (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ ∞ u S) (directions : List (Fin n)) :
    ContDiffOn ℝ ∞ (spaceDerivative S directions u) S := by
  induction directions with
  | nil => exact hu
  | cons i l ih => exact partial_smooth hS ih _

private theorem spaceDerivative_congr {S : Set (Point n × ℝ)} {u v : ScalarField n}
    (h : EqOn u v S) (directions : List (Fin n)) :
    EqOn (spaceDerivative S directions u) (spaceDerivative S directions v) S := by
  induction directions with
  | nil => exact h
  | cons i l ih => exact partial_congr ih _

private theorem jet_spaceDerivative {U : Set (Point n)} {T : ℝ} {u : ScalarField n}
    (hU : IsOpen U) (hT : 0 < T) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T)) (directions : List (Fin n)) (k : ℕ) :
    EqOn (jet (Cylinder U T) k (spaceDerivative (Cylinder U T) directions u))
      (spaceDerivative (Cylinder U T) directions (jet (Cylinder U T) k u)) (Cylinder U T) := by
  induction directions with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    exact (jet_partial hU hT hS (spaceDerivative_smooth hS hu l) _ k).trans (partial_congr ih _)

private theorem spaceDerivative_freeze {U : Set (Point n)} {T t : ℝ} {u : ScalarField n}
    (hC : UniqueDiffOn ℝ (closure U)) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T)) (ht : t ∈ Icc 0 T)
    (directions : List (Fin n)) :
    EqOn (spaceDerivative (Cylinder U T) directions (freeze t u))
      (freeze t (spaceDerivative (Cylinder U T) directions u)) (Cylinder U T) := by
  induction directions with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    exact (partial_congr ih _).trans (spacePart_freeze hC (spaceDerivative_smooth hS hu l) ht i)

private abbrev SpatialIndex (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n ⊕ Unit)

/-- Coefficients of the spatial operator after applying the product rule. -/
private noncomputable def spatialCoefficient (S : Set (Point n × ℝ)) (A : Coefficients n) :
    SpatialIndex n → ScalarField n
  | .inl (i, j) => -A.a i j
  | .inr (.inl i) => fun z => A.b i z - ∑ j, spacePart S j (A.a i j) z
  | .inr (.inr ()) => A.c

private def spatialDirections : SpatialIndex n → List (Fin n)
  | .inl (i, j) => [j, i]
  | .inr (.inl i) => [i]
  | .inr (.inr ()) => []

private noncomputable def spatialField (S : Set (Point n × ℝ)) (A : Coefficients n)
    (u : ScalarField n) : ScalarField n :=
  fun z => ∑ i : SpatialIndex n, spatialCoefficient S A i z * spaceDerivative S (spatialDirections i) u z

private theorem spatialField_congr {S : Set (Point n × ℝ)} {A : Coefficients n}
    {u v : ScalarField n} (h : EqOn u v S) : EqOn (spatialField S A u) (spatialField S A v) S :=
  fun z hz => Finset.sum_congr rfl fun i _ =>
    congrArg (spatialCoefficient S A i z * ·) (spaceDerivative_congr h (spatialDirections i) hz)

private theorem spatialCoefficient_smooth {S : Set (Point n × ℝ)} {A : Coefficients n}
    (hS : UniqueDiffOn ℝ S) (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) S)
    (hb : ∀ i, ContDiffOn ℝ ∞ (A.b i) S) (hc : ContDiffOn ℝ ∞ A.c S)
    (i : SpatialIndex n) : ContDiffOn ℝ ∞ (spatialCoefficient S A i) S := by
  rcases i with ⟨i, j⟩ | i | ⟨⟩
  · exact (ha i j).neg
  · exact (hb i).sub (ContDiffOn.sum fun j _ => partial_smooth hS (ha i j) (Pi.single j 1, 0))
  · exact hc

private theorem spatialField_smooth {S : Set (Point n × ℝ)} {A : Coefficients n}
    {u : ScalarField n} (hS : UniqueDiffOn ℝ S)
    (hA : ∀ i, ContDiffOn ℝ ∞ (spatialCoefficient S A i) S)
    (hu : ContDiffOn ℝ ∞ u S) : ContDiffOn ℝ ∞ (spatialField S A u) S := by
  exact ContDiffOn.sum (fun i _ => (hA i).mul (spaceDerivative_smooth hS hu (spatialDirections i)))

/-- Differentiate the spatial operator in time, freezing each time derivative of the input
at the evaluation time in the corresponding summand. -/
private theorem jet_spatialField {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {u : ScalarField n} (hU : IsOpen U) (hT : 0 < T)
    (hC : UniqueDiffOn ℝ (closure U)) (hS : UniqueDiffOn ℝ (Cylinder U T))
    (hA : ∀ i, ContDiffOn ℝ ∞ (spatialCoefficient (Cylinder U T) A i) (Cylinder U T))
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T))
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    jet (Cylinder U T) k (spatialField (Cylinder U T) A u) (x, t) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * jet (Cylinder U T) (k - j)
        (spatialField (Cylinder U T) A (freeze t (jet (Cylinder U T) j u))) (x, t) := by
  let S := Cylinder U T
  let a := spatialCoefficient S A
  let D := fun i => spaceDerivative S (spatialDirections i)
  have hsD (i) {w : ScalarField n} (hw : ContDiffOn ℝ ∞ w S) : ContDiffOn ℝ ∞ (D i w) S :=
    spaceDerivative_smooth hS hw _
  have hd (i j) : EqOn (freeze t (jet S j (D i u))) (D i (freeze t (jet S j u))) S :=
    (freeze_congr (jet_spaceDerivative hU hT hS hu _ j) ht).trans
      (spaceDerivative_freeze hC hS (jet_smooth hS hu j) ht _).symm
  calc
    _ = ∑ i : SpatialIndex n, jet S k (a i * D i u) (x, t) :=
      jet_sum (I := Finset.univ) (w := fun i => a i * D i u) hT hS
        (fun i _ => (hA i).mul (hsD i hu)) hx ht k
    _ = ∑ i : SpatialIndex n, ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        jet S (k - j) (a i * D i (freeze t (jet S j u))) (x, t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [jet_const_time_product hT hS (hA i) (hsD i hu) hx ht k]
      refine Finset.sum_congr rfl fun j _ => congrArg ((k.choose j : ℝ) * ·) ?_
      exact jet_congr (fun z hz => congrArg (a i z * ·) (hd i j hz)) (k - j) ⟨hx, ht⟩
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      exact congrArg ((k.choose j : ℝ) * ·) (jet_sum
        (I := Finset.univ) (w := fun i => a i * D i (freeze t (jet S j u)))
        hT hS (fun i _ => (hA i).mul (hsD i (freeze_smooth (jet_smooth hS hu j) ht)))
        hx ht (k - j)).symm

private theorem spatialField_eq_spatial {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {u : ScalarField n} (hU : IsOpen U) (hC : UniqueDiffOn ℝ (closure U))
    (hS : UniqueDiffOn ℝ (Cylinder U T))
    (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T))
    (hu : ContDiffOn ℝ ∞ u (Cylinder U T))
    {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialField (Cylinder U T) A u (x, t) = spatial A t (fun y => u (y, t)) x := by
  let S := Cylinder U T
  let z := (x, t)
  have hz : z ∈ S := ⟨subset_closure hx, ht⟩
  have hd (i) : dx i (fun y => u (y, t)) x = spacePart S i u z :=
    (partial_space hU hC hu i hx ht).symm
  have hflux (i j) :
      dx j (fun y => A.a i j (y, t) * dx i (fun y' => u (y', t)) y) x =
      A.a i j z * spacePart S j (spacePart S i u) z +
        spacePart S j (A.a i j) z * spacePart S i u z := by
    let F : ScalarField n := A.a i j * spacePart S i u
    have hsi := partial_smooth hS hu (Pi.single i 1, 0)
    have hF : ContDiffOn ℝ ∞ F S := (ha i j).mul hsi
    have hEq : (fun y => A.a i j (y, t) * dx i (fun y' => u (y', t)) y) =ᶠ[𝓝 x]
        (fun y => F (y, t)) := mem_of_superset (hU.mem_nhds hx) fun y hy => by
      exact congrArg (A.a i j (y, t) * ·) (partial_space hU hC hu i hy ht).symm
    calc
      _ = dx j (fun y => F (y, t)) x := by
        rw [dx, dx, hEq.fderiv_eq]
      _ = spacePart S j F z := (partial_space hU hC hF j hx ht).symm
      _ = _ := by
        unfold spacePart partialWithin
        rw [show F = A.a i j * spacePart S i u from rfl,
          fderivWithin_mul (hS z hz) ((ha i j).differentiableOn (by simp) z hz)
            (hsi.differentiableOn (by simp) z hz)]
        simp only [partialWithin, S, add_apply, smul_apply, smul_eq_mul]
        exact congrArg₂ (· + ·) rfl (mul_comm _ _)
  change spatialField S A u z = _
  unfold spatialField spatial
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    spatialCoefficient, spatialDirections, spaceDerivative, List.foldr_cons, List.foldr_nil,
    Pi.neg_apply, Fintype.sum_unique, hflux, hd, neg_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  ring

/-- The initial time derivatives of a smooth Dirichlet solution satisfy compatibility at
every order. The argument uses the PDE and smoothness on the closed cylinder. -/
private theorem compatible_of_solution {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {f u : ScalarField n} {g : Point n → ℝ} (hU : IsOpen U) (hB : SmoothBoundary U)
    (hT : 0 < T) (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T))
    (hb : ∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T))
    (hc : ContDiffOn ℝ ∞ A.c (Cylinder U T)) (hf : ContDiffOn ℝ ∞ f (Cylinder U T))
    (hg : ContDiffOn ℝ ∞ g (closure U)) (hu : ContDiffOn ℝ ∞ u (Cylinder U T))
    (hPDE : ∀ x ∈ U, ∀ t ∈ Ioo 0 T,
      deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t))
    (hboundary : ∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u (x, t) = 0)
    (hinitial : ∀ x ∈ U, u (x, 0) = g x) : Compatible U T A f g := by
  let S := Cylinder U T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hC := uniqueDiffOn_space hU hB
  have hS : UniqueDiffOn ℝ S := hC.prod (uniqueDiffOn_Icc hT)
  let v := fun k x => jet S k u (x, 0)
  have hv (k) : ContDiffOn ℝ ∞ (v k) (closure U) := smooth_space (jet_smooth hS hu k) h0
  refine ⟨v, ?_, ?_, ?_⟩
  · exact EqOn.of_subset_closure hinitial (hv 0).continuousOn hg.continuousOn
      subset_closure Subset.rfl
  · intro k
    refine ⟨(hv k).continuousOn, fun x hx => ?_⟩
    rw [show v k x = jet S k u (x, 0) from rfl,
      jet_time_apply hT hS hu (frontier_subset_closure hx) k h0,
      iteratedDerivWithin_congr (hboundary x hx) h0, iteratedDerivWithin_fun_const_zero]
  have hA := spatialCoefficient_smooth hS ha hb hc
  let L := spatialField S A u
  let ut := partialWithin S (0, 1) u
  have hL : ContDiffOn ℝ ∞ L S := spatialField_smooth hS hA hu
  have hut : ContDiffOn ℝ ∞ ut S := partial_smooth hS hu _
  have hP : EqOn (ut + L) f (U ×ˢ Ioo 0 T) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht' := Ioo_subset_Icc_self ht
    change ut (x, t) + L (x, t) = f (x, t)
    rw [show ut (x, t) = _ from partial_time hT hu (subset_closure hx) ht',
      derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self),
      show L (x, t) = _ from spatialField_eq_spatial hU hC hS ha hu hx ht']
    exact hPDE x hx t ht
  have hP' : EqOn (ut + L) f S := hP.of_subset_closure (hut.add hL).continuousOn
    hf.continuousOn (Set.prod_mono subset_closure Ioo_subset_Icc_self) (cylinder_closure hT).ge
  intro k x hx
  have hx' := subset_closure hx
  have hz : (x, (0 : ℝ)) ∈ S := ⟨hx', h0⟩
  have hjet := jet_congr hP' k hz
  rw [jet_add hT hS hut hL hx' h0 k, jet_time_apply hT hS hf hx' k h0,
    show jet S k ut (x, 0) = v (k + 1) x from congrFun (jet_succ k) (x, 0)] at hjet
  refine Eq.trans (congrArg (v (k + 1) x + ·) ?_) hjet
  rw [show jet S k L (x, 0) = _ from jet_spatialField hU hT hC hS hA hu hx' h0 k]
  refine Finset.sum_congr rfl fun j _ => congrArg ((k.choose j : ℝ) * ·) ?_
  let w := freeze 0 (jet S j u)
  have hw := freeze_smooth (jet_smooth hS hu j) h0
  have hLw := spatialField_smooth hS hA hw
  have heq : EqOn (fun t => spatialField S A w (x, t))
      (fun t => spatial A t (v j) x) (Icc 0 T) := by
    intro t ht
    exact spatialField_eq_spatial hU hC hS ha hw hx ht
  exact ((jet_time_apply hT hS hLw hx' (k - j) h0).trans
    (iteratedDerivWithin_congr heq h0)).symm

private theorem fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (d e : E) :
    fderiv ℝ (fun y => fderiv ℝ w y d) x e = fderiv ℝ (fderiv ℝ w) x e d := by
  have h := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply h (differentiableAt_const d)]
  simp

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Calculus/DerivativeTest.lean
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

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/PDE/LaplaceMaximumPrinciple.lean
private theorem hessian_diagonal_nonpos {w : Point n → ℝ} {x : Point n}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (d : Point n) :
    fderiv ℝ (fderiv ℝ w) x d d ≤ 0 := by
  let line : ℝ → Point n := fun s => x + s • d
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

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/PDE/MaximumPrinciple/NonDivergence/Basic.lean
private theorem weighted_hessian_nonpos {w : Point n → ℝ} {x : Point n}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (a : Fin n → Fin n → ℝ)
    (ha : ∀ v : Point n, 0 ≤ ∑ i, ∑ j, a i j * v i * v j) :
    (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) ≤ 0 := by
  classical
  let H := fderiv ℝ (fderiv ℝ w) x
  let e : Fin n → Point n := fun i => Pi.single i 1
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => -H (e j) (e i)
  have hM : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      simpa [M] using hw.isSymmSndFDerivAt (by simp) (e i) (e j)
    have sum_repr (p : Point n) : ∑ i, p i • e i = p := by
      simpa only [e, Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr p
    have hcoord (p q : Point n) : H p q = ∑ i, ∑ j, p i * q j * H (e i) (e j) := by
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
    exact neg_nonneg.mpr (hessian_diagonal_nonpos hw hmax v)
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

private noncomputable def spatialExpanded (A : Coefficients n) (t : ℝ)
    (w : Point n → ℝ) (x : Point n) : ℝ :=
  -(∑ i, ∑ j, A.a i j (x, t) * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) +
    (∑ i, (A.b i (x, t) - ∑ j, dx j (fun y => A.a i j (y, t)) x) * dx i w x) +
    A.c (x, t) * w x

private theorem spatial_eq_expanded {A : Coefficients n} {t : ℝ} {w : Point n → ℝ} {x : Point n}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => A.a i j (y, t)) x)
    (hw : ContDiffAt ℝ 2 w x) :
    spatial A t w x = spatialExpanded A t w x := by
  have hflux (i j : Fin n) :
      dx j (fun y => A.a i j (y, t) * dx i w y) x =
      A.a i j (x, t) * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1) +
        dx j (fun y => A.a i j (y, t)) x * dx i w x := by
    have hd : DifferentiableAt ℝ (dx i w) x :=
      ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    change fderiv ℝ (fun y => A.a i j (y, t) * dx i w y) x (Pi.single j 1) = _
    rw [fderiv_fun_mul (ha i j) hd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact congrArg₂ (· + ·) (congrArg (A.a i j (x, t) * ·) (fderiv_eval hw _ _)) (mul_comm _ _)
  simp only [spatial, spatialExpanded, hflux, Finset.sum_add_distrib,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- Spatial operator in nondivergence form, with the sign convention `u_t + L u = F`. -/
private noncomputable def spatialNondivergence (A : Coefficients n) (t : ℝ)
    (w : Point n → ℝ) (x : Point n) : ℝ :=
  -(∑ i, ∑ j, A.a i j (x, t) * fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) +
  (∑ i, A.b i (x, t) * dx i w x) + A.c (x, t) * w x

private noncomputable def nondivergenceCoefficients (S : Set (Point n × ℝ))
    (A : Coefficients n) : Coefficients n where
  a i j z := (A.a i j z + A.a j i z) / 2
  b i z := A.b i z - ∑ j, partialWithin S (Pi.single j 1, 0) (A.a i j) z
  c := A.c

private theorem sum_symmetric_part_mul {s h : Fin n → Fin n → ℝ} (hh : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j, ((s i j + s j i) / 2) * h i j) = ∑ i, ∑ j, s i j * h i j := by
  have hswap : (∑ i, ∑ j, s j i * h i j) = ∑ i, ∑ j, s i j * h i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (s i j * ·) (hh j i)
  calc
    _ = ((∑ i, ∑ j, s i j * h i j) + ∑ i, ∑ j, s j i * h i j) / 2 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hswap]; ring

/-- Transferring the coefficient divergence into the drift gives a symmetric nondivergence
operator with the same parabolicity constant. -/
private theorem exists_symmetric_nondivergence {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    (hU : IsOpen U) (hB : SmoothBoundary U) (hab : a < b) (m : ℕ)
    (hpar : UniformlyParabolic A (Slab U a b))
    (ha : ∀ i j, ContDiffOn ℝ (↑(m + 1) : ℕ∞ω) (A.a i j) (Slab U a b))
    (hb : ∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) (Slab U a b))
    (hc : ContDiffOn ℝ (m : ℕ∞ω) A.c (Slab U a b)) :
    ∃ B : Coefficients n, UniformlyParabolic B (Slab U a b) ∧
      (∀ i j, B.a i j = B.a j i) ∧
      (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (B.a i j) (Slab U a b)) ∧
      (∀ i, ContDiffOn ℝ (m : ℕ∞ω) (B.b i) (Slab U a b)) ∧
      ContDiffOn ℝ (m : ℕ∞ω) B.c (Slab U a b) ∧
      ∀ x ∈ U, ∀ t ∈ Icc a b, ∀ w : Point n → ℝ,
        ContDiffAt ℝ 2 w x → spatial A t w x = spatialNondivergence B t w x := by
  let S := Slab U a b
  let B := nondivergenceCoefficients S A
  have hC := uniqueDiffOn_space hU hB
  have hS : UniqueDiffOn ℝ S := hC.prod (uniqueDiffOn_Icc hab)
  have hm : (m : ℕ∞ω) ≤ (↑(m + 1) : ℕ∞ω) := by
    exact_mod_cast (Nat.le_succ m)
  have haD (i j : Fin n) : DifferentiableOn ℝ (A.a i j) S :=
    (ha i j).differentiableOn (by simp)
  have hpr : UniformlyParabolic B S := by
    obtain ⟨θ, hθ, hθA⟩ := hpar
    refine ⟨θ, hθ, fun z hz ξ => ?_⟩
    have H := sum_symmetric_part_mul (s := fun i j => A.a i j z)
      (h := fun i j => ξ i * ξ j) (fun i j => mul_comm _ _)
    change θ * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, ((A.a i j z + A.a j i z) / 2) * ξ i * ξ j
    simp only [← mul_assoc] at H
    exact H ▸ hθA z hz ξ
  refine ⟨B, hpr, fun i j => funext (fun z => congrArg (· / 2) (add_comm _ _)),
    fun i j => (((ha i j).of_le hm).add ((ha j i).of_le hm)).div_const _,
    ?_, hc, ?_⟩
  · intro i
    refine (hb i).sub (ContDiffOn.sum fun j _ => ?_)
    exact ((ha i j).fderivWithin hS (by norm_cast)).clm_apply contDiffOn_const
  intro x hx t ht w hw
  have hda (i j : Fin n) : DifferentiableAt ℝ (fun y => A.a i j (y, t)) x :=
    ((haD i j).comp ((show Differentiable ℝ (fun y : Point n => (y, t)) from
      differentiable_id.prodMk (differentiable_const t)).differentiableOn)
      (fun _ hy => ⟨subset_closure hy, ht⟩) x hx).differentiableAt (hU.mem_nhds hx)
  have hb' (i : Fin n) :
      B.b i (x, t) = A.b i (x, t) - ∑ j, dx j (fun y => A.a i j (y, t)) x := by
    change A.b i (x, t) - ∑ j, partialWithin S (Pi.single j 1, 0) (A.a i j) (x, t) = _
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [partial_spaceWithin hC (haD i j) _ (subset_closure hx) ht,
        fderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hx) subset_closure), dx]
  rw [spatial_eq_expanded hda hw]
  have H := sum_symmetric_part_mul (s := fun i j => A.a i j (x, t))
    (h := fun i j => fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1))
    (fun i j => hw.isSymmSndFDerivAt (by simp) _ _)
  simp only [spatialExpanded, spatialNondivergence, hb']
  change _ = -(∑ i, ∑ j, ((A.a i j (x, t) + A.a j i (x, t)) / 2) *
      fderiv ℝ (fderiv ℝ w) x (Pi.single j 1) (Pi.single i 1)) + _ + _
  rw [H]
  rfl

private theorem spatial_sub {A : Coefficients n} {t : ℝ} {u v : Point n → ℝ} {x : Point n}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => A.a i j (y, t)) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    spatial A t (fun y => u y - v y) x = spatial A t u x - spatial A t v x := by
  rw [spatial_eq_expanded ha (hu.sub hv), spatial_eq_expanded ha hu, spatial_eq_expanded ha hv]
  have heq : fderiv ℝ (fun y => u y - v y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y - fderiv ℝ v y := by
    filter_upwards [locally_differentiable hu, locally_differentiable hv] with y hy hy'
    exact fderiv_fun_sub hy hy'
  have hgrad (i) : dx i (fun y => u y - v y) x = dx i u x - dx i v x := by
    simp only [dx, heq.self_of_nhds, sub_apply]
  have hH := heq.fderiv_eq.trans (fderiv_fun_sub
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)))
  simp only [spatialExpanded, hgrad, hH, sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem space_contDiffAt {U : Set (Point n)} {I : Set ℝ} {t : ℝ} {w : ScalarField n}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w (closure U ×ˢ I)) (ht : t ∈ I)
    {x : Point n} (hx : x ∈ U) : ContDiffAt ℝ 2 (fun y => w (y, t)) x :=
  ((hw.comp (contDiff_prodMk_left t).contDiffOn
    (fun _ hy => ⟨subset_closure hy, ht⟩)) x hx).contDiffAt (hU.mem_nhds hx)

private theorem time_differentiableAt {U : Set (Point n)} {I : Set ℝ} {t : ℝ} {w : ScalarField n}
    (hw : ContDiffOn ℝ 2 w (closure U ×ˢ I)) (ht : t ∈ I) (hI : I ∈ 𝓝 t)
    {x : Point n} (hx : x ∈ closure U) : DifferentiableAt ℝ (fun s => w (x, s)) t :=
  (((hw.comp (contDiff_prodMk_right x).contDiffOn
    (fun _ hs => ⟨hx, hs⟩)) t ht).contDiffAt hI).differentiableAt (by norm_num)

private theorem time_differentiableAt_cyl {U : Set (Point n)} {T t : ℝ} {w : ScalarField n}
    (hw : ContDiffOn ℝ 2 w (Cylinder U T)) (ht : t ∈ Ioo 0 T)
    {x : Point n} (hx : x ∈ closure U) : DifferentiableAt ℝ (fun s => w (x, s)) t :=
  time_differentiableAt hw (Ioo_subset_Icc_self ht)
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self) hx

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/UniformlyParabolicMaximumPrinciple.lean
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

private theorem nondivergence_nonpos_of_subsolution {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    {w : ScalarField n} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hpar : UniformlyParabolic A (Slab U a b))
    (hc : ContinuousOn A.c (Slab U a b))
    (hw : ContinuousOn w (Slab U a b))
    (hwx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hwt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => w (x, r)) t)
    (hPDE : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => w (x, s)) t + spatialNondivergence A t (fun y => w (y, t)) x ≤ 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, w (x, t) ≤ 0)
    (hinit : ∀ x ∈ closure U, w (x, a) ≤ 0) :
    ∀ x ∈ U, ∀ t ∈ Ioo a b, w (x, t) ≤ 0 := by
  intro x hx t ht
  by_contra! hpos
  let S := Slab U a b
  have hp : (x, t) ∈ S := ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨z, hz, hzmin⟩ := (hK.prod isCompact_Icc : IsCompact S).exists_isMinOn ⟨(x, t), hp⟩ hc
  let C := 1 - A.c z
  let W : ScalarField n := fun p => Real.exp (-(C * p.2)) * w p
  have hW : ContinuousOn W S :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_snd).neg).mul hw
  have hWt : ContinuousOn W (Slab U a t) :=
    hW.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht.2.le))
  obtain ⟨⟨y, s⟩, hys, hmax⟩ := (hK.prod isCompact_Icc : IsCompact (Slab U a t)).exists_isMaxOn
    ⟨(x, t), subset_closure hx, ht.1.le, le_rfl⟩ hWt
  have hys' : (y, s) ∈ S := ⟨hys.1, hys.2.1, hys.2.2.trans ht.2.le⟩
  have hWy : 0 < W (y, s) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hmax (show (x, t) ∈ Slab U a t from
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
    exact le_of_mul_le_mul_left (hmax (show (y', s) ∈ Slab U a t from
      ⟨subset_closure hy', hys.2⟩)) (Real.exp_pos _)
  have hmt (r : ℝ) (hr : r ∈ Icc a s) : W (y, r) ≤ W (y, s) :=
    hmax (show (y, r) ∈ Slab U a t from ⟨hys.1, hr.1, hr.2.trans hys.2.2⟩)
  have hExp : HasDerivAt (fun r => Real.exp (-(C * r)))
      (-C * Real.exp (-(C * s))) s := by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul C).neg.exp)
  have htime := left_deriv_nonneg hs.1
    (hExp.mul (hwt y hy s hs).hasDerivAt) hmt
  have hcd := hwx y hy s hs
  have hgrad (i : Fin n) : dx i (fun p => w (p, s)) y = 0 := by simp [dx, hmx.fderiv_eq_zero]
  obtain ⟨θ, hθ, hell⟩ := hpar
  have hhess := weighted_hessian_nonpos hcd hmx (fun i j => A.a i j (y, s))
    (fun v => (mul_nonneg hθ.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans
      (hell (y, s) hys' v))
  have hpde := hPDE y hy s hs
  rw [spatialNondivergence] at hpde
  simp only [hgrad, mul_zero, Finset.sum_const_zero, add_zero] at hpde
  have hcmin : A.c z ≤ A.c (y, s) := hzmin hys'
  have hγ : 0 < C + A.c (y, s) := by dsimp [C]; linarith only [hcmin]
  have hdt : 0 ≤ deriv (fun r => w (y, r)) s - C * w (y, s) := by
    apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (-(C * s)))
    change 0 ≤ (-C * Real.exp (-(C * s))) * w (y, s) +
      Real.exp (-(C * s)) * deriv (fun r => w (y, r)) s at htime
    linarith only [htime]
  nlinarith only [hpde, hhess, hdt, mul_pos hγ hwy]

private theorem nonpos_of_subsolution {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    {w : ScalarField n} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hpar : UniformlyParabolic A (Slab U a b))
    (ha : ∀ x ∈ U, ∀ t ∈ Ioo a b, ∀ i j, DifferentiableAt ℝ (fun y => A.a i j (y, t)) x)
    (hc : ContinuousOn A.c (Slab U a b))
    (hw : ContinuousOn w (Slab U a b))
    (hwx : ∀ x ∈ U, ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hwt : ∀ x ∈ U, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun r => w (x, r)) t)
    (hPDE : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => w (x, s)) t + spatial A t (fun y => w (y, t)) x ≤ 0)
    (hlat : ∀ x ∈ frontier U, ∀ t ∈ Icc a b, w (x, t) ≤ 0)
    (hinit : ∀ x ∈ closure U, w (x, a) ≤ 0) :
    ∀ x ∈ U, ∀ t ∈ Ioo a b, w (x, t) ≤ 0 := by
  let B : Coefficients n :=
    ⟨A.a, fun i z => A.b i z - ∑ j, dx j (fun y => A.a i j (y, z.2)) z.1, A.c⟩
  refine nondivergence_nonpos_of_subsolution (A := B) hU hUb hpar hc hw hwx hwt ?_ hlat hinit
  intro x hx t ht
  rw [← show spatial A t (fun y => w (y, t)) x =
    spatialNondivergence B t (fun y => w (y, t)) x from
      spatial_eq_expanded (ha x hx t ht) (hwx x hx t ht)]
  exact hPDE x hx t ht

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicContinuationProof/Uniqueness.lean#L222

/-- The PDE and boundary data shared by smooth and finite-regularity solutions. -/
private def SolvesDirichletOn (U : Set (Point n)) (a b : ℝ) (A : Coefficients n)
    (f : ScalarField n) (g : Point n → ℝ) (u : ScalarField n) : Prop :=
  (∀ x ∈ U, ∀ t ∈ Ioo a b,
    deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t)) ∧
  (∀ x ∈ frontier U, ∀ t ∈ Icc a b, u (x, t) = 0) ∧
  (∀ x ∈ U, u (x, a) = g x)

private abbrev SolvesDirichlet (U : Set (Point n)) (T : ℝ) := SolvesDirichletOn U 0 T

private theorem solution_le_on {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    {f u v : ScalarField n} {g : Point n → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hab : a < b)
    (hpar : UniformlyParabolic A (Slab U a b))
    (ha : ∀ i j, ContDiffOn ℝ 2 (A.a i j) (closure U ×ˢ Ioo a b))
    (hc : ContinuousOn A.c (Slab U a b))
    (hu0 : ContinuousOn u (Slab U a b)) (hv0 : ContinuousOn v (Slab U a b))
    (hu : ContDiffOn ℝ 2 u (closure U ×ˢ Ioo a b)) (hv : ContDiffOn ℝ 2 v (closure U ×ˢ Ioo a b))
    (hsu : SolvesDirichletOn U a b A f g u) (hsv : SolvesDirichletOn U a b A f g v) :
    ∀ x ∈ U, ∀ t ∈ Ioo a b, u (x, t) ≤ v (x, t) := by
  have h0 : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hinit :
      EqOn (fun x => u (x, a)) (fun x => v (x, a)) (closure U) := by
    have H : EqOn (fun x => u (x, a)) (fun x => v (x, a)) U :=
      fun x hx => (hsu.2.2 x hx).trans (hsv.2.2 x hx).symm
    exact H.of_subset_closure
      (hu0.comp (by fun_prop) (fun _ hx => ⟨hx, h0⟩))
      (hv0.comp (by fun_prop) (fun _ hx => ⟨hx, h0⟩))
      subset_closure Subset.rfl
  have hpde : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      deriv (fun s => u (x, s) - v (x, s)) t +
        spatial A t (fun y => u (y, t) - v (y, t)) x ≤ 0 := by
    intro x hx t ht
    have ht' := isOpen_Ioo.mem_nhds ht
    have hda (i j) := (space_contDiffAt hU (ha i j) ht hx).differentiableAt (by norm_num)
    rw [deriv_fun_sub (time_differentiableAt hu ht ht' (subset_closure hx))
      (time_differentiableAt hv ht ht' (subset_closure hx)),
      spatial_sub hda (space_contDiffAt hU hu ht hx) (space_contDiffAt hU hv ht hx),
      sub_add_sub_comm, hsu.1 x hx t ht, hsv.1 x hx t ht, sub_self]
  intro x hx t ht
  exact sub_nonpos.mp (nonpos_of_subsolution hU hUb hpar
    (fun y hy s hs i j => (space_contDiffAt hU (ha i j) hs hy).differentiableAt (by norm_num))
    hc (hu0.sub hv0)
    (fun y hy s hs => space_contDiffAt hU (hu.sub hv) hs hy)
    (fun y hy s hs => time_differentiableAt (hu.sub hv) hs (isOpen_Ioo.mem_nhds hs) (subset_closure hy))
    hpde
    (fun y hy s hs => sub_nonpos.mpr ((hsu.2.1 y hy s hs).trans (hsv.2.1 y hy s hs).symm).le)
    (fun y hy => sub_nonpos.mpr (hinit hy).le) x hx t ht)

/-- Two classical solutions with the same data agree on the closed cylinder. -/
private theorem solution_unique_on {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    {f u v : ScalarField n} {g : Point n → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hab : a < b)
    (hpar : UniformlyParabolic A (Slab U a b))
    (ha : ∀ i j, ContDiffOn ℝ 2 (A.a i j) (closure U ×ˢ Ioo a b))
    (hc : ContinuousOn A.c (Slab U a b))
    (hu0 : ContinuousOn u (Slab U a b)) (hv0 : ContinuousOn v (Slab U a b))
    (hu : ContDiffOn ℝ 2 u (closure U ×ˢ Ioo a b)) (hv : ContDiffOn ℝ 2 v (closure U ×ˢ Ioo a b))
    (hsu : SolvesDirichletOn U a b A f g u) (hsv : SolvesDirichletOn U a b A f g v) :
    EqOn u v (Slab U a b) := by
  have h : EqOn u v (U ×ˢ Ioo a b) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact le_antisymm (solution_le_on hU hUb hab hpar ha hc hu0 hv0 hu hv hsu hsv x hx t ht)
      (solution_le_on hU hUb hab hpar ha hc hv0 hu0 hv hu hsv hsu x hx t ht)
  exact h.of_subset_closure hu0 hv0
    (Set.prod_mono subset_closure Ioo_subset_Icc_self) (cylinder_closure hab).ge

private theorem solution_unique {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {f u v : ScalarField n} {g : Point n → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hT : 0 < T)
    (hpar : UniformlyParabolic A (Cylinder U T))
    (ha : ∀ i j, ContDiffOn ℝ 2 (A.a i j) (Cylinder U T))
    (hc : ContinuousOn A.c (Cylinder U T))
    (hu : ContDiffOn ℝ 2 u (Cylinder U T)) (hv : ContDiffOn ℝ 2 v (Cylinder U T))
    (hsu : SolvesDirichlet U T A f g u) (hsv : SolvesDirichlet U T A f g v) :
    EqOn u v (Cylinder U T) := by
  have hsub : closure U ×ˢ Ioo 0 T ⊆ Cylinder U T := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  exact solution_unique_on hU hUb hT hpar (fun i j => (ha i j).mono hsub) hc
    hu.continuousOn hv.continuousOn (hu.mono hsub) (hv.mono hsub) hsu hsv

/-- Existence at each finite order and uniqueness give a single smooth solution. -/
private theorem exists_smooth_of_finite {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {f : ScalarField n} {g : Point n → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hT : 0 < T)
    (hpar : UniformlyParabolic A (Cylinder U T))
    (ha : ∀ i j, ContDiffOn ℝ 2 (A.a i j) (Cylinder U T))
    (hc : ContinuousOn A.c (Cylinder U T))
    (hfinite : ∀ k : ℕ, ∃ u : ScalarField n,
      ContDiffOn ℝ (↑(k + 2) : ℕ∞ω) u (Cylinder U T) ∧ SolvesDirichlet U T A f g u) :
    ∃ u : ScalarField n, ContDiffOn ℝ ∞ u (Cylinder U T) ∧ SolvesDirichlet U T A f g u := by
  obtain ⟨u, hu, hsu⟩ := hfinite 0
  refine ⟨u, contDiffOn_infty.mpr (fun k => ?_), hsu⟩
  obtain ⟨v, hv, hsv⟩ := hfinite k
  have hv2 : ContDiffOn ℝ 2 v (Cylinder U T) := hv.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hEq := solution_unique hU hUb hT hpar ha hc hu hv2 hsu hsv
  exact (hv.of_le (by exact_mod_cast (Nat.le_add_right k 2))).congr hEq

/-- The recurrence determines smooth time jets on the closed spatial domain. -/
private theorem compatibility_jets_smooth {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {f : ScalarField n} {g : Point n → ℝ} {v : ℕ → Point n → ℝ}
    (hU : IsOpen U) (hB : SmoothBoundary U) (hT : 0 < T)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T))
    (hb : ∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T))
    (hc : ContDiffOn ℝ ∞ A.c (Cylinder U T)) (hf : ContDiffOn ℝ ∞ f (Cylinder U T))
    (hg : ContDiffOn ℝ ∞ g (closure U)) (hinit : EqOn (v 0) g (closure U))
    (hv : ∀ k, ContinuousOn (v k) (closure U))
    (hrec : ∀ k : ℕ, ∀ x ∈ U,
      v (k + 1) x + (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * iteratedDerivWithin (k - j)
          (fun t => spatial A t (v j) x) (Icc 0 T) 0) =
        iteratedDerivWithin k (fun t => f (x, t)) (Icc 0 T) 0) :
    ∀ k, ContDiffOn ℝ ∞ (v k) (closure U) := by
  let S := Cylinder U T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hC := uniqueDiffOn_space hU hB
  have hS : UniqueDiffOn ℝ S := hC.prod (uniqueDiffOn_Icc hT)
  have hA := spatialCoefficient_smooth hS ha hb hc
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact hg.congr hinit
    | succ k =>
      let V : ℕ → ScalarField n := fun j z => v j z.1
      let L := fun j => spatialField S A (V j)
      have hL (j) (hj : j ∈ Finset.range (k + 1)) : ContDiffOn ℝ ∞ (L j) S :=
        spatialField_smooth hS hA
          ((ih j (Finset.mem_range.mp hj)).comp contDiffOn_fst fun _ hz => hz.1)
      let R : ScalarField n := fun z => jet S k f z - ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * jet S (k - j) (L j) z
      have hR : ContDiffOn ℝ ∞ R S :=
        (jet_smooth hS hf k).sub (ContDiffOn.sum fun j hj =>
          contDiffOn_const.mul (jet_smooth hS (hL j hj) (k - j)))
      have hR0 := smooth_space hR h0
      apply hR0.congr
      refine EqOn.of_subset_closure (s := U) ?_ (hv _) hR0.continuousOn subset_closure Subset.rfl
      intro x hx
      change v (k + 1) x = jet S k f (x, 0) - _
      rw [jet_time_apply hT hS hf (subset_closure hx) k h0]
      refine (eq_sub_of_add_eq (hrec k x hx)).trans (congrArg
        (fun r => iteratedDerivWithin k (fun t => f (x, t)) (Icc 0 T) 0 - r) ?_)
      refine Finset.sum_congr rfl fun j hj => congrArg ((k.choose j : ℝ) * ·) ?_
      have hV : ContDiffOn ℝ ∞ (V j) S :=
        (ih j (Finset.mem_range.mp hj)).comp contDiffOn_fst fun _ hz => hz.1
      have hEq : EqOn (fun t => L j (x, t)) (fun t => spatial A t (v j) x) (Icc 0 T) :=
        fun t ht => spatialField_eq_spatial hU hC hS ha hV hx ht
      exact ((jet_time_apply hT hS (hL j hj) (subset_closure hx) (k - j) h0).trans
        (iteratedDerivWithin_congr hEq h0)).symm

private noncomputable def timePolynomial (v : ℕ → Point n → ℝ) (N : ℕ) : ScalarField n :=
  fun p => ∑ m ∈ Finset.range (N + 1), p.2 ^ m * (v m p.1 / (m.factorial : ℝ))

private theorem timePolynomial_smooth {U : Set (Point n)} {a b : ℝ} {v : ℕ → Point n → ℝ}
    (hv : ∀ m, ContDiffOn ℝ ∞ (v m) (closure U)) (N : ℕ) :
    ContDiffOn ℝ ∞ (timePolynomial v N) (Slab U a b) := by
  refine ContDiffOn.sum fun m _ => (contDiffOn_snd.pow m).mul ?_
  exact ((hv m).comp contDiffOn_fst (fun _ hz => hz.1)).div_const _

private theorem timePolynomial_jet {U : Set (Point n)} {a b : ℝ} {v : ℕ → Point n → ℝ}
    {N k : ℕ} (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b) (hS : UniqueDiffOn ℝ (Slab U a b))
    (hv : ∀ m, ContDiffOn ℝ ∞ (v m) (closure U)) (hk : k ≤ N)
    {x : Point n} (hx : x ∈ closure U) :
    jet (Slab U a b) k (timePolynomial v N) (x, 0) = v k x := by
  rw [jet_time_apply hab hS (timePolynomial_smooth hv N) hx k h0]
  let φ : ℕ → ℝ → ℝ := fun m t => t ^ m * (v m x / (m.factorial : ℝ))
  change iteratedDerivWithin k (fun t => ∑ m ∈ Finset.range (N + 1), φ m t) (Icc a b) 0 = _
  rw [iteratedDerivWithin_fun_sum (f := φ) (I := Finset.range (N + 1)) h0 (uniqueDiffOn_Icc hab)
    (fun m _ => ((contDiff_id.pow m).mul contDiff_const : ContDiff ℝ k (φ m)).contDiffWithinAt)]
  have hterm (m : ℕ) :
      iteratedDerivWithin k (φ m) (Icc a b) 0 = if m = k then v k x else 0 := by
    dsimp [φ]
    rw [iteratedDerivWithin_mul_const_field, iteratedDerivWithin_pow h0 (uniqueDiffOn_Icc hab)]
    rcases lt_trichotomy m k with h | rfl | h
    · simp [h.ne, Nat.descFactorial_of_lt h]
    · have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, if_true]
      rw [mul_comm, div_mul_cancel₀ _ hm]
    · simp [h.ne', zero_pow (Nat.sub_ne_zero_of_lt h)]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_range_succ_iff.mpr hk, if_true]

private theorem centeredPolynomial_jet {U : Set (Point n)} {a b s : ℝ}
    {v : ℕ → Point n → ℝ} {m j : ℕ} (hC : UniqueDiffOn ℝ (closure U))
    (hab : a < b) (hs : s ∈ Icc a b) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (closure U))
    (hj : j ≤ m) {x : Point n} (hx : x ∈ closure U) :
    jet (Slab U a b) j (fun z => timePolynomial v m (z.1, z.2 - s)) (x, s) = v j x := by
  have hI : a - s < b - s := sub_lt_sub_right hab s
  have h0 : (0 : ℝ) ∈ Icc (a - s) (b - s) := ⟨sub_nonpos.mpr hs.1, sub_nonneg.mpr hs.2⟩
  have hsm : ContDiffOn ℝ ∞ (fun z => timePolynomial v m (z.1, z.2 - s)) (Slab U a b) :=
    (timePolynomial_smooth hv m (a := a - s) (b := b - s)).comp
      (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
      (fun z hz => ⟨hz.1, sub_le_sub_right hz.2.1 s, sub_le_sub_right hz.2.2 s⟩)
  rw [jet_time_apply hab (hC.prod (uniqueDiffOn_Icc hab)) hsm hx j hs]
  rw [congrFun (iteratedDerivWithin_comp_sub_const (f := fun t => timePolynomial v m (x, t))
    (n := j) (s := Icc a b) s) s, sub_self]
  have hset : -s +ᵥ Icc a b = Icc (a - s) (b - s) := by
    change (fun t : ℝ => -s + t) '' Icc a b = _
    rw [image_const_add_Icc]
    congr 1 <;> ring
  rw [hset, ← jet_time_apply hI (hC.prod (uniqueDiffOn_Icc hI))
      (timePolynomial_smooth hv m) hx j h0]
  exact timePolynomial_jet hI h0 (hC.prod (uniqueDiffOn_Icc hI)) hv hj hx

/-- Finite-order extension in time. When the initial time derivatives through order `m`
vanish, the extension is identically zero for times up to the initial time. -/
private theorem exists_time_extension {U : Set (Point n)} {a b : ℝ} {f : ScalarField n}
    (hU : IsOpen U) (hB : SmoothBoundary U) (hab : a < b) (m : ℕ)
    (hf : ContDiffOn ℝ ∞ f (Slab U a b)) :
    ∃ F : ScalarField n, ContDiffOn ℝ (m : ℕ∞ω) F (Slab U (a - 1) (b + 1)) ∧
      EqOn F f (Slab U a b) ∧
      ((∀ j ≤ m, ∀ x ∈ closure U, iteratedDerivWithin j (fun t => f (x, t)) (Icc a b) a = 0) →
        ∀ x ∈ closure U, ∀ t ≤ a, F (x, t) = 0) := by
  have hC := uniqueDiffOn_space hU hB
  have hS : UniqueDiffOn ℝ (Slab U a b) := hC.prod (uniqueDiffOn_Icc hab)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let v (s : ℝ) (j : ℕ) (x : Point n) := jet (Slab U a b) j f (x, s)
  let P (s : ℝ) : ScalarField n := fun z => timePolynomial (v s) m (z.1, z.2 - s)
  have hv (s : ℝ) (hs : s ∈ Icc a b) (j : ℕ) :
      ContDiffOn ℝ ∞ (v s j) (closure U) := smooth_space (jet_smooth hS hf j) hs
  have hP (s : ℝ) (hs : s ∈ Icc a b) (c d : ℝ) : ContDiffOn ℝ ∞ (P s) (Slab U c d) :=
    (timePolynomial_smooth (hv s hs) m (a := c - s) (b := d - s)).comp
      (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
      (fun z hz => ⟨hz.1, sub_le_sub_right hz.2.1 s, sub_le_sub_right hz.2.2 s⟩)
  have hlt : a - 1 < a := sub_lt_self _ zero_lt_one
  have hgt : b < b + 1 := lt_add_of_pos_right _ zero_lt_one
  have hPa (x : Point n) (hx : x ∈ closure U) : P a (x, a) = f (x, a) := by
    simpa only [jet, Function.iterate_zero, id_eq, v, P] using
      centeredPolynomial_jet hC hlt ⟨hlt.le, le_rfl⟩ (hv a ha) (Nat.zero_le m) hx
  let F : ScalarField n := fun z => if z.2 < a then P a z else if z.2 ≤ b then f z else P b z
  have hFleft : ContDiffOn ℝ (m : ℕ∞ω) F (Slab U (a - 1) b) := by
    refine (contDiffOn_time_glue hU hC hlt hab m (hP a ha _ _) hf
      (fun j hj x hx => centeredPolynomial_jet hC hlt ⟨hlt.le, le_rfl⟩ (hv a ha) hj hx)).congr ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases lt_trichotomy t a with h | rfl | h
    · simp [F, h, h.le]
    · simpa only [F, lt_irrefl, if_false, hab.le, if_true, le_refl] using (hPa x hx).symm
    · simp [F, h.not_gt, h.not_ge, ht.2]
  have hFright : ContDiffOn ℝ (m : ℕ∞ω) F (Slab U a (b + 1)) := by
    refine (contDiffOn_time_glue hU hC hab hgt m hf (hP b hb _ _)
      (fun j hj x hx =>
        (centeredPolynomial_jet hC hgt ⟨le_rfl, hgt.le⟩ (hv b hb) hj hx).symm)).congr ?_
    intro z hz
    exact if_neg hz.2.1.not_gt
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h : z.2 < b
    · apply (hFleft z ⟨hz.1, hz.2.1, h.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin (s := Slab U (a - 1) (b + 1)),
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds h)] with y hy hyt
      exact ⟨hy.1, hy.2.1, (show y.2 < b from hyt).le⟩
    · have h' := hab.trans_le (le_of_not_gt h)
      apply (hFright z ⟨hz.1, h'.le, hz.2.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin (s := Slab U (a - 1) (b + 1)),
        mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds h')] with y hy hyt
      exact ⟨hy.1, (show a < y.2 from hyt).le, hy.2.2⟩
  · intro z hz
    simp [F, hz.2.1.not_gt, hz.2.2]
  · intro hflat x hx t ht
    rcases ht.eq_or_lt with rfl | h
    · have hz := hflat 0 (Nat.zero_le m) x hx
      simpa [F, hab.le] using hz
    · change (if t < a then P a (x, t) else _) = _
      rw [if_pos h]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hz : v a j x = 0 := (jet_time_apply hab hS hf hx j ha).trans (hflat j hj' x hx)
      simp [hz]

/-- Uniform parabolicity persists for a short time beyond both endpoints of a closed
interval when the extended coefficients are continuous. -/
private theorem parabolic_on_larger_slab {U : Set (Point n)} {a b : ℝ} {A : Coefficients n}
    (hUb : Bornology.IsBounded U) (hab : a < b)
    (hA : ∀ i j, ContinuousOn (A.a i j) (Slab U (a - 1) (b + 1)))
    (hpar : UniformlyParabolic A (Slab U a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ UniformlyParabolic A (Slab U (a - ε) (b + ε)) := by
  obtain ⟨θ, hθ, hθA⟩ := hpar
  let K := closure U ×ˢ Metric.sphere (0 : Point n) 1
  let Q := K ×ˢ Icc (a - 1) (b + 1)
  let G : (Point n × Point n) × ℝ → ℝ := fun p =>
    (∑ i, ∑ j, A.a i j (p.1.1, p.2) * p.1.2 i * p.1.2 j) - (θ / 2) * ∑ i, (p.1.2 i) ^ 2
  have hK : IsCompact K := hUb.isCompact_closure.prod (isCompact_sphere _ _)
  have hmap : MapsTo (fun p : (Point n × Point n) × ℝ => (p.1.1, p.2))
      Q (Slab U (a - 1) (b + 1)) := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hG : ContinuousOn G Q := by
    have hproj : Continuous (fun p : (Point n × Point n) × ℝ => (p.1.1, p.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    have hvec (i : Fin n) : ContinuousOn (fun p : (Point n × Point n) × ℝ => p.1.2 i) Q :=
      ((continuous_apply i).comp continuous_fst.snd).continuousOn
    have hleft (i j : Fin n) : ContinuousOn (fun p : (Point n × Point n) × ℝ =>
        A.a i j (p.1.1, p.2) * p.1.2 i * p.1.2 j) Q :=
      (((hA i j).comp hproj.continuousOn hmap).mul (hvec i)).mul (hvec j)
    have hright (i : Fin n) : ContinuousOn (fun p : (Point n × Point n) × ℝ =>
        (p.1.2 i) ^ 2) Q := (hvec i).pow 2
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hleft i j).sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => hright i))
  have hJ : Icc a b ⊆ Icc (a - 1) (b + 1) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hG (Ioi 0) isOpen_Ioi
  have hKO : K ×ˢ Icc a b ⊆ O := by
    intro p hp
    have hpQ : p ∈ Q := ⟨hp.1, hJ hp.2⟩
    have hξ : p.1.2 ≠ 0 := by
      have h := hp.1.2
      intro hzero
      simp [hzero] at h
    have hs : 0 < ∑ i, (p.1.2 i) ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, p.1.2 i ≠ 0 := by
        by_contra! h
        exact hξ (funext h)
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hpos : 0 < G p := by
      have h := hθA (p.1.1, p.2) ⟨hp.1.1, hp.2⟩ p.1.2
      dsimp [G]
      nlinarith only [h, mul_pos hθ hs]
    exact (show p ∈ O ∩ Q from hOeq ▸ ⟨hpos, hpQ⟩).1
  obtain ⟨X, J, _, hJopen, hKX, hJJ, hXJ⟩ :=
    generalized_tube_lemma hK isCompact_Icc hO hKO
  obtain ⟨δ, hδ, hδJ⟩ := isCompact_Icc.exists_cthickening_subset_open hJopen hJJ
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right _ _
  have hε₂ : ε ≤ δ := min_le_left _ _
  have hsmall : Icc (a - ε) (b + ε) ⊆ Icc (a - 1) (b + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hwide : Icc (a - ε) (b + ε) ⊆ J := by
    intro t ht
    apply hδJ
    have hlow : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hhigh : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    by_cases hta : t < a
    · apply Metric.mem_cthickening_of_dist_le t a δ _ hlow
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hta.le)]
      linarith only [ht.1, hε₂]
    by_cases htb : b < t
    · apply Metric.mem_cthickening_of_dist_le t b δ _ hhigh
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htb.le)]
      linarith only [ht.2, hε₂]
    exact Metric.mem_cthickening_of_dist_le t t δ _ ⟨le_of_not_gt hta, le_of_not_gt htb⟩
      (by simpa using hδ.le)
  refine ⟨ε, hε, hε₁, θ / 2, by positivity, ?_⟩
  intro z hz ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let η : Point n := ‖ξ‖⁻¹ • ξ
  have hη : η ∈ Metric.sphere (0 : Point n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show η = _ from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have hQ : ((z.1, η), z.2) ∈ Q := ⟨⟨hz.1, hη⟩, hsmall hz.2⟩
  have hOpoint : ((z.1, η), z.2) ∈ O := hXJ ⟨hKX ⟨hz.1, hη⟩, hwide hz.2⟩
  have hpos : 0 < G ((z.1, η), z.2) :=
    (show ((z.1, η), z.2) ∈ G ⁻¹' Ioi 0 ∩ Q from hOeq.symm ▸ ⟨hOpoint, hQ⟩).1
  have hη' (i : Fin n) : ξ i = ‖ξ‖ * η i := by
    change ξ i = ‖ξ‖ * (‖ξ‖⁻¹ * ξ i)
    rw [← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul]
  have hleft : (∑ i, (ξ i) ^ 2) = ‖ξ‖ ^ 2 * ∑ i, (η i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hη' i, mul_pow]
  have hright : (∑ i, ∑ j, A.a i j z * ξ i * ξ j) =
      ‖ξ‖ ^ 2 * ∑ i, ∑ j, A.a i j z * η i * η j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ξ i = _ from hη' i, show ξ j = _ from hη' j]
    ring
  rw [hleft, hright, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖ξ‖)
  exact sub_nonneg.mp hpos.le

/-- Compatibility supplies a smooth function with the prescribed initial and boundary values.
Subtracting it from the unknown gives homogeneous data and a forcing term whose initial time
derivatives through order `N - 1` all vanish. -/
private theorem exists_compatible_lift {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {f : ScalarField n} {g : Point n → ℝ} (hU : IsOpen U) (hB : SmoothBoundary U) (hT : 0 < T)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T))
    (hb : ∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T))
    (hc : ContDiffOn ℝ ∞ A.c (Cylinder U T)) (hf : ContDiffOn ℝ ∞ f (Cylinder U T))
    (hg : ContDiffOn ℝ ∞ g (closure U)) (hcompat : Compatible U T A f g) (N : ℕ) :
    ∃ w F : ScalarField n,
      ContDiffOn ℝ ∞ w (Cylinder U T) ∧ ContDiffOn ℝ ∞ F (Cylinder U T) ∧
      EqOn (fun x => w (x, 0)) g (closure U) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, w (x, t) = 0) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 T,
        deriv (fun s => w (x, s)) t + spatial A t (fun y => w (y, t)) x + F (x, t) = f (x, t)) ∧
      (∀ k < N, ∀ x ∈ closure U,
        iteratedDerivWithin k (fun t => F (x, t)) (Icc 0 T) 0 = 0) := by
  obtain ⟨v, hvg, hv, hrec⟩ := hcompat
  let S := Cylinder U T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hC := uniqueDiffOn_space hU hB
  have hS : UniqueDiffOn ℝ S := hC.prod (uniqueDiffOn_Icc hT)
  have hA := spatialCoefficient_smooth hS ha hb hc
  have hv' := compatibility_jets_smooth hU hB hT ha hb hc hf hg hvg (fun j => (hv j).1) hrec
  let w := timePolynomial v N
  have hw : ContDiffOn ℝ ∞ w S := timePolynomial_smooth hv' N
  let wt := partialWithin S (0, 1) w
  let L := spatialField S A w
  have hwt : ContDiffOn ℝ ∞ wt S := partial_smooth hS hw _
  have hL : ContDiffOn ℝ ∞ L S := spatialField_smooth hS hA hw
  let F := f - (wt + L)
  have hF : ContDiffOn ℝ ∞ F S := hf.sub (hwt.add hL)
  have hjets (k : ℕ) (hk : k ≤ N) (x : Point n) (hx : x ∈ closure U) :
      jet S k w (x, 0) = v k x := timePolynomial_jet hT h0 hS hv' hk hx
  refine ⟨w, F, hw, hF, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => (hjets 0 (Nat.zero_le N) x hx).trans (hvg hx)
  · intro x hx t _
    exact Finset.sum_eq_zero fun m _ => by simp [(hv m).2 x hx]
  · intro x hx t ht
    have ht' := Ioo_subset_Icc_self ht
    have ht0 : deriv (fun s => w (x, s)) t = wt (x, t) := by
      rw [show wt (x, t) = _ from partial_time hT hw (subset_closure hx) ht',
        derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)]
    rw [ht0, ← spatialField_eq_spatial hU hC hS ha hw hx ht']
    change wt (x, t) + L (x, t) + (f (x, t) - (wt (x, t) + L (x, t))) = f (x, t)
    ring
  intro k hk
  have hsF : ContDiffOn ℝ ∞ (fun x => jet S k F (x, 0)) (closure U) :=
    smooth_space (jet_smooth hS hF k) h0
  have heq : EqOn (fun x => jet S k F (x, 0)) (fun _ => 0) U := by
    intro x hx
    have hx' := subset_closure hx
    change jet S k (f - (wt + L)) (x, 0) = 0
    rw [jet_sub (b := wt + L) hT hS hf (hwt.add hL) hx' h0 k,
      jet_add hT hS hwt hL hx' h0 k,
      show jet S k wt (x, 0) = v (k + 1) x from
        (congrFun (jet_succ k) (x, 0)).trans (hjets (k + 1) (Nat.succ_le_of_lt hk) x hx'),
      jet_time_apply hT hS hf hx' k h0, sub_eq_zero]
    refine (hrec k x hx).symm.trans (congrArg (v (k + 1) x + ·) ?_)
    rw [show jet S k L (x, 0) = _ from jet_spatialField hU hT hC hS hA hw hx' h0 k]
    refine Finset.sum_congr rfl fun j hj => congrArg ((k.choose j : ℝ) * ·) ?_
    have hj' : j ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk.le
    let V : ScalarField n := fun p => v j p.1
    have hV : ContDiffOn ℝ ∞ V S := (hv' j).comp contDiffOn_fst (fun _ hz => hz.1)
    have hEq : EqOn (freeze 0 (jet S j w)) V S := fun z hz => hjets j hj' z.1 hz.1
    have hLV := spatialField_smooth hS hA hV
    have hslice : EqOn (fun t => spatialField S A V (x, t))
        (fun t => spatial A t (v j) x) (Icc 0 T) :=
      fun t ht => spatialField_eq_spatial hU hC hS ha hV hx ht
    exact ((jet_congr (spatialField_congr hEq) (k - j) ⟨hx', h0⟩).trans
      ((jet_time_apply hT hS hLV hx' (k - j) h0).trans (iteratedDerivWithin_congr hslice h0))).symm
  intro x hx
  exact (jet_time_apply hT hS hF hx k h0).symm.trans
    (heq.of_subset_closure hsF.continuousOn continuousOn_const subset_closure Subset.rfl hx)

private theorem spatial_add {A : Coefficients n} {t : ℝ} {u v : Point n → ℝ} {x : Point n}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => A.a i j (y, t)) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    spatial A t (fun y => u y + v y) x = spatial A t u x + spatial A t v x := by
  have h := spatial_sub ha (hu.add hv) hv
  change spatial A t (fun y => u y + v y - v y) x = _ at h
  simp only [add_sub_cancel_right] at h
  linarith only [h]

/-- Finite-order parabolic existence with zero data and vanishing initial forcing derivatives. -/
private def FlatDirichletSolvable (U : Set (Point n)) (T : ℝ) (A : Coefficients n) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ F : ScalarField n, ContDiffOn ℝ ∞ F (Cylinder U T) →
    (∀ j < m, ∀ x ∈ closure U, iteratedDerivWithin j (fun t => F (x, t)) (Icc 0 T) 0 = 0) →
    ∃ v : ScalarField n, ContDiffOn ℝ (↑(k + 2) : ℕ∞ω) v (Cylinder U T) ∧
      SolvesDirichlet U T A F (fun _ => 0) v

/-- Smooth Dirichlet solvability characterized by the compatibility conditions in dimension `n`. -/
private def CompatibilityCharacterizationAt (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (T : ℝ),
    IsOpen U → Bornology.IsBounded U → SmoothBoundary U → 0 < T →
    ∀ (A : Coefficients n) (f : ScalarField n) (g : Point n → ℝ),
    let Q := closure U ×ˢ Icc 0 T
    UniformlyParabolic A Q →
    (∀ i j, ContDiffOn ℝ ∞ (A.a i j) Q) →
    (∀ i, ContDiffOn ℝ ∞ (A.b i) Q) →
    ContDiffOn ℝ ∞ A.c Q → ContDiffOn ℝ ∞ f Q → ContDiffOn ℝ ∞ g (closure U) →
    (Compatible U T A f g ↔
      ∃ u : ScalarField n, ContDiffOn ℝ ∞ u Q ∧
        (∀ x ∈ U, ∀ t ∈ Ioo 0 T,
          deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t)) ∧
        (∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u (x, t) = 0) ∧
        (∀ x ∈ U, u (x, 0) = g x))

/-- Finite-order solvability with flat forcing gives the compatibility theorem in a fixed dimension. -/
private theorem main_at_dimension_of_flat_solvability (n : ℕ)
    (hflat : ∀ (U : Set (Point n)) (T : ℝ),
      IsOpen U → Bornology.IsBounded U → SmoothBoundary U → 0 < T →
      ∀ (A : Coefficients n), UniformlyParabolic A (Cylinder U T) →
      (∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T)) →
      (∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T)) → ContDiffOn ℝ ∞ A.c (Cylinder U T) →
      FlatDirichletSolvable U T A) : CompatibilityCharacterizationAt n := by
  intro U T hU hUb hB hT A f g Q hpar ha hb hc hf hg
  constructor
  · intro hcompat
    have ha2 (i j) : ContDiffOn ℝ 2 (A.a i j) (Cylinder U T) :=
      (ha i j).of_le (finite_le_smooth 2)
    apply exists_smooth_of_finite hU hUb hT hpar ha2 hc.continuousOn
    intro k
    obtain ⟨m, hsolve⟩ := hflat U T hU hUb hB hT A hpar ha hb hc k
    obtain ⟨w, F, hw, hF, hw0, hwlat, hwP, hwflat⟩ :=
      exists_compatible_lift hU hB hT ha hb hc hf hg hcompat m
    obtain ⟨v, hv, hvs⟩ := hsolve F hF hwflat
    have hw2 : ContDiffOn ℝ 2 w (Cylinder U T) := hw.of_le (finite_le_smooth 2)
    have hv2 : ContDiffOn ℝ 2 v (Cylinder U T) :=
      hv.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
    refine ⟨fun p => w p + v p, (hw.of_le (finite_le_smooth (k + 2))).add hv, ?_, ?_, ?_⟩
    · intro x hx t ht
      have hx' := subset_closure hx
      have ht' := Ioo_subset_Icc_self ht
      have hda (i j) := (space_contDiffAt hU (ha2 i j) ht' hx).differentiableAt (by norm_num)
      rw [deriv_fun_add (time_differentiableAt_cyl hw2 ht hx') (time_differentiableAt_cyl hv2 ht hx'),
        spatial_add hda (space_contDiffAt hU hw2 ht' hx) (space_contDiffAt hU hv2 ht' hx),
        add_add_add_comm, hvs.1 x hx t ht]
      exact hwP x hx t ht
    · intro x hx t ht
      change w (x, t) + v (x, t) = 0
      rw [hwlat x hx t ht, hvs.2.1 x hx t ht, add_zero]
    · intro x hx
      change w (x, 0) + v (x, 0) = g x
      rw [hvs.2.2 x hx]
      simpa using hw0 (subset_closure hx)
  · rintro ⟨u, hu, hP, hlat, hinit⟩
    exact compatible_of_solution hU hB hT ha hb hc hf hg hu hP hlat hinit

/-- The finite-order existence theorem for the homogeneous problem with flat forcing
suffices for the compatibility characterization. -/
private theorem main_of_flat_solvability
    (hflat : ∀ (n : ℕ), 0 < n → ∀ (U : Set (Point n)) (T : ℝ),
      IsOpen U → Bornology.IsBounded U → SmoothBoundary U → 0 < T →
      ∀ (A : Coefficients n), UniformlyParabolic A (Cylinder U T) →
      (∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T)) →
      (∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T)) → ContDiffOn ℝ ∞ A.c (Cylinder U T) →
      FlatDirichletSolvable U T A) : type_of% @OMA.S_mo_455308.main :=
  fun n hn => main_at_dimension_of_flat_solvability n (hflat n hn)

private theorem spatial_eq_on_slab {U : Set (Point n)} {I : Set ℝ} {A B : Coefficients n}
    (hU : IsOpen U) (ha : ∀ i j, EqOn (A.a i j) (B.a i j) (closure U ×ˢ I))
    (hb : ∀ i, EqOn (A.b i) (B.b i) (closure U ×ˢ I))
    (hc : EqOn A.c B.c (closure U ×ˢ I)) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ I)
    (w : Point n → ℝ) : spatial A t w x = spatial B t w x := by
  have hflux (i j : Fin n) :
      dx j (fun y => A.a i j (y, t) * dx i w y) x =
        dx j (fun y => B.a i j (y, t) * dx i w y) x := by
    have heq : (fun y => A.a i j (y, t) * dx i w y) =ᶠ[𝓝 x]
        fun y => B.a i j (y, t) * dx i w y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [ha i j ⟨subset_closure hy, ht⟩]
    exact congrArg (fun L : Point n →L[ℝ] ℝ => L (Pi.single j 1)) heq.fderiv_eq
  have hz : (x, t) ∈ closure U ×ˢ I := ⟨subset_closure hx, ht⟩
  simp only [spatial, hflux, fun i => hb i hz, hc hz]

/-- Dirichlet solvability for a forcing term that is zero on an initial time interval.
Differentiability is required on the closed spatial domain at interior times. -/
private def InteriorTimeDirichletSolvable (n k m : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (a s b : ℝ), a < s → s < b →
    IsOpen U → Bornology.IsBounded U → SmoothBoundary U →
    ∀ (A : Coefficients n) (F : ScalarField n),
    UniformlyParabolic A (Slab U a b) →
    (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (A.a i j) (Slab U a b)) →
    (∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) (Slab U a b)) →
    ContDiffOn ℝ (m : ℕ∞ω) A.c (Slab U a b) →
    ContDiffOn ℝ (m : ℕ∞ω) F (Slab U a b) →
    (∀ x ∈ closure U, ∀ t ∈ Icc a s, F (x, t) = 0) →
    ∃ v : ScalarField n, ContinuousOn v (closure U ×ˢ Ico a b) ∧
      ContDiffOn ℝ (↑(k + 2) : ℕ∞ω) v (closure U ×ˢ Ioo a b) ∧
      SolvesDirichletOn U a b A F (fun _ => 0) v

/-- Interior-time solvability yields finite-order solvability on the original closed cylinder
by extending the coefficients and the flat forcing in time and restricting the solution. -/
private theorem flat_solvability_of_interior_time {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hB : SmoothBoundary U) (hT : 0 < T)
    (hpar : UniformlyParabolic A (Cylinder U T))
    (ha : ∀ i j, ContDiffOn ℝ ∞ (A.a i j) (Cylinder U T))
    (hb : ∀ i, ContDiffOn ℝ ∞ (A.b i) (Cylinder U T))
    (hc : ContDiffOn ℝ ∞ A.c (Cylinder U T))
    (hsolve : ∀ k, ∃ m : ℕ, 2 ≤ m ∧ InteriorTimeDirichletSolvable n k m) :
    FlatDirichletSolvable U T A := by
  intro k
  obtain ⟨m, hm, hsolve⟩ := hsolve k
  refine ⟨m + 1, ?_⟩
  intro F hF hFflat
  choose a' ha' hae _ using fun i j => exists_time_extension hU hB hT m (ha i j)
  choose b' hb' hbe _ using fun i => exists_time_extension hU hB hT m (hb i)
  obtain ⟨c', hc', hce, _⟩ := exists_time_extension hU hB hT m hc
  obtain ⟨F', hF', hFe, hFz⟩ := exists_time_extension hU hB hT m hF
  let A' : Coefficients n := ⟨a', b', c'⟩
  have hpar₀ : UniformlyParabolic A' (Cylinder U T) := by
    obtain ⟨θ, hθ, hθA⟩ := hpar
    refine ⟨θ, hθ, fun z hz ξ => ?_⟩
    have heq (i j : Fin n) : A'.a i j z = A.a i j z := hae i j hz
    simpa only [heq] using hθA z hz ξ
  obtain ⟨ε, hε, hε₁, hpar'⟩ :=
    parabolic_on_larger_slab hUb hT (fun i j => (ha' i j).continuousOn) hpar₀
  rw [zero_sub] at hpar'
  have hεt : 0 < T + ε := add_pos hT hε
  have hneg : -ε < 0 := neg_lt_zero.mpr hε
  have hsub : Slab U (-ε) (T + ε) ⊆ Slab U (0 - 1) (T + 1) :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith) (by linarith))
  have hFzero : ∀ x ∈ closure U, ∀ t ∈ Icc (-ε) 0, F' (x, t) = 0 :=
    fun x hx t ht => hFz (fun j hj => hFflat j (Nat.lt_succ_of_le hj)) x hx t ht.2
  obtain ⟨u, hu0, hu, hsu⟩ := hsolve U (-ε) 0 (T + ε) hneg hεt hU hUb hB A' F' hpar'
    (fun i j => (ha' i j).mono hsub) (fun i => (hb' i).mono hsub) (hc'.mono hsub)
    (hF'.mono hsub) hFzero
  have hleft' : closure U ×ˢ Ioo (-ε) 0 ⊆ closure U ×ˢ Ioo (-ε) (T + ε) :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hεt.le)
  have hleft : Slab U (-ε) 0 ⊆ closure U ×ˢ Ico (-ε) (T + ε) := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans_lt hεt⟩
  have hleft₀ : Slab U (-ε) 0 ⊆ Slab U (-ε) (T + ε) :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc_right hεt.le)
  have hleft₂ : closure U ×ˢ Ioo (-ε) 0 ⊆ Slab U (0 - 1) (T + 1) :=
    (Set.prod_mono Subset.rfl Ioo_subset_Icc_self).trans (hleft₀.trans hsub)
  let z : ScalarField n := fun _ => 0
  have hus : SolvesDirichletOn U (-ε) 0 A' z (fun _ => 0) u := by
    refine ⟨?_, fun x hx t ht => hsu.2.1 x hx t (Icc_subset_Icc_right hεt.le ht), hsu.2.2⟩
    intro x hx t ht
    exact (hsu.1 x hx t (Ioo_subset_Ioo_right hεt.le ht)).trans
      (hFzero x (subset_closure hx) t (Ioo_subset_Icc_self ht))
  have hzs : SolvesDirichletOn U (-ε) 0 A' z (fun _ => 0) z := by
    refine ⟨fun x _ t _ => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
    simp [z, spatial, dx]
  have hu2 : ContDiffOn ℝ 2 u (closure U ×ˢ Ioo (-ε) 0) :=
    (hu.mono hleft').of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hA2 (i j : Fin n) : ContDiffOn ℝ 2 (A'.a i j) (closure U ×ˢ Ioo (-ε) 0) :=
    ((ha' i j).mono hleft₂).of_le (by exact_mod_cast hm)
  have heq : EqOn u z (Slab U (-ε) 0) :=
    solution_unique_on hU hUb hneg
      (by obtain ⟨θ, hθ, hθA⟩ := hpar'; exact ⟨θ, hθ, fun p hp => hθA p (hleft₀ hp)⟩)
      hA2 (hc'.continuousOn.mono (hleft₀.trans hsub)) (hu0.mono hleft) continuousOn_const
      hu2 contDiffOn_const hus hzs
  have htarget : Cylinder U T ⊆ closure U ×ˢ Ioo (-ε) (T + ε) := by
    intro p hp
    exact ⟨hp.1, hneg.trans_le hp.2.1, hp.2.2.trans_lt (lt_add_of_pos_right T hε)⟩
  refine ⟨u, hu.mono htarget, ?_, ?_, ?_⟩
  · intro x hx t ht
    have ht' := Ioo_subset_Icc_self ht
    have hts : t ∈ Ioo (-ε) (T + ε) := (htarget (show (x, t) ∈ Cylinder U T from ⟨subset_closure hx, ht'⟩)).2
    rw [← spatial_eq_on_slab hU (A := A') (B := A) hae hbe hce hx ht']
    exact (hsu.1 x hx t hts).trans (hFe ⟨subset_closure hx, ht'⟩)
  · intro x hx t ht
    have hts : t ∈ Ioo (-ε) (T + ε) := (htarget (show (x, t) ∈ Cylinder U T from ⟨frontier_subset_closure hx, ht⟩)).2
    exact hsu.2.1 x hx t (Ioo_subset_Icc_self hts)
  · intro x hx
    exact heq (show (x, (0 : ℝ)) ∈ Slab U (-ε) 0 from ⟨subset_closure hx, hneg.le, le_rfl⟩)

/-- The problem reduces to finite-order Dirichlet solvability with regularity at interior
times and with forcing that is zero on an initial interval. -/
private theorem main_of_interior_time_solvability
    (hsolve : ∀ n : ℕ, 0 < n → ∀ k, ∃ m : ℕ, 2 ≤ m ∧ InteriorTimeDirichletSolvable n k m) :
    type_of% @OMA.S_mo_455308.main :=
  main_of_flat_solvability fun n hn _ _ hU hUb hB hT _ hpar ha hb hc =>
    flat_solvability_of_interior_time hU hUb hB hT hpar ha hb hc (hsolve n hn)

/-- Interior-time solvability for symmetric nondivergence operators. -/
private def SymmetricNondivergenceDirichletSolvable (n k m : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (a s b : ℝ), a < s → s < b →
    IsOpen U → Bornology.IsBounded U → SmoothBoundary U →
    ∀ (A : Coefficients n) (F : ScalarField n),
    UniformlyParabolic A (Slab U a b) →
    (∀ i j, A.a i j = A.a j i) →
    (∀ i j, ContDiffOn ℝ (m : ℕ∞ω) (A.a i j) (Slab U a b)) →
    (∀ i, ContDiffOn ℝ (m : ℕ∞ω) (A.b i) (Slab U a b)) →
    ContDiffOn ℝ (m : ℕ∞ω) A.c (Slab U a b) →
    ContDiffOn ℝ (m : ℕ∞ω) F (Slab U a b) →
    (∀ x ∈ closure U, ∀ t ∈ Icc a s, F (x, t) = 0) →
    ∃ v : ScalarField n, ContinuousOn v (closure U ×ˢ Ico a b) ∧
      ContDiffOn ℝ (↑(k + 2) : ℕ∞ω) v (closure U ×ˢ Ioo a b) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo a b,
        deriv (fun s => v (x, s)) t + spatialNondivergence A t (fun y => v (y, t)) x = F (x, t)) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ (∀ x ∈ U, v (x, a) = 0)

private theorem interior_time_of_symmetric_nondivergence {k m : ℕ}
    (hsolve : SymmetricNondivergenceDirichletSolvable n k m) :
    InteriorTimeDirichletSolvable n k (m + 1) := by
  intro U a s b has hsb hU hUb hB A F hpar ha hb hc hF h0
  have hm : (m : ℕ∞ω) ≤ (↑(m + 1) : ℕ∞ω) := by exact_mod_cast (Nat.le_succ m)
  obtain ⟨B, hpar', hsym, ha', hb', hc', hL⟩ :=
    exists_symmetric_nondivergence hU hB (has.trans hsb) m hpar ha
      (fun i => (hb i).of_le hm) (hc.of_le hm)
  obtain ⟨u, hu0, hu, hPDE, hlat, hinit⟩ :=
    hsolve U a s b has hsb hU hUb hB B F hpar' hsym ha' hb' hc' (hF.of_le hm) h0
  have hu2 : ContDiffOn ℝ 2 u (closure U ×ˢ Ioo a b) :=
    hu.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  refine ⟨u, hu0, hu, ?_, hlat, hinit⟩
  intro x hx t ht
  rw [hL x hx t (Ioo_subset_Icc_self ht) _ (space_contDiffAt hU hu2 ht hx)]
  exact hPDE x hx t ht

private theorem main_of_symmetric_nondivergence_solvability
    (hsolve : ∀ n : ℕ, 0 < n → ∀ k, ∃ m : ℕ, SymmetricNondivergenceDirichletSolvable n k m) :
    type_of% @OMA.S_mo_455308.main := by
  apply main_of_interior_time_solvability
  intro n hn k
  obtain ⟨m, hm⟩ := hsolve n hn k
  have hm' : SymmetricNondivergenceDirichletSolvable n k (max m 1) := by
    intro U a s b has hsb hU hUb hB A F hpar hsym ha hb hc hF h0
    have h : (m : ℕ∞ω) ≤ (↑(max m 1) : ℕ∞ω) := by exact_mod_cast (le_max_left m 1)
    exact hm U a s b has hsb hU hUb hB A F hpar hsym
      (fun i j => (ha i j).of_le h) (fun i => (hb i).of_le h) (hc.of_le h) (hF.of_le h) h0
  exact ⟨max m 1 + 1, by omega, interior_time_of_symmetric_nondivergence hm'⟩

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Calculus/ContDiffGermExtension.lean#L28

-- This is the predicate used by the local variable-coefficient Dirichlet solver in PaperLib.
-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NonlinearParabolicRegularity/SmoothDomain.lean#L79

-- Source: https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/NonlinearParabolicRegularity/ParabolicContinuationProof/SpatialBootstrapCommon.lean#L232

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/PentagonalNumberTheoremAnalytic/QSeries/JTPAnalytic.lean#L218

/-- A common modulus for spatial exponent `1/2` and temporal exponent `1/4`. -/
private noncomputable def parabolicModulus (p q : Point n × ℝ) : ℝ :=
  dist p.1 q.1 ^ (1 / 2 : ℝ) + dist p.2 q.2 ^ (1 / 4 : ℝ)

/-- Parabolic Hölder regularity on the closed slab, measured in the sum of the
spatial and temporal moduli. -/
private def ParabolicHolderOn {E : Type*} [PseudoMetricSpace E]
    (U : Set (Point n)) (a b : ℝ) (f : Point n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Slab U a b, ∀ w ∈ Slab U a b,
    dist (f z) (f w) ≤ K * parabolicModulus z w

namespace ParabolicHolderOn

private theorem mono {E : Type*} [PseudoMetricSpace E] {U : Set (Point n)} {a b c d : ℝ}
    {f : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) (hac : a ≤ c) (hdb : d ≤ b) :
    ParabolicHolderOn U c d f := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, fun z hz w hw => hf z ⟨hz.1, hac.trans hz.2.1, hz.2.2.trans hdb⟩
    w ⟨hw.1, hac.trans hw.2.1, hw.2.2.trans hdb⟩⟩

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

private theorem add {E : Type*} [NormedAddCommGroup E] {U : Set (Point n)} {a b : ℝ}
    {f g : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) (hg : ParabolicHolderOn U a b g) :
    ParabolicHolderOn U a b (f + g) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨K + L, add_nonneg hK hL, fun z hz w hw => ?_⟩
  calc
    dist ((f + g) z) ((f + g) w) ≤ dist (f z) (f w) + dist (g z) (g w) := by
      simp only [Pi.add_apply, dist_eq_norm]
      rw [show (f z + g z) - (f w + g w) = (f z - f w) + (g z - g w) by abel]
      exact norm_add_le _ _
    _ ≤ K * parabolicModulus z w + L * parabolicModulus z w := add_le_add (hf z hz w hw) (hg z hz w hw)
    _ = _ := (add_mul ..).symm

private theorem neg {E : Type*} [NormedAddCommGroup E] {U : Set (Point n)} {a b : ℝ}
    {f : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) : ParabolicHolderOn U a b (-f) := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, fun z hz w hw => by simpa [dist_neg_neg] using hf z hz w hw⟩

private theorem zero {E : Type*} [NormedAddCommGroup E] {U : Set (Point n)} {a b : ℝ} :
    ParabolicHolderOn U a b (0 : Point n × ℝ → E) :=
  ⟨0, le_rfl, by simp⟩

private theorem sum {ι : Type*} {U : Set (Point n)} {a b : ℝ}
    {f : ι → ScalarField n} {s : Finset ι}
    (hf : ∀ i ∈ s, ParabolicHolderOn U a b (f i)) : ParabolicHolderOn U a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (U := U) (a := a) (b := b) (E := ℝ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem mul {U : Set (Point n)} {a b : ℝ} {f g : ScalarField n}
    (hU : Bornology.IsBounded U) (hf : ParabolicHolderOn U a b f)
    (hg : ParabolicHolderOn U a b g) : ParabolicHolderOn U a b (f * g) := by
  have hQ : IsCompact (Slab U a b) := hU.isCompact_closure.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨N, hN⟩ := hQ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  refine ⟨max 0 M * L + max 0 N * K, by positivity, fun z hz w hw => ?_⟩
  have hP : 0 ≤ parabolicModulus z w := by unfold parabolicModulus; positivity
  simp only [Pi.mul_apply, Real.dist_eq] at hf hg ⊢
  calc
    |f z * g z - f w * g w| = |f z * (g z - g w) + (f z - f w) * g w| := by ring_nf
    _ ≤ |f z * (g z - g w)| + |(f z - f w) * g w| := abs_add_le _ _
    _ ≤ max 0 M * (L * parabolicModulus z w) + (K * parabolicModulus z w) * max 0 N := by
      simp only [abs_mul]
      gcongr
      · exact ((Real.norm_eq_abs _).symm ▸ hM z hz).trans (le_max_right _ _)
      · exact hg z hz w hw
      · exact hf z hz w hw
      · exact ((Real.norm_eq_abs _).symm ▸ hN w hw).trans (le_max_right _ _)
    _ = _ := by ring

private theorem eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (Point n)} {a b : ℝ}
    {f : Point n × ℝ → E →L[ℝ] F} (hf : ParabolicHolderOn U a b f) (x : E) :
    ParabolicHolderOn U a b (fun z => f z x) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K * ‖x‖, by positivity, fun z hz w hw => ?_⟩
  calc
    dist (f z x) (f w x) = ‖(f z - f w) x‖ := by rw [sub_apply, dist_eq_norm]
    _ ≤ ‖f z - f w‖ * ‖x‖ := (f z - f w).le_opNorm x
    _ ≤ (K * parabolicModulus z w) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hf z hz w hw) (norm_nonneg _)
    _ = _ := by ring

private theorem freeze {E : Type*} [PseudoMetricSpace E] {U : Set (Point n)} {a b c d t : ℝ}
    {f : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) (ht : t ∈ Icc a b) :
    ParabolicHolderOn U c d (fun z => f (z.1, t)) := by
  obtain ⟨K, hK, hf⟩ := hf
  refine ⟨K, hK, fun z hz w hw => (hf (z.1, t) ⟨hz.1, ht⟩ (w.1, t) ⟨hw.1, ht⟩).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hK
  simp only [parabolicModulus, dist_self, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), add_zero]
  exact le_add_of_nonneg_right (by positivity)

private theorem glue {E : Type*} [PseudoMetricSpace E] {U : Set (Point n)} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {f : Point n × ℝ → E}
    (hf : ParabolicHolderOn U a c f) (hg : ParabolicHolderOn U c b f) : ParabolicHolderOn U a b f := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  have hM (z w : Point n × ℝ) : 0 ≤ parabolicModulus z w := by unfold parabolicModulus; positivity
  have hcross (z : Point n × ℝ) (hz : z ∈ Slab U a c)
      (w : Point n × ℝ) (hw : w ∈ Slab U c b) :
      dist (f z) (f w) ≤ (K + L) * parabolicModulus z w := by
    let v := (w.1, c)
    have hv : v ∈ Slab U a c := ⟨hw.1, hac, le_rfl⟩
    have hv' : v ∈ Slab U c b := ⟨hw.1, le_rfl, hcb⟩
    have h₁ : dist z.2 c ≤ dist z.2 w.2 := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2.2),
        abs_of_nonpos (sub_nonpos.mpr (hz.2.2.trans hw.2.1))]
      linarith only [hw.2.1]
    have h₂ : dist c w.2 ≤ dist z.2 w.2 := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hw.2.1),
        abs_of_nonpos (sub_nonpos.mpr (hz.2.2.trans hw.2.1))]
      linarith only [hz.2.2]
    have hMv : parabolicModulus z v ≤ parabolicModulus z w := by
      change dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 c ^ (1 / 4 : ℝ) ≤ _
      exact add_le_add le_rfl (Real.rpow_le_rpow dist_nonneg h₁ (by norm_num))
    have hMv' : parabolicModulus v w ≤ parabolicModulus z w := by
      simp only [parabolicModulus, v, dist_self, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_add]
      exact (Real.rpow_le_rpow dist_nonneg h₂ (by norm_num)).trans (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ dist (f z) (f v) + dist (f v) (f w) := dist_triangle _ _ _
      _ ≤ K * parabolicModulus z v + L * parabolicModulus v w := add_le_add (hf z hz v hv) (hg v hv' w hw)
      _ ≤ K * parabolicModulus z w + L * parabolicModulus z w := by gcongr
      _ = _ := (add_mul ..).symm
  refine ⟨K + L, add_nonneg hK hL, fun z hz w hw => ?_⟩
  rcases Icc_subset_Icc_union_Icc (b := c) hz.2 with hz' | hz' <;>
    rcases Icc_subset_Icc_union_Icc (b := c) hw.2 with hw' | hw'
  · exact (hf z ⟨hz.1, hz'⟩ w ⟨hw.1, hw'⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (hM z w))
  · exact hcross z ⟨hz.1, hz'⟩ w ⟨hw.1, hw'⟩
  · simpa only [dist_comm, show parabolicModulus w z = parabolicModulus z w by
      simp only [parabolicModulus, dist_comm]] using hcross w ⟨hw.1, hw'⟩ z ⟨hz.1, hz'⟩
  · exact (hg z ⟨hz.1, hz'⟩ w ⟨hw.1, hw'⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (hM z w))

private theorem congr {E : Type*} [PseudoMetricSpace E] {U : Set (Point n)} {a b : ℝ}
    {f g : Point n × ℝ → E} (hf : ParabolicHolderOn U a b f) (h : EqOn f g (Slab U a b)) :
    ParabolicHolderOn U a b g := by
  obtain ⟨K, hK, hf⟩ := hf
  exact ⟨K, hK, fun z hz w hw => by rw [← h hz, ← h hw]; exact hf z hz w hw⟩

end ParabolicHolderOn

/-- The spatial derivatives through order two and the first time derivative of a
classical parabolic solution, represented by continuous fields on the closed slab. -/
private structure ParabolicJet (n : ℕ) where
  value : ScalarField n
  gradient : Point n × ℝ → Point n →L[ℝ] ℝ
  hessian : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ
  time : ScalarField n

namespace ParabolicJet

variable {U : Set (Point n)} {a b c : ℝ}

/-- Equations specifying the derivatives of a parabolic jet and their Hölder regularity. -/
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

/-- Continuous parabolic jet fields, as required by the local spatial bootstrap. -/
private structure ContinuousRegular (u : ParabolicJet n) (U : Set (Point n)) (a b : ℝ) : Prop where
  value_continuousOn : ContinuousOn u.value (Slab U a b)
  gradient_continuousOn : ContinuousOn u.gradient (Slab U a b)
  hessian_continuousOn : ContinuousOn u.hessian (Slab U a b)
  time_continuousOn : ContinuousOn u.time (Slab U a b)
  dx : ∀ z ∈ Slab U a b,
    HasFDerivWithinAt (fun x => u.value (x, z.2)) (u.gradient z) (closure U) z.1
  dxx : ∀ z ∈ Slab U a b,
    HasFDerivWithinAt (fun x => u.gradient (x, z.2)) (u.hessian z) (closure U) z.1
  dt : ∀ z ∈ Slab U a b,
    HasDerivWithinAt (fun t => u.value (z.1, t)) (u.time z) (Icc a b) z.2

private theorem Regular.continuousRegular {u : ParabolicJet n} (hu : u.Regular U a b) :
    u.ContinuousRegular U a b :=
  ⟨hu.value_holder.continuousOn, hu.gradient_holder.continuousOn,
    hu.hessian_holder.continuousOn, hu.time_holder.continuousOn, hu.dx, hu.dxx, hu.dt⟩

/-- Evaluate the spatial operator using the jet, including at the lateral boundary. -/
private noncomputable def spatial (A : Coefficients n) (u : ParabolicJet n) : ScalarField n :=
  fun z => -(∑ i, ∑ j, A.a i j z * u.hessian z (Pi.single j 1) (Pi.single i 1)) +
    (∑ i, A.b i z * u.gradient z (Pi.single i 1)) + A.c z * u.value z

private noncomputable def freeze (u : ParabolicJet n) (t : ℝ) : ParabolicJet n :=
  ⟨fun z => u.value (z.1, t), fun z => u.gradient (z.1, t), fun z => u.hessian (z.1, t), 0⟩

private noncomputable def add (u v : ParabolicJet n) : ParabolicJet n :=
  ⟨u.value + v.value, u.gradient + v.gradient, u.hessian + v.hessian, u.time + v.time⟩

private noncomputable def paste (u v : ParabolicJet n) (c : ℝ) : ParabolicJet n := by
  classical
  exact ⟨fun z => if z.2 ≤ c then u.value z else v.value z,
    fun z => if z.2 ≤ c then u.gradient z else v.gradient z,
    fun z => if z.2 ≤ c then u.hessian z else v.hessian z,
    fun z => if z.2 ≤ c then u.time z else v.time z⟩

private theorem regular_freeze {u : ParabolicJet n} (hu : u.Regular U a b)
    {t c d : ℝ} (ht : t ∈ Icc a b) : (u.freeze t).Regular U c d := by
  refine ⟨hu.value_holder.freeze ht, hu.gradient_holder.freeze ht, hu.hessian_holder.freeze ht,
    ParabolicHolderOn.zero, fun z hz => hu.dx (z.1, t) ⟨hz.1, ht⟩,
    fun z hz => hu.dxx (z.1, t) ⟨hz.1, ht⟩, fun z _ => ?_⟩
  exact hasDerivWithinAt_const z.2 (Icc c d) (u.value (z.1, t))

private theorem regular_add {u v : ParabolicJet n} (hu : u.Regular U a b) (hv : v.Regular U a b) :
    (u.add v).Regular U a b :=
  ⟨hu.value_holder.add hv.value_holder, hu.gradient_holder.add hv.gradient_holder,
    ParabolicHolderOn.add (E := Point n →L[ℝ] (Point n →L[ℝ] ℝ))
      hu.hessian_holder hv.hessian_holder, hu.time_holder.add hv.time_holder,
    fun z hz => (hu.dx z hz).add (hv.dx z hz), fun z hz => (hu.dxx z hz).add (hv.dxx z hz),
    fun z hz => (hu.dt z hz).add (hv.dt z hz)⟩

private theorem spatial_add (A : Coefficients n) (u v : ParabolicJet n) (z : Point n × ℝ) :
    (u.add v).spatial A z = u.spatial A z + v.spatial A z := by
  simp [spatial, add, mul_add, Finset.sum_add_distrib]
  ring

private theorem spatial_holder (hU : Bornology.IsBounded U) {A : Coefficients n} {u : ParabolicJet n}
    (ha : ∀ i j, ParabolicHolderOn U a b (A.a i j)) (hb : ∀ i, ParabolicHolderOn U a b (A.b i))
    (hc : ParabolicHolderOn U a b A.c) (hu : u.Regular U a b) : ParabolicHolderOn U a b (u.spatial A) := by
  let e (i : Fin n) : Point n := Pi.single i 1
  have h₁ (i : Fin n) : ParabolicHolderOn U a b (fun z => u.gradient z (e i)) :=
    hu.gradient_holder.eval (e i)
  have h₂ (j i : Fin n) : ParabolicHolderOn U a b (fun z => u.hessian z (e j) (e i)) := by
    have H := ParabolicHolderOn.eval (E := Point n) (F := Point n →L[ℝ] ℝ) hu.hessian_holder (e j)
    exact H.eval (e i)
  have hp := ParabolicHolderOn.sum (s := Finset.univ) fun i _ =>
    ParabolicHolderOn.sum (s := Finset.univ) fun j _ => (ha i j).mul hU (h₂ j i)
  have hq := ParabolicHolderOn.sum (s := Finset.univ) fun i _ => (hb i).mul hU (h₁ i)
  refine ((hp.neg.add hq).add (hc.mul hU hu.value_holder)).congr ?_
  intro z _
  simp only [spatial, e, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_apply]

private theorem zero_spatial_jet {v : ParabolicJet n} (hD : UniqueDiffOn ℝ (closure U))
    (hv : v.Regular U c b) (hcb : c ≤ b) (h0 : ∀ x ∈ closure U, v.value (x, c) = 0) :
    ∀ x ∈ closure U, v.gradient (x, c) = 0 ∧ v.hessian (x, c) = 0 := by
  have ht : c ∈ Icc c b := ⟨le_rfl, hcb⟩
  have hg (x : Point n) (hx : x ∈ closure U) : v.gradient (x, c) = 0 := by
    have H := (hasFDerivWithinAt_const (𝕜 := ℝ) (c := (0 : ℝ)) x (closure U)).congr'
      h0 hx
    exact ((hv.dx (x, c) ⟨hx, ht⟩).fderivWithin (hD x hx)).symm.trans
      (H.fderivWithin (hD x hx))
  intro x hx
  have H := (hasFDerivWithinAt_const (𝕜 := ℝ) (c := (0 : Point n →L[ℝ] ℝ))
    x (closure U)).congr' hg hx
  exact ⟨hg x hx, ((hv.dxx (x, c) ⟨hx, ht⟩).fderivWithin (hD x hx)).symm.trans
    (H.fderivWithin (hD x hx))⟩

private theorem paste_time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hac : a ≤ c) (hcb : c ≤ b) {f g : ℝ → E} {t : ℝ} {D : E} (ht : t ∈ Icc a b)
    (hfg : f c = g c)
    (h₁ : t ∈ Icc a c → HasDerivWithinAt f D (Icc a c) t)
    (h₂ : t ∈ Icc c b → HasDerivWithinAt g D (Icc c b) t) :
    HasDerivWithinAt (fun r => if r ≤ c then f r else g r) D (Icc a b) t := by
  have hl (ht' : t ∈ Icc a c) : HasDerivWithinAt (fun r => if r ≤ c then f r else g r) D (Icc a c) t :=
    (h₁ ht').congr_of_mem (fun r hr => if_pos hr.2) ht'
  have hr (ht' : t ∈ Icc c b) : HasDerivWithinAt (fun r => if r ≤ c then f r else g r) D (Icc c b) t :=
    (h₂ ht').congr_of_mem (fun r (hr : r ∈ Icc c b) => by
    rcases hr.1.eq_or_lt with he | he
    · rw [← he, if_pos le_rfl, hfg]
    · exact if_neg he.not_ge) ht'
  rcases lt_trichotomy t c with h | rfl | h
  · have H := hl ⟨ht.1, h.le⟩
    exact H.congr_set (by
      filter_upwards [eventually_lt_nhds h] with r hr
      apply propext
      change r ∈ Icc a c ↔ r ∈ Icc a b
      simp only [mem_Icc, hr.le, hr.le.trans hcb, and_true])
  · exact (Icc_union_Icc_eq_Icc hac hcb) ▸ (hl ⟨hac, le_rfl⟩).union (hr ⟨le_rfl, hcb⟩)
  · have H := hr ⟨h.le, ht.2⟩
    exact H.congr_set (by
      filter_upwards [eventually_gt_nhds h] with r hr
      apply propext
      change r ∈ Icc c b ↔ r ∈ Icc a b
      simp only [mem_Icc, hr.le, hac.trans hr.le, true_and])

private theorem paste_left {u v : ParabolicJet n} {z : Point n × ℝ} (hz : z.2 ≤ c) :
    (u.paste v c).value z = u.value z ∧ (u.paste v c).gradient z = u.gradient z ∧
    (u.paste v c).hessian z = u.hessian z ∧ (u.paste v c).time z = u.time z := by
  simp [paste, hz]

private theorem paste_right {u v : ParabolicJet n} {z : Point n × ℝ} (hz : c ≤ z.2)
    (hmatch : ∀ x ∈ closure U, u.value (x, c) = v.value (x, c) ∧
      u.gradient (x, c) = v.gradient (x, c) ∧ u.hessian (x, c) = v.hessian (x, c) ∧
      u.time (x, c) = v.time (x, c)) (hx : z.1 ∈ closure U) :
    (u.paste v c).value z = v.value z ∧ (u.paste v c).gradient z = v.gradient z ∧
    (u.paste v c).hessian z = v.hessian z ∧ (u.paste v c).time z = v.time z := by
  rcases z with ⟨x, t⟩
  change c ≤ t at hz
  rcases hz.eq_or_lt with he | ht
  · subst t
    simpa [paste] using hmatch x hx
  · simp [paste, ht.not_ge]

private theorem regular_paste {u v : ParabolicJet n} (hac : a ≤ c) (hcb : c ≤ b)
    (hu : u.Regular U a c) (hv : v.Regular U c b)
    (hmatch : ∀ x ∈ closure U, u.value (x, c) = v.value (x, c) ∧
      u.gradient (x, c) = v.gradient (x, c) ∧ u.hessian (x, c) = v.hessian (x, c) ∧
      u.time (x, c) = v.time (x, c)) : (u.paste v c).Regular U a b := by
  have hl : ∀ z ∈ Slab U a c,
      (u.paste v c).value z = u.value z ∧ (u.paste v c).gradient z = u.gradient z ∧
      (u.paste v c).hessian z = u.hessian z ∧ (u.paste v c).time z = u.time z :=
    fun _ hz => paste_left hz.2.2
  have hr : ∀ z ∈ Slab U c b,
      (u.paste v c).value z = v.value z ∧ (u.paste v c).gradient z = v.gradient z ∧
      (u.paste v c).hessian z = v.hessian z ∧ (u.paste v c).time z = v.time z :=
    fun _ hz => paste_right hz.2.1 hmatch hz.1
  refine ⟨.glue hac hcb (hu.value_holder.congr fun z hz => (hl z hz).1.symm)
      (hv.value_holder.congr fun z hz => (hr z hz).1.symm),
    .glue hac hcb (hu.gradient_holder.congr fun z hz => (hl z hz).2.1.symm)
      (hv.gradient_holder.congr fun z hz => (hr z hz).2.1.symm),
    .glue hac hcb (hu.hessian_holder.congr fun z hz => (hl z hz).2.2.1.symm)
      (hv.hessian_holder.congr fun z hz => (hr z hz).2.2.1.symm),
    .glue hac hcb (hu.time_holder.congr fun z hz => (hl z hz).2.2.2.symm)
      (hv.time_holder.congr fun z hz => (hr z hz).2.2.2.symm), ?_, ?_, ?_⟩
  · intro z hz
    rcases Icc_subset_Icc_union_Icc (b := c) hz.2 with ht | ht
    · rw [(hl z ⟨hz.1, ht⟩).2.1]
      exact (hu.dx z ⟨hz.1, ht⟩).congr' (fun x hx => (hl (x, z.2) ⟨hx, ht⟩).1) hz.1
    · rw [(hr z ⟨hz.1, ht⟩).2.1]
      exact (hv.dx z ⟨hz.1, ht⟩).congr' (fun x hx => (hr (x, z.2) ⟨hx, ht⟩).1) hz.1
  · intro z hz
    rcases Icc_subset_Icc_union_Icc (b := c) hz.2 with ht | ht
    · rw [(hl z ⟨hz.1, ht⟩).2.2.1]
      exact (hu.dxx z ⟨hz.1, ht⟩).congr' (fun x hx => (hl (x, z.2) ⟨hx, ht⟩).2.1) hz.1
    · rw [(hr z ⟨hz.1, ht⟩).2.2.1]
      exact (hv.dxx z ⟨hz.1, ht⟩).congr' (fun x hx => (hr (x, z.2) ⟨hx, ht⟩).2.1) hz.1
  · intro z hz
    apply paste_time_derivative hac hcb hz.2 (hmatch z.1 hz.1).1
    · intro ht
      rw [(hl z ⟨hz.1, ht⟩).2.2.2]
      exact hu.dt z ⟨hz.1, ht⟩
    · intro ht
      rw [(hr z ⟨hz.1, ht⟩).2.2.2]
      exact hv.dt z ⟨hz.1, ht⟩

end ParabolicJet

/-- The nondivergence Dirichlet problem for parabolic Hölder jets, with the equation
on the closed cylinder and zero initial and lateral data. -/
private def ParabolicJet.SolvesOn (u : ParabolicJet n) (U : Set (Point n)) (a b : ℝ)
    (A : Coefficients n) (F : ScalarField n) : Prop :=
  u.Regular U a b ∧ (∀ z ∈ Slab U a b, u.time z + u.spatial A z = F z) ∧
  (∀ x ∈ frontier U, ∀ t ∈ Icc a b, u.value (x, t) = 0) ∧
  ∀ x ∈ closure U, u.value (x, a) = 0

private theorem extend_parabolicDirichlet {U : Set (Point n)} {a c b : ℝ}
    {A : Coefficients n} {F : ScalarField n} {u : ParabolicJet n}
    (hU : Bornology.IsBounded U) (hD : UniqueDiffOn ℝ (closure U)) (hac : a < c) (hcb : c < b)
    (hu : u.SolvesOn U a c A F) (ha : ∀ i j, ParabolicHolderOn U c b (A.a i j))
    (hb : ∀ i, ParabolicHolderOn U c b (A.b i)) (hc : ParabolicHolderOn U c b A.c)
    (hF : ParabolicHolderOn U c b F)
    (hsolve : ∀ G : ScalarField n, ParabolicHolderOn U c b G →
      (∀ x ∈ frontier U, G (x, c) = 0) → ∃ w : ParabolicJet n, w.SolvesOn U c b A G) :
    ∃ v : ParabolicJet n, v.SolvesOn U a b A F := by
  let u₀ := u.freeze c
  have hu₀ : u₀.Regular U c b := ParabolicJet.regular_freeze hu.1 ⟨hac.le, le_rfl⟩
  let G := F + (-u₀.spatial A)
  have hG : ParabolicHolderOn U c b G := hF.add (ParabolicJet.spatial_holder hU ha hb hc hu₀).neg
  have hu₀sp (x : Point n) : u₀.spatial A (x, c) = u.spatial A (x, c) := rfl
  have hG0 (x : Point n) (hx : x ∈ frontier U) : G (x, c) = 0 := by
    have H := hu.1.dt (x, c) ⟨frontier_subset_closure hx, hac.le, le_rfl⟩
    have hxu : ∀ r ∈ Icc a c, u.value (x, r) = 0 := hu.2.2.1 x hx
    have h0 := (hasDerivWithinAt_const c (Icc a c) (0 : ℝ)).congr_of_mem hxu
      (right_mem_Icc.mpr hac.le)
    have htz : u.time (x, c) = 0 := ((H.derivWithin (uniqueDiffOn_Icc hac c (right_mem_Icc.mpr hac.le))).symm.trans
      (h0.derivWithin (uniqueDiffOn_Icc hac c (right_mem_Icc.mpr hac.le))))
    have hP := hu.2.1 (x, c) ⟨frontier_subset_closure hx, hac.le, le_rfl⟩
    change F (x, c) + -(u₀.spatial A (x, c)) = 0
    rw [hu₀sp]
    linarith only [htz, hP]
  obtain ⟨w, hw⟩ := hsolve G hG hG0
  let v := u₀.add w
  have hv := ParabolicJet.regular_add hu₀ hw.1
  have hvP (z : Point n × ℝ) (hz : z ∈ Slab U c b) : v.time z + v.spatial A z = F z := by
    have h := hw.2.1 z hz
    change w.time z + w.spatial A z = F z + -(u₀.spatial A z) at h
    rw [ParabolicJet.spatial_add]
    change 0 + w.time z + (u₀.spatial A z + w.spatial A z) = F z
    linarith only [h]
  have hz0 := ParabolicJet.zero_spatial_jet hD hw.1 hcb.le hw.2.2.2
  have hmatch (x : Point n) (hx : x ∈ closure U) : u.value (x, c) = v.value (x, c) ∧
      u.gradient (x, c) = v.gradient (x, c) ∧ u.hessian (x, c) = v.hessian (x, c) ∧
      u.time (x, c) = v.time (x, c) := by
    have hv0 : v.value (x, c) = u.value (x, c) := by
      change u.value (x, c) + w.value (x, c) = _
      rw [hw.2.2.2 x hx, add_zero]
    have hvg : v.gradient (x, c) = u.gradient (x, c) := by
      change u.gradient (x, c) + w.gradient (x, c) = _
      rw [(hz0 x hx).1, add_zero]
    have hvh : v.hessian (x, c) = u.hessian (x, c) := by
      change u.hessian (x, c) + w.hessian (x, c) = _
      rw [(hz0 x hx).2]
      exact add_zero (u.hessian (x, c))
    refine ⟨hv0.symm, hvg.symm, hvh.symm, ?_⟩
    have hl := hu.2.1 (x, c) ⟨hx, hac.le, le_rfl⟩
    have hr := hvP (x, c) ⟨hx, le_rfl, hcb.le⟩
    simp only [ParabolicJet.spatial, hv0, hvg, hvh] at hr hl
    linarith only [hl, hr]
  refine ⟨u.paste v c, ParabolicJet.regular_paste hac.le hcb.le hu.1 hv hmatch, ?_, ?_, ?_⟩
  · intro z hz
    rcases Icc_subset_Icc_union_Icc (b := c) hz.2 with ht | ht
    · obtain ⟨h0, hg, hh, hd⟩ := ParabolicJet.paste_left (u := u) (v := v) (z := z) ht.2
      simpa only [ParabolicJet.spatial, h0, hg, hh, hd] using hu.2.1 z ⟨hz.1, ht⟩
    · obtain ⟨h0, hg, hh, hd⟩ := ParabolicJet.paste_right (z := z) ht.1 hmatch hz.1
      simpa only [ParabolicJet.spatial, h0, hg, hh, hd] using hvP z ⟨hz.1, ht⟩
  · intro x hx t ht
    rcases Icc_subset_Icc_union_Icc (b := c) ht with ht' | ht'
    · rw [(ParabolicJet.paste_left (z := (x, t)) ht'.2).1]
      exact hu.2.2.1 x hx t ht'
    · rw [(ParabolicJet.paste_right (z := (x, t)) ht'.1 hmatch (frontier_subset_closure hx)).1]
      change u.value (x, c) + w.value (x, t) = 0
      rw [hu.2.2.1 x hx c ⟨hac.le, le_rfl⟩, hw.2.2.1 x hx t ht', add_zero]
  · intro x hx
    rw [(ParabolicJet.paste_left (z := (x, a)) hac.le).1]
    exact hu.2.2.2 x hx

/-- A common short-time existence horizon suffices for a solution on the whole slab.
At each join the correction has zero initial spatial jet. The two time derivatives
agree by the equation on the shared time slice. -/
private theorem parabolicDirichlet_of_short_time {U : Set (Point n)} {a b δ : ℝ}
    {A : Coefficients n} {F : ScalarField n} (hab : a < b) (hδ : 0 < δ)
    (hU : Bornology.IsBounded U) (hD : UniqueDiffOn ℝ (closure U))
    (ha : ∀ i j, ParabolicHolderOn U a b (A.a i j))
    (hb : ∀ i, ParabolicHolderOn U a b (A.b i)) (hc : ParabolicHolderOn U a b A.c)
    (hF : ParabolicHolderOn U a b F) (hF0 : ∀ x ∈ frontier U, F (x, a) = 0)
    (hsolve : ∀ {l r : ℝ}, a ≤ l → r ≤ b → l < r → r - l ≤ δ →
      ∀ G : ScalarField n, ParabolicHolderOn U l r G →
      (∀ x ∈ frontier U, G (x, l) = 0) → ∃ w : ParabolicJet n, w.SolvesOn U l r A G) :
    ∃ u : ParabolicJet n, u.SolvesOn U a b A F := by
  have H (N : ℕ) : ∀ r, a < r → r ≤ b → r - a ≤ ((N : ℝ) + 1) * δ →
      ∃ u : ParabolicJet n, u.SolvesOn U a r A F := by
    induction N with
    | zero =>
      intro r har hr hsize
      exact hsolve le_rfl hr har (by simpa using hsize) F (hF.mono le_rfl hr) hF0
    | succ N ih =>
      intro r har hr hsize
      by_cases hshort : r - a ≤ δ
      · exact hsolve le_rfl hr har hshort F (hF.mono le_rfl hr) hF0
      · let c := r - δ
        have hac : a < c := by dsimp [c]; linarith only [lt_of_not_ge hshort]
        have hcr : c < r := by dsimp [c]; linarith only [hδ]
        have hbound : c - a ≤ ((N : ℝ) + 1) * δ := by
          rw [Nat.cast_succ, add_mul ((N : ℝ) + 1) 1 δ, one_mul] at hsize
          dsimp [c]
          linarith only [hsize]
        obtain ⟨u, hu⟩ := ih c hac (hcr.le.trans hr) hbound
        exact extend_parabolicDirichlet hU hD hac hcr hu
          (fun i j => (ha i j).mono hac.le hr) (fun i => (hb i).mono hac.le hr)
          (hc.mono hac.le hr) (hF.mono hac.le hr)
          (hsolve hac.le hr hcr (by dsimp [c]; linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  apply H N b hab le_rfl
  have h := (div_lt_iff₀ hδ).mp hN
  exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)

namespace ParabolicJet

variable {U : Set (Point n)} {a b : ℝ}

private theorem ContinuousRegular.hasFDerivAt_space {u : ParabolicJet n} (hu : u.ContinuousRegular U a b)
    (hU : IsOpen U) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun y => u.value (y, t)) (u.gradient (x, t)) x :=
  (hu.dx (x, t) ⟨subset_closure hx, ht⟩).hasFDerivAt
    (mem_of_superset (hU.mem_nhds hx) subset_closure)

private theorem ContinuousRegular.hasFDerivAt_gradient {u : ParabolicJet n} (hu : u.ContinuousRegular U a b)
    (hU : IsOpen U) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun y => u.gradient (y, t)) (u.hessian (x, t)) x :=
  (hu.dxx (x, t) ⟨subset_closure hx, ht⟩).hasFDerivAt
    (mem_of_superset (hU.mem_nhds hx) subset_closure)

private theorem Regular.hasDerivAt_time {u : ParabolicJet n} (hu : u.Regular U a b)
    {x : Point n} (hx : x ∈ closure U) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => u.value (x, r)) (u.time (x, t)) t :=
  (hu.dt (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)

private theorem ContinuousRegular.hessian_eq {u : ParabolicJet n} (hu : u.ContinuousRegular U a b)
    (hU : IsOpen U) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    fderiv ℝ (fderiv ℝ (fun y => u.value (y, t))) x = u.hessian (x, t) := by
  have h : fderiv ℝ (fun y => u.value (y, t)) =ᶠ[𝓝 x] fun y => u.gradient (y, t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hu.hasFDerivAt_space hU hy ht).fderiv
  exact h.fderiv_eq.trans (hu.hasFDerivAt_gradient hU hx ht).fderiv

private theorem ContinuousRegular.spatial_eq {u : ParabolicJet n} (hu : u.ContinuousRegular U a b)
    (hU : IsOpen U) (A : Coefficients n) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    u.spatial A (x, t) = spatialNondivergence A t (fun y => u.value (y, t)) x := by
  simp only [spatial, spatialNondivergence, S_mo_455308.dx, hu.hessian_eq hU hx ht,
    (hu.hasFDerivAt_space hU hx ht).fderiv]

private theorem Regular.spatial_eq {u : ParabolicJet n} (hu : u.Regular U a b)
    (hU : IsOpen U) (A : Coefficients n) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    u.spatial A (x, t) = spatialNondivergence A t (fun y => u.value (y, t)) x :=
  hu.continuousRegular.spatial_eq hU A hx ht

private theorem SolvesOn.pde {u : ParabolicJet n} {A : Coefficients n} {F : ScalarField n}
    (hu : u.SolvesOn U a b A F) (hU : IsOpen U) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv (fun r => u.value (x, r)) t + spatialNondivergence A t (fun y => u.value (y, t)) x = F (x, t) := by
  rw [(hu.1.hasDerivAt_time (subset_closure hx) ht).deriv, ← hu.1.spatial_eq hU A hx (Ioo_subset_Icc_self ht)]
  exact hu.2.1 (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩

end ParabolicJet

/-- Time differentiation of the coefficient fields of the spatial operator. -/
private def CoefficientTimeDerivative (A B : Coefficients n) (U : Set (Point n)) (a b : ℝ) : Prop :=
  (∀ i j, ∀ z ∈ Slab U a b,
    HasDerivWithinAt (fun r => A.a i j (z.1, r)) (B.a i j z) (Icc a b) z.2) ∧
  (∀ i, ∀ z ∈ Slab U a b,
    HasDerivWithinAt (fun r => A.b i (z.1, r)) (B.b i z) (Icc a b) z.2) ∧
  ∀ z ∈ Slab U a b, HasDerivWithinAt (fun r => A.c (z.1, r)) (B.c z) (Icc a b) z.2

/-- On a compact slab, ordinary spatial and temporal Lipschitz bounds imply the
parabolic Hölder bound. -/
private theorem ParabolicHolderOn.of_lipschitzOn {E : Type*} [PseudoMetricSpace E]
    {U : Set (Point n)} {a b : ℝ} {f : Point n × ℝ → E} {L : NNReal}
    (hUb : Bornology.IsBounded U) (hf : LipschitzOnWith L f (Slab U a b)) :
    ParabolicHolderOn U a b f := by
  have hB := (hUb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).isBounded
  let R := max 1 (Metric.diam (Slab U a b))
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
  unfold parabolicModulus
  apply max_le
  · exact (hpow _ _ dist_nonneg ((le_max_left _ _).trans h) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hRn)
  · exact (hpow _ _ dist_nonneg ((le_max_right _ _).trans h) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hRn)

/-- A locally Lipschitz field on a compact slab has parabolic Hölder regularity. -/
private theorem ParabolicHolderOn.of_locallyLipschitzOn {E : Type*} [PseudoMetricSpace E]
    {U : Set (Point n)} {a b : ℝ} {f : Point n × ℝ → E}
    (hUb : Bornology.IsBounded U) (hf : LocallyLipschitzOn (Slab U a b) f) :
    ParabolicHolderOn U a b f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact (hUb.isCompact_closure.prod isCompact_Icc)
  exact ParabolicHolderOn.of_lipschitzOn hUb hK

/-- Smooth coordinates which take the domain to the negative side of a coordinate plane. -/
private theorem exists_defining_function_chart {U V : Set (Point n)} {x : Point n}
    {ρ : Point n → ℝ} (hV : IsOpen V) (hxV : x ∈ V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hρx : ρ x = 0) (hL : fderiv ℝ ρ x ≠ 0)
    (hside : ∀ y ∈ V, y ∈ U ↔ ρ y < 0) :
    ∃ (e : OpenPartialHomeomorph (Point n) (Point n)) (i : Fin n),
      x ∈ e.source ∧ e x i = 0 ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ e.source ⊆ V ∧
      (∀ y ∈ e.source, y ∈ U ↔ e y i < 0) := by
  classical
  let L := fderiv ℝ ρ x
  let unit (i : Fin n) : Point n := Pi.single i 1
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
  let J := ContinuousLinearMap.id ℝ (Point n) - P.smulRight (unit i)
  let Φ (y : Point n) := J y + ρ y • unit i
  have hΦ_coord (y : Point n) : Φ y i = ρ y := by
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
  let E : Point n ≃L[ℝ] Point n := ContinuousLinearEquiv.ofBijective D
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
  have hc_source {y : Point n} (hy : y ∈ c.source) : y ∈ e.source ∩ V := by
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
      exact congrArg (fun L : Point n →L[ℝ] Point n => L y) hleft
    let D := fderiv ℝ Φ (e.symm z)
    let L : Point n ≃L[ℝ] Point n := ContinuousLinearEquiv.ofBijective D
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
    exact (e.contDiffAt_symm (f₀' := L) hzt hFd.hasFDerivAt hF).contDiffWithinAt
  · intro y hy
    rw [hside y (hc_source hy).2]
    change ρ y < 0 ↔ Φ y i < 0
    rw [hΦ_coord]

/-- The spatial closure is locally a closed half-space in the defining-function chart. -/
private theorem exists_closure_chart {U V : Set (Point n)} {x : Point n}
    {ρ : Point n → ℝ} (hV : IsOpen V) (hxV : x ∈ V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hρx : ρ x = 0) (hL : fderiv ℝ ρ x ≠ 0)
    (hside : ∀ y ∈ V, y ∈ U ↔ ρ y < 0) :
    ∃ (e : OpenPartialHomeomorph (Point n) (Point n)) (i : Fin n) (r : ℝ),
      x ∈ e.source ∧ 0 < r ∧ e x i = 0 ∧ ContDiffAt ℝ 1 e x ∧
      Metric.closedBall (e x) r ⊆ e.target ∧
      ContDiffOn ℝ 1 e.symm (Metric.closedBall (e x) r) ∧
      (∀ y ∈ e.source ∩ V, y ∈ closure U → e y i ≤ 0) ∧
      (∀ z ∈ Metric.closedBall (e x) r, z i ≤ 0 → e.symm z ∈ closure U) := by
  obtain ⟨e, i, hxe, hzero, he, he', _, hneg⟩ :=
    exists_defining_function_chart hV hxV hρ hρx hL hside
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
    let v : Point n := Pi.single i 1
    have hpath : Continuous (fun t : ℝ => z - t • v) := by fun_prop
    have htend : Tendsto (fun t : ℝ => z - t • v) (𝓝[>] 0) (𝓝 z) := by
      simpa [ContinuousWithinAt] using (hpath.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    apply mem_closure_of_tendsto ((e.continuousAt_symm (hrsub hz)).tendsto.comp htend)
    filter_upwards [htend.eventually (e.open_target.mem_nhds (hrsub hz)), self_mem_nhdsWithin]
      with t ht htpos
    apply (hneg _ (e.map_target ht)).mpr
    rw [e.right_inv ht]
    simpa [v] using sub_neg.mpr (hzi.trans_lt htpos)

/-- A parameter may vary on an open set while the spatial and temporal variables
range over a closed smooth cylinder. One joint derivative gives local Lipschitz bounds. -/
private theorem locallyLipschitzOn_param_smoothSlab {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} (hs : IsOpen s)
    {U : Set (Point n)} {a b : ℝ} (hU : IsOpen U) (hB : SmoothBoundary U)
    {f : P × (Point n × ℝ) → E} (hf : ContDiffOn ℝ 1 f (s ×ˢ Slab U a b)) :
    LocallyLipschitzOn (s ×ˢ Slab U a b) f := by
  rintro ⟨p, x, t⟩ ⟨hp, hx, ht⟩
  obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hp)
  let P₀ := Metric.closedBall p (R₀ / 2)
  have hP₀ : P₀ ⊆ s := (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀s
  have hP₀N : P₀ ∈ 𝓝 p := Metric.closedBall_mem_nhds _ (half_pos hR₀)
  have hp₀ : p ∈ P₀ := mem_of_mem_nhds hP₀N
  by_cases hxU : x ∈ U
  · obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let C := P₀ ×ˢ (Metric.ball x R ×ˢ Icc a b)
    have hC : C ⊆ s ×ˢ Slab U a b := Set.prod_mono hP₀ (Set.prod_mono (hRU.trans subset_closure) Subset.rfl)
    have hconv : Convex ℝ C := (convex_closedBall _ _).prod ((convex_ball _ _).prod (convex_Icc _ _))
    obtain ⟨K, W, hW, hLip⟩ := ((hf.mono hC).locallyLipschitzOn hconv)
      (x := (p, x, t)) ⟨hp₀, Metric.mem_ball_self hR, ht⟩
    let O := P₀ ×ˢ (Metric.ball x R ×ˢ (univ : Set ℝ))
    have hn : O ∈ 𝓝 (p, x, t) := prod_mem_nhds hP₀N
      (prod_mem_nhds (Metric.ball_mem_nhds _ hR) univ_mem)
    have hC' : (s ×ˢ Slab U a b) ∩ O = C := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1, hz.2.2.1, hz.1.2.2⟩, fun hz => ⟨hC hz, hz.1, hz.2.1, mem_univ _⟩⟩
    exact ⟨K, W, by rwa [← hC', ← nhdsWithin_restrict' _ hn] at hW, hLip⟩
  have hxf : x ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    exact ⟨hx, hxU⟩
  obtain ⟨V, ρ, hV, hxV, hρ, hρx, hL, hside⟩ := hB x hxf
  obtain ⟨e, i, r, hxe, hr, _, hcd, _, hcdinv, hforward, hback⟩ :=
    exists_closure_chart hV hxV hρ hρx hL hside
  let C := P₀ ×ˢ ((Metric.closedBall (e x) r ∩ {y | y i ≤ 0}) ×ˢ Icc a b)
  let forward (z : P × (Point n × ℝ)) : P × (Point n × ℝ) := (z.1, e z.2.1, z.2.2)
  let backward (z : P × (Point n × ℝ)) : P × (Point n × ℝ) := (z.1, e.symm z.2.1, z.2.2)
  have hmaps : MapsTo backward C (s ×ˢ Slab U a b) := fun z hz =>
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
  let N := (s ×ˢ Slab U a b) ∩ (W ∩ (O ∩ forward ⁻¹' (univ ×ˢ (Metric.ball (e x) r ×ˢ univ))))
  have hO : O ∈ 𝓝 (p, x, t) := prod_mem_nhds hP₀N
    (((e.open_source.inter hV).prod isOpen_univ).mem_nhds ⟨⟨hxe, hxV⟩, mem_univ _⟩)
  have hball : forward ⁻¹' (univ ×ˢ (Metric.ball (e x) r ×ˢ univ)) ∈ 𝓝 (p, x, t) :=
    hcdf.continuousAt.preimage_mem_nhds
      ((isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, Metric.mem_ball_self hr, mem_univ _⟩)
  have hN : N ∈ 𝓝[s ×ˢ Slab U a b] (p, x, t) := inter_mem self_mem_nhdsWithin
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

/-- (C^1) fields on a closed smooth cylinder are locally Lipschitz, including at the
spatial boundary and the time endpoints. -/
private theorem locallyLipschitzOn_smoothSlab {U : Set (Point n)} {a b : ℝ}
    (hU : IsOpen U) (hB : SmoothBoundary U) {f : ScalarField n}
    (hf : ContDiffOn ℝ 1 f (Slab U a b)) : LocallyLipschitzOn (Slab U a b) f := by
  let i (z : Point n × ℝ) : ℝ × (Point n × ℝ) := (0, z)
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hmap : MapsTo i (Slab U a b) (univ ×ˢ Slab U a b) := fun _ hz => ⟨mem_univ _, hz⟩
  have hL := locallyLipschitzOn_param_smoothSlab (s := (univ : Set ℝ)) isOpen_univ hU hB
    (hf.comp contDiffOn_snd (fun _ hz => hz.2))
  intro z hz
  obtain ⟨K, W, hW, hLip⟩ := hL (hmap hz)
  have ht := hi.continuousWithinAt.tendsto_nhdsWithin (x := z) hmap
  refine ⟨K, i ⁻¹' W, ht hW, ?_⟩
  intro x hx y hy
  simpa [i, Prod.edist_eq] using hLip hx hy

/-- Smooth spatial boundary suffices for the Hölder regularity of (C^1) data on the closed slab. -/
private theorem ParabolicHolderOn.of_contDiffOn {U : Set (Point n)} {a b : ℝ} {f : ScalarField n}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hB : SmoothBoundary U)
    (hf : ContDiffOn ℝ 1 f (Slab U a b)) : ParabolicHolderOn U a b f :=
  ParabolicHolderOn.of_locallyLipschitzOn hUb (locallyLipschitzOn_smoothSlab hU hB hf)

section

open Function
open scoped NNReal

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/Analysis/CircleDomains/Topology/SmallPerturbationHomeomorph.lean

section

variable {E : Type*} [NormedAddCommGroup E]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-352189.R1.H2.lean

variable [NormedSpace ℝ E]

end

end

/-- Solvability of the linear Dirichlet problem in parabolic Hölder spaces. -/
private def ParabolicHolderDirichletSolvable (n : ℕ) : Prop :=
  ∀ {U : Set (Point n)} {a b : ℝ}, IsOpen U → Bornology.IsBounded U → SmoothBoundary U → a < b →
    ∀ A : Coefficients n, UniformlyParabolic A (Slab U a b) → (∀ i j, A.a i j = A.a j i) →
    (∀ i j, ParabolicHolderOn U a b (A.a i j)) →
    (∀ i, ParabolicHolderOn U a b (A.b i)) → ParabolicHolderOn U a b A.c →
    ∀ F : ScalarField n, ParabolicHolderOn U a b F →
    (∀ x ∈ frontier U, F (x, a) = 0) → ∃ u : ParabolicJet n, u.SolvesOn U a b A F

section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

end

section

open Function ContinuousLinearMap

section SpatialDerivatives

variable {P E F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

end SpatialDerivatives

section SpatialJetPullback

open ContinuousLinearMap

/-- Pull a jet back by a smooth spatial map, taking the spatial derivatives within the chart domain. -/
private noncomputable def ParabolicJet.pullbackSpace (u : ParabolicJet n) (S : Set (Point n))
    (φ : Point n → Point n) : ParabolicJet n where
  value z := u.value (φ z.1, z.2)
  gradient z := (u.gradient (φ z.1, z.2)).comp (fderivWithin ℝ φ S z.1)
  hessian z :=
    let J := fderivWithin ℝ φ S z.1
    (compL ℝ (Point n) (Point n) ℝ (u.gradient (φ z.1, z.2))).comp
      (fderivWithin ℝ (fderivWithin ℝ φ S) S z.1) +
      ((compL ℝ (Point n) (Point n) ℝ).flip J).comp ((u.hessian (φ z.1, z.2)).comp J)
  time z := u.time (φ z.1, z.2)

end SpatialJetPullback

end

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

open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped Topology InnerProductSpace ContDiff ENNReal

open OMA.S_mo_455308 MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped Topology InnerProductSpace ContDiff ENNReal Distributions

end OMA.Mo455308

-- Source: https://github.com/LeanPool/lean-pool/blob/8f8cc46fdf762fa4321869ca57151730d2d49e58/LeanPool/NavierStokesAndEuler/Euler/LpDominatedConvergence.lean#L29

-- Source: https://github.com/LeanPool/lean-pool/blob/8f8cc46fdf762fa4321869ca57151730d2d49e58/LeanPool/NavierStokesAndEuler/Euler/LpDominatedConvergence.lean#L37

namespace OMA.Mo455308

open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff ENNReal

noncomputable section L2TranslationDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Source: https://github.com/LeanPool/lean-pool/blob/8f8cc46fdf762fa4321869ca57151730d2d49e58/LeanPool/NavierStokesAndEuler/Euler/LpSmoothApproximation.lean#L54

end L2TranslationDerivative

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

open OMA.S_mo_455308 Set
open scoped ContDiff

private def RedH {n : ℕ} {E : Type} [PseudoMetricSpace E] (Q : Set (Point n × ℝ))
    (f : Point n × ℝ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q,
    dist (f z) (f w) ≤ K * (dist z.1 w.1 ^ (1 / 2 : ℝ) + dist z.2 w.2 ^ (1 / 4 : ℝ))

private def RedS {n : ℕ} (W U : Set (Point n)) (a b : ℝ) (A : Coefficients n)
    (F v : ScalarField n) : Prop :=
  ∃ (τ : ScalarField n) (g : Point n × ℝ → Point n →L[ℝ] ℝ)
    (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) (Q : Set (Point n × ℝ)),
    Q = W ×ˢ Icc a b ∧ RedH Q v ∧ RedH Q g ∧ RedH Q h ∧ RedH Q τ ∧ (∃ K : ℝ, ∀ z ∈ Q, |τ z| ≤ K) ∧
    (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x, z.2)) (g z) W z.1 ∧
      HasFDerivWithinAt (fun x => g (x, z.2)) (h z) W z.1 ∧
      HasDerivWithinAt (fun t => v (z.1, t)) (τ z) (Icc a b) z.2 ∧
      (z.1 ∈ closure U → τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
        (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z)) ∧
    (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x, t) = 0) ∧ ∀ x ∈ W, v (x, a) = 0

private theorem red_short {n : ℕ} (hn : 0 < n) (h1 : OMA.R_mo_455308_R2.H1) {U : Set (Point n)} {a b : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hB : SmoothBoundary U) (hab : a < b)
    (A : Coefficients n) (hpar : UniformlyParabolic A (closure U ×ˢ Icc a b))
    (hsym : ∀ i j, A.a i j = A.a j i) (ha : ∀ i j, ParabolicHolderOn U a b (A.a i j))
    (hb : ∀ i, ParabolicHolderOn U a b (A.b i)) (hc : ParabolicHolderOn U a b A.c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s : ℝ, a ≤ l → l < s → s ≤ b → s - l ≤ δ →
      ∀ G : ScalarField n, RedH (closure U ×ˢ Icc l s) G → (∀ x ∈ frontier U, G (x, l) = 0) →
      ∃ w, RedS univ U l s A G w :=
  h1 n hn (@RedH n) (fun _ _ _ _ => Iff.rfl) RedS (fun _ _ _ _ _ _ _ => Iff.rfl)
    U a b hU hUb hB hab A _ rfl hpar hsym ha hb hc

private theorem red_solvable {n : ℕ} (hn : 0 < n) (h1 : OMA.R_mo_455308_R2.H1) :
    ParabolicHolderDirichletSolvable n := by
  intro U a b hU hUb hB hab A hpar hsym ha hb hc F hF hzero
  obtain ⟨δ, hδ, hs⟩ := red_short hn h1 hU hUb hB hab A hpar hsym ha hb hc
  refine parabolicDirichlet_of_short_time hab hδ hUb (uniqueDiffOn_space hU hB) ha hb hc hF hzero ?_
  intro l r hl hr hlr hsize G hG hG0
  obtain ⟨w, τ, g, h, Q, rfl, hv, hg, hh, hτ, -, hz, hbd, hinit⟩ := hs l r hl hlr hr hsize G hG hG0
  have hsub : closure U ×ˢ Icc l r ⊆ univ ×ˢ Icc l r := Set.prod_mono (subset_univ _) Subset.rfl
  have mono {E : Type} [PseudoMetricSpace E] {f : Point n × ℝ → E}
      (hf : RedH (univ ×ˢ Icc l r) f) : ParabolicHolderOn U l r f := by
    obtain ⟨K, hK, hf⟩ := hf
    exact ⟨K, hK, fun z hz w hw => hf z (hsub hz) w (hsub hw)⟩
  exact ⟨⟨w, g, h, τ⟩, ⟨mono hv, mono hg, mono hh, mono hτ,
      fun z hz' => (hz z (hsub hz')).1.mono (subset_univ _),
      fun z hz' => (hz z (hsub hz')).2.1.mono (subset_univ _),
      fun z hz' => (hz z (hsub hz')).2.2.1⟩,
    fun z hz' => (hz z (hsub hz')).2.2.2 hz'.1, hbd, fun x _ => hinit x (mem_univ x)⟩

private theorem red_regular {n : ℕ} (hn : 0 < n) (h1 : OMA.R_mo_455308_R2.H1) (h2 : OMA.R_mo_455308_R2.H2)
    {U : Set (Point n)} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hB : SmoothBoundary U) (m : ℕ) {A : Coefficients n}
    {F : ScalarField n} {u : ParabolicJet n} (hu : u.SolvesOn U a b A F)
    (hsym : ∀ i j, A.a i j = A.a j i) (hpar : UniformlyParabolic A (closure U ×ˢ Icc a b))
    (ha : ∀ i j, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.a i j) (closure U ×ˢ Icc a b))
    (hb : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (A.b i) (closure U ×ˢ Icc a b))
    (hc : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) A.c (closure U ×ˢ Icc a b))
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) F (closure U ×ˢ Icc a b)) :
    ContDiffOn ℝ (m : ℕ∞ω) u.value (closure U ×ˢ Ioo a b) := by
  have hm : (1 : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m
  have holder {g : ScalarField n} (hg : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) g (closure U ×ˢ Icc a b)) :
      ParabolicHolderOn U a b g := .of_contDiffOn hU hUb hB (hg.of_le hm)
  obtain ⟨C, hC⟩ := (hUb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    hu.1.time_holder.continuousOn
  exact h2 n hn (@RedH n) (fun _ _ _ _ => Iff.rfl) RedS (fun _ _ _ _ _ _ _ => Iff.rfl)
    U a b hU hUb hB m _ A F u.value _ rfl rfl
    ⟨u.time, u.gradient, u.hessian, _, rfl, hu.1.value_holder, hu.1.gradient_holder,
      hu.1.hessian_holder, hu.1.time_holder, ⟨C, hC⟩,
      fun z hz => ⟨hu.1.dx z hz, hu.1.dxx z hz, hu.1.dt z hz, fun _ => hu.2.1 z hz⟩,
      hu.2.2.1, hu.2.2.2⟩
    hsym hpar ha hb hc hF
    (red_short hn h1 hU hUb hB hab A hpar hsym (fun i j => holder (ha i j))
      (fun i => holder (hb i)) (holder hc))

private theorem red_main : OMA.R_mo_455308_R2.H1 → OMA.R_mo_455308_R2.H2 → type_of% @OMA.S_mo_455308.main := by
  intro h1 h2
  refine main_of_symmetric_nondivergence_solvability fun n hn k => ⟨k + 3, ?_⟩
  intro U a s b has hsb hU hUb hS A F hpar hsym ha hb hc hF hzero
  have hsol : ParabolicHolderDirichletSolvable n := red_solvable hn h1
  have hm : (1 : ℕ∞ω) ≤ ((k + 3 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ k + 3 by omega)
  have holder {g : ScalarField n} (hg : ContDiffOn ℝ ((k + 3 : ℕ) : ℕ∞ω) g (closure U ×ˢ Icc a b)) :
      ParabolicHolderOn U a b g := .of_contDiffOn hU hUb hS (hg.of_le hm)
  obtain ⟨u, hu⟩ := hsol hU hUb hS (has.trans hsb) A hpar hsym
    (fun i j => holder (ha i j)) (fun i => holder (hb i)) (holder hc) F (holder hF)
    (fun x hx => hzero x (frontier_subset_closure hx) a (left_mem_Icc.mpr has.le))
  have hreg := red_regular hn h1 h2 (has.trans hsb) hU hUb hS (k + 2) hu hsym hpar ha hb hc hF
  exact ⟨u.value, hu.1.value_holder.continuousOn.mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self),
    hreg, fun x hx t ht => hu.pde hU hx ht, hu.2.2.1, fun x hx => hu.2.2.2 x (subset_closure hx)⟩

end OMA.Mo455308

namespace OMA.R_mo_455308_R2

theorem main : H1 → H2 → type_of% @OMA.S_mo_455308.main :=
  OMA.Mo455308.red_main

end OMA.R_mo_455308_R2
