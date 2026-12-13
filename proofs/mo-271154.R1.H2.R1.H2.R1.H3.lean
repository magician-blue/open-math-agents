import OMAReductions.R_mo_271154_R1_H2_R1_H2_R1

namespace OMA.Mo271154

open OMA.S_mo_271154

namespace Internal

open FirstOrder

variable {M : Type} {E : M → M → Prop} {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean
-- The formula combinators below adapt its variable and parameter treatment.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean

def LexLess (w x y : M) : Prop :=
  ∃ n, E n w ∧ ¬ E n x ∧ E n y ∧ ∀ j, E j n → (E j x ↔ E j y)

def PrefixAgrees (n x y : M) : Prop := ∀ j, E j n → (E j x ↔ E j y)

def PrefixMaximum (w c n : M) : Prop :=
  E n w ∧ E n c ∧ ∀ j, E j c → ¬ E n j

def IsSuccessor (n s : M) : Prop := ∀ j, E j s ↔ E j n ∨ j = n

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L364

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean

end Internal

namespace Ground

open FirstOrder

universe u

abbrev membershipStructure {A : Type u} (D : A → A → Prop) : setLanguage.Structure A where
  funMap f _ := Empty.elim f
  RelMap r v := match r with
    | .mem => D (v 0) (v 1)

section Formula

variable {V : Type} {A : Type u} {D : A → A → Prop}

variable [DecidableEq V]

end Formula

section ZFSetModel

variable {M : Type} {E : M → M → Prop}

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/SetTheory/PartitionConsistency/Logic/GroundModels.lean#L317

end ZFSetModel

end Ground

end OMA.Mo271154

universe u w

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/ZFC/Class.lean#L32
abbrev ZFClass := Set ZFSet

namespace FirstOrder.Language

protected abbrev set : Language.{0, 0} := OMA.S_mo_271154.setLanguage

instance : Language.set.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

abbrev memSymb : Language.set.Relations 2 := OMA.S_mo_271154.SetRelation.mem

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L257
instance _root_.ZFClass.instSetStructure (M : ZFClass.{u}) : Language.set.Structure M :=
  ⟨fun f _ => Empty.elim f, fun r => OMA.S_mo_271154.SetRelation.casesOn (motive := fun n _ => (Fin n → M) → Prop) r fun v => (v 0).1 ∈ (v 1).1⟩

end FirstOrder.Language

namespace ZFClass

open FirstOrder FirstOrder.Language

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L71
def IsTransitiveClass (M : ZFClass.{u}) : Prop :=
  ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L136
def IsRudimentaryClosed (M : ZFClass.{u}) : Prop :=
  ∅ ∈ M ∧ ZFSet.omega ∈ M ∧ (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) ∧
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L225
def SatisfiesComprehension (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ φ : Language.set.Formula (M ⊕ Fin 1),
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L270
def SatisfiesPowerset (M : ZFClass.{u}) : Prop := ∀ x ∈ M, x.powerset.sep (· ∈ M) ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L284
def SatisfiesReplacement (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ ψ : Language.set.Formula (M ⊕ Fin 2),
    (∀ a : M, a.1 ∈ x → ∃! b : M, ψ.Realize (Sum.elim id ![a, b])) →
    ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
      ∃ hz : z ∈ M, ∃ a : M, a.1 ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, hz⟩])

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L320
def IsZFModel (M : ZFClass.{u}) : Prop :=
  M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.SatisfiesPowerset ∧
    M.SatisfiesComprehension ∧ M.SatisfiesReplacement

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L605

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L620

end ZFClass
namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 FirstOrder

section PaperLibBridge

variable {M : Type} {E : M → M → Prop}

end PaperLibBridge

end OMA.Mo271154.Ground

section GenericFilters

open scoped Ordinal

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L36
def IsZFForcingPoset (pSet leSet one : ZFSet.{u}) : Prop :=
  one ∈ pSet ∧
  leSet ⊆ pSet.prod pSet ∧
  (∀ p ∈ pSet, pair p p ∈ leSet) ∧
  (∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet, pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet) ∧
  (∀ p ∈ pSet, pair p one ∈ leSet)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L55
theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : pair σ p ∈ τ) : σ.rank < τ.rank :=
  (rank_lt_of_mem (mem_singleton.mpr rfl)).trans <|
    (rank_lt_of_mem (by rw [pair]; exact mem_insert _ _)).trans (rank_lt_of_mem h)

noncomputable def nameVal (G : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ σ : ZFSet.{u}, ∃ p ∈ G, pair σ p = z.1 then
        {ih (Classical.choose h)
          (rank_lt_of_pair_mem ((Classical.choose_spec h).choose_spec.2 ▸ z.2))}
      else ∅

theorem mem_nameVal_iff {G : Set ZFSet.{u}} {τ y : ZFSet.{u}} :
    y ∈ nameVal G τ ↔ ∃ σ : ZFSet.{u}, ∃ p ∈ G, pair σ p ∈ τ ∧ nameVal G σ = y := by
  classical
  conv_lhs => rw [nameVal, WellFounded.fix_eq]
  simp only [mem_iUnion]
  refine ⟨fun ⟨⟨z, hz⟩, hy⟩ ↦ ?_, fun ⟨σ, p, hpG, hmem, hy⟩ ↦ ?_⟩
  · split_ifs at hy with h
    · have hspec := Classical.choose_spec h
      have hEq : pair (Classical.choose h) hspec.choose = z := hspec.choose_spec.2
      exact ⟨Classical.choose h, hspec.choose, hspec.choose_spec.1, hEq.symm ▸ hz,
        (mem_singleton.mp hy).symm⟩
    · exact (notMem_empty _ hy).elim
  · refine ⟨⟨pair σ p, hmem⟩, ?_⟩
    have hex : ∃ σ' : ZFSet.{u}, ∃ p' ∈ G, pair σ' p' = pair σ p := ⟨σ, p, hpG, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hσEq : Classical.choose hex = σ :=
      (pair_injective (Classical.choose_spec hex).choose_spec.2).1
    rw [hσEq]; exact hy.symm

noncomputable def checkName (one : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun x ih ↦
    ZFSet.iUnion fun y : x ↦ {pair (ih y.1 (rank_lt_of_mem y.2)) one}

theorem nameVal_checkName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (x : ZFSet.{u}) : nameVal G (checkName one x) = x := by
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    ext z
    rw [mem_nameVal_iff]
    conv_lhs => arg 1; intro σ; rw [checkName, WellFounded.fix_eq]
    simp only [mem_iUnion, mem_singleton]
    refine ⟨fun ⟨σ, _, _, ⟨⟨y, hy⟩, hEq⟩, hval⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨hσ, _⟩ := pair_injective hEq
      have h1 : nameVal G σ = y := hσ ▸ ih y (rank_lt_of_mem hy)
      exact (hval.symm.trans h1) ▸ hy
    · refine ⟨checkName one z, one, hone, ⟨⟨z, hz⟩, rfl⟩, ih z (rank_lt_of_mem hz)⟩

end ZFSet

namespace ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L170
def IsGenericFilter (W : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (G : Set ZFSet.{u}) : Prop :=
  (∀ p ∈ G, p ∈ pSet) ∧ one ∈ G ∧
  (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
  ∀ D ∈ W, D ⊆ pSet → (∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet) → ∃ d ∈ G, d ∈ D

def genericExtension (W : ZFClass.{u}) (G : Set ZFSet.{u}) : ZFClass.{u} :=
  {y : ZFSet.{u} | ∃ τ ∈ W, ZFSet.nameVal G τ = y}

@[simp] theorem mem_genericExtension_iff {W : ZFClass.{u}} {G : Set ZFSet.{u}}
    {y : ZFSet.{u}} :
    y ∈ W.genericExtension G ↔ ∃ τ ∈ W, ZFSet.nameVal G τ = y := Iff.rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L252
theorem exists_isGenericFilter_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {p₀ : ZFSet.{u}} (hp₀ : p₀ ∈ pSet) :
    ∃ G : Set ZFSet.{u}, p₀ ∈ G ∧ M.IsGenericFilter pSet leSet one G := by
  classical
  obtain ⟨hone, hle_sub, hrefl, htrans, htop⟩ := hP
  let 𝒟 : Set ZFSet.{u} :=
    {D ∈ M | D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet}
  have h𝒟cnt : 𝒟.Countable := hMcnt.mono fun _ h ↦ h.1
  by_cases h𝒟ne : 𝒟.Nonempty
  · obtain ⟨enum, henum⟩ := h𝒟cnt.exists_eq_range h𝒟ne
    have henum_mem : ∀ n : ℕ, enum n ∈ 𝒟 := fun n ↦ by
      rw [henum]; exact ⟨n, rfl⟩
    let step : ℕ → {p : ZFSet.{u} // p ∈ pSet} → {p : ZFSet.{u} // p ∈ pSet} := fun n p ↦
      let hex := (henum_mem n).2.2 p.1 p.2
      ⟨Classical.choose hex, (henum_mem n).2.1 (Classical.choose_spec hex).1⟩
    let seq : ℕ → {p : ZFSet.{u} // p ∈ pSet} :=
      Nat.rec ⟨p₀, hp₀⟩ fun n cur ↦ step n cur
    have hseq_step : ∀ n : ℕ, ZFSet.pair (seq (n + 1)).1 (seq n).1 ∈ leSet := fun n ↦
      (Classical.choose_spec ((henum_mem n).2.2 (seq n).1 (seq n).2)).2
    have hseq_memD : ∀ n : ℕ, (seq (n + 1)).1 ∈ enum n := fun n ↦
      (Classical.choose_spec ((henum_mem n).2.2 (seq n).1 (seq n).2)).1
    have hseq_mono : ∀ {m n : ℕ}, m ≤ n → ZFSet.pair (seq n).1 (seq m).1 ∈ leSet := by
      intro m n hmn
      induction hmn with
      | refl => exact hrefl (seq m).1 (seq m).2
      | @step k hmk ih => exact htrans _ (seq (k + 1)).2 _ (seq k).2 _ (seq m).2 (hseq_step k) ih
    let G : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ pSet ∧ ∃ n : ℕ, ZFSet.pair (seq n).1 q ∈ leSet}
    refine ⟨G, ⟨hp₀, 0, hrefl p₀ hp₀⟩, fun _ hq ↦ hq.1, ⟨hone, 0, htop _ (seq 0).2⟩,
      fun p hp q hq hpq ↦ ?_, fun p hp q hq ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
    · obtain ⟨hp1, n, hnp⟩ := hp
      exact ⟨hq, n, htrans _ (seq n).2 p hp1 q hq hnp hpq⟩
    · obtain ⟨hp1, m, hmp⟩ := hp
      obtain ⟨hq1, n, hnq⟩ := hq
      let k := max m n
      refine ⟨(seq k).1, ⟨(seq k).2, k, hrefl _ (seq k).2⟩,
        htrans _ (seq k).2 _ (seq m).2 p hp1 (hseq_mono (le_max_left m n)) hmp,
        htrans _ (seq k).2 _ (seq n).2 q hq1 (hseq_mono (le_max_right m n)) hnq⟩
    · have hD : D ∈ 𝒟 := ⟨hDM, hDsub, hDdense⟩
      rw [henum] at hD
      obtain ⟨n, rfl⟩ := hD
      exact ⟨(seq (n + 1)).1, ⟨(seq (n + 1)).2, n + 1, hrefl _ (seq (n + 1)).2⟩, hseq_memD n⟩
  · let G : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ pSet ∧ ZFSet.pair p₀ q ∈ leSet}
    refine ⟨G, ⟨hp₀, hrefl p₀ hp₀⟩, fun _ hq ↦ hq.1, ⟨hone, htop p₀ hp₀⟩,
      fun p hp q hq hpq ↦ ⟨hq, htrans p₀ hp₀ p hp.1 q hq hp.2 hpq⟩,
      fun p hp q hq ↦ ⟨p₀, ⟨hp₀, hrefl p₀ hp₀⟩, hp.2, hq.2⟩, fun D hDM hDsub hDdense ↦ ?_⟩
    exact (h𝒟ne ⟨D, hDM, hDsub, hDdense⟩).elim

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L304

end ZFClass

end GenericFilters

noncomputable section

open FirstOrder FirstOrder.Language Ordinal
open FirstOrder.Language.Structure (RelMap)
open scoped Ordinal Cardinal
universe u'

namespace FirstOrder.Language

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L270
@[simp] theorem _root_.ZFClass.relMap_memSymb {M : ZFClass.{u}} (xs : Fin 2 → M) :
    RelMap (L := Language.set) memSymb xs ↔ (xs 0).1 ∈ (xs 1).1 := Iff.rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L278
def Term.bdMem {α : Type u'} {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n := memSymb.boundedFormula₂ t₁ t₂

@[simp] theorem Term.realize_bdMem {α : Type u'} {n : ℕ} {M : Type w} [Language.set.Structure M]
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t₁.bdMem t₂).Realize v xs ↔
      RelMap (L := Language.set) memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by simp [Term.bdMem]

end FirstOrder.Language

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L98
def iteratedSUnion : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, x => x
  | n + 1, x => ⋃₀ (iteratedSUnion n x)

@[simp]
theorem iteratedSUnion_zero (x : ZFSet.{u}) : iteratedSUnion 0 x = x := by
  rfl

@[simp]
theorem iteratedSUnion_succ (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (n + 1) x = ⋃₀ (iteratedSUnion n x) := by
  rfl

noncomputable def transitiveClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x

theorem transitiveClosure_def (x : ZFSet.{u}) :
    x.transitiveClosure = ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x := by
  rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L163
@[simp]
theorem mem_transitiveClosure_iff {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ ∃ n : ℕ, z ∈ iteratedSUnion n x := by
  rw [transitiveClosure_def, mem_iUnion]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

theorem iteratedSUnion_subset_transitiveClosure (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion n x ⊆ x.transitiveClosure := by
  intro z hz
  exact (mem_transitiveClosure_iff (z := z)).2 ⟨n, hz⟩

theorem subset_transitiveClosure (x : ZFSet.{u}) : x ⊆ x.transitiveClosure :=
  iteratedSUnion_subset_transitiveClosure 0 x

theorem mem_transitiveClosure_of_mem {x z : ZFSet.{u}} (h : z ∈ x) :
    z ∈ x.transitiveClosure :=
  subset_transitiveClosure x h

theorem isTransitive_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.IsTransitive := by
  intro y hy z hz
  obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hy
  exact mem_transitiveClosure_iff.2 ⟨n + 1, mem_sUnion_of_mem hz hn⟩

theorem transitiveClosure_subset_iff {x t : ZFSet.{u}} (ht : t.IsTransitive) :
    x.transitiveClosure ⊆ t ↔ x ⊆ t := by
  refine ⟨(subset_transitiveClosure x).trans, fun hxt ↦ ?_⟩
  have hsub : ∀ n, iteratedSUnion n x ⊆ t := by
    intro n
    induction n with
    | zero => exact hxt
    | succ n ih =>
      intro u hu
      obtain ⟨w, hw, huw⟩ := mem_sUnion.1 hu
      exact ht.mem_trans huw (ih hw)
  intro z hz
  obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hz
  exact hsub n hn

theorem transitiveClosure_subset {x t : ZFSet.{u}} (ht : t.IsTransitive) (hxt : x ⊆ t) :
    x.transitiveClosure ⊆ t :=
  (transitiveClosure_subset_iff ht).2 hxt

theorem transitiveClosure_subset_of_mem {x y : ZFSet.{u}} (h : y ∈ x) :
    y.transitiveClosure ⊆ x.transitiveClosure :=
  (transitiveClosure_subset_iff (isTransitive_transitiveClosure x)).2 <|
    (isTransitive_transitiveClosure x).subset_of_mem (mem_transitiveClosure_of_mem h)

theorem mem_transitiveClosure_of_mem_of_mem {x y z : ZFSet.{u}}
    (hz : z ∈ y.transitiveClosure) (hy : y ∈ x) : z ∈ x.transitiveClosure :=
  transitiveClosure_subset_of_mem hy hz

theorem iteratedSUnion_succ_eq_iUnion (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (n + 1) x = ⋃ y : x, iteratedSUnion n y.1 := by
  induction n with
  | zero =>
    ext z
    simp [Subtype.exists]
  | succ n ih =>
    ext z
    rw [iteratedSUnion_succ, ih, mem_sUnion]
    simp only [mem_iUnion, iteratedSUnion_succ, mem_sUnion]
    exact ⟨fun ⟨w, ⟨y, hwy⟩, hzw⟩ ↦ ⟨y, w, hwy, hzw⟩,
      fun ⟨y, w, hwy, hzw⟩ ↦ ⟨w, ⟨y, hwy⟩, hzw⟩⟩

theorem transitiveClosure_eq_self_union_iUnion (x : ZFSet.{u}) :
    x.transitiveClosure = x ∪ ⋃ y : x, y.1.transitiveClosure := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hz
    cases n with
    | zero => exact mem_union.2 (Or.inl hn)
    | succ n =>
      rw [iteratedSUnion_succ_eq_iUnion, mem_iUnion] at hn
      obtain ⟨y, hy⟩ := hn
      exact mem_union.2 (Or.inr (mem_iUnion.2 ⟨y, mem_transitiveClosure_iff.2 ⟨n, hy⟩⟩))
  · rcases mem_union.1 hz with hzx | hz
    · exact mem_transitiveClosure_of_mem hzx
    · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
      exact mem_transitiveClosure_of_mem_of_mem hy y.2

theorem mem_transitiveClosure_iff_mem_or {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ z ∈ x ∨ ∃ w ∈ x, z ∈ w.transitiveClosure := by
  conv_lhs => rw [transitiveClosure_eq_self_union_iUnion]
  simp [Subtype.exists]

@[simp]
theorem rank_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.rank = x.rank :=
  le_antisymm
    (subset_vonNeumann.1 <|
      (transitiveClosure_subset_iff (isTransitive_vonNeumann x.rank)).2 (subset_vonNeumann_self x))
    (rank_mono (subset_transitiveClosure x))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L538
@[simp]
theorem mk_ofNat_eq_toZFSet (n : ℕ) :
    ZFSet.mk (PSet.ofNat n) = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero =>
    change (∅ : ZFSet.{u}) = ((0 : ℕ) : Ordinal.{u}).toZFSet
    rw [Nat.cast_zero, Ordinal.toZFSet_zero]
  | succ n ih =>
    change insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) =
      ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    rw [ih, Nat.cast_add_one, Ordinal.toZFSet_add_one]

end ZFSet

namespace ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L77
theorem IsTransitiveClass.mem_of_mem {M : ZFClass.{u}} (hM : IsTransitiveClass M)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hyx : y ∈ x) : y ∈ M := hM hx hyx

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L132
variable {M : ZFClass.{u}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L156
theorem IsRudimentaryClosed.empty_mem (hM : M.IsRudimentaryClosed) : (∅ : ZFSet.{u}) ∈ M := hM.1

theorem IsRudimentaryClosed.omega_mem (hM : M.IsRudimentaryClosed) : ZFSet.omega ∈ M := hM.2.1

theorem IsRudimentaryClosed.upair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := hM.2.2.1 hx hy

theorem IsRudimentaryClosed.sUnion_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ZFSet.sUnion x ∈ M := hM.2.2.2.1 hx

theorem IsRudimentaryClosed.sdiff_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x \ y ∈ M := hM.2.2.2.2.1 hx hy

theorem IsRudimentaryClosed.prod_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ZFSet.prod x y ∈ M := hM.2.2.2.2.2 hx hy

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L237
private lemma realize_relabel_id_iff {n : ℕ}
    (φ : Language.set.Formula (M ⊕ Fin n)) (xs : Fin n → M) :
    (BoundedFormula.relabel (id : M ⊕ Fin n → M ⊕ Fin n) φ).Realize id xs ↔
      φ.Realize (Sum.elim id xs) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
    Function.comp_id, Function.comp_id]
  exact iff_of_eq (congrArg (BoundedFormula.Realize φ (Sum.elim id xs))
    (Subsingleton.elim _ default))

theorem satisfiesComprehension_iff_boundedFormula :
    M.SatisfiesComprehension ↔ ∀ x ∈ M, ∀ φ : Language.set.BoundedFormula M 1,
      x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M := by
  refine ⟨fun h x hx φ ↦ ?_, fun h x hx φ ↦ ?_⟩
  · convert h x hx φ.toFormula using 2 with z
    simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  · convert h x hx (BoundedFormula.relabel (id : M ⊕ Fin 1 → M ⊕ Fin 1) φ) using 2 with z
    simp only [realize_relabel_id_iff]

theorem SatisfiesComprehension.sep_boundedFormula_mem (hM : M.SatisfiesComprehension)
    {x : ZFSet.{u}} (hx : x ∈ M) (φ : Language.set.BoundedFormula M 1) :
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M :=
  satisfiesComprehension_iff_boundedFormula.mp hM x hx φ

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L302
theorem satisfiesReplacement_iff_boundedFormula :
    M.SatisfiesReplacement ↔ ∀ x ∈ M, ∀ ψ : Language.set.BoundedFormula M 2,
      (∀ a : M, a.1 ∈ x → ∃! b : M, ψ.Realize id ![a, b]) →
      ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
        ∃ hz : z ∈ M, ∃ a : M, a.1 ∈ x ∧ ψ.Realize id ![a, ⟨z, hz⟩] := by
  refine ⟨fun h x hx ψ huniq ↦ ?_, fun h x hx ψ huniq ↦ ?_⟩
  · convert h x hx ψ.toFormula ?_ using 4 with y _ z
    · simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    · exact fun a ha ↦ by simpa only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
        Sum.elim_comp_inr] using huniq a ha
  · convert h x hx (BoundedFormula.relabel (id : M ⊕ Fin 2 → M ⊕ Fin 2) ψ) ?_ using 4 with y _ z
    · simp only [realize_relabel_id_iff]
    · exact fun a ha ↦ by simpa only [realize_relabel_id_iff] using huniq a ha

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L332
theorem IsZFModel.isTransitiveClass (hM : M.IsZFModel) : M.IsTransitiveClass := hM.1

theorem IsZFModel.isRudimentaryClosed (hM : M.IsZFModel) : M.IsRudimentaryClosed := hM.2.1

theorem IsZFModel.satisfiesPowerset (hM : M.IsZFModel) : M.SatisfiesPowerset := hM.2.2.1

theorem IsZFModel.satisfiesComprehension (hM : M.IsZFModel) : M.SatisfiesComprehension :=
  hM.2.2.2.1

theorem IsZFModel.satisfiesReplacement (hM : M.IsZFModel) : M.SatisfiesReplacement := hM.2.2.2.2

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L410
variable {M : ZFClass.{u}}

theorem IsRudimentaryClosed.singleton_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M :=
  (show ({x, x} : ZFSet.{u}) = {x} by ext; simp) ▸ hM.upair_mem hx hx

theorem IsRudimentaryClosed.union_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M :=
  ZFSet.sUnion_pair x y ▸ hM.sUnion_mem (hM.upair_mem hx hy)

theorem IsRudimentaryClosed.inter_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M :=
  (show x \ (x \ y) = x ∩ y by ext; simp; tauto) ▸ hM.sdiff_mem hx (hM.sdiff_mem hx hy)

theorem IsRudimentaryClosed.insert_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M :=
  ZFSet.insert_eq x y ▸ hM.union_mem (hM.singleton_mem hx) hy

theorem IsRudimentaryClosed.pair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.upair_mem (hM.singleton_mem hx) (hM.upair_mem hx hy)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L627

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/LevyReflection.lean#L910
noncomputable def rankSlice (M : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  (ZFSet.vonNeumann α).sep (· ∈ M)

@[simp] theorem mem_rankSlice_iff {M : ZFClass.{u}} {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ rankSlice M α ↔ x ∈ ZFSet.vonNeumann α ∧ x ∈ M := ZFSet.mem_sep

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelDefinability.lean#L37
namespace FirstOrder.Language.BoundedFormula

def reindexTerm {α : Type*} {m n : ℕ} (f : Fin m → Fin n) :
    Language.set.Term (α ⊕ Fin m) → Language.set.Term (α ⊕ Fin n) :=
  Term.relabel (Sum.map id f)

def liftMap {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last n)

def reindex {α : Type*} : ∀ {m n : ℕ}, (Fin m → Fin n) →
    Language.set.BoundedFormula α m → Language.set.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (reindexTerm f t₁) (reindexTerm f t₂)
  | _, _, f, .rel R ts => .rel R (fun i ↦ reindexTerm f (ts i))
  | _, _, f, .imp φ₁ φ₂ => .imp (reindex f φ₁) (reindex f φ₂)
  | _, _, f, .all φ => .all (reindex (liftMap f) φ)

@[simp]
theorem realize_reindexTerm {α M : Type*} [Language.set.Structure M] {m n : ℕ}
    (f : Fin m → Fin n) (t : Language.set.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin n → M) :
    (reindexTerm f t).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ f)) := by
  rw [reindexTerm, Term.realize_relabel]
  exact congrArg t.realize (funext fun x ↦ by cases x <;> rfl)

@[simp]
theorem realize_reindex {α M : Type*} [Language.set.Structure M] {m n : ℕ}
    (f : Fin m → Fin n) (φ : Language.set.BoundedFormula α m) (v : α → M) (xs : Fin n → M) :
    (reindex f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ => simp only [reindex, Realize, realize_reindexTerm]
  | rel R ts =>
    simp only [reindex, Realize]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ realize_reindexTerm f (ts i) v xs))
  | imp _ _ ih₁ ih₂ => simp [reindex, ih₁, ih₂]
  | all ψ ih =>
    simp only [reindex, realize_all]
    refine forall_congr' fun a ↦ (ih (liftMap f) (Fin.snoc xs a)).trans ?_
    exact iff_of_eq (congrArg (Realize ψ v)
      (funext fun i ↦ Fin.lastCases (by simp [liftMap]) (fun _ ↦ by simp [liftMap]) i))

def mapFree {α β : Type*} (g : α → β) :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → Language.set.BoundedFormula β n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map g id))
  | _, .imp φ₁ φ₂ => .imp (mapFree g φ₁) (mapFree g φ₂)
  | _, .all φ => .all (mapFree g φ)

@[simp]
theorem realize_mapFree {α β M : Type*} [Language.set.Structure M] (g : α → β) {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : β → M) (xs : Fin n → M) :
    (mapFree g φ).Realize v xs ↔ φ.Realize (v ∘ g) xs := by
  have h : ∀ {k} (ys : Fin k → M), Sum.elim v ys ∘ Sum.map g id = Sum.elim (v ∘ g) ys :=
    fun _ ↦ funext fun x ↦ by cases x <;> rfl
  induction φ with
  | falsum => rfl
  | equal => simp [mapFree, Realize, h]
  | rel => simp [mapFree, Realize, h]
  | imp _ _ ih₁ ih₂ => simp [mapFree, ih₁, ih₂]
  | all _ ih => simp [mapFree, ih]

def termIdx {n : ℕ} : Language.set.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => e.elim
  | .var (.inr i) => i
  | .func f _ => isEmptyElim f

@[simp]
theorem realize_termIdx {M : Type*} [Language.set.Structure M] {n : ℕ}
    (t : Language.set.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (termIdx t) := by
  cases t with
  | var x => cases x with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact isEmptyElim f

end FirstOrder.Language.BoundedFormula

/-! ### 2. Check-Name Membership API -/

namespace ZFSet

theorem mem_checkName_iff {one x z : ZFSet.{u}} :
    z ∈ checkName one x ↔ ∃ y ∈ x, z = pair (checkName one y) one := by
  have hfix : checkName one x = iUnion fun y : x ↦ {pair (checkName one y.1) one} :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u})))
      (fun u ih ↦ iUnion fun y : u ↦ {pair (ih y.1 (rank_lt_of_mem y.2)) one}) x
  rw [hfix, mem_iUnion]
  exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, mem_singleton.mp hz⟩,
    fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, mem_singleton.mpr hz⟩⟩

theorem left_mem_sUnion_sUnion {a b s : ZFSet.{u}} (h : pair a b ∈ s) :
    a ∈ s.sUnion.sUnion :=
  mem_sUnion.mpr ⟨{a}, mem_sUnion.mpr ⟨pair a b, h, mem_insert _ _⟩, mem_singleton.mpr rfl⟩

theorem right_mem_sUnion_sUnion {a b s : ZFSet.{u}} (h : pair a b ∈ s) :
    b ∈ s.sUnion.sUnion :=
  mem_sUnion.mpr ⟨{a, b}, mem_sUnion.mpr
    ⟨pair a b, h, mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩,
    mem_insert_of_mem _ (mem_singleton.mpr rfl)⟩

end ZFSet

/-! ### 3. Uniform (`ZFDef`) and Parameterized (`IsDef`) Definability Combinators -/

namespace ZFClass

private def consToSnoc (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases (Fin.last n) Fin.castSucc

private lemma snoc_comp_consToSnoc {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) :
    Fin.snoc xs a ∘ consToSnoc n = Matrix.vecCons a xs :=
  funext fun i ↦ Fin.cases (by simp [consToSnoc]) (fun j ↦ by simp [consToSnoc]) i

def ZFDef (n : ℕ) (P : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.BoundedFormula Empty n,
    ∀ (M : ZFClass.{u}) (hM : M.IsZFModel) (xs : Fin n → M),
      P M hM xs ↔ φ.Realize Empty.elim xs

def IsDef (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.BoundedFormula M n, ∀ xs : Fin n → M, P xs ↔ φ.Realize id xs

section ZFDefOps

variable {n m : ℕ}
variable {P Q : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin n → M) → Prop}

theorem ZFDef.congr (h : ∀ (M : ZFClass.{u}) (hM : M.IsZFModel) xs, P M hM xs ↔ Q M hM xs)
    (hQ : ZFDef n Q) : ZFDef n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun M hM xs ↦ (h M hM xs).trans (hφ M hM xs)⟩

theorem ZFDef.relabel (f : Fin m → Fin n)
    {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin m → M) → Prop} (hR : ZFDef m R) :
    ZFDef n (fun M hM xs ↦ R M hM (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨BoundedFormula.reindex f φ, fun M hM xs ↦ (hφ M hM (xs ∘ f)).trans
    (BoundedFormula.realize_reindex f φ Empty.elim xs).symm⟩

theorem ZFDef.bot : ZFDef.{u} n (fun _ _ _ ↦ False) :=
  ⟨⊥, fun _ _ _ ↦ Iff.rfl⟩

theorem ZFDef.of_eq (i j : Fin n) : ZFDef.{u} n (fun _ _ xs ↦ (xs i).1 = (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j)), fun _ _ _ ↦ by
    simp [Subtype.ext_iff]⟩

theorem ZFDef.of_mem (i j : Fin n) : ZFDef.{u} n (fun _ _ xs ↦ (xs i).1 ∈ (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j)), fun _ _ _ ↦ by simp⟩

theorem ZFDef.and (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ∧ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem ZFDef.or (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ∨ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem ZFDef.imp (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs → Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem ZFDef.iff (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ↔ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

theorem ZFDef.all_snoc {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∀ a : M, R M hM (Fin.snoc xs a)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.all, fun M hM xs ↦ by simp [hφ M hM]⟩

theorem ZFDef.ex_snoc {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∃ a : M, R M hM (Fin.snoc xs a)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.ex, fun M hM xs ↦ by simp [hφ M hM]⟩

theorem ZFDef.all {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∀ a : M, R M hM (Matrix.vecCons a xs)) :=
  (hR.relabel (consToSnoc n)).all_snoc.congr fun _ _ xs ↦
    forall_congr' fun a ↦ by rw [snoc_comp_consToSnoc]

theorem ZFDef.ex {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∃ a : M, R M hM (Matrix.vecCons a xs)) :=
  (hR.relabel (consToSnoc n)).ex_snoc.congr fun _ _ xs ↦
    exists_congr fun a ↦ by rw [snoc_comp_consToSnoc]

theorem ZFDef.toIsDef (hP : ZFDef n P) {M : ZFClass.{u}} (hM : M.IsZFModel) :
    IsDef M n (P M hM) :=
  let ⟨φ, hφ⟩ := hP
  ⟨BoundedFormula.mapFree Empty.elim φ, fun xs ↦ (hφ M hM xs).trans <| by
    rw [BoundedFormula.realize_mapFree]
    exact iff_of_eq (congrArg (fun f ↦ φ.Realize f xs) (funext fun e ↦ e.elim))⟩

end ZFDefOps

section IsDefOps

variable {M : ZFClass.{u}} {n m : ℕ} {P Q : (Fin n → M) → Prop}

theorem IsDef.congr (h : ∀ xs, P xs ↔ Q xs) (hQ : IsDef M n Q) : IsDef M n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun xs ↦ (h xs).trans (hφ xs)⟩

theorem IsDef.relabel (f : Fin m → Fin n) {R : (Fin m → M) → Prop} (hR : IsDef M m R) :
    IsDef M n (fun xs ↦ R (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨BoundedFormula.reindex f φ, fun xs ↦ (hφ (xs ∘ f)).trans
    (BoundedFormula.realize_reindex f φ id xs).symm⟩

theorem IsDef.of_eq (i j : Fin n) : IsDef M n (fun xs ↦ (xs i).1 = (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j)), fun _ ↦ by simp [Subtype.ext_iff]⟩

theorem IsDef.of_mem (i j : Fin n) : IsDef M n (fun xs ↦ (xs i).1 ∈ (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j)), fun _ ↦ by simp⟩

theorem IsDef.of_const_eq (i : Fin n) (c : M) : IsDef M n (fun xs ↦ (xs i).1 = c.1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inl c)), fun _ ↦ by simp [Subtype.ext_iff]⟩

theorem IsDef.of_mem_const (i : Fin n) (c : M) : IsDef M n (fun xs ↦ (xs i).1 ∈ c.1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inl c)), fun _ ↦ by simp⟩

theorem IsDef.not (hP : IsDef M n P) : IsDef M n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ.not, fun xs ↦ by simp [hφ xs]⟩

theorem IsDef.and (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem IsDef.or (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem IsDef.imp (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem IsDef.iff (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

theorem IsDef.all {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) :
    IsDef M n (fun xs ↦ ∀ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR.relabel (consToSnoc n)
  ⟨φ.all, fun xs ↦ by
    simp only [BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ by
      have h := hφ (Fin.snoc xs a)
      dsimp only at h
      rwa [snoc_comp_consToSnoc] at h⟩

theorem IsDef.ex {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) :
    IsDef M n (fun xs ↦ ∃ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR.relabel (consToSnoc n)
  ⟨φ.ex, fun xs ↦ by
    simp only [BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ by
      have h := hφ (Fin.snoc xs a)
      dsimp only at h
      rwa [snoc_comp_consToSnoc] at h⟩

theorem IsDef.fix {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) (c : M) :
    IsDef M n (fun xs ↦ R (Matrix.vecCons c xs)) :=
  IsDef.congr (fun _ ↦ ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, he, h⟩ ↦ (Subtype.ext he) ▸ h⟩)
    (IsDef.ex ((IsDef.of_const_eq 0 c).and hR))

theorem IsDef.fixRight {k : ℕ} : ∀ {m : ℕ} {R : (Fin (k + m) → M) → Prop},
    IsDef M (k + m) R → ∀ (cs : Fin m → M), IsDef M k (fun xs ↦ R (Fin.addCases xs cs))
  | 0, _, hR, _ => hR.congr fun xs ↦
      iff_of_eq (congrArg _ (funext fun i ↦ by simp [Fin.addCases]; congr))
  | m + 1, R, hR, cs => by
      have h1 : IsDef M (k + m) (fun ys ↦ R (Fin.snoc ys (cs (Fin.last m)))) :=
        ((hR.relabel (Fin.lastCases 0 Fin.succ)).fix (cs (Fin.last m))).congr fun ys ↦
          iff_of_eq (congrArg R (funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i))
      exact (IsDef.fixRight h1 (Fin.init cs)).congr fun xs ↦
        iff_of_eq (congrArg R (funext fun i ↦ Fin.lastCases
          (by rw [Fin.snoc_last]; rw [show Fin.last (k.add m) = Fin.natAdd k (Fin.last m) from
            Fin.ext rfl, Fin.addCases_right])
          (fun j ↦ by
            rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) j
            · rw [Fin.addCases_left,
                show (Fin.castAdd m r).castSucc = Fin.castAdd (m + 1) r from Fin.ext rfl,
                Fin.addCases_left]
            · rw [Fin.addCases_right, Fin.init_def,
                show (Fin.natAdd k s).castSucc = Fin.natAdd k s.castSucc from Fin.ext rfl,
                Fin.addCases_right]) i))

theorem IsDef.fixLeft {k m : ℕ} {R : (Fin (m + k) → M) → Prop} (hR : IsDef M (m + k) R)
    (cs : Fin m → M) : IsDef M k (fun xs ↦ R (Fin.addCases cs xs)) :=
  (IsDef.fixRight (hR.relabel (Fin.addCases (Fin.natAdd k) (Fin.castAdd m))) cs).congr fun xs ↦
    iff_of_eq (congrArg R (funext fun i ↦
      Fin.addCases (fun r ↦ by simp) (fun s ↦ by simp) i))

theorem IsDef.sep_mem (hM : M.IsTransitiveClass) (hcomp : M.SatisfiesComprehension)
    {a : ZFSet.{u}} (ha : a ∈ M) {P : ZFSet.{u} → Prop}
    (hP : IsDef M 1 (fun xs ↦ P (xs 0).1)) : a.sep P ∈ M := by
  obtain ⟨φ, hφ⟩ := hP
  have hEq : a.sep P = a.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) := by
    ext z; simp only [ZFSet.mem_sep]
    exact and_congr_right fun hza ↦ let hz := hM.mem_of_mem ha hza
      ⟨fun h ↦ ⟨hz, (hφ ![⟨z, hz⟩]).mp h⟩, fun ⟨_, h⟩ ↦ (hφ ![⟨z, hz⟩]).mpr h⟩
  exact hEq ▸ hcomp.sep_boundedFormula_mem ha φ

theorem IsDef.replacement (hrep : M.SatisfiesReplacement) {a : ZFSet.{u}} (ha : a ∈ M)
    {P : M → M → Prop} (hP : IsDef M 2 (fun xs ↦ P (xs 0) (xs 1)))
    (huniq : ∀ x : M, x.1 ∈ a → ∃! y : M, P x y) :
    ∃ b ∈ M, ∀ z : ZFSet.{u}, z ∈ b ↔ ∃ hz : z ∈ M, ∃ x : M, x.1 ∈ a ∧ P x ⟨z, hz⟩ := by
  obtain ⟨φ, hφ⟩ := hP
  have h1 : ∀ x y : M, P x y ↔ φ.Realize id ![x, y] := fun x y ↦ hφ ![x, y]
  obtain ⟨b, hbM, hb⟩ :=
    satisfiesReplacement_iff_boundedFormula.mp hrep a ha φ
      (fun x hx ↦ by simpa only [← h1] using huniq x hx)
  exact ⟨b, hbM, fun z ↦ (hb z).trans (exists_congr fun hz ↦ exists_congr fun x ↦
    and_congr_right fun _ ↦ (h1 x ⟨z, hz⟩).symm)⟩

theorem IsDef.ex_mem (htr : M.IsTransitiveClass) (c : M) {P : ZFSet.{u} → (Fin n → M) → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs 0).1 (xs ∘ Fin.succ)) :
    IsDef M n fun xs ↦ ∃ a ∈ c.1, P a xs :=
  (IsDef.ex ((IsDef.of_mem_const 0 c).and hP)).congr fun _ ↦
    ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem c.2 ha⟩, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a.1, ha, hp⟩⟩

theorem IsDef.all_mem (htr : M.IsTransitiveClass) (c : M) {P : ZFSet.{u} → (Fin n → M) → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs 0).1 (xs ∘ Fin.succ)) :
    IsDef M n fun xs ↦ ∀ a ∈ c.1, P a xs :=
  (IsDef.all ((IsDef.of_mem_const 0 c).imp hP)).congr fun _ ↦
    ⟨fun h (a : M) ha ↦ h a.1 ha, fun h a ha ↦ h ⟨a, htr.mem_of_mem c.2 ha⟩ ha⟩

theorem IsTransitiveClass.isDef_eq_of_mem_iff (htr : M.IsTransitiveClass)
    {f : (Fin n → M) → ZFSet.{u}} (hfM : ∀ xs, f xs ∈ M)
    {Q : (Fin n → M) → ZFSet.{u} → Prop}
    (hQ : IsDef M (n + 1) fun xs ↦ Q (xs ∘ Fin.succ) (xs 0).1)
    (hiff : ∀ xs (z : M), z.1 ∈ f xs ↔ Q xs z.1) :
    IsDef M (n + 1) fun xs ↦ (xs 0).1 = f (xs ∘ Fin.succ) :=
  (IsDef.all ((IsDef.of_mem 0 1).iff (hQ.relabel (Fin.cases 0 (fun i ↦ i.succ.succ))))).congr
    fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h z ↦ h ▸ hiff (xs ∘ Fin.succ) z, fun h ↦ ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hiff _ ⟨z, htr.mem_of_mem (xs 0).2 hz⟩).mpr
            ((h ⟨z, htr.mem_of_mem (xs 0).2 hz⟩).mp hz),
         fun hz ↦ let hm := htr.mem_of_mem (hfM (xs ∘ Fin.succ)) hz
            (h ⟨z, hm⟩).mpr ((hiff _ ⟨z, hm⟩).mp hz)⟩⟩

end IsDefOps

section BasicZFDef

theorem pair_left_mem_of_isTransitive {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

theorem pair_right_mem_of_isTransitive {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

theorem zfDef_sub : ZFDef.{u} 2 (fun _ _ xs ↦ (xs 0).1 ⊆ (xs 1).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h _ ha ↦ h ha, fun h z hz ↦ h ⟨z, hM.isTransitiveClass.mem_of_mem (xs 0).2 hz⟩ hz⟩)
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.of_mem 0 2)))

theorem zfDef_isUpair : ZFDef.{u} 3 (fun _ _ xs ↦ (xs 2).1 = {(xs 0).1, (xs 1).1}) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨by simp [h], by simp [h]⟩, fun a ha ↦ by
        rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ha; exact ha⟩,
      fun ⟨⟨h0, h1⟩, ha⟩ ↦ ZFSet.ext fun z ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
        exact ⟨fun hz ↦ ha ⟨z, hM.isTransitiveClass.mem_of_mem (xs 2).2 hz⟩ hz,
          fun h ↦ h.elim (· ▸ h0) (· ▸ h1)⟩⟩)
    (((ZFDef.of_mem 0 2).and (ZFDef.of_mem 1 2)).and
      (ZFDef.all ((ZFDef.of_mem 0 3).imp ((ZFDef.of_eq 0 1).or (ZFDef.of_eq 0 2)))))

theorem zfDef_isPair : ZFDef.{u} 3 (fun _ _ xs ↦ (xs 2).1 = ZFSet.pair (xs 0).1 (xs 1).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨{(xs 0).1}, hM.isTransitiveClass.mem_of_mem (xs 2).2
        (h ▸ ZFSet.mem_insert _ _)⟩,
      ⟨{(xs 0).1, (xs 1).1}, hM.isTransitiveClass.mem_of_mem (xs 2).2
        (h ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩,
      ⟨by ext; simp, rfl⟩, h⟩,
      fun ⟨_, _, ⟨hs, hq⟩, hp⟩ ↦ by rw [hp, hs, hq, ZFSet.pair]; congr 1; ext; simp⟩)
    (ZFDef.ex (ZFDef.ex (((zfDef_isUpair.relabel ![2, 2, 1]).and
      (zfDef_isUpair.relabel ![2, 3, 0])).and (zfDef_isUpair.relabel ![1, 0, 4]))))

theorem zfDef_pairMem : ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.pair (xs 0).1 (xs 1).1 ∈ (xs 2).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isTransitiveClass.mem_of_mem (xs 2).2 h⟩, h, rfl⟩,
      fun ⟨_, hp, e⟩ ↦ e ▸ hp⟩)
    (ZFDef.ex ((ZFDef.of_mem 0 3).and (zfDef_isPair.relabel ![1, 2, 0])))

theorem isDef_pairMem_const {M : ZFClass.{u}} (hM : M.IsZFModel) (c : M) {n : ℕ} (i j : Fin n) :
    IsDef M n (fun xs ↦ ZFSet.pair (xs i).1 (xs j).1 ∈ c.1) :=
  ((((zfDef_pairMem.toIsDef hM).relabel ![1, 2, 0]).fix c).relabel ![i, j]).congr fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem isDef_pairMem_fixedRight {M : ZFClass.{u}} (hM : M.IsZFModel) (c r : M) :
    IsDef M 1 (fun xs ↦ ZFSet.pair (xs 0).1 r.1 ∈ c.1) :=
  (((isDef_pairMem_const hM c 1 0).fix r).congr fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one])

theorem zfDef_isTrans : ZFDef.{u} 1 (fun _ _ xs ↦ (xs 0).1.IsTransitive) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ht a ha b hb ↦ ht.mem_trans hb ha, fun h {a} ha {b} hb ↦
      h ⟨a, hM.isTransitiveClass.mem_of_mem (xs 0).2 ha⟩ ha
        ⟨b, hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem (xs 0).2 ha) hb⟩ hb⟩)
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.of_mem 0 2)))))

theorem zfDef_isOrd : ZFDef.{u} 1 (fun _ _ xs ↦ (xs 0).1.IsOrdinal) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    exact and_congr_right fun _ ↦
      ⟨fun h a ha ↦ h a.1 ha, fun h a ha ↦ h ⟨a, hM.isTransitiveClass.mem_of_mem (xs 0).2 ha⟩ ha⟩)
    (zfDef_isTrans.and (ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_isTrans.relabel ![0]))))

theorem zfDef_isPairPair :
    ZFDef.{u} 4 (fun _ _ xs ↦ (xs 3).1 = ZFSet.pair (xs 0).1 (ZFSet.pair (xs 1).1 (xs 2).1)) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isRudimentaryClosed.pair_mem (xs 1).2 (xs 2).2⟩, rfl, h⟩,
      fun ⟨_, hq, hp⟩ ↦ hq ▸ hp⟩)
    (ZFDef.ex ((zfDef_isPair.relabel ![2, 3, 0]).and (zfDef_isPair.relabel ![1, 0, 4])))

theorem zfDef_pairPairMem :
    ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.pair (xs 0).1 (ZFSet.pair (xs 1).1 (xs 2).1) ∈ (xs 3).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isTransitiveClass.mem_of_mem (xs 3).2 h⟩, h, rfl⟩,
      fun ⟨_, hp, hq⟩ ↦ hq ▸ hp⟩)
    (ZFDef.ex ((ZFDef.of_mem 0 4).and (zfDef_isPairPair.relabel ![1, 2, 3, 0])))

end BasicZFDef

section TransitiveClosureAndRecursion

def IsMinTransContaining (M : ZFClass.{u}) (w D : ZFSet.{u}) : Prop :=
  w ∈ D ∧ D.IsTransitive ∧ ∀ D' : M, D'.1 ⊆ D → w ∈ D'.1 → D'.1.IsTransitive → D'.1 = D

theorem zfDef_isMinTransContaining :
    ZFDef.{u} 2 (fun M _ xs ↦ IsMinTransContaining M (xs 0).1 (xs 1).1) :=
  ZFDef.congr (fun _ _ xs ↦ by
    simp only [IsMinTransContaining, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, and_assoc])
    (((ZFDef.of_mem 0 1).and (zfDef_isTrans.relabel ![1])).and
      (ZFDef.all ((zfDef_sub.relabel ![0, 2]).imp
        ((ZFDef.of_mem 1 0).imp ((zfDef_isTrans.relabel ![0]).imp (ZFDef.of_eq 0 2))))))

private lemma isMinTransContaining_insert_tc (M : ZFClass.{u}) (x : ZFSet.{u}) :
    IsMinTransContaining M x (insert x x.transitiveClosure) := by
  refine ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), fun u hu v hvu ↦ ?_,
    fun D' hsub hxD' hD'tr ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub hz, fun hz ↦ ?_⟩⟩
  · rcases ZFSet.mem_insert_iff.mp hu with hux | htc
    · rw [hux] at hvu
      exact ZFSet.mem_insert_of_mem _ (ZFSet.subset_transitiveClosure x hvu)
    · exact ZFSet.mem_insert_of_mem _ ((ZFSet.isTransitive_transitiveClosure x).mem_trans hvu htc)
  · rcases ZFSet.mem_insert_iff.mp hz with hzx | htc
    · exact hzx ▸ hxD'
    · exact ZFSet.transitiveClosure_subset hD'tr (fun w hw ↦ hD'tr.mem_trans hw hxD') htc

private lemma isMinTransContaining_unique {M : ZFClass.{u}} (hM : M.IsZFModel) {w D₁ D₂ : ZFSet.{u}}
    (hD₁M : D₁ ∈ M) (hD₂M : D₂ ∈ M)
    (h₁ : IsMinTransContaining M w D₁) (h₂ : IsMinTransContaining M w D₂) : D₁ = D₂ := by
  have hinterM : D₁ ∩ D₂ ∈ M := hM.isRudimentaryClosed.inter_mem hD₁M hD₂M
  have hinterTr : (D₁ ∩ D₂).IsTransitive := fun u hu v hvu ↦
    ZFSet.mem_inter.mpr ⟨h₁.2.1.mem_trans hvu (ZFSet.mem_inter.mp hu).1,
      h₂.2.1.mem_trans hvu (ZFSet.mem_inter.mp hu).2⟩
  have h1 : D₁ ∩ D₂ = D₁ := h₁.2.2 ⟨_, hinterM⟩ (fun _ h ↦ (ZFSet.mem_inter.mp h).1)
    (ZFSet.mem_inter.mpr ⟨h₁.1, h₂.1⟩) hinterTr
  have h2 : D₁ ∩ D₂ = D₂ := h₂.2.2 ⟨_, hinterM⟩ (fun _ h ↦ (ZFSet.mem_inter.mp h).2)
    (ZFSet.mem_inter.mpr ⟨h₁.1, h₂.1⟩) hinterTr
  exact h1.symm.trans h2

theorem IsZFModel.insert_transitiveClosure_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} (hx : x ∈ M) :
    insert x x.transitiveClosure ∈ M ∧ x.transitiveClosure ∈ M := by
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    have huniq : ∀ w : M, w.1 ∈ x → ∃! D : M, IsMinTransContaining M w.1 D.1 := by
      intro w hw
      have hwtc := (ih w.1 (ZFSet.rank_lt_of_mem hw) (hM.isTransitiveClass.mem_of_mem hx hw)).1
      refine ⟨⟨_, hwtc⟩, isMinTransContaining_insert_tc M w.1, fun D hD ↦ Subtype.ext ?_⟩
      exact isMinTransContaining_unique hM D.2 hwtc hD (isMinTransContaining_insert_tc M w.1)
    obtain ⟨R, hRM, hR⟩ :=
      (zfDef_isMinTransContaining.toIsDef hM).replacement hM.satisfiesReplacement hx huniq
    have htcEq : x.transitiveClosure = R.sUnion := by
      ext z
      rw [ZFSet.mem_transitiveClosure_iff_mem_or, ZFSet.mem_sUnion]
      constructor
      · intro hz
        rcases hz with hzx | ⟨w, hwx, hzw⟩
        · have hwM := hM.isTransitiveClass.mem_of_mem hx hzx
          have hwtc := (ih z (ZFSet.rank_lt_of_mem hzx) hwM).1
          exact ⟨insert z z.transitiveClosure,
            (hR _).mpr ⟨hwtc, ⟨z, hwM⟩, hzx, isMinTransContaining_insert_tc M z⟩,
            ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
        · have hwM := hM.isTransitiveClass.mem_of_mem hx hwx
          have hwtc := (ih w (ZFSet.rank_lt_of_mem hwx) hwM).1
          exact ⟨insert w w.transitiveClosure,
            (hR _).mpr ⟨hwtc, ⟨w, hwM⟩, hwx, isMinTransContaining_insert_tc M w⟩,
            ZFSet.mem_insert_of_mem _ hzw⟩
      · rintro ⟨D, hDR, hzD⟩
        obtain ⟨hDM, w, hwx, hDmin⟩ := (hR D).mp hDR
        have hwtc := (ih w.1 (ZFSet.rank_lt_of_mem hwx) w.2).1
        have hDEq : D = insert w.1 w.1.transitiveClosure :=
          isMinTransContaining_unique hM hDM hwtc hDmin (isMinTransContaining_insert_tc M w.1)
        rw [hDEq, ZFSet.mem_insert_iff] at hzD
        exact hzD.elim (fun e ↦ .inl (e ▸ hwx)) (fun h ↦ .inr ⟨w.1, hwx, h⟩)
    have htcM : x.transitiveClosure ∈ M := htcEq ▸ hM.isRudimentaryClosed.sUnion_mem hRM
    exact ⟨hM.isRudimentaryClosed.insert_mem hx htcM, htcM⟩

theorem IsZFModel.transitiveClosure_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} (hx : x ∈ M) : x.transitiveClosure ∈ M :=
  (hM.insert_transitiveClosure_mem hx).2

noncomputable def wfRecStep (step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun u ih ↦
    step u (ZFSet.iUnion fun w : u.transitiveClosure ↦
      {ZFSet.pair w.1
        (ih w.1 ((ZFSet.rank_lt_of_mem w.2).trans_eq (ZFSet.rank_transitiveClosure u)))})

theorem wfRecStep_eq (step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (u : ZFSet.{u}) :
    wfRecStep step u =
      step u (ZFSet.iUnion fun w : u.transitiveClosure ↦
        {ZFSet.pair w.1 (wfRecStep step w.1)}) := by
  conv_lhs => rw [wfRecStep, WellFounded.fix_eq]
  rfl

private def IsRecTableFor (M : ZFClass.{u}) (step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (x h : ZFSet.{u}) : Prop :=
  (∀ p : M, p.1 ∈ h → ∃ u v : M, p.1 = ZFSet.pair u.1 v.1) ∧
  (∀ u v₁ v₂ : M, ZFSet.pair u.1 v₁.1 ∈ h → ZFSet.pair u.1 v₂.1 ∈ h → v₁.1 = v₂.1) ∧
  (∃ D : M, (∀ u : M, u.1 ∈ D.1 ↔ ∃ v : M, ZFSet.pair u.1 v.1 ∈ h) ∧
    IsMinTransContaining M x D.1) ∧
  (∀ u v : M, ZFSet.pair u.1 v.1 ∈ h →
    ∃ T g : M, IsMinTransContaining M u.1 T.1 ∧
      (∀ p : M, p.1 ∈ g.1 ↔
        p.1 ∈ h ∧ ∃ w z : M, w.1 ∈ T.1 ∧ w.1 ≠ u.1 ∧ p.1 = ZFSet.pair w.1 z.1) ∧
      v.1 = step u.1 g.1)

private lemma isRecTableFor_sound {M : ZFClass.{u}} (hM : M.IsZFModel)
    {step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {x h : ZFSet.{u}} (hhM : h ∈ M)
    (hrec : IsRecTableFor M step x h) :
    ∀ p, p ∈ h ↔ ∃ u ∈ insert x x.transitiveClosure, p = ZFSet.pair u (wfRecStep step u) := by
  let htr := hM.isTransitiveClass
  obtain ⟨hpairs, huniq, ⟨D, hDdom, hDmin⟩, hstep⟩ := hrec
  have hDEq : D.1 = insert x x.transitiveClosure := by
    have hxM : x ∈ M := htr.mem_of_mem D.2 hDmin.1
    exact isMinTransContaining_unique hM D.2 (hM.insert_transitiveClosure_mem hxM).1
      hDmin (isMinTransContaining_insert_tc M x)
  have hval : ∀ u v, ZFSet.pair u v ∈ h → v = wfRecStep step u := by
    intro u
    induction u using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h u ih =>
      intro v hp
      have huM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hhM hp)
      have hvM := pair_right_mem_of_isTransitive htr (htr.mem_of_mem hhM hp)
      obtain ⟨T, g, hTmin, hgiff, hvstep⟩ := hstep ⟨u, huM⟩ ⟨v, hvM⟩ hp
      have hTEq : T.1 = insert u u.transitiveClosure :=
        isMinTransContaining_unique hM T.2 (hM.insert_transitiveClosure_mem huM).1
          hTmin (isMinTransContaining_insert_tc M u)
      have hgEq : g.1 = ZFSet.iUnion fun w : u.transitiveClosure ↦
          {ZFSet.pair w.1 (wfRecStep step w.1)} := by
        ext p
        rw [ZFSet.mem_iUnion]
        constructor
        · intro hpg
          obtain ⟨hph, w, z, hwT, hwne, rfl⟩ := (hgiff ⟨p, htr.mem_of_mem g.2 hpg⟩).mp hpg
          have hwtc : w.1 ∈ u.transitiveClosure := by
            rw [hTEq, ZFSet.mem_insert_iff] at hwT
            exact hwT.resolve_left hwne
          have hwrank : w.1.rank < u.rank :=
            (ZFSet.rank_lt_of_mem hwtc).trans_eq (ZFSet.rank_transitiveClosure u)
          exact ⟨⟨w.1, hwtc⟩, ZFSet.mem_singleton.mpr (by rw [ih w.1 hwrank z.1 hph])⟩
        · rintro ⟨⟨w, hwtc⟩, hps⟩
          rw [ZFSet.mem_singleton] at hps; subst hps
          have hwD : w ∈ D.1 := by
            have huD : u ∈ D.1 := (hDdom ⟨u, huM⟩).mpr ⟨⟨v, hvM⟩, hp⟩
            exact ZFSet.transitiveClosure_subset hDmin.2.1 (fun z hz ↦ hDmin.2.1.mem_trans hz huD)
              hwtc
          have hwM : w ∈ M := htr.mem_of_mem D.2 hwD
          obtain ⟨z, hwz⟩ := (hDdom ⟨w, hwM⟩).mp hwD
          have hwrank : w.rank < u.rank :=
            (ZFSet.rank_lt_of_mem hwtc).trans_eq (ZFSet.rank_transitiveClosure u)
          have hzEq : z.1 = wfRecStep step w := ih w hwrank z.1 hwz
          have hwne : w ≠ u := fun e ↦ by subst e; exact lt_irrefl _ hwrank
          have hwz' : ZFSet.pair w (wfRecStep step w) ∈ h := hzEq ▸ hwz
          have hpairM : ZFSet.pair w (wfRecStep step w) ∈ M := htr.mem_of_mem hhM hwz'
          have hzvM : wfRecStep step w ∈ M := hzEq ▸ z.2
          exact (hgiff ⟨_, hpairM⟩).mpr
            ⟨hwz', ⟨w, hwM⟩, ⟨_, hzvM⟩,
              hTEq ▸ ZFSet.mem_insert_of_mem _ hwtc, hwne, rfl⟩
      change v = step u g.1 at hvstep
      rw [hvstep, hgEq, wfRecStep_eq]
  intro p
  constructor
  · intro hp
    obtain ⟨u, v, rfl⟩ := hpairs ⟨p, htr.mem_of_mem hhM hp⟩ hp
    have huD : u.1 ∈ insert x x.transitiveClosure := hDEq ▸ (hDdom u).mpr ⟨v, hp⟩
    exact ⟨u.1, huD, by rw [hval u.1 v.1 hp]⟩
  · rintro ⟨u, huD, rfl⟩
    have huD' : u ∈ D.1 := hDEq.symm ▸ huD
    have huM : u ∈ M := htr.mem_of_mem D.2 huD'
    obtain ⟨v, hp⟩ := (hDdom ⟨u, huM⟩).mp huD'
    rwa [hval u v.1 hp] at hp

private lemma isDef_isRecTableFor {M : ZFClass.{u}} (hM : M.IsZFModel)
    {step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hstep_def : IsDef M 3 (fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1)) :
    IsDef M 2 (fun xs ↦ IsRecTableFor M step (xs 0).1 (xs 1).1) := by
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPairMem := zfDef_pairMem.toIsDef hM
  have hdMin := zfDef_isMinTransContaining.toIsDef hM
  exact IsDef.congr (fun xs ↦ by
    simp only [IsRecTableFor, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]) <|
    (IsDef.all ((IsDef.of_mem 0 2).imp (IsDef.ex (IsDef.ex (hdPair.relabel ![1, 0, 2]))))).and <|
    (IsDef.all (IsDef.all (IsDef.all ((hdPairMem.relabel ![2, 1, 4]).imp
      ((hdPairMem.relabel ![2, 0, 4]).imp (IsDef.of_eq 1 0)))))).and <|
    (IsDef.ex ((IsDef.all ((IsDef.of_mem 0 1).iff (IsDef.ex (hdPairMem.relabel ![1, 0, 4])))).and
      (hdMin.relabel ![1, 0]))).and <|
    (IsDef.all (IsDef.all ((hdPairMem.relabel ![1, 0, 3]).imp
      (IsDef.ex (IsDef.ex ((hdMin.relabel ![3, 1]).and
        ((IsDef.all ((IsDef.of_mem 0 1).iff ((IsDef.of_mem 0 6).and
          (IsDef.ex (IsDef.ex ((IsDef.of_mem 1 4).and
            (((IsDef.of_eq 1 6).not).and (hdPair.relabel ![1, 0, 2])))))))).and
        (hstep_def.relabel ![3, 0, 2]))))))))

theorem IsZFModel.wfRecStep_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hstep_mem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M)
    (hstep_def : IsDef M 3 (fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1)) :
    (∀ x ∈ M, wfRecStep step x ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = wfRecStep step (xs 0).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hdefTab := isDef_isRecTableFor hM hstep_def
  have hexTab : ∀ x ∈ M, ∃ h ∈ M, IsRecTableFor M step x h := by
    intro x
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h x ih =>
      intro hx
      have huniq : ∀ w : M, w.1 ∈ x → ∃! h : M, IsRecTableFor M step w.1 h.1 := by
        intro w hw
        obtain ⟨h, hhM, hh⟩ := ih w.1 (ZFSet.rank_lt_of_mem hw) (htr.mem_of_mem hx hw)
        refine ⟨⟨h, hhM⟩, hh, fun h' hh' ↦ Subtype.ext (ZFSet.ext fun p ↦ ?_)⟩
        rw [isRecTableFor_sound hM h'.2 hh', isRecTableFor_sound hM hhM hh]
      obtain ⟨Hfam, hHfamM, hHfam⟩ := hdefTab.replacement hM.satisfiesReplacement hx huniq
      let H := Hfam.sUnion
      have hHM : H ∈ M := hrud.sUnion_mem hHfamM
      have hHiff : ∀ p, p ∈ H ↔ ∃ u ∈ x.transitiveClosure, p = ZFSet.pair u (wfRecStep step u) := by
        intro p
        rw [ZFSet.mem_sUnion]
        constructor
        · rintro ⟨h, hhF, hph⟩
          obtain ⟨hhM, w, hwx, hrec⟩ := (hHfam h).mp hhF
          obtain ⟨u, huw, rfl⟩ := (isRecTableFor_sound hM hhM hrec p).mp hph
          refine ⟨u, ?_, rfl⟩
          rw [ZFSet.mem_transitiveClosure_iff_mem_or]
          rcases ZFSet.mem_insert_iff.mp huw with rfl | hutc
          · exact .inl hwx
          · exact .inr ⟨w.1, hwx, hutc⟩
        · rintro ⟨u, hutc, rfl⟩
          rw [ZFSet.mem_transitiveClosure_iff_mem_or] at hutc
          rcases hutc with hux | ⟨w, hwx, huw⟩
          · have huM := htr.mem_of_mem hx hux
            obtain ⟨h, hhM, hrec⟩ := ih u (ZFSet.rank_lt_of_mem hux) huM
            exact ⟨h, (hHfam h).mpr ⟨hhM, ⟨u, huM⟩, hux, hrec⟩,
              (isRecTableFor_sound hM hhM hrec _).mpr ⟨u, ZFSet.mem_insert_iff.mpr (.inl rfl), rfl⟩⟩
          · have hwM := htr.mem_of_mem hx hwx
            obtain ⟨h, hhM, hrec⟩ := ih w (ZFSet.rank_lt_of_mem hwx) hwM
            exact ⟨h, (hHfam h).mpr ⟨hhM, ⟨w, hwM⟩, hwx, hrec⟩,
              (isRecTableFor_sound hM hhM hrec _).mpr ⟨u, ZFSet.mem_insert_of_mem _ huw, rfl⟩⟩
      have hHEq : H = ZFSet.iUnion fun w : x.transitiveClosure ↦
          {ZFSet.pair w.1 (wfRecStep step w.1)} := by
        ext p; rw [hHiff, ZFSet.mem_iUnion]
        exact ⟨fun ⟨u, hu, e⟩ ↦ ⟨⟨u, hu⟩, ZFSet.mem_singleton.mpr e⟩,
          fun ⟨⟨u, hu⟩, e⟩ ↦ ⟨u, hu, ZFSet.mem_singleton.mp e⟩⟩
      have hvxM : wfRecStep step x ∈ M := by
        rw [wfRecStep_eq, ← hHEq]; exact hstep_mem x hx H hHM
      let hxTab := insert (ZFSet.pair x (wfRecStep step x)) H
      have hhxM : hxTab ∈ M := hrud.insert_mem (hrud.pair_mem hx hvxM) hHM
      have hhxIff : ∀ p, p ∈ hxTab ↔
          ∃ u ∈ insert x x.transitiveClosure, p = ZFSet.pair u (wfRecStep step u) := fun p ↦ by
        simp only [hxTab, ZFSet.mem_insert_iff, hHiff]
        exact ⟨fun h ↦ h.elim (fun e ↦ ⟨x, .inl rfl, e⟩) fun ⟨u, hu, e⟩ ↦ ⟨u, .inr hu, e⟩,
          fun ⟨u, hu, e⟩ ↦ hu.elim (fun eu ↦ .inl (eu ▸ e)) fun hu' ↦ .inr ⟨u, hu', e⟩⟩
      refine ⟨hxTab, hhxM, ?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨u, _, hEq⟩ := (hhxIff p.1).mp hp
        exact ⟨⟨u, pair_left_mem_of_isTransitive htr (hEq ▸ p.2)⟩,
          ⟨_, pair_right_mem_of_isTransitive htr (hEq ▸ p.2)⟩, hEq⟩
      · intro u v₁ v₂ h1 h2
        obtain ⟨u₁, _, e1⟩ := (hhxIff _).mp h1
        obtain ⟨u₂, _, e2⟩ := (hhxIff _).mp h2
        obtain ⟨hu1, hv1⟩ := ZFSet.pair_injective e1
        obtain ⟨hu2, hv2⟩ := ZFSet.pair_injective e2
        rw [hv1, hv2, ← hu1, ← hu2]
      · refine ⟨⟨_, (hM.insert_transitiveClosure_mem hx).1⟩, fun u ↦ ?_,
          isMinTransContaining_insert_tc M x⟩
        constructor
        · intro hu
          have hpairM : ZFSet.pair u.1 (wfRecStep step u.1) ∈ M :=
            htr.mem_of_mem hhxM ((hhxIff _).mpr ⟨u.1, hu, rfl⟩)
          exact ⟨⟨_, pair_right_mem_of_isTransitive htr hpairM⟩, (hhxIff _).mpr ⟨u.1, hu, rfl⟩⟩
        · rintro ⟨_, hp⟩
          obtain ⟨u', hu', hEq⟩ := (hhxIff _).mp hp
          exact (ZFSet.pair_injective hEq).1 ▸ hu'
      · intro u v hp
        obtain ⟨u', hu', hEq⟩ := (hhxIff _).mp hp
        obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hEq
        have hu'M : u.1 ∈ insert x x.transitiveClosure := huEq ▸ hu'
        have hT := hM.insert_transitiveClosure_mem u.2
        have hdPair := zfDef_isPair.toIsDef hM
        let gu := hxTab.sep fun p ↦
          ∃ w z : M, w.1 ∈ u.1.transitiveClosure ∧ p = ZFSet.pair w.1 z.1
        have hguM : gu ∈ M := (IsDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
          IsDef.ex (IsDef.ex ((IsDef.of_mem_const 1 ⟨_, hT.2⟩).and
            (hdPair.relabel ![1, 0, 2])))).sep_mem htr hM.satisfiesComprehension hhxM
        have hguEq : gu = ZFSet.iUnion fun w : u.1.transitiveClosure ↦
            {ZFSet.pair w.1 (wfRecStep step w.1)} := by
          ext p; simp only [gu, ZFSet.mem_sep, ZFSet.mem_iUnion, ZFSet.mem_singleton]
          constructor
          · rintro ⟨hph, w, z, hwtc, rfl⟩
            obtain ⟨u'', _, hEq'⟩ := (hhxIff _).mp hph
            obtain ⟨hwEq, hzEq⟩ := ZFSet.pair_injective hEq'
            exact ⟨⟨w.1, hwtc⟩, by rw [hzEq, ← hwEq]⟩
          · rintro ⟨⟨w, hwtc⟩, rfl⟩
            have hwD : w ∈ insert x x.transitiveClosure :=
              ZFSet.transitiveClosure_subset (isMinTransContaining_insert_tc M x).2.1
                (fun z hz ↦ (isMinTransContaining_insert_tc M x).2.1.mem_trans hz hu'M) hwtc
            have hph : ZFSet.pair w (wfRecStep step w) ∈ hxTab := (hhxIff _).mpr ⟨w, hwD, rfl⟩
            exact ⟨hph, ⟨w, htr.mem_of_mem hT.2 hwtc⟩,
              ⟨_, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hhxM hph)⟩, hwtc, rfl⟩
        refine ⟨⟨_, hT.1⟩, ⟨gu, hguM⟩, isMinTransContaining_insert_tc M u.1, fun p ↦ ?_, ?_⟩
        · simp only [gu, ZFSet.mem_sep, ZFSet.mem_insert_iff]
          refine and_congr_right fun _ ↦ exists_congr fun w ↦ exists_congr fun z ↦ ?_
          constructor
          · rintro ⟨hwtc, hEq'⟩
            exact ⟨.inr hwtc, fun e ↦
              lt_irrefl u.1.rank ((ZFSet.rank_lt_of_mem (e ▸ hwtc)).trans_eq
                (ZFSet.rank_transitiveClosure u.1)), hEq'⟩
          · rintro ⟨hw, hwne, hEq'⟩
            exact ⟨hw.resolve_left hwne, hEq'⟩
        · dsimp only
          rw [hvEq, ← huEq, hguEq]
          exact wfRecStep_eq step u.1
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨h, hhM, hrec⟩ := hexTab x hx
    have hmem : ZFSet.pair x (wfRecStep step x) ∈ h :=
      (isRecTableFor_sound hM hhM hrec _).mpr ⟨x, ZFSet.mem_insert_iff.mpr (.inl rfl), rfl⟩
    exact pair_right_mem_of_isTransitive htr (htr.mem_of_mem hhM hmem)
  · have hdPairMem := zfDef_pairMem.toIsDef hM
    refine IsDef.congr (fun xs ↦ ?_)
      (IsDef.ex ((hdefTab.relabel ![1, 0]).and (hdPairMem.relabel ![1, 2, 0])))
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq
      obtain ⟨h, hhM, hrec⟩ := hexTab (xs 0).1 (xs 0).2
      exact ⟨⟨h, hhM⟩, hrec,
        (isRecTableFor_sound hM hhM hrec _).mpr
          ⟨(xs 0).1, ZFSet.mem_insert_iff.mpr (.inl rfl), by rw [hEq]⟩⟩
    · rintro ⟨h, hrec, hmem⟩
      obtain ⟨u, _, hEq⟩ := (isRecTableFor_sound hM h.2 hrec _).mp hmem
      obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hEq
      rw [hvEq, ← huEq]

private lemma wfRecStep_sep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {B : ZFSet.{u} → ZFSet.{u}} (hB : ∀ g ∈ M, B g ∈ M)
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hQ : IsDef M 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1)
    (hbound : ∀ u ∈ M, ∀ g ∈ M, ∀ z ∈ M, Q u g z → z ∈ B g) :
    (∀ x ∈ M, wfRecStep (fun u g ↦ (B g).sep (Q u g)) x ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = wfRecStep (fun u g ↦ (B g).sep (Q u g)) (xs 0).1) := by
  have hmem : ∀ u ∈ M, ∀ g ∈ M, (B g).sep (Q u g) ∈ M := fun u hu g hg ↦
    ((hQ.fix ⟨u, hu⟩).fix ⟨g, hg⟩).sep_mem hM.isTransitiveClass hM.satisfiesComprehension (hB g hg)
  have hdef : IsDef M 3 fun xs ↦ (xs 2).1 = (B (xs 1).1).sep (Q (xs 0).1 (xs 1).1) :=
    ((hM.isTransitiveClass.isDef_eq_of_mem_iff
      (f := fun ps : Fin 2 → M ↦ (B (ps 1).1).sep (Q (ps 0).1 (ps 1).1))
      (fun ps ↦ hmem _ (ps 0).2 _ (ps 1).2)
      (Q := fun ps z ↦ Q (ps 0).1 (ps 1).1 z)
      (hQ.relabel ![1, 2, 0])
      (fun ps z ↦ ⟨fun h ↦ (ZFSet.mem_sep.mp h).2,
        fun h ↦ ZFSet.mem_sep.mpr ⟨hbound _ (ps 0).2 _ (ps 1).2 _ z.2 h, h⟩⟩)).relabel ![2, 0, 1])
  exact hM.wfRecStep_mem_and_def hmem hdef

private lemma isDef_wfStepRel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (hQ : IsDef M 2 fun xs ↦ Q (xs 0).1 (xs 1).1) :
    IsDef M 3 fun xs ↦ ∃ w ∈ (xs 0).1, ∃ r, ZFSet.pair w r ∈ (xs 1).1 ∧ Q r (xs 2).1 :=
  IsDef.congr (fun xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨w, hw, r, hwr, hq⟩ ↦ ⟨⟨w, htr.mem_of_mem (xs 0).2 hw⟩,
        ⟨r, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hwr)⟩, hw, hwr, hq⟩,
      fun ⟨w, r, hw, hwr, hq⟩ ↦ ⟨w.1, hw, r.1, hwr, hq⟩⟩) <|
  IsDef.ex (IsDef.ex ((IsDef.of_mem 1 2).and
    (((zfDef_pairMem.toIsDef hM).relabel ![1, 0, 3]).and (hQ.relabel ![0, 4]))))

theorem IsZFModel.rank_toZFSet_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel) :
    (∀ x ∈ M, x.rank.toZFSet ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = (xs 0).1.rank.toZFSet) := by
  let hrud := hM.isRudimentaryClosed
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion ∪ g.sUnion.sUnion.sUnion
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g z ↦
    ∃ w ∈ u, ∃ r, ZFSet.pair w r ∈ g ∧ (z = r ∨ z ∈ r)
  have hbound : ∀ {u g z}, Q u g z → z ∈ B g := fun ⟨_, _, r, hwr, hzr⟩ ↦
    ZFSet.mem_union.mpr <| hzr.elim (fun e ↦ .inl (e ▸ ZFSet.right_mem_sUnion_sUnion hwr))
      fun h ↦ .inr (ZFSet.mem_sUnion.mpr ⟨r, ZFSet.right_mem_sUnion_sUnion hwr, h⟩)
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hrecEq : ∀ x : ZFSet.{u}, wfRecStep step x = x.rank.toZFSet := by
    intro x
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h x ih =>
      rw [wfRecStep_eq]; ext z; simp only [step, Q, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨_, w, hwu, r, hpair, hzr⟩
        obtain ⟨⟨w', _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        rw [ih w (ZFSet.rank_lt_of_mem hwu)] at hzr
        rcases hzr with rfl | hmem
        · exact ⟨w.rank, ZFSet.rank_lt_of_mem hwu, rfl⟩
        · obtain ⟨β, hβw, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmem
          exact ⟨β, hβw.trans (ZFSet.rank_lt_of_mem hwu), rfl⟩
      · rintro ⟨β, hβx, rfl⟩
        have hlt : ∃ w ∈ x, β ≤ w.rank := by
          by_contra! h; exact hβx.not_ge (ZFSet.rank_le_iff.mpr fun w hw ↦ h w hw)
        obtain ⟨w, hwu, hβw⟩ := hlt
        have hp : ZFSet.pair w w.rank.toZFSet ∈ ZFSet.iUnion
            (fun y : x.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨w, ZFSet.subset_transitiveClosure x hwu⟩,
            ZFSet.mem_singleton.mpr (by rw [ih w (ZFSet.rank_lt_of_mem hwu)])⟩
        have hzr : β.toZFSet = w.rank.toZFSet ∨ β.toZFSet ∈ w.rank.toZFSet :=
          (eq_or_lt_of_le hβw).imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
        exact ⟨hbound ⟨w, hwu, w.rank.toZFSet, hp, hzr⟩, w, hwu, w.rank.toZFSet, hp, hzr⟩
  obtain ⟨hmem, hdef⟩ := wfRecStep_sep hM (B := B) (Q := Q)
    (fun _ hg ↦ hrud.union_mem (hrud.sUnion_mem (hrud.sUnion_mem hg))
      (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem hg))))
    (isDef_wfStepRel hM (Q := fun r z ↦ z = r ∨ z ∈ r) ((IsDef.of_eq 1 0).or (IsDef.of_mem 1 0)))
    (fun _ _ _ _ _ _ h ↦ hbound h)
  exact ⟨fun x hx ↦ hrecEq x ▸ hmem x hx, hdef.congr fun _ ↦ by rw [hrecEq]⟩

theorem IsZFModel.rank_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} (hx : x ∈ M) : x.rank.toZFSet ∈ M :=
  hM.rank_toZFSet_mem_and_def.1 x hx

theorem IsZFModel.checkName_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one : ZFSet.{u}} (hone : one ∈ M) :
    (∀ x ∈ M, ZFSet.checkName one x ∈ M) ∧
    IsDef M 2 (fun xs ↦ (xs 1).1 = ZFSet.checkName one (xs 0).1) := by
  let hrud := hM.isRudimentaryClosed
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.prod {one}
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g p ↦
    ∃ w ∈ u, ∃ v, ZFSet.pair w v ∈ g ∧ p = ZFSet.pair v one
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hrecEq : ∀ x : ZFSet.{u}, wfRecStep step x = ZFSet.checkName one x := by
    intro x
    induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h x ih =>
      rw [wfRecStep_eq]; ext p; rw [ZFSet.mem_checkName_iff]; simp only [step, Q, B, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, w, hwu, v, hpair, rfl⟩
        obtain ⟨⟨w', _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        exact ⟨w, hwu, by rw [ih w (ZFSet.rank_lt_of_mem hwu)]⟩
      · rintro ⟨w, hwu, rfl⟩
        have hp : ZFSet.pair w (ZFSet.checkName one w) ∈ ZFSet.iUnion
            (fun y : x.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨w, ZFSet.subset_transitiveClosure x hwu⟩,
            ZFSet.mem_singleton.mpr (by rw [ih w (ZFSet.rank_lt_of_mem hwu)])⟩
        exact ⟨ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.right_mem_sUnion_sUnion hp, ZFSet.mem_singleton.mpr rfl⟩,
          w, hwu, ZFSet.checkName one w, hp, rfl⟩
  obtain ⟨hmem, hdef⟩ := wfRecStep_sep hM (B := B) (Q := Q)
    (fun _ hg ↦ hrud.prod_mem (hrud.sUnion_mem (hrud.sUnion_mem hg)) (hrud.singleton_mem hone))
    (isDef_wfStepRel hM (Q := fun v p ↦ p = ZFSet.pair v one)
      ((((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).fix ⟨one, hone⟩).congr fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]))
    (fun _ _ _ _ _ _ ⟨_, _, _, hwv, hp⟩ ↦ hp ▸ ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.right_mem_sUnion_sUnion hwv, ZFSet.mem_singleton.mpr rfl⟩)
  exact ⟨fun x hx ↦ hrecEq x ▸ hmem x hx, hdef.congr fun _ ↦ by rw [hrecEq]⟩

theorem IsZFModel.checkName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one : ZFSet.{u}} (hone : one ∈ M) {x : ZFSet.{u}} (hx : x ∈ M) :
    ZFSet.checkName one x ∈ M :=
  (hM.checkName_mem_and_def hone).1 x hx

theorem IsZFModel.rankSlice_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : rankSlice M α ∈ M := by
  let hrud := hM.isRudimentaryClosed
  let B : ZFSet.{u} → ZFSet.{u} := fun g ↦ g.sUnion.sUnion.sUnion.powerset.sep (· ∈ M)
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g z ↦
    z ∈ M ∧ ∃ w ∈ u, ∃ V, ZFSet.pair w V ∈ g ∧ z ⊆ V
  have hbound : ∀ {u g z}, Q u g z → z ∈ B g := fun ⟨hzM, _, _, V, hpair, hzV⟩ ↦
    ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun a ha ↦
      ZFSet.mem_sUnion.mpr ⟨V, ZFSet.right_mem_sUnion_sUnion hpair, hzV ha⟩, hzM⟩
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ (B g).sep (Q u g)
  have hrecEq : ∀ β : Ordinal.{u}, wfRecStep step β.toZFSet = rankSlice M β := fun β ↦ by
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      rw [wfRecStep_eq]; ext z; simp only [step, Q, ZFSet.mem_sep, mem_rankSlice_iff,
        ZFSet.mem_vonNeumann]
      constructor
      · rintro ⟨_, hzM, w, hwβ, V, hpair, hzV⟩
        obtain ⟨⟨w', _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwβ
        rw [ih γ hγβ] at hzV
        exact ⟨(ZFSet.subset_vonNeumann.mp fun u hu ↦ (mem_rankSlice_iff.mp (hzV hu)).1).trans_lt
          hγβ, hzM⟩
      · rintro ⟨hzlt, hzM⟩
        have hq : Q β.toZFSet (ZFSet.iUnion fun y : β.toZFSet.transitiveClosure ↦
            {ZFSet.pair y.1 (wfRecStep step y.1)}) z :=
          ⟨hzM, z.rank.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hzlt, rankSlice M z.rank,
            ZFSet.mem_iUnion.mpr ⟨⟨_, ZFSet.subset_transitiveClosure _
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr hzlt)⟩,
              ZFSet.mem_singleton.mpr (by rw [ih z.rank hzlt])⟩,
            fun u hu ↦ mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem hu),
              hM.isTransitiveClass.mem_of_mem hzM hu⟩⟩
        exact ⟨hbound hq, hq⟩
  exact hrecEq α ▸ (wfRecStep_sep hM (B := B) (Q := Q)
    (fun _ hg ↦ hM.satisfiesPowerset _ (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem hg))))
    ((isDef_wfStepRel hM (Q := fun V z ↦ z ⊆ V)
      ((zfDef_sub.toIsDef hM).relabel ![1, 0])).congr fun xs ↦ by
        simp only [Q, (xs 2).2, true_and])
    (fun _ _ _ _ _ _ h ↦ hbound h)).1 α.toZFSet hα

end TransitiveClosureAndRecursion

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingSyntax.lean#L31
namespace ZFSet

def ForcesEq (pSet leSet : ZFSet.{u}) (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  WellFounded.fix (C := fun _ ↦ ZFSet.{u} → ZFSet.{u} → Prop)
    (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u})))
    (fun x ih ↦ fun p y ↦
      p ∈ pSet ∧
      (∀ σ s (hσ : pair σ s ∈ x), ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ y ∧ pair r t ∈ leSet ∧
          ih σ (rank_lt_of_pair_mem hσ) r π) ∧
      (∀ π t, pair π t ∈ y → ∀ q ∈ pSet, pair q p ∈ leSet → pair q t ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ σ s, ∃ (hσ : pair σ s ∈ x), pair r s ∈ leSet ∧
          ih σ (rank_lt_of_pair_mem hσ) r π))
    τ₁ p τ₂

theorem forcesEq_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    ForcesEq pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧
      (∀ σ s, pair σ s ∈ τ₁ → ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
          ForcesEq pSet leSet r σ π) ∧
      (∀ π t, pair π t ∈ τ₂ → ∀ q ∈ pSet, pair q p ∈ leSet → pair q t ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ σ s, pair σ s ∈ τ₁ ∧ pair r s ∈ leSet ∧
          ForcesEq pSet leSet r σ π) := by
  conv_lhs => rw [ForcesEq, WellFounded.fix_eq]
  refine and_congr_right fun _ ↦ and_congr Iff.rfl ?_
  refine forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  exact ⟨fun ⟨hσ, hrs, hEq⟩ ↦ ⟨hσ, hrs, hEq⟩, fun ⟨hσ, hrs, hEq⟩ ↦ ⟨hσ, hrs, hEq⟩⟩

theorem ForcesEq.mem_pSet {pSet leSet p τ₁ τ₂ : ZFSet.{u}} (h : ForcesEq pSet leSet p τ₁ τ₂) :
    p ∈ pSet := (forcesEq_iff.mp h).1

theorem ForcesEq.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (h : ForcesEq pSet leSet p τ₁ τ₂)
    (hq : q ∈ pSet) (hqp : pair q p ∈ leSet) : ForcesEq pSet leSet q τ₁ τ₂ := by
  obtain ⟨hp, h1, h2⟩ := forcesEq_iff.mp h
  refine forcesEq_iff.mpr ⟨hq, fun σ s hσ q' hq' hq'q hq's ↦
      h1 σ s hσ q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq's,
    fun π t hπ q' hq' hq'q hq't ↦
      h2 π t hπ q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq't⟩

theorem ForcesEq.of_dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ ForcesEq pSet leSet r τ₁ τ₂) :
    ForcesEq pSet leSet p τ₁ τ₂ := by
  refine forcesEq_iff.mpr ⟨hp, fun σ s hσ q hq hqp hqs ↦ ?_, fun π t hπ q hq hqp hqt ↦ ?_⟩
  · obtain ⟨r₀, hr₀, hr₀q, hEq⟩ := hd q hq hqp
    have hs : s ∈ pSet := (pair_mem_prod.mp (hP.2.1 hqs)).2
    have hr₀s : pair r₀ s ∈ leSet := hP.2.2.2.1 r₀ hr₀ q hq s hs hr₀q hqs
    obtain ⟨r, hr, hrr₀, π, t, hπ, hrt, hσπ⟩ :=
      (forcesEq_iff.mp hEq).2.1 σ s hσ r₀ hr₀ (hP.2.2.1 r₀ hr₀) hr₀s
    exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, π, t, hπ, hrt, hσπ⟩
  · obtain ⟨r₀, hr₀, hr₀q, hEq⟩ := hd q hq hqp
    have ht : t ∈ pSet := (pair_mem_prod.mp (hP.2.1 hqt)).2
    have hr₀t : pair r₀ t ∈ leSet := hP.2.2.2.1 r₀ hr₀ q hq t ht hr₀q hqt
    obtain ⟨r, hr, hrr₀, σ, s, hσ, hrs, hσπ⟩ :=
      (forcesEq_iff.mp hEq).2.2 π t hπ r₀ hr₀ (hP.2.2.1 r₀ hr₀) hr₀t
    exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, σ, s, hσ, hrs, hσπ⟩

theorem forcesEq_symm {pSet leSet p τ₁ τ₂ : ZFSet.{u}}
    (h : ForcesEq pSet leSet p τ₁ τ₂) : ForcesEq pSet leSet p τ₂ τ₁ := by
  induction τ₁ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p τ₂ with
  | h τ₁ ih =>
    obtain ⟨hp, h1, h2⟩ := forcesEq_iff.mp h
    refine forcesEq_iff.mpr ⟨hp, fun π t hπ q hq hqp hqt ↦ ?_, fun σ s hσ q hq hqp hqs ↦ ?_⟩
    · obtain ⟨r, hr, hrq, σ, s, hσ, hrs, hEq⟩ := h2 π t hπ q hq hqp hqt
      exact ⟨r, hr, hrq, σ, s, hσ, hrs, ih σ (rank_lt_of_pair_mem hσ) hEq⟩
    · obtain ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h1 σ s hσ q hq hqp hqs
      exact ⟨r, hr, hrq, π, t, hπ, hrt, ih σ (rank_lt_of_pair_mem hσ) hEq⟩

def ForcesMem (pSet leSet p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leSet →
    ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
      ForcesEq pSet leSet r τ₁ π

theorem forcesMem_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    ForcesMem pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
          ForcesEq pSet leSet r τ₁ π := Iff.rfl

theorem ForcesMem.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (h : ForcesMem pSet leSet p τ₁ τ₂)
    (hq : q ∈ pSet) (hqp : pair q p ∈ leSet) : ForcesMem pSet leSet q τ₁ τ₂ :=
  ⟨hq, fun q' hq' hq'q ↦ h.2 q' hq' (hP.2.2.2.1 q' hq' q hq p h.1 hq'q hqp)⟩

theorem ForcesMem.of_dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ ForcesMem pSet leSet r τ₁ τ₂) :
    ForcesMem pSet leSet p τ₁ τ₂ := by
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀q, hMem⟩ := hd q hq hqp
  obtain ⟨r, hr, hrr₀, π, t, hπ, hrt, hEq⟩ := hMem.2 r₀ hr₀ (hP.2.2.1 r₀ hr₀)
  exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, π, t, hπ, hrt, hEq⟩

end ZFSet

/-! ### 2. Uniform First-Order Definability of `ForcesEq`, `ForcesMem`, and `Forces` -/

namespace ZFClass

private def ForcesEqStep (pSet leSet E p x y : ZFSet.{u}) : Prop :=
  (∀ σ s, ZFSet.pair σ s ∈ x → ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ π t, ZFSet.pair π t ∈ y ∧ ZFSet.pair r t ∈ leSet ∧
      ZFSet.pair r (ZFSet.pair σ π) ∈ E) ∧
  (∀ π t, ZFSet.pair π t ∈ y → ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q t ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ σ s, ZFSet.pair σ s ∈ x ∧ ZFSet.pair r s ∈ leSet ∧
      ZFSet.pair r (ZFSet.pair σ π) ∈ E)

private def IsForcesEqTable (pSet leSet T E : ZFSet.{u}) : Prop :=
  T.IsTransitive ∧
  (∀ z ∈ E, ∃ p ∈ pSet, ∃ x ∈ T, ∃ y ∈ T, z = ZFSet.pair p (ZFSet.pair x y)) ∧
  ∀ p ∈ pSet, ∀ x ∈ T, ∀ y ∈ T,
    ZFSet.pair p (ZFSet.pair x y) ∈ E ↔ ForcesEqStep pSet leSet E p x y

private lemma isForcesEqTable_sound {pSet leSet T E : ZFSet.{u}}
    (htab : IsForcesEqTable pSet leSet T E) :
    ∀ x ∈ T, ∀ y ∈ T, ∀ p ∈ pSet,
      ZFSet.pair p (ZFSet.pair x y) ∈ E ↔ ZFSet.ForcesEq pSet leSet p x y := by
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hx y hy p hp
    rw [htab.2.2 p hp x hx y hy, ZFSet.forcesEq_iff, and_iff_right hp]
    have hmemT : ∀ {a b c}, c ∈ T → ZFSet.pair a b ∈ c → a ∈ T := fun hc hpair ↦
      htab.1.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
        htab.1.mem_trans (ZFSet.mem_insert _ _) (htab.1.mem_trans hpair hc)
    refine and_congr ?_ ?_
    · refine forall₂_congr fun σ s ↦ imp_congr_right fun hσ ↦
        forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦
        exists_congr fun π ↦ exists_congr fun t ↦ and_congr_right fun hπ ↦
        and_congr_right fun _ ↦
        ih σ (ZFSet.rank_lt_of_pair_mem hσ) (hmemT hx hσ) π (hmemT hy hπ) r hr
    · refine forall₂_congr fun π t ↦ imp_congr_right fun hπ ↦
        forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦
        exists_congr fun σ ↦ exists_congr fun s ↦ and_congr_right fun hσ ↦
        and_congr_right fun _ ↦
        ih σ (ZFSet.rank_lt_of_pair_mem hσ) (hmemT hx hσ) π (hmemT hy hπ) r hr

private lemma zfDef_forcesEqHalf {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ZFDef.{u} 4 (fun _ _ xs ↦ P (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1)) :
    ZFDef.{u} 6 (fun _ _ xs ↦
      ∀ σ s, ZFSet.pair σ s ∈ (xs 4).1 →
        ∀ q ∈ (xs 0).1, ZFSet.pair q (xs 3).1 ∈ (xs 1).1 → ZFSet.pair q s ∈ (xs 1).1 →
          ∃ r ∈ (xs 0).1, ZFSet.pair r q ∈ (xs 1).1 ∧
            ∃ π t, ZFSet.pair π t ∈ (xs 5).1 ∧ ZFSet.pair r t ∈ (xs 1).1 ∧
              P r σ π (xs 2).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h σ s hσ q hq hqp hqs
      obtain ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ := h σ.1 s.1 hσ q.1 hq hqp hqs
      exact ⟨⟨r, htr.mem_of_mem (xs 0).2 hr⟩, hr, hrq,
        ⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 5).2 hπ)⟩,
        ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 5).2 hπ)⟩, hπ, hrt, hE⟩
    · intro h σ s hσ q hq hqp hqs
      obtain ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ :=
        h ⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).2 hσ)⟩
          ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).2 hσ)⟩ hσ
          ⟨q, htr.mem_of_mem (xs 0).2 hq⟩ hq hqp hqs
      exact ⟨r.1, hr, hrq, π.1, t.1, hπ, hrt, hE⟩) <|
    ZFDef.all (ZFDef.all ((zfDef_pairMem.relabel ![1, 0, 6]).imp <|
      ZFDef.all ((ZFDef.of_mem 0 3).imp ((zfDef_pairMem.relabel ![0, 6, 4]).imp
        ((zfDef_pairMem.relabel ![0, 1, 4]).imp <|
          ZFDef.ex ((ZFDef.of_mem 0 4).and ((zfDef_pairMem.relabel ![0, 1, 5]).and <|
            ZFDef.ex (ZFDef.ex ((zfDef_pairMem.relabel ![1, 0, 11]).and
              ((zfDef_pairMem.relabel ![2, 0, 7]).and (hP.relabel ![2, 5, 1, 8])))))))))))

private lemma zfDef_forcesEqStep :
    ZFDef.{u} 6
      (fun _ _ xs ↦ ForcesEqStep (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1 (xs 5).1) :=
  have h1 := zfDef_forcesEqHalf
    (P := fun r σ π e ↦ ZFSet.pair r (ZFSet.pair σ π) ∈ e) zfDef_pairPairMem
  have hswap : ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.pair (xs 0).1 (ZFSet.pair (xs 2).1 (xs 1).1) ∈
      (xs 3).1) :=
    (zfDef_pairPairMem.relabel ![0, 2, 1, 3]).congr fun _ _ _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 := zfDef_forcesEqHalf
    (P := fun r σ π e ↦ ZFSet.pair r (ZFSet.pair π σ) ∈ e) hswap
  ZFDef.congr (fun _ _ _ ↦ by
      simp only [ForcesEqStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    h1.and (h2.relabel ![0, 1, 2, 3, 5, 4])

private lemma zfDef_isForcesEqTable :
    ZFDef.{u} 4 (fun _ _ xs ↦ IsForcesEqTable (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [IsForcesEqTable, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h z hz ↦ let ⟨p, hp, x, hx, y, hy, e⟩ := h z.1 hz
          ⟨⟨p, htr.mem_of_mem (xs 0).2 hp⟩, hp, ⟨x, htr.mem_of_mem (xs 2).2 hx⟩, hx,
            ⟨y, htr.mem_of_mem (xs 2).2 hy⟩, hy, e⟩,
        fun h z hz ↦ let ⟨p, hp, x, hx, y, hy, e⟩ := h ⟨z, htr.mem_of_mem (xs 3).2 hz⟩ hz
          ⟨p.1, hp, x.1, hx, y.1, hy, e⟩⟩
    · exact ⟨fun h p hp x hx y hy ↦ h p.1 hp x.1 hx y.1 hy,
        fun h p hp x hx y hy ↦ h ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp
          ⟨x, htr.mem_of_mem (xs 2).2 hx⟩ hx ⟨y, htr.mem_of_mem (xs 2).2 hy⟩ hy⟩) <|
    (zfDef_isTrans.relabel ![2]).and <|
    (ZFDef.all ((ZFDef.of_mem 0 4).imp (ZFDef.ex ((ZFDef.of_mem 0 2).and
      (ZFDef.ex ((ZFDef.of_mem 0 5).and (ZFDef.ex ((ZFDef.of_mem 0 6).and
        (zfDef_isPairPair.relabel ![2, 1, 0, 3]))))))))).and <|
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 4).imp
      (ZFDef.all ((ZFDef.of_mem 0 5).imp ((zfDef_pairPairMem.relabel ![2, 1, 0, 6]).iff
        (zfDef_forcesEqStep.relabel ![3, 4, 6, 2, 1, 0]))))))))

private lemma forcesEqStep_mono {pSet leSet E₁ E₂ p x y : ZFSet.{u}} (hsub : E₁ ⊆ E₂)
    (h : ForcesEqStep pSet leSet E₁ p x y) : ForcesEqStep pSet leSet E₂ p x y :=
  ⟨fun σ s hσ q hq hqp hqs ↦
    let ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ := h.1 σ s hσ q hq hqp hqs
    ⟨r, hr, hrq, π, t, hπ, hrt, hsub hE⟩,
   fun π t hπ q hq hqp hqt ↦
    let ⟨r, hr, hrq, σ, s, hσ, hrs, hE⟩ := h.2 π t hπ q hq hqp hqt
    ⟨r, hr, hrq, σ, s, hσ, hrs, hsub hE⟩⟩

private lemma exists_isForcesEqTable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet T : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hTM : T ∈ M) (hTtr : T.IsTransitive) :
    ∃ E ∈ M, IsForcesEqTable pSet leSet T E := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let U : ZFSet.{u} := pSet.prod (T.prod T)
  have hUM : U ∈ M := hrud.prod_mem hpM (hrud.prod_mem hTM hTM)
  let Pow : ZFSet.{u} := U.powerset.sep (· ∈ M)
  have hPowM : Pow ∈ M := hM.satisfiesPowerset U hUM
  have hdStep := zfDef_forcesEqStep.toIsDef hM
  have hdPP := zfDef_isPairPair.toIsDef hM
  have hdPPM := zfDef_pairPairMem.toIsDef hM
  let Closed (X : ZFSet.{u}) : Prop :=
    ∀ p ∈ pSet, ∀ x ∈ T, ∀ y ∈ T,
      ForcesEqStep pSet leSet X p x y → ZFSet.pair p (ZFSet.pair x y) ∈ X
  let 𝒞 : ZFSet.{u} := Pow.sep Closed
  have h𝒞M : 𝒞 ∈ M :=
    (IsDef.all_mem htr ⟨pSet, hpM⟩ <| IsDef.all_mem htr ⟨T, hTM⟩ <| IsDef.all_mem htr ⟨T, hTM⟩ <|
      ((((hdStep.fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel ![3, 2, 1, 0]).imp
        (hdPPM.relabel ![2, 1, 0, 3])).congr fun _ ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; rfl).sep_mem htr hM.satisfiesComprehension hPowM
  let E₀ : ZFSet.{u} := U.sep fun z ↦ ∀ X ∈ 𝒞, z ∈ X
  have hE₀M : E₀ ∈ M :=
    (IsDef.all_mem htr ⟨𝒞, h𝒞M⟩ (IsDef.of_mem 1 0)).sep_mem htr hM.satisfiesComprehension hUM
  let ΦE₀ : ZFSet.{u} := U.sep fun z ↦
    ∃ p ∈ pSet, ∃ x ∈ T, ∃ y ∈ T,
      z = ZFSet.pair p (ZFSet.pair x y) ∧ ForcesEqStep pSet leSet E₀ p x y
  have hΦE₀M : ΦE₀ ∈ M :=
    (IsDef.ex_mem htr ⟨pSet, hpM⟩ <| IsDef.ex_mem htr ⟨T, hTM⟩ <| IsDef.ex_mem htr ⟨T, hTM⟩ <|
      ((hdPP.relabel ![2, 1, 0, 3]).and
        ((((hdStep.fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix ⟨E₀, hE₀M⟩).relabel ![2, 1, 0])).congr
        fun _ ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; rfl).sep_mem htr hM.satisfiesComprehension hUM
  have hΦ_sub : ΦE₀ ⊆ E₀ := fun z hz ↦ by
    obtain ⟨hzU, p, hp, x, hx, y, hy, rfl, hstep⟩ := ZFSet.mem_sep.mp hz
    refine ZFSet.mem_sep.mpr ⟨hzU, fun X hX ↦ ?_⟩
    have hE₀X : E₀ ⊆ X := fun w hw ↦ (ZFSet.mem_sep.mp hw).2 X hX
    exact (ZFSet.mem_sep.mp hX).2 p hp x hx y hy (forcesEqStep_mono hE₀X hstep)
  have hΦ_mem : ΦE₀ ∈ 𝒞 := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hΦE₀M⟩,
      fun p hp x hx y hy hstep ↦ ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩,
          p, hp, x, hx, y, hy, rfl, forcesEqStep_mono hΦ_sub hstep⟩⟩
  have hE₀_sub : E₀ ⊆ ΦE₀ := fun z hz ↦ (ZFSet.mem_sep.mp hz).2 ΦE₀ hΦ_mem
  refine ⟨E₀, hE₀M, hTtr, fun z hz ↦ ?_, fun p hp x hx y hy ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hz)
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hq
    exact ⟨p, hp, x, hx, y, hy, rfl⟩
  · constructor
    · intro hmem
      obtain ⟨_, p', _, x', _, y', _, hEq, hs⟩ := ZFSet.mem_sep.mp (hE₀_sub hmem)
      obtain ⟨rfl, hxy⟩ := ZFSet.pair_injective hEq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hxy
      exact hs
    · intro hstep
      exact hΦ_sub (ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩,
          p, hp, x, hx, y, hy, rfl, hstep⟩)

theorem zfDef_forcesEq :
    ZFDef.{u} 5 (fun _ _ xs ↦ ZFSet.ForcesEq (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) :=
  ZFDef.congr (fun M hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq
      have hUpM : ({(xs 3).1, (xs 4).1} : ZFSet.{u}) ∈ M :=
        hM.isRudimentaryClosed.upair_mem (xs 3).2 (xs 4).2
      let T := ({(xs 3).1, (xs 4).1} : ZFSet.{u}).transitiveClosure
      have hTM : T ∈ M := hM.transitiveClosure_mem hUpM
      have hTtr : T.IsTransitive := ZFSet.isTransitive_transitiveClosure _
      have h3T : (xs 3).1 ∈ T :=
        ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_iff.mpr (.inl rfl))
      have h4T : (xs 4).1 ∈ T :=
        ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      obtain ⟨E, hEM, htab⟩ := exists_isForcesEqTable hM (xs 0).2 (xs 1).2 hTM hTtr
      exact ⟨⟨T, hTM⟩, ⟨E, hEM⟩, hEq.mem_pSet, h3T, h4T, htab,
        (isForcesEqTable_sound htab _ h3T _ h4T _ hEq.mem_pSet).mpr hEq⟩
    · rintro ⟨T, E, hp, h3T, h4T, htab, hmem⟩
      exact (isForcesEqTable_sound htab _ h3T _ h4T _ hp).mp hmem) <|
    ZFDef.ex (ZFDef.ex ((ZFDef.of_mem 4 2).and ((ZFDef.of_mem 5 1).and ((ZFDef.of_mem 6 1).and
      ((zfDef_isForcesEqTable.relabel ![2, 3, 1, 0]).and
        (zfDef_pairPairMem.relabel ![4, 5, 6, 0]))))))

theorem zfDef_forcesMem :
    ZFDef.{u} 5 (fun _ _ xs ↦ ZFSet.ForcesMem (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 (xs 4).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [ZFSet.forcesMem_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h q hq hqp ↦ let ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h q.1 hq hqp
          ⟨⟨r, htr.mem_of_mem (xs 0).2 hr⟩, hr, hrq,
            ⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).2 hπ)⟩,
            ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).2 hπ)⟩, hπ, hrt, hEq⟩,
       fun h q hq hqp ↦
          let ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h ⟨q, htr.mem_of_mem (xs 0).2 hq⟩ hq hqp
          ⟨r.1, hr, hrq, π.1, t.1, hπ, hrt, hEq⟩⟩) <|
    (ZFDef.of_mem 2 0).and <|
    ZFDef.all ((ZFDef.of_mem 0 1).imp ((zfDef_pairMem.relabel ![0, 3, 2]).imp <|
      ZFDef.ex ((ZFDef.of_mem 0 2).and ((zfDef_pairMem.relabel ![0, 1, 3]).and <|
        ZFDef.ex (ZFDef.ex ((zfDef_pairMem.relabel ![1, 0, 8]).and
          ((zfDef_pairMem.relabel ![2, 0, 5]).and
            (zfDef_forcesEq.relabel ![4, 5, 2, 7, 1]))))))))

def Forces (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (p : ZFSet.{u}) :
    ∀ {n : ℕ}, Language.set.BoundedFormula Empty n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, τ =>
      ZFSet.ForcesEq pSet leSet p (τ (BoundedFormula.termIdx t₁)).1
        (τ (BoundedFormula.termIdx t₂)).1
  | _, .rel R ts, τ => match R with
      | .mem => ZFSet.ForcesMem pSet leSet p (τ (BoundedFormula.termIdx (ts 0))).1
          (τ (BoundedFormula.termIdx (ts 1))).1
  | _, .imp φ₁ φ₂, τ =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        Forces M pSet leSet one q φ₁ τ → Forces M pSet leSet one q φ₂ τ
  | _, .all φ, τ =>
      p ∈ pSet ∧ ∀ σ : M, Forces M pSet leSet one p φ (Fin.snoc τ σ)

@[simp]
theorem forces_imp {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (φ₁ φ₂ : Language.set.BoundedFormula Empty n) (τ : Fin n → M) :
    Forces M pSet leSet one p (φ₁.imp φ₂) τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        Forces M pSet leSet one q φ₁ τ → Forces M pSet leSet one q φ₂ τ := Iff.rfl

@[simp]
theorem forces_all {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (φ : Language.set.BoundedFormula Empty (n + 1)) (τ : Fin n → M) :
    Forces M pSet leSet one p φ.all τ ↔
      p ∈ pSet ∧ ∀ σ : M, Forces M pSet leSet one p φ (Fin.snoc τ σ) := Iff.rfl

theorem Forces.mono {M : ZFClass.{u}} {pSet leSet one p q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (h : Forces M pSet leSet one p φ τ) (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet) :
    Forces M pSet leSet one q φ τ := by
  induction φ generalizing p q with
  | falsum => exact h.elim
  | equal => exact ZFSet.ForcesEq.mono hP h hq hqp
  | rel R ts => cases R; exact ZFSet.ForcesMem.mono hP h hq hqp
  | imp φ₁ φ₂ _ _ =>
    exact ⟨hq, fun r hr hrq h1 ↦ h.2 r hr (hP.2.2.2.1 r hr q hq p h.1 hrq hqp) h1⟩
  | all φ ih =>
    exact ⟨hq, fun σ ↦ ih (h.2 σ) hq hqp⟩

theorem Forces.of_dense {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ Forces M pSet leSet one r φ τ) :
    Forces M pSet leSet one p φ τ := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, _, hbot⟩ := hd p hp (hP.2.2.1 p hp)
    exact hbot
  | equal => exact ZFSet.ForcesEq.of_dense hP hp hd
  | rel R ts => cases R; exact ZFSet.ForcesMem.of_dense hP hp hd
  | imp φ₁ φ₂ _ ih₂ =>
    refine ⟨hp, fun q hq hqp h1 ↦ ih₂ hq fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', hImp⟩ := hd q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    exact ⟨r, hr, hrq', hImp.2 r hr (hP.2.2.1 r hr)
      (h1.mono hP hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q))⟩
  | all φ ih =>
    refine ⟨hp, fun σ ↦ ih hp fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq, hAll⟩ := hd q hq hqp
    exact ⟨r, hr, hrq, hAll.2 σ⟩

theorem zfDef_forces : ∀ (n : ℕ) (φ : Language.set.BoundedFormula Empty n),
    ZFDef.{u} (n + 4) (fun M _ xs ↦
      Forces M (xs 1).1 (xs 2).1 (xs 3).1 (xs 0).1 φ (fun i ↦ xs i.succ.succ.succ.succ)) := by
  intro n φ
  induction φ with
  | falsum => exact ZFDef.bot
  | @equal k t₁ t₂ =>
    let i₁ : Fin (k + 4) := (BoundedFormula.termIdx t₁).succ.succ.succ.succ
    let i₂ : Fin (k + 4) := (BoundedFormula.termIdx t₂).succ.succ.succ.succ
    exact (zfDef_forcesEq.relabel ![1, 2, 0, i₁, i₂]).congr fun _ _ _ ↦ Iff.rfl
  | @rel k l R ts =>
    cases R
    let i₁ : Fin (k + 4) := (BoundedFormula.termIdx (ts 0)).succ.succ.succ.succ
    let i₂ : Fin (k + 4) := (BoundedFormula.termIdx (ts 1)).succ.succ.succ.succ
    exact (zfDef_forcesMem.relabel ![1, 2, 0, i₁, i₂]).congr fun _ _ _ ↦ Iff.rfl
  | @imp k φ₁ φ₂ ih₁ ih₂ =>
    let stepMap : Fin (k + 4) → Fin (k + 4 + 1) :=
      Fin.cases 0 (fun j ↦ j.succ.succ)
    have hcomp : ∀ (M : ZFClass.{u}) (xs : Fin (k + 4) → M) (q : M),
        (Matrix.vecCons q xs ∘ stepMap) 0 = q ∧
        (Matrix.vecCons q xs ∘ stepMap) 1 = xs 1 ∧
        (Matrix.vecCons q xs ∘ stepMap) 2 = xs 2 ∧
        (Matrix.vecCons q xs ∘ stepMap) 3 = xs 3 ∧
        ∀ i : Fin k,
          (Matrix.vecCons q xs ∘ stepMap) i.succ.succ.succ.succ = xs i.succ.succ.succ.succ :=
      fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
    refine ZFDef.congr (fun M hM xs ↦ ?_) <|
      (ZFDef.of_mem 0 1).and <|
      ZFDef.all ((ZFDef.of_mem 0 2).imp ((zfDef_pairMem.relabel ![0, 1, 3]).imp
        ((ih₁.relabel stepMap).imp (ih₂.relabel stepMap))))
    simp only [forces_imp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h q hq hqp h1 ↦ ?_, fun h q hq hqp h1 ↦ ?_⟩
    · have hc := hcomp M xs q
      simp only [Function.comp_apply] at hc
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h1 ⊢
      exact h q.1 hq hqp h1
    · have hc := hcomp M xs ⟨q, hM.isTransitiveClass.mem_of_mem (xs 1).2 hq⟩
      simp only [Function.comp_apply] at hc
      have h' := h ⟨q, hM.isTransitiveClass.mem_of_mem (xs 1).2 hq⟩ hq hqp
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h'
      exact h' h1
  | @all k ψ ih =>
    refine ZFDef.congr (fun M _ xs ↦ ?_) ((ZFDef.of_mem 0 1).and (ZFDef.all_snoc ih))
    simp only [forces_all]
    refine and_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
    have h0 : Fin.snoc (α := fun _ ↦ M) xs σ 0 = xs 0 := by
      rw [show (0 : Fin (k + 4 + 1)) = (0 : Fin (k + 4)).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc]
    have h1 : Fin.snoc (α := fun _ ↦ M) xs σ 1 = xs 1 := by
      rw [show (1 : Fin (k + 4 + 1)) = (1 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have h2 : Fin.snoc (α := fun _ ↦ M) xs σ 2 = xs 2 := by
      rw [show (2 : Fin (k + 4 + 1)) = (2 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have h3 : Fin.snoc (α := fun _ ↦ M) xs σ 3 = xs 3 := by
      rw [show (3 : Fin (k + 4 + 1)) = (3 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have htail : (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ M) xs σ i.succ.succ.succ.succ) =
        Fin.snoc (α := fun _ ↦ M) (fun i : Fin k ↦ xs i.succ.succ.succ.succ) σ :=
      funext fun i ↦ Fin.lastCases (by simp [Fin.succ_last])
        (fun j ↦ by simp only [Fin.succ_castSucc, Fin.snoc_castSucc]) i
    simp only [h0, h1, h2, h3, htail]

private lemma isDef_forcesEq_poset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    IsDef M 3 (fun xs ↦ ZFSet.ForcesEq pSet leSet (xs 0).1 (xs 1).1 (xs 2).1) :=
  (((zfDef_forcesEq.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma mem_nameVal_of_forcesMem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {τ₁ τ₂ p : ZFSet.{u}}
    (hτ₁ : τ₁ ∈ M) (hτ₂ : τ₂ ∈ M) (hpG : p ∈ G) (hfm : ZFSet.ForcesMem pSet leSet p τ₁ τ₂)
    (hIH : ∀ π ∈ M, (∃ t, ZFSet.pair π t ∈ τ₂) →
      (∃ r ∈ G, ZFSet.ForcesEq pSet leSet r τ₁ π) → ZFSet.nameVal G τ₁ = ZFSet.nameVal G π) :
    ZFSet.nameVal G τ₁ ∈ ZFSet.nameVal G τ₂ := by
  let htr := hM.isTransitiveClass
  have hdEq3 := isDef_forcesEq_poset hM hpM hleM
  have hpM' := htr.mem_of_mem hpM (hG.1 p hpG)
  let D : ZFSet.{u} := pSet.sep fun r ↦
    (∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair r t ∈ leSet ∧ ZFSet.ForcesEq pSet leSet r τ₁ π) ∨
    ¬ ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧ ZFSet.pair u p ∈ leSet
  have hDM : D ∈ M := by
    have hd1 : IsDef M 1 (fun xs ↦
        ∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair (xs 0).1 t ∈ leSet ∧
          ZFSet.ForcesEq pSet leSet (xs 0).1 τ₁ π) :=
      IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨π, t, hπ, hrt, hEq⟩ ↦
            ⟨⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)⟩,
             ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)⟩, hπ, hrt, hEq⟩,
          fun ⟨π, t, hπ, hrt, hEq⟩ ↦ ⟨π.1, t.1, hπ, hrt, hEq⟩⟩) <|
      IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨τ₂, hτ₂⟩ 1 0).and
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and
          (((hdEq3.relabel ![1, 0, 2]).fix ⟨τ₁, hτ₁⟩).relabel ![2, 1]))))
    have hd2 : IsDef M 1 (fun xs ↦
        ¬ ∃ u ∈ pSet, ZFSet.pair u (xs 0).1 ∈ leSet ∧ ZFSet.pair u p ∈ leSet) :=
      (IsDef.ex_mem htr ⟨pSet, hpM⟩ <|
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).and
          ((isDef_pairMem_fixedRight hM ⟨leSet, hleM⟩ ⟨p, hpM'⟩).relabel ![0])).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero]; rfl).not
    exact (hd1.or hd2).sep_mem htr hM.satisfiesComprehension hpM
  have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
    by_cases hcomp : ∃ u ∈ pSet, ZFSet.pair u q ∈ leSet ∧ ZFSet.pair u p ∈ leSet
    · obtain ⟨u, hu, huq, hup⟩ := hcomp
      obtain ⟨r, hr, hru, π, t, hπ, hrt, hEq⟩ := hfm.2 u hu hup
      exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inl ⟨π, t, hπ, hrt, hEq⟩⟩,
        hP.2.2.2.1 r hr u hu q hq hru huq⟩
    · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr hcomp⟩, hP.2.2.1 q hq⟩
  obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
  rcases (ZFSet.mem_sep.mp hrD).2 with ⟨π, t, hπ, hrt, hEq⟩ | hno
  · have htG : t ∈ G := hG.2.2.1 r hrG t (ZFSet.pair_mem_prod.mp (hP.2.1 hrt)).2 hrt
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)
    exact ZFSet.mem_nameVal_iff.mpr ⟨π, t, htG, hπ, (hIH π hπM ⟨t, hπ⟩ ⟨r, hrG, hEq⟩).symm⟩
  · obtain ⟨u, huG, hur, hup⟩ := hG.2.2.2.1 r hrG p hpG
    exact (hno ⟨u, hG.1 u huG, hur, hup⟩).elim

private lemma isDef_forcesEq_fail {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet a b : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsDef M 1 (fun xs ↦
      ∃ σ s, ZFSet.pair σ s ∈ a ∧ ZFSet.pair (xs 0).1 s ∈ leSet ∧
        ∀ r ∈ pSet, ZFSet.pair r (xs 0).1 ∈ leSet →
          ¬ ∃ π t, ZFSet.pair π t ∈ b ∧ ZFSet.pair r t ∈ leSet ∧
            ZFSet.ForcesEq pSet leSet r σ π) :=
  let htr := hM.isTransitiveClass
  let hdEq3 := isDef_forcesEq_poset hM hpM hleM
  IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨σ, s, hσ, hps, hno⟩
      exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)⟩,
        ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)⟩, hσ, hps,
        fun r hr hrp ⟨π, t, hπ, hrt, hEq⟩ ↦ hno r.1 hr hrp ⟨π.1, t.1, hπ, hrt, hEq⟩⟩
    · rintro ⟨σ, s, hσ, hps, hno⟩
      exact ⟨σ.1, s.1, hσ, hps, fun r hr hrp ⟨π, t, hπ, hrt, hEq⟩ ↦
        hno ⟨r, htr.mem_of_mem hpM hr⟩ hr hrp
          ⟨⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hb hπ)⟩,
           ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hb hπ)⟩, hπ, hrt, hEq⟩⟩) <|
  IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨a, ha⟩ 1 0).and
    ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and <|
      IsDef.all ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 3).imp <|
          (IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨b, hb⟩ 1 0).and
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and (hdEq3.relabel ![2, 4, 1]))))).not)))))

theorem truth_forcesEq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) :
    ∀ τ₁ ∈ M, ∀ τ₂ ∈ M,
      ZFSet.nameVal G τ₁ = ZFSet.nameVal G τ₂ ↔
        ∃ p ∈ G, ZFSet.ForcesEq pSet leSet p τ₁ τ₂ := by
  let htr := hM.isTransitiveClass
  have hdEq3 := isDef_forcesEq_poset hM hpM hleM
  suffices hmain : ∀ α : Ordinal.{u}, ∀ τ₁ ∈ M, ∀ τ₂ ∈ M, max τ₁.rank τ₂.rank = α →
      (ZFSet.nameVal G τ₁ = ZFSet.nameVal G τ₂ ↔ ∃ p ∈ G, ZFSet.ForcesEq pSet leSet p τ₁ τ₂) from
    fun τ₁ hτ₁ τ₂ hτ₂ ↦ hmain _ τ₁ hτ₁ τ₂ hτ₂ rfl
  intro α
  induction α using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h α ih =>
    intro τ₁ hτ₁ τ₂ hτ₂ hα
    have hih12 : ∀ σ s, ZFSet.pair σ s ∈ τ₁ → ∀ π t, ZFSet.pair π t ∈ τ₂ →
        (ZFSet.nameVal G σ = ZFSet.nameVal G π ↔ ∃ r ∈ G, ZFSet.ForcesEq pSet leSet r σ π) :=
      fun σ _ hσ π _ hπ ↦ ih (max σ.rank π.rank)
        (hα ▸ max_lt (lt_of_lt_of_le (ZFSet.rank_lt_of_pair_mem hσ) (le_max_left _ _))
          (lt_of_lt_of_le (ZFSet.rank_lt_of_pair_mem hπ) (le_max_right _ _)))
        σ (pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₁ hσ))
        π (pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)) rfl
    have hih21 : ∀ π t, ZFSet.pair π t ∈ τ₂ → ∀ σ s, ZFSet.pair σ s ∈ τ₁ →
        (ZFSet.nameVal G π = ZFSet.nameVal G σ ↔ ∃ r ∈ G, ZFSet.ForcesEq pSet leSet r π σ) :=
      fun π t hπ σ s hσ ↦ (eq_comm.trans (hih12 σ s hσ π t hπ)).trans
        (exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨ZFSet.forcesEq_symm, ZFSet.forcesEq_symm⟩)
    constructor
    · intro hvalEq
      let D : ZFSet.{u} := pSet.sep fun p ↦
        ZFSet.ForcesEq pSet leSet p τ₁ τ₂ ∨
        (∃ σ s, ZFSet.pair σ s ∈ τ₁ ∧ ZFSet.pair p s ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ¬ ∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair r t ∈ leSet ∧
              ZFSet.ForcesEq pSet leSet r σ π) ∨
        (∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair p t ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ¬ ∃ σ s, ZFSet.pair σ s ∈ τ₁ ∧ ZFSet.pair r s ∈ leSet ∧
              ZFSet.ForcesEq pSet leSet r π σ)
      have hDM : D ∈ M := by
        have hd1 : IsDef M 1 (fun xs ↦ ZFSet.ForcesEq pSet leSet (xs 0).1 τ₁ τ₂) :=
          (((hdEq3.relabel ![2, 0, 1]).fix ⟨τ₁, hτ₁⟩).fix ⟨τ₂, hτ₂⟩).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
        exact (hd1.or ((isDef_forcesEq_fail hM hpM hleM hτ₁ hτ₂).or
          (isDef_forcesEq_fail hM hpM hleM hτ₂ hτ₁))).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfe : ZFSet.ForcesEq pSet leSet p τ₁ τ₂
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfe⟩, hP.2.2.1 p hp⟩
        · rw [ZFSet.forcesEq_iff] at hfe; push Not at hfe
          rcases Classical.em (∀ σ s, ZFSet.pair σ s ∈ τ₁ → ∀ q ∈ pSet,
              ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
              ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ π t, ZFSet.pair π t ∈ τ₂ ∧
                ZFSet.pair r t ∈ leSet ∧ ZFSet.ForcesEq pSet leSet r σ π) with h1 | h1
          · obtain ⟨π, t, hπ, q, hq, hqp, hqt, hno⟩ := hfe hp h1
            exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr (.inr ⟨π, t, hπ, hqt,
              fun r hr hrq ⟨σ, s, hσ, hrs, hEq⟩ ↦
                hno r hr hrq σ s hσ hrs (ZFSet.forcesEq_symm hEq)⟩)⟩, hqp⟩
          · push Not at h1
            obtain ⟨σ, s, hσ, q, hq, hqp, hqs, hno⟩ := h1
            exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr (.inl ⟨σ, s, hσ, hqs,
              fun r hr hrq ⟨π, t, hπ, hrt, hEq⟩ ↦ hno r hr hrq π t hπ hrt hEq⟩)⟩, hqp⟩
      have hcontra : ∀ {a b : ZFSet.{u}}, ZFSet.nameVal G a = ZFSet.nameVal G b →
          (∀ σ s, ZFSet.pair σ s ∈ a → ∀ π t, ZFSet.pair π t ∈ b →
            ZFSet.nameVal G σ = ZFSet.nameVal G π → ∃ w ∈ G, ZFSet.ForcesEq pSet leSet w σ π) →
          ∀ {p : ZFSet.{u}}, p ∈ G →
            ¬ (∃ σ s, ZFSet.pair σ s ∈ a ∧ ZFSet.pair p s ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
                ¬ ∃ π t, ZFSet.pair π t ∈ b ∧ ZFSet.pair r t ∈ leSet ∧
                  ZFSet.ForcesEq pSet leSet r σ π) := by
        rintro a b hab hih p hpG ⟨σ, s, hσ, hps, hno⟩
        have hsG : s ∈ G := hG.2.2.1 p hpG s (ZFSet.pair_mem_prod.mp (hP.2.1 hps)).2 hps
        obtain ⟨π, t, htG, hπ, hval⟩ :=
          ZFSet.mem_nameVal_iff.mp (hab ▸ ZFSet.mem_nameVal_iff.mpr ⟨σ, s, hsG, hσ, rfl⟩)
        obtain ⟨w, hwG, hfeW⟩ := hih σ s hσ π t hπ hval.symm
        obtain ⟨u, huG, hup, hut⟩ := hG.2.2.2.1 p hpG t htG
        obtain ⟨r, hrG, hru, hrw⟩ := hG.2.2.2.1 u huG w hwG
        exact hno r (hG.1 r hrG) (hP.2.2.2.1 r (hG.1 r hrG) u (hG.1 u huG) p (hG.1 p hpG) hru hup)
          ⟨π, t, hπ, hP.2.2.2.1 r (hG.1 r hrG) u (hG.1 u huG) t (hG.1 t htG) hru hut,
            hfeW.mono hP (hG.1 r hrG) hrw⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfe | hfail | hfail
      · exact ⟨p, hpG, hfe⟩
      · exact (hcontra hvalEq (fun σ s hσ π t hπ ↦ (hih12 σ s hσ π t hπ).mp) hpG hfail).elim
      · exact (hcontra hvalEq.symm (fun π t hπ σ s hσ ↦ (hih21 π t hπ σ s hσ).mp) hpG hfail).elim
    · rintro ⟨p, hpG, hfe⟩
      have hsub : ∀ {a b : ZFSet.{u}}, a ∈ M → b ∈ M → ZFSet.ForcesEq pSet leSet p a b →
          (∀ σ s, ZFSet.pair σ s ∈ a → ∀ π t, ZFSet.pair π t ∈ b →
            (∃ r ∈ G, ZFSet.ForcesEq pSet leSet r σ π) → ZFSet.nameVal G σ = ZFSet.nameVal G π) →
          ∀ {y}, y ∈ ZFSet.nameVal G a → y ∈ ZFSet.nameVal G b := by
        intro a b ha hb hfe' hih y hy
        obtain ⟨σ, s, hsG, hσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
        obtain ⟨p₀, hp₀G, hp₀p, hp₀s⟩ := hG.2.2.2.1 p hpG s hsG
        have hfm : ZFSet.ForcesMem pSet leSet p₀ σ b :=
          ⟨hG.1 p₀ hp₀G, fun q hq hqp₀ ↦ (ZFSet.forcesEq_iff.mp hfe').2.1 σ s hσ q hq
            (hP.2.2.2.1 q hq p₀ (hG.1 p₀ hp₀G) p (hG.1 p hpG) hqp₀ hp₀p)
            (hP.2.2.2.1 q hq p₀ (hG.1 p₀ hp₀G) s (hG.1 s hsG) hqp₀ hp₀s)⟩
        exact mem_nameVal_of_forcesMem hM hP hpM hleM hG
          (pair_left_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)) hb hp₀G hfm
          (fun π _ ⟨t, hπ⟩ hr ↦ hih σ s hσ π t hπ hr)
      exact ZFSet.ext fun _ ↦
        ⟨hsub hτ₁ hτ₂ hfe (fun σ s hσ π t hπ ↦ (hih12 σ s hσ π t hπ).mpr),
         hsub hτ₂ hτ₁ (ZFSet.forcesEq_symm hfe) (fun π t hπ σ s hσ ↦ (hih21 π t hπ σ s hσ).mpr)⟩

theorem truth_forcesMem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {τ₁ τ₂ : ZFSet.{u}} (hτ₁ : τ₁ ∈ M) (hτ₂ : τ₂ ∈ M) :
    ZFSet.nameVal G τ₁ ∈ ZFSet.nameVal G τ₂ ↔
      ∃ p ∈ G, ZFSet.ForcesMem pSet leSet p τ₁ τ₂ := by
  let htr := hM.isTransitiveClass
  constructor
  · intro hmem
    obtain ⟨π, t, htG, hπ, hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)
    obtain ⟨w, hwG, hfeW⟩ := (truth_forcesEq hM hP hpM hleM hG τ₁ hτ₁ π hπM).mp hvalEq.symm
    obtain ⟨p, hpG, hpt, hpw⟩ := hG.2.2.2.1 t htG w hwG
    refine ⟨p, hpG, hG.1 p hpG, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, π, t, hπ,
      hP.2.2.2.1 q hq p (hG.1 p hpG) t (hG.1 t htG) hqp hpt,
      hfeW.mono hP hq (hP.2.2.2.1 q hq p (hG.1 p hpG) w (hG.1 w hwG) hqp hpw)⟩⟩
  · rintro ⟨p, hpG, hfm⟩
    exact mem_nameVal_of_forcesMem hM hP hpM hleM hG hτ₁ hτ₂ hpG hfm
      (fun π hπM _ hr ↦ (truth_forcesEq hM hP hpM hleM hG τ₁ hτ₁ π hπM).mpr hr)

theorem isDef_forces_addCases {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {m k : ℕ} (ψ : Language.set.BoundedFormula Empty (m + k)) (σ : Fin m → M) :
    IsDef M (k + 1) (fun xs ↦
      Forces M pSet leSet one (xs 0).1 ψ (Fin.addCases σ (fun i : Fin k ↦ xs i.succ))) := by
  let f : Fin ((m + k) + 4) → Fin ((m + 3) + (k + 1)) :=
    Fin.cases (Fin.natAdd (m + 3) 0) (Fin.cases (Fin.castAdd (k + 1) 0)
      (Fin.cases (Fin.castAdd (k + 1) 1) (Fin.cases (Fin.castAdd (k + 1) 2)
        (Fin.addCases (fun a : Fin m ↦ Fin.castAdd (k + 1) a.succ.succ.succ)
          (fun b : Fin k ↦ Fin.natAdd (m + 3) b.succ)))))
  let cs : Fin (m + 3) → M :=
    Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ (Matrix.vecCons ⟨one, honeM⟩ σ))
  refine ((((zfDef_forces (m + k) ψ).toIsDef hM).relabel f).fixLeft cs).congr fun xs ↦ ?_
  have h0 : Fin.addCases cs xs (f 0) = xs 0 := by simp [f]
  have h1 : Fin.addCases cs xs (f 1) = (⟨pSet, hpM⟩ : M) := by
    rw [show f 1 = Fin.castAdd (k + 1) (0 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have h2 : Fin.addCases cs xs (f 2) = (⟨leSet, hleM⟩ : M) := by
    rw [show f 2 = Fin.castAdd (k + 1) (1 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have h3 : Fin.addCases cs xs (f 3) = (⟨one, honeM⟩ : M) := by
    rw [show f 3 = Fin.castAdd (k + 1) (2 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have htail : (fun i : Fin (m + k) ↦ Fin.addCases cs xs (f i.succ.succ.succ.succ)) =
      Fin.addCases σ (fun i : Fin k ↦ xs i.succ) :=
    funext fun i ↦ Fin.addCases (fun a ↦ by simp [f, cs]) (fun b ↦ by simp [f]) i
  simp only [Function.comp_apply, h0, h1, h2, h3, htail]

theorem isDef_forces_fixed {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (τ : Fin n → M) :
    IsDef M 1 (fun xs ↦ Forces M pSet leSet one (xs 0).1 φ τ) :=
  (isDef_forces_addCases (k := 0) hM hpM hleM honeM φ τ).congr fun xs ↦
    iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).1 φ)
      (funext fun i ↦ by simp [Fin.addCases]; congr))

theorem forces_iff_realize_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (τ : Fin n → M),
      φ.Realize Empty.elim
          (fun i ↦ (⟨ZFSet.nameVal G (τ i).1,
            mem_genericExtension_iff.mpr ⟨(τ i).1, (τ i).2, rfl⟩⟩ :
            M.genericExtension G)) ↔
        ∃ p ∈ G, Forces M pSet leSet one p φ τ := by
  let htr := hM.isTransitiveClass
  intro n φ
  induction φ with
  | falsum => intro τ; exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    intro τ
    simp only [BoundedFormula.Realize, BoundedFormula.realize_termIdx, Subtype.ext_iff]
    exact truth_forcesEq hM hP hpM hleM hG _ (τ _).2 _ (τ _).2
  | rel R ts =>
    cases R
    intro τ
    simp only [BoundedFormula.Realize, relMap_memSymb, BoundedFormula.realize_termIdx, Forces]
    exact truth_forcesMem hM hP hpM hleM hG (τ _).2 (τ _).2
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro τ
    simp only [BoundedFormula.realize_imp, ih₁ τ, ih₂ τ, forces_imp]
    constructor
    · intro himp
      let D : ZFSet.{u} := pSet.sep fun p ↦
        Forces M pSet leSet one p (φ₁.imp φ₂) τ ∨
        (Forces M pSet leSet one p φ₁ τ ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet → ¬ Forces M pSet leSet one r φ₂ τ)
      have hDM : D ∈ M := by
        have hdImp := isDef_forces_fixed hM hpM hleM honeM (φ₁.imp φ₂) τ
        have hd1 := isDef_forces_fixed hM hpM hleM honeM φ₁ τ
        have hd2 := isDef_forces_fixed hM hpM hleM honeM φ₂ τ
        have hdNo : IsDef M 1 (fun xs ↦
            ∀ r ∈ pSet, ZFSet.pair r (xs 0).1 ∈ leSet → ¬ Forces M pSet leSet one r φ₂ τ) :=
          IsDef.all_mem htr ⟨pSet, hpM⟩ <|
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).imp ((hd2.relabel ![0]).not)).congr
              fun _ ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero]; rfl
        exact (hdImp.or (hd1.and hdNo)).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfi : Forces M pSet leSet one p (φ₁.imp φ₂) τ
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfi⟩, hP.2.2.1 p hp⟩
        · rw [forces_imp] at hfi; push Not at hfi
          obtain ⟨q, hq, hqp, h1, hnot2⟩ := hfi hp
          have hnotdense : ¬ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
              ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ Forces M pSet leSet one s φ₂ τ :=
            fun hd ↦ hnot2 (Forces.of_dense hP hq hd)
          push Not at hnotdense
          obtain ⟨r, hr, hrq, hno⟩ := hnotdense
          exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨h1.mono hP hr hrq, hno⟩⟩,
            hP.2.2.2.1 r hr q hq p hp hrq hqp⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfi | ⟨h1, hno⟩
      · exact ⟨p, hpG, hfi⟩
      · obtain ⟨q, hqG, h2⟩ := himp ⟨p, hpG, h1⟩
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (hno r (hG.1 r hrG) hrp (h2.mono hP (hG.1 r hrG) hrq)).elim
    · rintro ⟨p, hpG, _, hfi⟩ ⟨q, hqG, h1⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      exact ⟨r, hrG, hfi r (hG.1 r hrG) hrp (h1.mono hP (hG.1 r hrG) hrq)⟩
  | all ψ ih =>
    intro τ
    simp only [BoundedFormula.realize_all, forces_all]
    constructor
    · intro hall
      let D : ZFSet.{u} := pSet.sep fun p ↦
        Forces M pSet leSet one p ψ.all τ ∨
        ∃ σ : M, ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
          ¬ Forces M pSet leSet one r ψ (Fin.snoc τ σ)
      have hDM : D ∈ M := by
        have hdAll := isDef_forces_fixed hM hpM hleM honeM ψ.all τ
        have hdPsi : IsDef M 2 (fun xs ↦
            Forces M pSet leSet one (xs 0).1 ψ (Fin.snoc τ (xs 1))) :=
          (isDef_forces_addCases (k := 1) hM hpM hleM honeM ψ τ).congr fun xs ↦
            iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).1 ψ)
              (funext fun i ↦ Fin.lastCases
                (by rw [Fin.snoc_last, show Fin.last _ = Fin.natAdd _ 0 from Fin.ext (by simp),
                  Fin.addCases_right]; rfl)
                (fun j ↦ by rw [Fin.snoc_castSucc,
                  show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl, Fin.addCases_left]) i))
        have hdEx : IsDef M 1 (fun xs ↦
            ∃ σ : M, ∀ r ∈ pSet, ZFSet.pair r (xs 0).1 ∈ leSet →
              ¬ Forces M pSet leSet one r ψ (Fin.snoc τ σ)) :=
          (IsDef.ex <| IsDef.all_mem (P := fun r ys ↦ ZFSet.pair r (ys 1).1 ∈ leSet →
              ¬ Forces M pSet leSet one r ψ (Fin.snoc τ (ys 0))) htr ⟨pSet, hpM⟩ <|
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 2).imp ((hdPsi.relabel ![0, 1]).not)).congr
              fun _ ↦ by
                simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
                rfl).congr
            fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (hdAll.or hdEx).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfa : Forces M pSet leSet one p ψ.all τ
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfa⟩, hP.2.2.1 p hp⟩
        · rw [forces_all] at hfa; push Not at hfa
          obtain ⟨σ, hnot⟩ := hfa hp
          have hnotdense : ¬ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
              ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ Forces M pSet leSet one r ψ (Fin.snoc τ σ) :=
            fun hd ↦ hnot (Forces.of_dense hP hp hd)
          push Not at hnotdense
          obtain ⟨q, hq, hqp, hno⟩ := hnotdense
          exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr ⟨σ, hno⟩⟩, hqp⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfa | ⟨σ, hno⟩
      · exact ⟨p, hpG, hfa⟩
      · have hreal : ψ.Realize Empty.elim (fun i ↦
            (⟨ZFSet.nameVal G (Fin.snoc (α := fun _ ↦ M) τ σ i).1,
              mem_genericExtension_iff.mpr
                ⟨_, (Fin.snoc (α := fun _ ↦ M) τ σ i).2, rfl⟩⟩ :
              M.genericExtension G)) := by
          convert hall ⟨ZFSet.nameVal G σ.1, mem_genericExtension_iff.mpr ⟨σ.1, σ.2, rfl⟩⟩ using 1
          exact funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        obtain ⟨q, hqG, hqψ⟩ := (ih (Fin.snoc τ σ)).mp hreal
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (hno r (hG.1 r hrG) hrp (hqψ.mono hP (hG.1 r hrG) hrq)).elim
    · rintro ⟨p, hpG, _, hfa⟩ ⟨y, hy⟩
      obtain ⟨σ, hσM, rfl⟩ := mem_genericExtension_iff.mp hy
      convert (ih (Fin.snoc τ ⟨σ, hσM⟩)).mpr ⟨p, hpG, hfa ⟨σ, hσM⟩⟩ using 1
      exact funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingExtension.lean#L33
namespace ZFSet

theorem isOrdinal_sUnion {A : ZFSet.{u}} (h : ∀ z ∈ A, z.IsOrdinal) : A.sUnion.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨fun u hu v hvu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact mem_sUnion.mpr ⟨α, hαA, (h α hαA).isTransitive.mem_trans hvu huα⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact ((h α hαA).mem huα).isTransitive

theorem forcesEq_refl {pSet leSet one p : ZFSet.{u}} (hP : IsZFForcingPoset pSet leSet one)
    (hp : p ∈ pSet) (τ : ZFSet.{u}) : ForcesEq pSet leSet p τ τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p with
  | h τ ih =>
    refine forcesEq_iff.mpr ⟨hp,
      fun σ s hσ q hq _ hqs ↦ ⟨q, hq, hP.2.2.1 q hq, σ, s, hσ, hqs,
        ih σ (rank_lt_of_pair_mem hσ) hq⟩,
      fun σ s hσ q hq _ hqs ↦ ⟨q, hq, hP.2.2.1 q hq, σ, s, hσ, hqs,
        ih σ (rank_lt_of_pair_mem hσ) hq⟩⟩

theorem nameVal_upair {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G) (a b : ZFSet.{u}) :
    nameVal G {pair a one, pair b one} = {nameVal G a, nameVal G b} := by
  ext z
  simp only [mem_nameVal_iff, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨σ, _, _, hEq | hEq, hval⟩
    · exact .inl (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
    · exact .inr (hval.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
  · rintro (rfl | rfl)
    · exact ⟨a, one, hone, .inl rfl, rfl⟩
    · exact ⟨b, one, hone, .inr rfl, rfl⟩

def pairName (one a b : ZFSet.{u}) : ZFSet.{u} :=
  {pair {pair a one} one, pair {pair a one, pair b one} one}

@[simp]
theorem nameVal_pairName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (a b : ZFSet.{u}) :
    nameVal G (pairName one a b) = pair (nameVal G a) (nameVal G b) := by
  have hsing : ∀ x : ZFSet.{u}, nameVal G {pair x one} = {nameVal G x} := fun x ↦ by
    have h := nameVal_upair hone x x
    simpa [ZFSet.ext_iff] using h
  rw [pairName, nameVal_upair hone, hsing, nameVal_upair hone, pair]

end ZFSet

namespace ZFClass

private def abstractTerm {α : Type*} {k : ℕ} :
    Language.set.Term (α ⊕ Fin k) →
      Σ m : ℕ, Language.set.Term (Empty ⊕ Fin (m + k)) × (Fin m → α)
  | .var (.inl a) => ⟨1, Term.var (.inr (Fin.castAdd k 0)), ![a]⟩
  | .var (.inr i) => ⟨0, Term.var (.inr (Fin.natAdd 0 i)), Fin.elim0⟩
  | .func f _ => Empty.elim f

private lemma realize_abstractTerm {α N : Type*} [Language.set.Structure N] {k : ℕ}
    (t : Language.set.Term (α ⊕ Fin k)) (v : α → N) (xs : Fin k → N) :
    (abstractTerm t).2.1.realize
        (Sum.elim Empty.elim (Fin.addCases (v ∘ (abstractTerm t).2.2) xs)) =
      t.realize (Sum.elim v xs) := by
  cases t with
  | var x =>
    cases x with
    | inl a => simp [abstractTerm]
    | inr i => simp only [abstractTerm, Term.realize_var, Sum.elim_inr, Fin.addCases_right]
  | func f _ => exact Empty.elim f

private lemma fin_addCases_snoc {N : Type*} {m k : ℕ} (u : Fin m → N) (xs : Fin k → N) (a : N) :
    Fin.addCases (m := m) (n := k + 1) u (Fin.snoc (α := fun _ ↦ N) xs a) =
      Fin.snoc (α := fun _ ↦ N) (Fin.addCases u xs) a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.addCases (m := m) (n := k + 1) u (Fin.snoc (α := fun _ ↦ N) xs a)
        (Fin.last (m + k)) =
      Fin.snoc (α := fun _ ↦ N) (Fin.addCases u xs) a (Fin.last (m + k))
    rw [Fin.snoc_last, show Fin.last (m + k) = Fin.natAdd m (Fin.last k) from Fin.ext (by simp),
      Fin.addCases_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) j
    · rw [show (Fin.castAdd k r).castSucc = Fin.castAdd (k + 1) r from Fin.ext rfl,
        Fin.addCases_left, Fin.addCases_left]
    · rw [show (Fin.natAdd m s).castSucc = Fin.natAdd m s.castSucc from Fin.ext rfl,
        Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc]

private def leftMap (m₁ m₂ k : ℕ) : Fin (m₁ + k) → Fin ((m₁ + m₂) + k) :=
  Fin.addCases (fun i ↦ Fin.castAdd k (Fin.castAdd m₂ i)) (Fin.natAdd (m₁ + m₂))

private def rightMap (m₁ m₂ k : ℕ) : Fin (m₂ + k) → Fin ((m₁ + m₂) + k) :=
  Fin.addCases (fun i ↦ Fin.castAdd k (Fin.natAdd m₁ i)) (Fin.natAdd (m₁ + m₂))

private lemma addCases_comp_leftMap {N : Type*} {m₁ m₂ k : ℕ}
    (u₁ : Fin m₁ → N) (u₂ : Fin m₂ → N) (xs : Fin k → N) :
    Fin.addCases (Fin.addCases u₁ u₂) xs ∘ leftMap m₁ m₂ k = Fin.addCases u₁ xs :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp [leftMap]) (fun _ ↦ by simp [leftMap]) i

private lemma addCases_comp_rightMap {N : Type*} {m₁ m₂ k : ℕ}
    (u₁ : Fin m₁ → N) (u₂ : Fin m₂ → N) (xs : Fin k → N) :
    Fin.addCases (Fin.addCases u₁ u₂) xs ∘ rightMap m₁ m₂ k = Fin.addCases u₂ xs :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp [rightMap]) (fun _ ↦ by simp [rightMap]) i

private lemma comp_addCases {α β : Type*} {m₁ m₂ : ℕ} (v : α → β)
    (u₁ : Fin m₁ → α) (u₂ : Fin m₂ → α) :
    v ∘ Fin.addCases u₁ u₂ = Fin.addCases (v ∘ u₁) (v ∘ u₂) :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

theorem abstract_boundedFormula {α : Type*} :
    ∀ {k : ℕ} (φ : Language.set.BoundedFormula α k),
      ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + k)) (ps : Fin m → α),
        ∀ {N : Type*} [Language.set.Structure N] (v : α → N) (xs : Fin k → N),
          φ.Realize v xs ↔ ψ.Realize Empty.elim (Fin.addCases (v ∘ ps) xs)
  | _, .falsum => ⟨0, .falsum, Fin.elim0, fun _ _ ↦ Iff.rfl⟩
  | k, .equal t₁ t₂ => by
    let a₁ := abstractTerm t₁; let a₂ := abstractTerm t₂
    refine ⟨a₁.1 + a₂.1,
      BoundedFormula.equal (BoundedFormula.reindexTerm (leftMap a₁.1 a₂.1 k) a₁.2.1)
        (BoundedFormula.reindexTerm (rightMap a₁.1 a₂.1 k) a₂.2.1),
      Fin.addCases a₁.2.2 a₂.2.2, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, BoundedFormula.realize_reindexTerm, comp_addCases,
      addCases_comp_leftMap, addCases_comp_rightMap, a₁, a₂, realize_abstractTerm]
  | k, .rel R ts => by
    cases R
    let a₁ := abstractTerm (ts 0); let a₂ := abstractTerm (ts 1)
    refine ⟨a₁.1 + a₂.1,
      (BoundedFormula.reindexTerm (leftMap a₁.1 a₂.1 k) a₁.2.1).bdMem
        (BoundedFormula.reindexTerm (rightMap a₁.1 a₂.1 k) a₂.2.1),
      Fin.addCases a₁.2.2 a₂.2.2, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.Realize, Term.realize_bdMem, BoundedFormula.realize_reindexTerm,
      comp_addCases, addCases_comp_leftMap, addCases_comp_rightMap, a₁, a₂, realize_abstractTerm]
    exact iff_of_eq (congrArg (Structure.RelMap Language.memSymb)
      (funext fun i ↦ by fin_cases i <;> rfl))
  | k, .imp φ₁ φ₂ => by
    obtain ⟨m₁, ψ₁, ps₁, h₁⟩ := abstract_boundedFormula φ₁
    obtain ⟨m₂, ψ₂, ps₂, h₂⟩ := abstract_boundedFormula φ₂
    refine ⟨m₁ + m₂,
      (BoundedFormula.reindex (leftMap m₁ m₂ k) ψ₁).imp
        (BoundedFormula.reindex (rightMap m₁ m₂ k) ψ₂),
      Fin.addCases ps₁ ps₂, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_reindex, comp_addCases,
      addCases_comp_leftMap, addCases_comp_rightMap, h₁ v xs, h₂ v xs]
  | _, .all φ => by
    obtain ⟨m, ψ, ps, h⟩ := abstract_boundedFormula φ
    refine ⟨m, ψ.all, ps, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (h v (Fin.snoc xs a)).trans (by rw [fin_addCases_snoc])

theorem abstract_boundedFormula_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {k : ℕ} (φ : Language.set.BoundedFormula (M.genericExtension G) k) :
    ∃ (m : ℕ) (ψ : Language.set.BoundedFormula Empty (m + k)) (σ : Fin m → M),
      ∀ (τ : Fin k → M),
        φ.Realize id (fun i ↦ (⟨ZFSet.nameVal G (τ i).1,
            mem_genericExtension_iff.mpr ⟨(τ i).1, (τ i).2, rfl⟩⟩ : M.genericExtension G)) ↔
          ∃ p ∈ G, Forces M pSet leSet one p ψ (Fin.addCases σ τ) := by
  classical
  obtain ⟨m, ψ, ps, h⟩ := abstract_boundedFormula φ
  let σ : Fin m → M := fun i ↦
    ⟨Classical.choose (mem_genericExtension_iff.mp (ps i).2),
     (Classical.choose_spec (mem_genericExtension_iff.mp (ps i).2)).1⟩
  have hσval : ∀ i : Fin m,
      (⟨ZFSet.nameVal G (σ i).1,
        mem_genericExtension_iff.mpr ⟨(σ i).1, (σ i).2, rfl⟩⟩ : M.genericExtension G) = ps i :=
    fun i ↦ Subtype.ext (Classical.choose_spec (mem_genericExtension_iff.mp (ps i).2)).2
  refine ⟨m, ψ, σ, fun τ ↦ ?_⟩
  rw [h id, ← forces_iff_realize_genericExtension hM hP hpM hleM honeM hG ψ (Fin.addCases σ τ)]
  exact iff_of_eq (congrArg (ψ.Realize Empty.elim)
    (funext fun i ↦ Fin.addCases (fun r ↦ by simp [hσval r]) (fun _ ↦ by simp) i))

theorem subset_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M ⊆ M.genericExtension G := fun x hx ↦
  mem_genericExtension_iff.mpr
    ⟨ZFSet.checkName one x, hM.checkName_mem honeM hx, ZFSet.nameVal_checkName hG.2.1 x⟩

theorem isTransitiveClass_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    (G : Set ZFSet.{u}) : (M.genericExtension G).IsTransitiveClass := by
  intro x hx y hy
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨σ, _, _, hσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
  exact mem_genericExtension_iff.mpr
    ⟨σ, pair_left_mem_of_isTransitive hM.isTransitiveClass (hM.isTransitiveClass hτM hσ), rfl⟩

/-! ### 3. Relativized $\mathrm{ZF}$ Axioms in $M[G]$ -/

theorem IsRudimentaryClosed.pairName_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed)
    {one a b : ZFSet.{u}} (honeM : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) :
    ZFSet.pairName one a b ∈ M :=
  hrud.upair_mem (hrud.pair_mem (hrud.singleton_mem (hrud.pair_mem haM honeM)) honeM)
    (hrud.pair_mem (hrud.upair_mem (hrud.pair_mem haM honeM) (hrud.pair_mem hbM honeM)) honeM)

theorem satisfiesComprehension_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesComprehension := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  rw [satisfiesComprehension_iff_boundedFormula]
  intro x hx φ
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨m, ψ, σ, hψ⟩ :=
    abstract_boundedFormula_genericExtension hM hP hpM hleM honeM hG φ
  let domτ : ZFSet.{u} := τ.sUnion.sUnion
  have hdomM : domτ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  have hdMem : IsDef M 2 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 0).1 (xs 1).1 τ) :=
    (((((zfDef_forcesMem.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
      ![1, 2, 0]).fix ⟨τ, hτM⟩).congr fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdPsi : IsDef M 2 (fun xs ↦
      Forces M pSet leSet one (xs 0).1 ψ (Fin.addCases σ ![xs 1])) :=
    (isDef_forces_addCases hM hpM hleM honeM ψ σ).congr fun xs ↦
      iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).1 ψ)
        (funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun j ↦ by fin_cases j; simp) i))
  let ρ : ZFSet.{u} := (domτ.prod pSet).sep fun z ↦
    ∃ π p : M, z = ZFSet.pair π.1 p.1 ∧
      ZFSet.ForcesMem pSet leSet p.1 π.1 τ ∧
      Forces M pSet leSet one p.1 ψ (Fin.addCases σ ![π])
  have hρM : ρ ∈ M :=
    (IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
        ((hdMem.relabel ![0, 1]).and (hdPsi.relabel ![0, 1])))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hdomM hpM)
  refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
  ext z
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨π, p, hpG, hpair, rfl⟩
    obtain ⟨_, π', p', hEq, hfm, hfp⟩ := ZFSet.mem_sep.mp hpair
    obtain ⟨hπEq, hpEq⟩ := ZFSet.pair_injective hEq
    have hπM : π ∈ M := hπEq ▸ π'.2
    have hmem : ZFSet.nameVal G π ∈ ZFSet.nameVal G τ :=
      (truth_forcesMem hM hP hpM hleM hG hπM hτM).mpr ⟨p, hpG, hπEq ▸ hpEq ▸ hfm⟩
    refine ⟨hmem, mem_genericExtension_iff.mpr ⟨π, hπM, rfl⟩, ?_⟩
    have hπSub : (⟨π, hπM⟩ : M) = π' := Subtype.ext hπEq
    have hreal := (hψ ![⟨π, hπM⟩]).mpr ⟨p, hpG, hpEq ▸ hπSub ▸ hfp⟩
    convert hreal using 1
    funext i; fin_cases i; rfl
  · rintro ⟨hz, _, hφ⟩
    obtain ⟨π, s, hsG, hπs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hz
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτM hπs)
    have hfm_s : ZFSet.ForcesMem pSet leSet s π τ :=
      ⟨hG.1 s hsG, fun q hq hqs ↦ ⟨q, hq, hP.2.2.1 q hq, π, s, hπs, hqs,
        ZFSet.forcesEq_refl hP hq π⟩⟩
    have hreal' : φ.Realize id (fun i ↦ (⟨ZFSet.nameVal G ((![⟨π, hπM⟩] : Fin 1 → M) i).1,
        mem_genericExtension_iff.mpr ⟨_, (![⟨π, hπM⟩] : Fin 1 → M) i |>.2, rfl⟩⟩ :
        M.genericExtension G)) := by
      convert hφ using 1; funext i; fin_cases i; rfl
    obtain ⟨q, hqG, hfq⟩ := (hψ ![⟨π, hπM⟩]).mp hreal'
    obtain ⟨p, hpG, hps, hpq⟩ := hG.2.2.2.1 s hsG q hqG
    have hp := hG.1 p hpG
    refine ⟨π, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.left_mem_sUnion_sUnion hπs, hp⟩, ⟨π, hπM⟩, ⟨p, htr.mem_of_mem hpM hp⟩, rfl,
      hfm_s.mono hP hp hps, hfq.mono hP hp hpq⟩, rfl⟩

theorem isDef_pairName {M : ZFClass.{u}} (hM : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M) :
    IsDef M 3 (fun xs ↦ (xs 2).1 = ZFSet.pairName one (xs 0).1 (xs 1).1) := by
  let hrud := hM.isRudimentaryClosed
  have hdPair := zfDef_isPair.toIsDef hM
  have hdUpair := zfDef_isUpair.toIsDef hM
  have hdPairOne : IsDef M 2 (fun xs ↦ (xs 1).1 = ZFSet.pair (xs 0).1 one) :=
    ((hdPair.relabel ![1, 0, 2]).fix ⟨one, honeM⟩).congr fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq
      have ha1 := hrud.pair_mem (xs 0).2 honeM
      have hb1 := hrud.pair_mem (xs 1).2 honeM
      have hs := hrud.singleton_mem ha1
      have ht := hrud.upair_mem ha1 hb1
      refine ⟨⟨_, ha1⟩, ⟨_, hb1⟩, ⟨_, hs⟩, ⟨_, ht⟩, ⟨_, hrud.pair_mem hs honeM⟩,
        ⟨_, hrud.pair_mem ht honeM⟩, rfl, rfl, ?_, rfl, rfl, rfl, hEq⟩
      ext z; simp
    · rintro ⟨a1, b1, s, t, ps, pt, ha1, hb1, hs, ht, hps, hpt, hu⟩
      have hs' : s.1 = {a1.1} := by rw [hs]; ext z; simp
      rw [hu, hps, hpt, hs', ht, ha1, hb1, ZFSet.pairName]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPairOne.relabel ![6, 5]).and <| (hdPairOne.relabel ![7, 4]).and <|
      (hdUpair.relabel ![5, 5, 3]).and <| (hdUpair.relabel ![5, 4, 2]).and <|
      (hdPairOne.relabel ![3, 1]).and <| (hdPairOne.relabel ![2, 0]).and <|
      (hdUpair.relabel ![1, 0, 8]))))))

theorem isRudimentaryClosed_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsRudimentaryClosed := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hsub := subset_genericExtension hM honeM hG
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  refine ⟨hsub hrud.empty_mem, hsub hrud.omega_mem, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨τ₁, hτ₁M, rfl⟩ := mem_genericExtension_iff.mp hx
    obtain ⟨τ₂, hτ₂M, rfl⟩ := mem_genericExtension_iff.mp hy
    exact mem_genericExtension_iff.mpr ⟨{ZFSet.pair τ₁ one, ZFSet.pair τ₂ one},
      hrud.upair_mem (hrud.pair_mem hτ₁M honeM) (hrud.pair_mem hτ₂M honeM),
      ZFSet.nameVal_upair hG.2.1 τ₁ τ₂⟩
  · intro x hx
    obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
    let big : ZFSet.{u} := τ.sUnion.sUnion.sUnion.sUnion.sUnion
    have hbigM : big ∈ M :=
      hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem (hrud.sUnion_mem hτM))))
    let ρ : ZFSet.{u} := (big.prod pSet).sep fun z ↦
      ∃ π p σ s t : M, z = ZFSet.pair π.1 p.1 ∧
        ZFSet.pair σ.1 s.1 ∈ τ ∧ ZFSet.pair π.1 t.1 ∈ σ.1 ∧
        ZFSet.pair p.1 s.1 ∈ leSet ∧ ZFSet.pair p.1 t.1 ∈ leSet
    have hρM : ρ ∈ M :=
      (IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
          ((zfDef_isPair.toIsDef hM).relabel ![4, 3, 5]).and <|
          (isDef_pairMem_const hM ⟨τ, hτM⟩ 2 1).and <|
          ((zfDef_pairMem.toIsDef hM).relabel ![4, 0, 2]).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 3 1).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 3 0))))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hbigM hpM)
    refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
    ext w
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨π, p, hpG, hpair, rfl⟩
      obtain ⟨_, π', p', σ, s, t, hEq, hσs, hπt, hps, hpt⟩ := ZFSet.mem_sep.mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hsG := hG.2.2.1 p'.1 hpG s.1 (ZFSet.pair_mem_prod.mp (hP.2.1 hps)).2 hps
      have htG := hG.2.2.1 p'.1 hpG t.1 (ZFSet.pair_mem_prod.mp (hP.2.1 hpt)).2 hpt
      exact ⟨ZFSet.nameVal G σ.1, ZFSet.mem_nameVal_iff.mpr ⟨σ.1, s.1, hsG, hσs, rfl⟩,
        ZFSet.mem_nameVal_iff.mpr ⟨π'.1, t.1, htG, hπt, rfl⟩⟩
    · rintro ⟨y, hy, hwy⟩
      obtain ⟨σ, s, hsG, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
      obtain ⟨π, t, htG, hπt, rfl⟩ := ZFSet.mem_nameVal_iff.mp hwy
      obtain ⟨p, hpG, hps, hpt⟩ := hG.2.2.2.1 s hsG t htG
      have hσbig : σ ∈ τ.sUnion.sUnion := ZFSet.left_mem_sUnion_sUnion hσs
      have hπbig : π ∈ big := ZFSet.left_mem_sUnion_sUnion (ZFSet.mem_sUnion.mpr ⟨σ, hσbig, hπt⟩)
      have hσM := htr.mem_of_mem (hrud.sUnion_mem (hrud.sUnion_mem hτM)) hσbig
      refine ⟨π, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπbig, hG.1 p hpG⟩,
        ⟨π, htr.mem_of_mem hbigM hπbig⟩, ⟨p, htr.mem_of_mem hpM (hG.1 p hpG)⟩,
        ⟨σ, hσM⟩, ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτM hσs)⟩,
        ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hσM hπt)⟩,
        rfl, hσs, hπt, hps, hpt⟩, rfl⟩
  · intro x y hx hy
    exact (by ext z; simp [ZFSet.mem_sdiff] : x \ y = x.sep (· ∉ y)) ▸
      ((IsDef.of_mem_const 0 ⟨y, hy⟩).not).sep_mem htrG hcompG hx
  · intro x y hx hy
    obtain ⟨τ₁, hτ₁M, rfl⟩ := mem_genericExtension_iff.mp hx
    obtain ⟨τ₂, hτ₂M, rfl⟩ := mem_genericExtension_iff.mp hy
    let D₁ := τ₁.sUnion.sUnion; let D₂ := τ₂.sUnion.sUnion
    have hD₁M : D₁ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτ₁M)
    have hD₂M : D₂ ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτ₂M)
    have hdPP := zfDef_isPairPair.toIsDef hM
    let W : ZFSet.{u} := (D₁.prod (D₂.prod pSet)).sep fun q ↦
      ∃ a b p s t : M, q = ZFSet.pair a.1 (ZFSet.pair b.1 p.1) ∧
        ZFSet.pair a.1 s.1 ∈ τ₁ ∧ ZFSet.pair b.1 t.1 ∈ τ₂ ∧
        ZFSet.pair p.1 s.1 ∈ leSet ∧ ZFSet.pair p.1 t.1 ∈ leSet
    have hWM : W ∈ M :=
      (IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
        IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
          (hdPP.relabel ![4, 3, 2, 5]).and <|
          (isDef_pairMem_const hM ⟨τ₁, hτ₁M⟩ 4 1).and <|
          (isDef_pairMem_const hM ⟨τ₂, hτ₂M⟩ 3 0).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 1).and <|
          (isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0))))))
      |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hD₁M (hrud.prod_mem hD₂M hpM))
    have hdP : IsDef M 2 fun xs ↦
        ∃ a b p w : M, (xs 0).1 = ZFSet.pair a.1 (ZFSet.pair b.1 p.1) ∧
          w.1 = ZFSet.pairName one a.1 b.1 ∧ (xs 1).1 = ZFSet.pair w.1 p.1 :=
      IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
        (hdPP.relabel ![3, 2, 1, 4]).and <|
        ((isDef_pairName hM honeM).relabel ![3, 2, 0]).and <|
        ((zfDef_isPair.toIsDef hM).relabel ![0, 1, 5]))))
    have huniq : ∀ q : M, q.1 ∈ W → ∃! z : M,
        ∃ a b p w : M, q.1 = ZFSet.pair a.1 (ZFSet.pair b.1 p.1) ∧
          w.1 = ZFSet.pairName one a.1 b.1 ∧ z.1 = ZFSet.pair w.1 p.1 := fun q hq ↦ by
      obtain ⟨_, a, b, p, _, _, hqEq, _, _, _, _⟩ := ZFSet.mem_sep.mp hq
      have hwM := hrud.pairName_mem honeM a.2 b.2
      refine ⟨⟨_, hrud.pair_mem hwM p.2⟩, ⟨a, b, p, ⟨_, hwM⟩, hqEq, rfl, rfl⟩,
        fun z ⟨a', b', p', w', hq', hw', hz'⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨ea, hbp⟩ := ZFSet.pair_injective (hqEq.symm.trans hq')
      obtain ⟨eb, ep⟩ := ZFSet.pair_injective hbp
      dsimp only; rw [hz', hw', ← ea, ← eb, ← ep]
    obtain ⟨ρ, hρM, hρ⟩ := hdP.replacement hM.satisfiesReplacement hWM huniq
    refine mem_genericExtension_iff.mpr ⟨ρ, hρM, ?_⟩
    ext w
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_prod]
    constructor
    · rintro ⟨σ, p, hpG, hpair, rfl⟩
      obtain ⟨_, q, hqW, a, b, p', w', hqEq, hw', hσp⟩ := (hρ _).mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hσp
      obtain ⟨_, a', b', p'', s, t, hq', has, hbt, hps, hpt⟩ := ZFSet.mem_sep.mp hqW
      obtain ⟨ea, hbp⟩ := ZFSet.pair_injective (hqEq.symm.trans hq')
      obtain ⟨eb, ep⟩ := ZFSet.pair_injective hbp
      have hsG := hG.2.2.1 p'.1 hpG s.1 (ZFSet.pair_mem_prod.mp (hP.2.1 (ep ▸ hps))).2 (ep ▸ hps)
      have htG := hG.2.2.1 p'.1 hpG t.1 (ZFSet.pair_mem_prod.mp (hP.2.1 (ep ▸ hpt))).2 (ep ▸ hpt)
      exact ⟨ZFSet.nameVal G a.1, ZFSet.mem_nameVal_iff.mpr ⟨a.1, s.1, hsG, ea ▸ has, rfl⟩,
        ZFSet.nameVal G b.1, ZFSet.mem_nameVal_iff.mpr ⟨b.1, t.1, htG, eb ▸ hbt, rfl⟩,
        by rw [hw', ZFSet.nameVal_pairName hG.2.1]⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, s, hsG, has, rfl⟩ := ZFSet.mem_nameVal_iff.mp hu
      obtain ⟨b, t, htG, hbt, rfl⟩ := ZFSet.mem_nameVal_iff.mp hv
      obtain ⟨p, hpG, hps, hpt⟩ := hG.2.2.2.1 s hsG t htG
      have haD := ZFSet.left_mem_sUnion_sUnion has; have hbD := ZFSet.left_mem_sUnion_sUnion hbt
      have haM := htr.mem_of_mem hD₁M haD; have hbM := htr.mem_of_mem hD₂M hbD
      have hpM' := htr.mem_of_mem hpM (hG.1 p hpG)
      have hwM := hrud.pairName_mem honeM haM hbM
      have hqW : ZFSet.pair a (ZFSet.pair b p) ∈ W := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨haD, ZFSet.pair_mem_prod.mpr ⟨hbD, hG.1 p hpG⟩⟩,
          ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM'⟩,
          ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₁M has)⟩,
          ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₂M hbt)⟩,
          rfl, has, hbt, hps, hpt⟩
      exact ⟨ZFSet.pairName one a b, p, hpG,
        (hρ _).mpr ⟨hrud.pair_mem hwM hpM', ⟨_, hrud.pair_mem haM (hrud.pair_mem hbM hpM')⟩,
          hqW, ⟨a, haM⟩, ⟨b, hbM⟩, ⟨p, hpM'⟩, ⟨_, hwM⟩, rfl, rfl, rfl⟩,
        ZFSet.nameVal_pairName hG.2.1 a b⟩

theorem satisfiesPowerset_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesPowerset := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  intro x hx
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  let D : ZFSet.{u} := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  let P : ZFSet.{u} := (D.prod pSet).powerset.sep (· ∈ M)
  have hPM : P ∈ M := hM.satisfiesPowerset _ (hrud.prod_mem hDM hpM)
  let B : ZFSet.{u} := P.prod {one}
  have hBM : B ∈ M := hrud.prod_mem hPM (hrud.singleton_mem honeM)
  have hBG : ZFSet.nameVal G B ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨B, hBM, rfl⟩
  have hpowEq : (ZFSet.nameVal G τ).powerset.sep (· ∈ M.genericExtension G) =
      (ZFSet.nameVal G B).sep (· ⊆ ZFSet.nameVal G τ) := by
    ext y
    rw [ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨hysub, hyG⟩
      obtain ⟨ρ, hρM, rfl⟩ := mem_genericExtension_iff.mp hyG
      have hdMem : IsDef M 2 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 0).1 (xs 1).1 ρ) :=
        (((((zfDef_forcesMem.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
          ![1, 2, 0]).fix ⟨ρ, hρM⟩).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
      let ρ' : ZFSet.{u} := (D.prod pSet).sep fun z ↦
        ∃ σ p : M, z = ZFSet.pair σ.1 p.1 ∧ ZFSet.ForcesMem pSet leSet p.1 σ.1 ρ
      have hρ'M : ρ' ∈ M :=
        (IsDef.congr (fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
          IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hM).relabel ![1, 0, 2]).and
            (hdMem.relabel ![0, 1]))))
          |>.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hDM hpM)
      have hρ'P : ρ' ∈ P := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hρ'M⟩
      have hvalEq : ZFSet.nameVal G ρ' = ZFSet.nameVal G ρ := by
        ext w
        rw [ZFSet.mem_nameVal_iff]
        constructor
        · rintro ⟨σ, p, hpG, hpair, rfl⟩
          obtain ⟨_, σ', p', hEq, hfm⟩ := ZFSet.mem_sep.mp hpair
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact (truth_forcesMem hM hP hpM hleM hG σ'.2 hρM).mpr ⟨p'.1, hpG, hfm⟩
        · intro hw
          obtain ⟨σ, s, _, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp (hysub hw)
          have hσD := ZFSet.left_mem_sUnion_sUnion hσs
          have hσM := htr.mem_of_mem hDM hσD
          obtain ⟨p, hpG, hfm⟩ := (truth_forcesMem hM hP hpM hleM hG hσM hρM).mp hw
          have hp := hG.1 p hpG
          exact ⟨σ, p, hpG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hσD, hp⟩,
            ⟨σ, hσM⟩, ⟨p, htr.mem_of_mem hpM hp⟩, rfl, hfm⟩, rfl⟩
      exact ⟨ZFSet.mem_nameVal_iff.mpr ⟨ρ', one, hG.2.1,
          ZFSet.pair_mem_prod.mpr ⟨hρ'P, ZFSet.mem_singleton.mpr rfl⟩, hvalEq⟩, hysub⟩
    · rintro ⟨hyB, hysub⟩; exact ⟨hysub, htrG.mem_of_mem hBG hyB⟩
  have hdSub : IsDef (M.genericExtension G) 1 fun xs ↦ (xs 0).1 ⊆ ZFSet.nameVal G τ :=
    (IsDef.all ((IsDef.of_mem 0 1).imp (IsDef.of_mem_const 0 ⟨_, hx⟩))).congr fun xs ↦
      ⟨fun h z hz ↦ h hz, fun h z hz ↦ h ⟨z, htrG.mem_of_mem (xs 0).2 hz⟩ hz⟩
  exact hpowEq ▸ hdSub.sep_mem htrG hcompG hBG

theorem satisfiesReplacement_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesReplacement := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have htrG := isTransitiveClass_genericExtension hM G
  have hcompG := satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG
  rw [satisfiesReplacement_iff_boundedFormula]
  intro x hx ψ huniq
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨m, θ, σ, hθ⟩ :=
    abstract_boundedFormula_genericExtension hM hP hpM hleM honeM hG ψ
  let D : ZFSet.{u} := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  let Q : ZFSet.{u} := D.prod pSet
  have hQM : Q ∈ M := hrud.prod_mem hDM hpM
  have hdTheta : IsDef M 3 (fun xs ↦
      Forces M pSet leSet one (xs 0).1 θ (Fin.addCases σ ![xs 1, xs 2])) :=
    (isDef_forces_addCases hM hpM hleM honeM θ σ).congr fun xs ↦
      iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).1 θ)
        (funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun j ↦ by fin_cases j <;> simp) i))
  let WitAt : ZFSet.{u} → ZFSet.{u} → Prop := fun q α ↦
    ∃ a p b : M, q = ZFSet.pair a.1 p.1 ∧ b.1.rank.toZFSet = α ∧
      Forces M pSet leSet one p.1 θ (Fin.addCases σ ![a, b])
  have hdWitAt : IsDef M 2 (fun xs ↦ WitAt (xs 0).1 (xs 1).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [WitAt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, eq_comm]) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      ((zfDef_isPair.toIsDef hM).relabel ![2, 1, 3]).and <|
      (hM.rank_toZFSet_mem_and_def.2.relabel ![0, 4]).and (hdTheta.relabel ![1, 2, 0])))
  let HasWit : ZFSet.{u} → Prop := fun q ↦ ∃ α : M, WitAt q α.1
  have hdHasWit : IsDef M 1 (fun xs ↦ HasWit (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [HasWit, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsDef.ex (hdWitAt.relabel ![1, 0])
  let MinRank : M → M → Prop := fun q α ↦
    (α.1.IsOrdinal ∧ WitAt q.1 α.1 ∧ ∀ β : M, β.1 ∈ α.1 → ¬ WitAt q.1 β.1) ∨
    (¬ HasWit q.1 ∧ α.1 = ∅)
  have hdMinRank : IsDef M 2 (fun xs ↦ MinRank (xs 0) (xs 1)) :=
    IsDef.congr (fun xs ↦ by
      simp only [MinRank, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    ((((zfDef_isOrd.toIsDef hM).relabel ![1]).and (hdWitAt.and
        (IsDef.all ((IsDef.of_mem 0 2).imp ((hdWitAt.relabel ![1, 0]).not))))).or
      ((hdHasWit.relabel ![0]).not.and (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)))
  have huniqQ : ∀ q : M, q.1 ∈ Q → ∃! α : M, MinRank q α := fun q _ ↦ by
    by_cases hw : HasWit q.1
    · let S : Set Ordinal.{u} := {o : Ordinal.{u} | WitAt q.1 o.toZFSet}
      have hSne : S.Nonempty := by
        obtain ⟨α, a, p, b, hq, hbr, hfp⟩ := hw
        exact ⟨b.1.rank, a, p, b, hq, hbr.symm ▸ hbr, hfp⟩
      let o₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      have ho₀ : WitAt q.1 o₀.toZFSet := WellFounded.min_mem _ S hSne
      have ⟨_, _, b₀, _, hb₀r, _⟩ := ho₀
      have ho₀M : o₀.toZFSet ∈ M := hb₀r ▸ hM.rank_toZFSet_mem b₀.2
      refine ⟨⟨o₀.toZFSet, ho₀M⟩, .inl ⟨ZFSet.isOrdinal_toZFSet o₀, ho₀, fun β hβ hW ↦ ?_⟩,
        fun α hα ↦ Subtype.ext ?_⟩
      · obtain ⟨γ, hγ, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          (show WitAt q.1 γ.toZFSet from hβEq.symm ▸ hW) hγ
      · rcases hα with ⟨hord, hW, hmin⟩ | ⟨hno, _⟩
        · have hαEq := hord.toZFSet_rank_eq
          rcases lt_trichotomy α.1.rank o₀ with hlt | hEq | hgt
          · exact (WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
              (show WitAt q.1 α.1.rank.toZFSet from hαEq.symm ▸ hW) hlt).elim
          · exact hαEq.symm.trans (congrArg Ordinal.toZFSet hEq)
          · exact (hmin ⟨o₀.toZFSet, ho₀M⟩
              (hαEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) ho₀).elim
        · exact (hno hw).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨hw, rfl⟩, fun α hα ↦ Subtype.ext ?_⟩
      rcases hα with ⟨_, hW, _⟩ | ⟨_, hEq⟩
      · exact (hw ⟨α, hW⟩).elim
      · exact hEq
  obtain ⟨A, hAM, hA⟩ := hdMinRank.replacement hM.satisfiesReplacement hQM huniqQ
  have hAord : ∀ z ∈ A, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, hMR⟩ := (hA z).mp hz
    rcases hMR with ⟨ho, _, _⟩ | ⟨_, rfl⟩
    · exact ho
    · exact Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0
  let U : ZFSet.{u} := A.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hAM
  have hUord : U.IsOrdinal := ZFSet.isOrdinal_sUnion hAord
  let δ : Ordinal.{u} := U.rank + 1
  have hδM : δ.toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one, hUord.toZFSet_rank_eq]; exact hrud.insert_mem hUM hUM
  let S : ZFSet.{u} := rankSlice M δ
  let B : ZFSet.{u} := S.prod {one}
  have hBM : B ∈ M := hrud.prod_mem (hM.rankSlice_mem hδM) (hrud.singleton_mem honeM)
  have hBG : ZFSet.nameVal G B ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨B, hBM, rfl⟩
  let φimg : Language.set.BoundedFormula (M.genericExtension G) 1 :=
    (((Term.var (.inr 1)).bdMem (Term.var (.inl ⟨_, hx⟩))) ⊓
      (BoundedFormula.reindex ![1, 0] ψ)).ex
  refine ⟨(ZFSet.nameVal G B).sep (fun z ↦ ∃ hz : z ∈ M.genericExtension G,
      φimg.Realize id ![⟨z, hz⟩]), hcompG.sep_boundedFormula_mem hBG φimg, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]
  have himgIff : ∀ hz : z ∈ M.genericExtension G,
      φimg.Realize id ![⟨z, hz⟩] ↔
        ∃ a : M.genericExtension G, a.1 ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨z, hz⟩] := by
    intro hz
    simp only [φimg, BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, relMap_memSymb, BoundedFormula.realize_reindex,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (ψ.Realize id) ?_)
    funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨_, hzG, hφ⟩; exact ⟨hzG, (himgIff hzG).mp hφ⟩
  · rintro ⟨hzG, a, ha, hψaz⟩
    obtain ⟨aDot, s, _, has, haEq⟩ := ZFSet.mem_nameVal_iff.mp ha
    obtain ⟨bDot, hbDotM, hbEq⟩ := mem_genericExtension_iff.mp hzG
    have haD := ZFSet.left_mem_sUnion_sUnion has
    have haDotM := htr.mem_of_mem hDM haD
    have hψ' : ψ.Realize id (fun i ↦ (⟨ZFSet.nameVal G ((![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩] :
        Fin 2 → M) i).1, mem_genericExtension_iff.mpr
          ⟨_, (![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩] : Fin 2 → M) i |>.2, rfl⟩⟩ :
        M.genericExtension G)) := by
      convert hψaz using 1
      funext i; fin_cases i
      · exact Subtype.ext haEq
      · exact Subtype.ext hbEq
    obtain ⟨p, hpG, hfp⟩ := (hθ ![⟨aDot, haDotM⟩, ⟨bDot, hbDotM⟩]).mp hψ'
    have hp := hG.1 p hpG
    have hpM' := htr.mem_of_mem hpM hp
    let q : M := ⟨ZFSet.pair aDot p, hrud.pair_mem haDotM hpM'⟩
    have hqQ : q.1 ∈ Q := ZFSet.pair_mem_prod.mpr ⟨haD, hp⟩
    obtain ⟨α, hαMR, _⟩ := huniqQ q hqQ
    have hαA : α.1 ∈ A := (hA α.1).mpr ⟨α.2, q, hqQ, hαMR⟩
    have hhasW : HasWit q.1 :=
      ⟨⟨bDot.rank.toZFSet, hM.rank_toZFSet_mem hbDotM⟩, ⟨aDot, haDotM⟩, ⟨p, hpM'⟩,
        ⟨bDot, hbDotM⟩, rfl, rfl, hfp⟩
    rcases hαMR with ⟨_, ⟨a', p', b₀, hqEq, hb₀r, hfp₀⟩, _⟩ | ⟨hno, _⟩
    · obtain ⟨ha'Eq, hp'Eq⟩ := ZFSet.pair_injective hqEq
      have ha'Sub : a' = ⟨aDot, haDotM⟩ := Subtype.ext ha'Eq.symm
      have hp'Sub : p' = ⟨p, hpM'⟩ := Subtype.ext hp'Eq.symm
      rw [ha'Sub, hp'Sub] at hfp₀
      have hψb₀ := (hθ ![⟨aDot, haDotM⟩, b₀]).mpr ⟨p, hpG, hfp₀⟩
      have hψb₀' : ψ.Realize id ![a, ⟨ZFSet.nameVal G b₀.1,
          mem_genericExtension_iff.mpr ⟨b₀.1, b₀.2, rfl⟩⟩] := by
        convert hψb₀ using 1
        funext i; fin_cases i
        · exact Subtype.ext haEq.symm
        · rfl
      have hzb₀ : z = ZFSet.nameVal G b₀.1 :=
        congrArg Subtype.val ((huniq a ha).unique hψaz hψb₀')
      have hb₀lt : b₀.1.rank < δ := by
        have hle : b₀.1.rank ≤ U.rank := by
          rw [← Ordinal.rank_toZFSet b₀.1.rank, hb₀r]
          exact ZFSet.rank_le_iff.mpr fun u hu ↦
            ZFSet.rank_lt_of_mem (ZFSet.mem_sUnion.mpr ⟨α.1, hαA, hu⟩)
        exact hle.trans_lt (lt_add_one U.rank)
      have hb₀S : b₀.1 ∈ S := mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr hb₀lt, b₀.2⟩
      exact ⟨ZFSet.mem_nameVal_iff.mpr ⟨b₀.1, one, hG.2.1,
          ZFSet.pair_mem_prod.mpr ⟨hb₀S, ZFSet.mem_singleton.mpr rfl⟩, hzb₀.symm⟩,
        hzG, (himgIff hzG).mpr ⟨a, ha, hψaz⟩⟩
    · exact (hno hhasW).elim

theorem isZFModel_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFModel :=
  ⟨isTransitiveClass_genericExtension hM G,
   isRudimentaryClosed_genericExtension hM hP hpM hleM honeM hG,
   satisfiesPowerset_genericExtension hM hP hpM hleM honeM hG,
   satisfiesComprehension_genericExtension hM hP hpM hleM honeM hG,
   satisfiesReplacement_genericExtension hM hP hpM hleM honeM hG⟩

end ZFClass

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L349

end ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L30
namespace ZFClass

section BasicModelHelpers

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L135
end BasicModelHelpers

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L258
section WellOrdering

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L773
end WellOrdering

end ZFClass

end

section FiniteConditions

open scoped Ordinal Cardinal

namespace ZFClass

variable {M : ZFClass.{u}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L443

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelCombinatorics.lean#L90

end ZFClass

end FiniteConditions

namespace ZFClass

universe v

open scoped Cardinal Ordinal

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L673

end ZFClass

namespace ZFClass

universe v

variable {C : ZFClass.{v}}

end ZFClass

namespace ZFClass

universe v

theorem zfDef_subset_prod : ZFDef.{v} 3
    (fun _ _ xs => (xs 0).val ⊆ (xs 1).val.prod (xs 2).val) := by
  refine (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.ex (ZFDef.ex
    ((ZFDef.of_mem 1 4).and ((ZFDef.of_mem 0 5).and (zfDef_isPair.relabel ![1, 0, 2]))))))).congr
      fun C hC xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let ht := hC.isTransitiveClass
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.mp (h hz)
    exact ⟨⟨x, ht (xs 1).property hx⟩, ⟨y, ht (xs 2).property hy⟩, hx, hy, he⟩
  · obtain ⟨x, y, hx, hy, he⟩ := h ⟨z, ht (xs 0).property hz⟩ hz
    exact ZFSet.mem_prod.mpr ⟨x.val, hx, y.val, hy, he⟩

end ZFClass

namespace OMA.Mo271154.Ground

open scoped Cardinal
open ZFClass

section SpecializingForcing

variable {C : ZFClass.{0}} (hC : ZFClass.IsZFModel C)

include hC

end SpecializingForcing

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} {V : Type}

end OMA.Mo271154.Internal

open FirstOrder FirstOrder.Language

namespace ZFClass

section Covering

universe v

variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L743

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingPreservation.lean#L183

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingPreservation.lean#L246

end Covering

end ZFClass

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Internal

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} {N : Type} {D : N → N → Prop}

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Ground

namespace ZFClass

universe v

open scoped Ordinal

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDeltaSystem.lean#L602

end ZFClass

namespace ZFClass

universe v

variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ForcingTruth.lean#L53

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/GenericExtension.lean#L647

end ZFClass

open scoped Cardinal

namespace ZFClass

universe v
variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L200

end ZFClass

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {B : ZFSet.{v}} {R : ZFSet.{v} → ZFSet.{v} → Prop}

end ZFClass

open scoped Cardinal Ordinal

open scoped Cardinal Ordinal

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Internal

open scoped Cardinal

namespace OMA.Mo271154.Ground

open FirstOrder OMA.S_mo_271154 ZFClass
open scoped Cardinal

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

end OMA.Mo271154.Ground

namespace ZFClass

open FirstOrder
universe v

variable {C : ZFClass.{v}} {P L one : ZFSet.{v}}

/-- Semantic forcing for a predicate evaluated in the generic extension. -/
def ForcesInModel (C : ZFClass.{v}) (P L one p : ZFSet.{v}) {n : ℕ}
    (F : ZFClass.{v} → (Fin n → ZFSet.{v}) → Prop) (τ : Fin n → ZFSet.{v}) : Prop :=
  ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G → p ∈ G → F (C.genericExtension G) (ZFSet.nameVal G ∘ τ)

section ForcesInModel

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : ZFClass.{v} → (Fin n → ZFSet.{v}) → Prop}

include hC hc hP hPC hLC hone

private theorem forcesInModel_spec
    {φ : Language.set.BoundedFormula Empty n}
    (hφ : ∀ W : ZFClass.{v}, W.IsZFModel → ∀ xs : Fin n → W,
      F W (Subtype.val ∘ xs) ↔ φ.Realize Empty.elim xs)
    {p : ZFSet.{v}} (hp : p ∈ P) (τ : Fin n → C) :
    C.ForcesInModel P L one p F (Subtype.val ∘ τ) ↔ Forces C P L one p φ τ := by
  have htruth {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G) :
      F (C.genericExtension G) (ZFSet.nameVal G ∘ Subtype.val ∘ τ) ↔ ∃ q ∈ G, Forces C P L one q φ τ := by
    exact (hφ _ (isZFModel_genericExtension hC hP hPC hLC hone hG)
      (fun i => ⟨_, ⟨(τ i).val, (τ i).property, rfl⟩⟩ : Fin n → C.genericExtension G)).trans
      (forces_iff_realize_genericExtension hC hP hPC hLC hone hG φ τ)
  refine ⟨fun h => Forces.of_dense hP hp fun q hq hqp => ?_, fun h G hG hpG => ?_⟩
  · obtain ⟨G, hqG, hG⟩ := exists_isGenericFilter_of_countable hc hP hq
    obtain ⟨r, hrG, hr⟩ := (htruth hG).mp (h G hG (hG.2.2.1 q hqG p hp hqp))
    obtain ⟨s, hsG, hsq, hsr⟩ := hG.2.2.2.1 q hqG r hrG
    exact ⟨s, hG.1 s hsG, hsq, hr.mono hP (hG.1 s hsG) hsr⟩
  · exact (htruth hG).mpr ⟨p, hpG, h⟩

end ForcesInModel

section ForcesIn

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : (Fin n → ZFSet.{v}) → Prop}

include hC hc hP hPC hLC hone

end ForcesIn

end ZFClass

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {P L one A Q K R S : ZFSet.{v}}

end ZFClass

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Internal

namespace ZFClass.TwoStepPresentation

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/TwoStep/ChainCondition.lean#L95

end ZFClass.TwoStepPresentation

namespace ZFSet

universe v

@[simp] theorem nameVal_empty (G : Set ZFSet.{v}) : nameVal G ∅ = ∅ := by
  ext z
  rw [mem_nameVal_iff]
  simp

end ZFSet

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {P L Q K one : ZFSet.{v}} {f : ZFSet.{v} → ZFSet.{v}}

end ZFClass

namespace ZFClass

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L742
theorem zfDef_isZFForcingPoset : ZFDef.{v} 3
    (fun _ _ xs => ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val (xs 2).val) := by
  refine ((ZFDef.of_mem 2 0).and ((zfDef_subset_prod.relabel ![1, 0, 0]).and
    ((ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_pairMem.relabel ![0, 0, 2]))).and
      ((ZFDef.all (ZFDef.all (ZFDef.all ((ZFDef.of_mem 2 3).imp ((ZFDef.of_mem 1 3).imp
        ((ZFDef.of_mem 0 3).imp ((zfDef_pairMem.relabel ![2, 1, 4]).imp
          ((zfDef_pairMem.relabel ![1, 0, 4]).imp (zfDef_pairMem.relabel ![2, 0, 4]))))))))).and
        (ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_pairMem.relabel ![0, 3, 2]))))))).congr fun C hC xs => ?_
  simp only [ZFSet.IsZFForcingPoset, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let asSub (p : ZFSet.{v}) (hp : p ∈ (xs 0).val) : C := ⟨p, hC.isTransitiveClass (xs 0).property hp⟩
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h p hp => h p.val hp, fun h p hp => h (asSub p hp) hp⟩
  · exact ⟨fun h p q r hp hq hr => h p.val hp q.val hq r.val hr,
      fun h p hp q hq r hr => h (asSub p hp) (asSub q hq) (asSub r hr) hp hq hr⟩
  · exact ⟨fun h p hp => h p.val hp, fun h p hp => h (asSub p hp) hp⟩

/-- The forcing predicate is definable with the forcing carrier, order, and top as variables. -/
theorem isDef_forcesInModel_varying {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {n : ℕ} {F : ZFClass.{v} → (Fin n → ZFSet.{v}) → Prop}
    (hF : ZFDef.{v} n (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 4) (fun xs =>
      ZFSet.IsZFForcingPoset (xs 1).val (xs 2).val (xs 3).val ∧ (xs 0).val ∈ (xs 1).val ∧
      C.ForcesInModel (xs 1).val (xs 2).val (xs 3).val (xs 0).val F
        (fun i => (xs i.succ.succ.succ.succ).val)) := by
  obtain ⟨φ, hφ⟩ := hF
  refine IsDef.congr (fun xs => ?_) (((zfDef_isZFForcingPoset.toIsDef hC).relabel ![1, 2, 3]).and
    ((IsDef.of_mem 0 1).and ((zfDef_forces n φ).toIsDef hC)))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact and_congr_right fun hp => and_congr_right fun hmem =>
    forcesInModel_spec hC hc hp (xs 1).property (xs 2).property (xs 3).property hφ hmem _

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem leaf_nameVal {v : Set ZFSet.{0} → ZFSet.{0} → ZFSet.{0}}
    (hv : ∀ G τ y, y ∈ v G τ ↔ ∃ σ, ∃ p ∈ G, ZFSet.pair σ p ∈ τ ∧ v G σ = y) : v = ZFSet.nameVal := by
  funext G τ
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{0}))).induction with
  | h τ ih =>
    ext y
    rw [hv, ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨σ, p, hp, hσ, rfl⟩
      exact ⟨σ, p, hp, hσ, (ih σ (ZFSet.rank_lt_of_pair_mem hσ)).symm⟩
    · rintro ⟨σ, p, hp, hσ, rfl⟩
      exact ⟨σ, p, hp, hσ, ih σ (ZFSet.rank_lt_of_pair_mem hσ)⟩

private theorem leafH3 : OMA.R_mo_271154_R1_H2_R1_H2_R1.H3 := by
  intro Z hZdef C v Q Γ hC hc hQ hΓ hv n F φ hφ
  have hZ' : ∀ C, Z C ↔ ZFClass.IsZFModel C := hZdef
  have hvn := leaf_nameVal hv
  subst hvn
  have hQ' : ∀ P L o, Q P L o ↔ ZFSet.IsZFForcingPoset P L o := hQ
  have hΓ' : ∀ P L o G, Γ P L o G ↔ ZFClass.IsGenericFilter C P L o G := hΓ
  have hF : ZFClass.ZFDef n (fun W _ xs => F W (Subtype.val ∘ xs)) :=
    ⟨φ, fun W hW xs => hφ W ((hZ' W).mpr hW) xs⟩
  obtain ⟨ψ, hψ⟩ := ZFClass.isDef_forcesInModel_varying ((hZ' C).mp hC) hc hF
  refine ⟨ψ, fun xs => ?_⟩
  have h := hψ xs
  constructor
  · intro h'
    exact h.mp ⟨(hQ' _ _ _).mp h'.1, h'.2.1,
      fun G hG hp => h'.2.2 G ((hΓ' _ _ _ G).mpr hG) hp⟩
  · intro h'
    have h'' := h.mpr h'
    exact ⟨(hQ' _ _ _).mpr h''.1, h''.2.1,
      fun G hG hp => h''.2.2 G ((hΓ' _ _ _ G).mp hG) hp⟩

end OMA.Mo271154.Ground

/-- Step `H3` of the reduction `mo-271154.R1.H2.R1.H2.R1`. -/
theorem OMA.solution : OMA.R_mo_271154_R1_H2_R1_H2_R1.H3 :=
  OMA.Mo271154.Ground.leafH3
