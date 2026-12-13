import OMAReductions.R_mo_271154_R1_H2_R1

/-!
# The iteration stage of mo-271154: forcing over a countable transitive model

`H1`: a countable transitive model of ZFC containing a given countable transitive set, and the
specialization poset of a family of nodes is ccc inside such a model. `H2`: a generic extension of a
transitive ZF model is a ZF model, with the truth lemma and the definability of forcing for a fixed
poset. `H3`: definability of forcing with the poset as a variable. `H4`: nice names for subsets and
countable covers of new functions under ccc. The proof of `main` is the finite-support iteration.
-/

namespace OMA.R_mo_271154_R1_H2_R1_H2_R1

open OMA.S_mo_271154 FirstOrder

def H1 : Prop :=
  (∀ s : Set ZFSet.{0}, s.Countable → (∀ x ∈ s, ∀ y ∈ x, y ∈ s) → ∃ (M : Type) (E : M → M → Prop) (t :
  M → ZFSet.{0}), Countable M ∧ ModelsZFC E ∧ Function.Injective t ∧ (∀ a b, t a ∈ t b ↔ E a b) ∧ (∀ a
  z, z ∈ t a → ∃ b, t b = z) ∧ s ⊆ Set.range t ∧ ∀ b ∈ Set.range t, ZFSet.omega ⊆ b → ∃ g ∈ Set.range
  t, ZFSet.IsFunc (b.prod b) b g ∧ ∀ a₁ ∈ (b.prod b), ∀ a₂ ∈ (b.prod b), ∀ b, ZFSet.pair a₁ b ∈ g →
  ZFSet.pair a₂ b ∈ g → a₁ = a₂) ∧ (∀ (M : Type) (E : M → M → Prop) (k : M → ZFSet.{0}),
  Function.Injective k → (∀ a b, k a ∈ k b ↔ E a b) → (∀ a z, z ∈ k a → ∃ b, k b = z) → ModelsZFC E →
  ∀ w r t : M, IsOmega E w → (∃ f ∈ Set.range k, ZFSet.IsFunc (ZFSet.omega.prod ZFSet.omega)
  ZFSet.omega f ∧ ∀ a₁ ∈ (ZFSet.omega.prod ZFSet.omega), ∀ a₂ ∈ (ZFSet.omega.prod ZFSet.omega), ∀ b,
  ZFSet.pair a₁ b ∈ f → ZFSet.pair a₂ b ∈ f → a₁ = a₂) → IsStrictTotalOrder (Members E w) (OnMembers E
  w r) → (∀ y, E y t → SubsetOf E y w ∧ (∀ u, SubsetOf E u y → (∃ x, E x u) → ∃ x, E x u ∧ ∀ z, E z u
  → ¬ Relates E r z x) ∧ ∃ b, E b w ∧ ∀ x, E x y → Relates E r x b) → ∀ P L : ZFSet.{0}, (∀ p, p ∈ P ↔
  (p ⊆ (k t).prod ZFSet.omega ∧ p.card < Cardinal.aleph0 ∧ (∀ x i j, ZFSet.pair x i ∈ p → ZFSet.pair x
  j ∈ p → i = j) ∧ ∀ x y i, (x ⊆ y ∧ ∀ u ∈ x, ∀ v ∈ y, ZFSet.pair v u ∈ k r → v ∈ x) → ZFSet.pair x i
  ∈ p → ZFSet.pair y i ∈ p → x = y)) → (∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) → ∀ U ∈
  Set.range k, U ⊆ P → (∀ p ∈ U, ∀ q ∈ U, p ≠ q → ¬ ∃ s ∈ P, ZFSet.pair s p ∈ L ∧ ZFSet.pair s q ∈ L)
  → ∃ g ∈ Set.range k, ZFSet.IsFunc U ZFSet.omega g ∧ ∀ a₁ ∈ U, ∀ a₂ ∈ U, ∀ b, ZFSet.pair a₁ b ∈ g →
  ZFSet.pair a₂ b ∈ g → a₁ = a₂)

def H2 : Prop :=
  letI I : ∀ W : Set ZFSet.{0}, setLanguage.Structure W := fun W => ⟨fun f _ => Empty.elim f, fun r => SetRelation.casesOn (motive := fun
  n _ => (Fin n → W) → Prop) r fun v => (v 0).1 ∈ (v 1).1⟩; ∀ Z : Set ZFSet.{0} → Prop, (∀ C, Z C ↔ (∀ x ∈ C, ∀ y ∈ x, y ∈ C) ∧ (∅ ∈ C ∧
  ZFSet.omega ∈ C ∧ (∀ x y, x ∈ C → y ∈ C → ({x, y} : ZFSet.{0}) ∈ C) ∧ (∀ x ∈ C, x.sUnion ∈ C) ∧ (∀ x y, x ∈ C → y ∈ C → x \ y ∈ C) ∧ ∀
  x y, x ∈ C → y ∈ C → x.prod y ∈ C) ∧ (∀ x ∈ C, x.powerset.sep (· ∈ C) ∈ C) ∧ (∀ x ∈ C, ∀ φ : setLanguage.Formula (C ⊕ Fin 1), x.sep
  (fun z ↦ ∃ h : z ∈ C, φ.Realize (Sum.elim id ![⟨z, h⟩])) ∈ C) ∧ ∀ x ∈ C, ∀ ψ : setLanguage.Formula (C ⊕ Fin 2), (∀ a : C, a.1 ∈ x → ∃!
  b : C, ψ.Realize (Sum.elim id ![a, b])) → ∃ y ∈ C, ∀ z, z ∈ y ↔ ∃ h : z ∈ C, ∃ a : C, a.1 ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, h⟩])) →
  ∀ (C : Set ZFSet.{0}) (P L o : ZFSet.{0}) (v : Set ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) (Γ : Set ZFSet.{0} → Prop), Z C → P ∈ C → L ∈ C →
  o ∈ C → (o ∈ P ∧ L ⊆ P.prod P ∧ (∀ p ∈ P, p.pair p ∈ L) ∧ (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.pair q ∈ L → q.pair r ∈ L → p.pair r ∈ L) ∧ ∀ p
  ∈ P, p.pair o ∈ L) → (∀ G, Γ G ↔ (∀ p ∈ G, p ∈ P) ∧ o ∈ G ∧ (∀ p ∈ G, ∀ q ∈ P, p.pair q ∈ L → q ∈ G) ∧ (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G,
  r.pair p ∈ L ∧ r.pair q ∈ L) ∧ ∀ D ∈ C, D ⊆ P → (∀ p ∈ P, ∃ d ∈ D, d.pair p ∈ L) → ∃ d ∈ G, d ∈ D) → (∀ G τ y, y ∈ v G τ ↔ ∃ σ, ∃ p ∈
  G, σ.pair p ∈ τ ∧ v G σ = y) → (∀ G, Γ G → Z {y | ∃ τ ∈ C, v G τ = y}) ∧ (C.Countable → ∀ (n : ℕ) (F : Set ZFSet.{0} → (Fin n →
  ZFSet.{0}) → Prop) (φ : setLanguage.BoundedFormula Empty n), (∀ W, Z W → ∀ xs : Fin n → W, F W (Subtype.val ∘ xs) ↔ φ.Realize
  Empty.elim xs) → (∀ G, Γ G → ∀ τ : Fin n → C, F {y | ∃ τ ∈ C, v G τ = y} (v G ∘ Subtype.val ∘ τ) → ∃ p ∈ G, ∀ G, Γ G → p ∈ G → F {y | ∃
  τ ∈ C, v G τ = y} (v G ∘ Subtype.val ∘ τ)) ∧ ∃ ψ : setLanguage.BoundedFormula C (n + 1), ∀ xs : Fin (n + 1) → C, ((xs 0).1 ∈ P ∧ ∀ G, Γ
  G → (xs 0).1 ∈ G → F {y | ∃ τ ∈ C, v G τ = y} (v G ∘ fun i => (xs i.succ).1)) ↔ ψ.Realize id xs)

def H3 : Prop :=
  letI I : ∀ W : Set ZFSet.{0}, setLanguage.Structure W := fun W => ⟨fun f _ => Empty.elim f, fun r =>
  SetRelation.casesOn (motive := fun n _ => (Fin n → W) → Prop) r fun v => (v 0).1 ∈ (v 1).1⟩; ∀ Z :
  Set ZFSet.{0} → Prop, (∀ C, Z C ↔ (∀ x ∈ C, ∀ y ∈ x, y ∈ C) ∧ (∅ ∈ C ∧ ZFSet.omega ∈ C ∧ (∀ x y, x ∈
  C → y ∈ C → ({x, y} : ZFSet.{0}) ∈ C) ∧ (∀ x ∈ C, x.sUnion ∈ C) ∧ (∀ x y, x ∈ C → y ∈ C → x \ y ∈ C)
  ∧ ∀ x y, x ∈ C → y ∈ C → x.prod y ∈ C) ∧ (∀ x ∈ C, x.powerset.sep (· ∈ C) ∈ C) ∧ (∀ x ∈ C, ∀ φ :
  setLanguage.Formula (C ⊕ Fin 1), x.sep (fun z ↦ ∃ h : z ∈ C, φ.Realize (Sum.elim id ![⟨z, h⟩])) ∈ C)
  ∧ ∀ x ∈ C, ∀ ψ : setLanguage.Formula (C ⊕ Fin 2), (∀ a : C, a.1 ∈ x → ∃! b : C, ψ.Realize (Sum.elim
  id ![a, b])) → ∃ y ∈ C, ∀ z, z ∈ y ↔ ∃ h : z ∈ C, ∃ a : C, a.1 ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z,
  h⟩])) → ∀ (C : Set ZFSet.{0}) (v : Set ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) (Q : ZFSet.{0} → ZFSet.{0}
  → ZFSet.{0} → Prop) (Γ : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Set ZFSet.{0} → Prop), Z C →
  C.Countable → (∀ P L o, Q P L o ↔ o ∈ P ∧ L ⊆ P.prod P ∧ (∀ p ∈ P, p.pair p ∈ L) ∧ (∀ p ∈ P, ∀ q ∈
  P, ∀ r ∈ P, p.pair q ∈ L → q.pair r ∈ L → p.pair r ∈ L) ∧ ∀ p ∈ P, p.pair o ∈ L) → (∀ P L o G, Γ P L
  o G ↔ (∀ p ∈ G, p ∈ P) ∧ o ∈ G ∧ (∀ p ∈ G, ∀ q ∈ P, p.pair q ∈ L → q ∈ G) ∧ (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈
  G, r.pair p ∈ L ∧ r.pair q ∈ L) ∧ ∀ D ∈ C, D ⊆ P → (∀ p ∈ P, ∃ d ∈ D, d.pair p ∈ L) → ∃ d ∈ G, d ∈
  D) → (∀ G τ y, y ∈ v G τ ↔ ∃ σ, ∃ p ∈ G, σ.pair p ∈ τ ∧ v G σ = y) → ∀ (n : ℕ) (F : Set ZFSet.{0} →
  (Fin n → ZFSet.{0}) → Prop) (φ : setLanguage.BoundedFormula Empty n), (∀ W, Z W → ∀ xs : Fin n → W,
  F W (Subtype.val ∘ xs) ↔ φ.Realize Empty.elim xs) → ∃ ψ : setLanguage.BoundedFormula C (n + 4), ∀ xs
  : Fin (n + 4) → C, (Q (xs 1).1 (xs 2).1 (xs 3).1 ∧ (xs 0).1 ∈ (xs 1).1 ∧ ∀ G, Γ (xs 1).1 (xs 2).1
  (xs 3).1 G → (xs 0).1 ∈ G → F {y | ∃ τ ∈ C, v G τ = y} (v G ∘ fun i => (xs
  i.succ.succ.succ.succ).1)) ↔ ψ.Realize id xs

def H4 : Prop :=
  ∀ (M : Type) (E : M → M → Prop) (k : M → ZFSet.{0}) (C : Set ZFSet.{0}), C = Set.range k →
  Function.Injective k → (∀ a b, k a ∈ k b ↔ E a b) → (∀ a z, z ∈ k a → ∃ b, k b = z) → ModelsZFC E →
  ∀ (P L o : ZFSet.{0}) (v : Set ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) (Γ : Set ZFSet.{0} → Prop) (J :
  ZFSet.{0} → ZFSet.{0} → Prop), P ∈ C → L ∈ C → o ∈ C → (o ∈ P ∧ L ⊆ P.prod P ∧ (∀ p ∈ P, p.pair p ∈
  L) ∧ (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.pair q ∈ L → q.pair r ∈ L → p.pair r ∈ L) ∧ ∀ p ∈ P, p.pair o ∈
  L) → (∀ G, Γ G ↔ (∀ p ∈ G, p ∈ P) ∧ o ∈ G ∧ (∀ p ∈ G, ∀ q ∈ P, p.pair q ∈ L → q ∈ G) ∧ (∀ p ∈ G, ∀ q
  ∈ G, ∃ r ∈ G, r.pair p ∈ L ∧ r.pair q ∈ L) ∧ ∀ D ∈ C, D ⊆ P → (∀ p ∈ P, ∃ d ∈ D, d.pair p ∈ L) → ∃ d
  ∈ G, d ∈ D) → (∀ G τ y, y ∈ v G τ ↔ ∃ σ, ∃ p ∈ G, σ.pair p ∈ τ ∧ v G σ = y) → (∀ x g, J x g ↔ g ∈ C
  ∧ ZFSet.IsFunc x ZFSet.omega g ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, ZFSet.pair a₁ b ∈ g → ZFSet.pair a₂ b ∈ g
  → a₁ = a₂) → (∀ X ∈ C, ∀ τ ∈ C, ∃ R ∈ C, R ⊆ X.prod P ∧ (∀ x ∈ X, ∀ p q, x.pair p ∈ R → x.pair q ∈ R
  → p ≠ q → ¬ ∃ r ∈ P, r.pair p ∈ L ∧ r.pair q ∈ L) ∧ ∀ G, Γ G → ∀ x ∈ X, x ∈ v G τ ↔ ∃ p ∈ G, x.pair
  p ∈ R) ∧ (Countable M → (∀ U ∈ C, U ⊆ P → (∀ p ∈ U, ∀ q ∈ U, p ≠ q → ¬ ∃ r ∈ P, r.pair p ∈ L ∧
  r.pair q ∈ L) → ∃ g, J U g) → ∀ A ∈ C, ∀ B ∈ C, ∀ τ ∈ C, ∀ G, Γ G → ZFSet.IsFunc A B (v G τ) → ∃ F ∈
  C, v G τ ⊆ F ∧ F ⊆ A.prod B ∧ ∀ a ∈ A, ∃ g, J (B.sep fun b => a.pair b ∈ F) g)

end OMA.R_mo_271154_R1_H2_R1_H2_R1

namespace OMA.Mo271154

open OMA.S_mo_271154

namespace Internal

open FirstOrder

variable {M : Type} {E : M → M → Prop} {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean
-- The formula combinators below adapt its variable and parameter treatment.
private def value (v : V → M) : M ⊕ V → M := Sum.elim id v

private def FO (E : M → M → Prop) (P : (V → M) → Prop) : Prop :=
  letI := interpretation E
  ∃ φ : setLanguage.Formula (M ⊕ V), ∀ v, φ.Realize (value v) ↔ P v

private theorem FO.definable {P : (V → M) → Prop} (h : FO E P) :
    letI := interpretation E
    (Set.univ : Set M).Definable setLanguage {v | P v} := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := h
  apply Set.definable_iff_exists_formula_sum.mpr
  let i : (M ⊕ V) → ((Set.univ : Set M) ⊕ V) :=
    Sum.map (fun x => ⟨x, Set.mem_univ x⟩) id
  refine ⟨φ.relabel i, ?_⟩
  ext v
  change P v ↔ (φ.relabel i).Realize (Sum.elim Subtype.val v)
  rw [Language.Formula.realize_relabel]
  have he : Sum.elim Subtype.val v ∘ i = value v := by
    funext k
    cases k <;> rfl
  rw [he]
  exact (hφ v).symm

private theorem FO.congr {P Q : (V → M) → Prop} (h : FO E P) (hPQ : ∀ v, P v ↔ Q v) :
    FO E Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (hPQ v)⟩

private theorem FO.and {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ∧ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊓ ψ, fun v => by simp [hφ, hψ]⟩

private theorem FO.or {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ∨ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊔ ψ, fun v => by simp [hφ, hψ]⟩

private theorem FO.imp {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v → Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by simp [hφ, hψ]⟩

private theorem FO.iff {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ↔ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.iff ψ, fun v => by simp [hφ, hψ]⟩

private theorem FO.not {P : (V → M) → Prop} (hP : FO E P) : FO E (fun v => ¬ P v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.not, fun v => by simp [hφ]⟩

private def bindIndex (i : M ⊕ (V ⊕ Unit)) : (M ⊕ V) ⊕ Unit :=
  match i with
  | .inl m => .inl (.inl m)
  | .inr (.inl v) => .inl (.inr v)
  | .inr (.inr k) => .inr k

private theorem bindIndex_value (v : V → M) (u : Unit → M) :
    Sum.elim (value v) u ∘ bindIndex = value (Sum.elim v u) := by
  funext i
  rcases i with a | (b | k) <;> rfl

private theorem FO.exists₁ {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
    FO E (fun v => ∃ x : M, P (Sum.elim v (fun _ : Unit => x))) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨(φ.relabel bindIndex).iExs Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iExs]
  simp only [Language.Formula.realize_relabel, bindIndex_value, hφ]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u (), ?_⟩
    have he : (fun _ : Unit => u ()) = u := by funext i; cases i; rfl
    rwa [he]
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

private theorem FO.forall₁ {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
    FO E (fun v => ∀ x : M, P (Sum.elim v (fun _ : Unit => x))) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨(φ.relabel bindIndex).iAlls Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  simp only [Language.Formula.realize_relabel, bindIndex_value, hφ]
  constructor
  · exact fun h x => h (fun _ => x)
  · intro h u
    have he : (fun _ : Unit => u ()) = u := by funext i; cases i; rfl
    rw [← he]
    exact h (u ())

private theorem FO.subst {W : Type} {P : (V → M) → Prop} (hP : FO E P) (f : V → M ⊕ W) :
    FO E (fun v => P (value v ∘ f)) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨φ.relabel (Sum.elim Sum.inl f), fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  have he : value v ∘ Sum.elim Sum.inl f = value (value v ∘ f) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hφ _

private theorem FO.eval₂ {P : M → M → Prop} (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (x y : M ⊕ V) : FO E (fun v => P (value v x) (value v y)) :=
  (hP.subst (fun i => if i = 0 then x else y)).congr (fun v => by simp)

private theorem fo_mem (x y : M ⊕ V) : FO E (fun v => E (value v x) (value v y)) := by
  let := interpretation E
  let r : setLanguage.Relations 2 := SetRelation.mem
  exact ⟨r.formula₂ (.var x) (.var y), fun _ => Iff.rfl⟩

private theorem fo_eq (x y : M ⊕ V) : FO E (fun v => value v x = value v y) := by
  let := interpretation E
  exact ⟨(Language.Term.var x).equal (Language.Term.var y), fun v => by simp⟩

private def older (x : M ⊕ V) : M ⊕ (V ⊕ Unit) := Sum.map id Sum.inl x
private def fresh : M ⊕ (V ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_older (v : V → M) (m : M) (x : M ⊕ V) :
    value (Sum.elim v (fun _ : Unit => m)) (older x) = value v x := by
  cases x <;> rfl

@[simp] private theorem value_fresh (v : V → M) (m : M) :
    value (Sum.elim v (fun _ : Unit => m)) fresh = m := rfl

@[simp] private theorem value_param (v : V → M) (m : M) : value v (Sum.inl m) = m := rfl
@[simp] private theorem value_var (v : V → M) (i : V) : value v (Sum.inr i) = v i := rfl

private theorem fo_pair (p x y : M ⊕ V) :
    FO E (fun v => PairOf E (value v p) (value v x) (value v y)) := by
  exact ((fo_mem fresh (older p)).iff
    ((fo_eq fresh (older x)).or (fo_eq fresh (older y)))).forall₁.congr
      (fun v => by simp [PairOf])

private theorem fo_orderedPair (p x y : M ⊕ V) :
    FO E (fun v => OrderedPairOf E (value v p) (value v x) (value v y)) := by
  let s : M ⊕ (V ⊕ Unit) := fresh
  let t : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_pair (E := E) (older s) (older (older x)) (older (older x))).and
    ((fo_pair t (older (older x)) (older (older y))).and
      (fo_pair (older (older p)) (older s) t))
  exact h.exists₁.exists₁.congr (fun v => by simp [OrderedPairOf, s, t])

private theorem fo_relates (r x y : M ⊕ V) :
    FO E (fun v => Relates E (value v r) (value v x) (value v y)) := by
  exact ((fo_mem fresh (older r)).and (fo_orderedPair fresh (older x) (older y))).exists₁.congr
    (fun v => by simp [Relates])

private theorem pairOf_unique (hZ : ModelsZFC E) {p q x y : M}
    (hp : PairOf E p x y) (hq : PairOf E q x y) : p = q :=
  hZ.extensionality p q fun z => (hp z).trans (hq z).symm

private theorem orderedPair_existsUnique (hZ : ModelsZFC E) (x y : M) :
    ∃! p, OrderedPairOf E p x y := by
  obtain ⟨s, hs⟩ := hZ.pairing x x
  obtain ⟨t, ht⟩ := hZ.pairing x y
  obtain ⟨p, hp⟩ := hZ.pairing s t
  refine ⟨p, ⟨s, t, hs, ht, hp⟩, ?_⟩
  rintro p' ⟨s', t', hs', ht', hp'⟩
  obtain rfl := pairOf_unique hZ hs' hs
  obtain rfl := pairOf_unique hZ ht' ht
  exact pairOf_unique hZ hp' hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean
private theorem orderedPair_components {p x y x' y' : M}
    (h : OrderedPairOf E p x y) (h' : OrderedPairOf E p x' y') :
    x = x' ∧ y = y' := by
  have left_iff {a b z : M} (hab : OrderedPairOf E p a b) :
      (∀ q, E q p → E z q) ↔ z = a := by
    obtain ⟨s, t, hs, ht, hp⟩ := hab
    constructor
    · intro hz
      exact ((hs z).mp (hz s ((hp s).mpr (Or.inl rfl)))).elim id id
    · rintro rfl q hq
      rcases (hp q).mp hq with rfl | rfl
      · exact (hs _).mpr (Or.inl rfl)
      · exact (ht _).mpr (Or.inl rfl)
  have union_iff {a b z : M} (hab : OrderedPairOf E p a b) :
      (∃ q, E q p ∧ E z q) ↔ z = a ∨ z = b := by
    obtain ⟨s, t, hs, ht, hp⟩ := hab
    constructor
    · rintro ⟨q, hq, hz⟩
      rcases (hp q).mp hq with rfl | rfl
      · exact Or.inl (((hs z).mp hz).elim id id)
      · exact (ht z).mp hz
    · intro hz
      exact ⟨t, (hp t).mpr (Or.inr rfl), (ht z).mpr hz⟩
  have hxx' := (left_iff (z := x) h').mp ((left_iff h).mpr rfl)
  subst x'
  rcases (union_iff (z := y) h').mp ((union_iff h).mpr (Or.inr rfl)) with hyx | hyy'
  · rcases (union_iff (z := y') h).mp ((union_iff h').mpr (Or.inr rfl)) with hyx' | hy'y
    · exact ⟨rfl, hyx.trans hyx'.symm⟩
    · exact ⟨rfl, hy'y.symm⟩
  · exact ⟨rfl, hyy'⟩

private theorem separate (hZ : ModelsZFC E) {P : M → Prop}
    (hP : FO E (fun v : Fin 1 → M => P (v 0))) (a : M) :
    ∃ s, ∀ x, E x s ↔ E x a ∧ P x :=
  hZ.separationAndReplacement.1 {x | P x} hP.definable a

private theorem fo_subset (x y : M ⊕ V) :
    FO E (fun v => SubsetOf E (value v x) (value v y)) :=
  ((fo_mem fresh (older x)).imp (fo_mem fresh (older y))).forall₁.congr
    (fun v => by simp [SubsetOf])

private theorem fo_transitive (x : M ⊕ V) : FO E (fun v => TransitiveSet E (value v x)) :=
  ((fo_mem fresh (older x)).imp (fo_subset fresh (older x))).forall₁.congr
    (fun v => by simp [TransitiveSet])

private theorem omega_induction (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    {P : M → Prop} (hP : FO E (fun v : Fin 1 → M => P (v 0)))
    (hzero : ∀ z, (∀ x, ¬ E x z) → P z)
    (hsucc : ∀ x y, E x w → P x → (∀ z, E z y ↔ E z x ∨ z = x) → P y) :
    ∀ x, E x w → P x := by
  obtain ⟨s, hs⟩ := separate hZ hP w
  have hsInd : InductiveSet E s := by
    constructor
    · obtain ⟨z, hz, hz'⟩ := hw.1.1
      exact ⟨z, (hs z).mpr ⟨hz, hzero z hz'⟩, hz'⟩
    · intro x hx
      obtain ⟨hxw, hPx⟩ := (hs x).mp hx
      obtain ⟨y, hy, hy'⟩ := hw.1.2 x hxw
      exact ⟨y, (hs y).mpr ⟨hy, hsucc x y hxw hPx hy'⟩, hy'⟩
  exact fun x hx => ((hs x).mp (hw.2 s hsInd x hx)).2

private theorem omega_isOrdinal (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) : IsOrdinal E w := by
  have hP : ∀ x, E x w → SubsetOf E x w ∧ TransitiveSet E x := by
    refine omega_induction hZ hw
      ((fo_subset (Sum.inr (0 : Fin 1)) (Sum.inl w)).and
        (fo_transitive (Sum.inr 0))) ?_ ?_
    · intro z hz
      exact ⟨fun x hx => (hz x hx).elim, fun x hx => (hz x hx).elim⟩
    · intro x y hx hPx hy
      constructor
      · intro z hz
        rcases (hy z).mp hz with h | rfl
        · exact hPx.1 z h
        · exact hx
      · intro z hz z' hz'
        apply (hy z').mpr
        left
        rcases (hy z).mp hz with h | rfl
        · exact hPx.2 z h z' hz'
        · exact hz'
  exact ⟨fun x hx => (hP x hx).1, fun x hx => (hP x hx).2⟩

private theorem ordinal_members_trichotomy (hZ : ModelsZFC E) {w : M} (hw : IsOrdinal E w) :
    ∀ x y, E x w → E y w → x = y ∨ E x y ∨ E y x := by
  classical
  let P (x : M) : Prop := ∀ y, E y w → x = y ∨ E x y ∨ E y x
  have hP : FO E (fun v : Fin 1 → M => P (v 0)) := by
    let x : M ⊕ (Fin 1 ⊕ Unit) := older (Sum.inr 0)
    exact ((fo_mem fresh (Sum.inl w)).imp
      ((fo_eq x fresh).or ((fo_mem x fresh).or (fo_mem fresh x)))).forall₁.congr
        (fun v => by simp [P, x])
  have hstep (x : M) (hx : E x w) (hbelow : ∀ z, E z x → P z) : P x := by
    intro y hy
    by_cases hyx : E y x
    · exact Or.inr (Or.inr hyx)
    have hsub : SubsetOf E x y := by
      intro z hz
      rcases hbelow z hz y hy with he | hzy | hyz
      · exact (hyx (he ▸ hz)).elim
      · exact hzy
      · exact (hyx (hw.2 x hx z hz y hyz)).elim
    by_cases he : x = y
    · exact Or.inl he
    have hdiff : ∃ z, E z y ∧ ¬ E z x := by
      by_contra! h
      exact he (hZ.extensionality x y fun z => ⟨hsub z, h z⟩)
    obtain ⟨s, hs⟩ := separate hZ (P := fun z => ¬ E z x)
      ((fo_mem (Sum.inr (0 : Fin 1)) (Sum.inl x)).not) y
    obtain ⟨z, hz, hmin⟩ := hZ.foundation s (hdiff.imp fun z hz => (hs z).mpr hz)
    obtain ⟨hzy, hzx⟩ := (hs z).mp hz
    have hzsub : SubsetOf E z x := by
      intro u hu
      by_contra hux
      exact hmin u hu ((hs u).mpr ⟨hw.2 y hy z hzy u hu, hux⟩)
    have hxsub : SubsetOf E x z := by
      intro u hu
      rcases hbelow u hu z (hw.1 y hy z hzy) with he' | huz | hzu
      · exact (hzx (he' ▸ hu)).elim
      · exact huz
      · exact (hzx (hw.2 x hx u hu z hzu)).elim
    have hxz : x = z := hZ.extensionality x z fun u => ⟨hxsub u, hzsub u⟩
    exact Or.inr (Or.inl (hxz.symm ▸ hzy))
  have hall (x : M) (hx : E x w) : P x := by
    by_contra hPx
    obtain ⟨s, hs⟩ := separate hZ (P := fun z => ¬ P z) hP.not w
    obtain ⟨u, hu, hmin⟩ := hZ.foundation s ⟨x, (hs x).mpr ⟨hx, hPx⟩⟩
    obtain ⟨huw, hPu⟩ := (hs u).mp hu
    apply hPu (hstep u huw ?_)
    intro z hz
    by_contra hPz
    exact hmin z hz ((hs z).mpr ⟨hw.1 u huw z hz, hPz⟩)
  exact fun x y hx hy => hall x hx y hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean
private theorem definable_relation_graph (hZ : ModelsZFC E) (a b : M) {P : M → M → Prop}
    (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1))) :
    ∃ g, RelationOn E g a b ∧ ∀ x y, Relates E g x y ↔ E x a ∧ E y b ∧ P x y := by
  obtain ⟨ab, hab⟩ := hZ.pairing a b
  obtain ⟨u, hu⟩ := hZ.unionSet ab
  obtain ⟨A, hA⟩ := hZ.powerSet u
  obtain ⟨B, hB⟩ := hZ.powerSet A
  let Q (p : M) : Prop := ∃ x y, E x a ∧ E y b ∧ P x y ∧ OrderedPairOf E p x y
  have hQ : FO E (fun v : Fin 1 → M => Q (v 0)) := by
    let p : M ⊕ Fin 1 := Sum.inr 0
    let x : M ⊕ (Fin 1 ⊕ Unit) := fresh
    let y : M ⊕ ((Fin 1 ⊕ Unit) ⊕ Unit) := fresh
    exact ((fo_mem (older x) (Sum.inl a)).and ((fo_mem y (Sum.inl b)).and
      ((hP.eval₂ (older x) y).and (fo_orderedPair (older (older p)) (older x) y)))).exists₁.exists₁.congr
        (fun v => by simp [Q, p, x, y])
  obtain ⟨g, hg⟩ := separate hZ (P := Q) hQ B
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, x, y, hx, hy, _, hpair⟩ := (hg p).mp hp
    exact ⟨x, y, hx, hy, hpair⟩
  · intro x y
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨_, x', y', hx', hy', hPxy, hpair'⟩ := (hg p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_components hpair' hpair
      exact ⟨hx', hy', hPxy⟩
    · rintro ⟨hx, hy, hxy⟩
      obtain ⟨p, ⟨s, t, hs, ht, hp⟩, _⟩ := orderedPair_existsUnique hZ x y
      have hxu : E x u := (hu x).mpr ⟨a, (hab a).mpr (Or.inl rfl), hx⟩
      have hyu : E y u := (hu y).mpr ⟨b, (hab b).mpr (Or.inr rfl), hy⟩
      have hsA : E s A := (hA s).mpr fun z hz => ((hs z).mp hz).elim
        (fun h => h.symm ▸ hxu) (fun h => h.symm ▸ hxu)
      have htA : E t A := (hA t).mpr fun z hz => ((ht z).mp hz).elim
        (fun h => h.symm ▸ hxu) (fun h => h.symm ▸ hyu)
      have hpB : E p B := (hB p).mpr fun z hz => ((hp z).mp hz).elim
        (fun h => h.symm ▸ hsA) (fun h => h.symm ▸ htA)
      have hPair : OrderedPairOf E p x y := ⟨s, t, hs, ht, hp⟩
      exact ⟨p, (hg p).mpr ⟨hpB, x, y, hx, hy, hxy, hPair⟩, hPair⟩

private theorem definable_function_graph (hZ : ModelsZFC E) {a b : M} {P : M → M → Prop}
    (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (hfun : ∀ x, E x a → ∃! y, E y b ∧ P x y) :
    ∃ g, FunctionFrom E g a b ∧ ∀ x y, Relates E g x y ↔ E x a ∧ E y b ∧ P x y := by
  obtain ⟨g, hg, hgraph⟩ := definable_relation_graph hZ a b hP
  refine ⟨g, ⟨hg, ?_⟩, hgraph⟩
  intro x hx
  obtain ⟨y, ⟨hy, hxy⟩, huniq⟩ := hfun x hx
  refine ⟨y, ⟨hy, (hgraph x y).mpr ⟨hx, hy, hxy⟩⟩, fun z hz => ?_⟩
  exact huniq z ⟨hz.1, ((hgraph x z).mp hz.2).2.2⟩

private def LexLess (w x y : M) : Prop :=
  ∃ n, E n w ∧ ¬ E n x ∧ E n y ∧ ∀ j, E j n → (E j x ↔ E j y)

private theorem mem_asymm (hZ : ModelsZFC E) {x y : M} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨p, hp⟩ := hZ.pairing x y
  have hx := (hp x).mpr (Or.inl rfl)
  have hy := (hp y).mpr (Or.inr rfl)
  obtain ⟨m, hm, hmin⟩ := hZ.foundation p ⟨x, hx⟩
  rcases (hp m).mp hm with rfl | rfl
  · exact hmin y hyx hy
  · exact hmin x hxy hx

private def PrefixAgrees (n x y : M) : Prop := ∀ j, E j n → (E j x ↔ E j y)

private def PrefixMaximum (w c n : M) : Prop :=
  E n w ∧ E n c ∧ ∀ j, E j c → ¬ E n j

private def IsSuccessor (n s : M) : Prop := ∀ j, E j s ↔ E j n ∨ j = n

private theorem fo_successor (n s : M ⊕ V) :
    FO E (fun v => IsSuccessor (E := E) (value v n) (value v s)) :=
  ((fo_mem fresh (older s)).iff
    ((fo_mem fresh (older n)).or (fo_eq fresh (older n)))).forall₁.congr
      (fun v => by simp [IsSuccessor])

private theorem fo_relationOn (g a b : M ⊕ V) :
    FO E (fun v => RelationOn E (value v g) (value v a) (value v b)) := by
  let p : M ⊕ (V ⊕ Unit) := fresh
  let x : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let y : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_mem (E := E) (older x) (older (older (older a)))).and
    ((fo_mem y (older (older (older b)))).and (fo_orderedPair (older (older p)) (older x) y))
  exact ((fo_mem p (older g)).imp h.exists₁.exists₁).forall₁.congr
    (fun v => by simp [RelationOn, p, x, y])

private theorem fo_functionFrom (g a b : M ⊕ V) :
    FO E (fun v => FunctionFrom E (value v g) (value v a) (value v b)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let y : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let z : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  have huniq := ((fo_mem (E := E) z (older (older (older b)))).and
    (fo_relates (older (older (older g))) (older (older x)) z)).imp (fo_eq z (older y))
  have hval := (fo_mem (E := E) y (older (older b))).and
    ((fo_relates (older (older g)) (older x) y).and huniq.forall₁)
  exact ((fo_relationOn g a b).and
    ((fo_mem x (older a)).imp hval.exists₁).forall₁).congr
      (fun v => by simp [FunctionFrom, ExistsUnique, x, y, z, and_assoc])

private theorem relates_mem {r a b x y : M} (hr : RelationOn E r a b) (h : Relates E r x y) :
    E x a ∧ E y b := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨u, v, hu, hv, huv⟩ := hr p hp
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp' huv
  exact ⟨hu, hv⟩

private theorem functionFrom_relates {f a b x y : M} (hf : FunctionFrom E f a b)
    (h : Relates E f x y) : E x a ∧ E y b :=
  relates_mem hf.1 h

private theorem functionFrom_value_unique {f a b x y z : M} (hf : FunctionFrom E f a b)
    (hy : Relates E f x y) (hz : Relates E f x z) : y = z :=
  (hf.2 x (functionFrom_relates hf hy).1).unique
    ⟨(functionFrom_relates hf hy).2, hy⟩ ⟨(functionFrom_relates hf hz).2, hz⟩

private theorem exists_adjoin (hZ : ModelsZFC E) (a x : M) :
    ∃ b, ∀ z, E z b ↔ E z a ∨ z = x := by
  obtain ⟨s, hs⟩ := hZ.pairing x x
  obtain ⟨p, hp⟩ := hZ.pairing a s
  obtain ⟨b, hb⟩ := hZ.unionSet p
  refine ⟨b, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨q, hq, hzq⟩ := (hb z).mp hz
    rcases (hp q).mp hq with rfl | rfl
    · exact Or.inl hzq
    · exact Or.inr (((hs z).mp hzq).elim id id)
  · rintro (hz | rfl)
    · exact (hb z).mpr ⟨a, (hp a).mpr (Or.inl rfl), hz⟩
    · exact (hb _).mpr ⟨s, (hp s).mpr (Or.inr rfl), (hs _).mpr (Or.inl rfl)⟩

private theorem IsSuccessor.unique (hZ : ModelsZFC E) {n s t : M}
    (hs : IsSuccessor (E := E) n s) (ht : IsSuccessor (E := E) n t) : s = t :=
  hZ.extensionality s t (fun j => (hs j).trans (ht j).symm)

private theorem mem_irrefl (hZ : ModelsZFC E) (x : M) : ¬ E x x :=
  fun hx => mem_asymm hZ hx hx

private theorem exists_product (hZ : ModelsZFC E) (a b : M) :
    ∃ c, ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ OrderedPairOf E p x y := by
  have htrue : FO E (fun _ : Fin 2 → M => True) :=
    (fo_eq (E := E) (Sum.inl a) (Sum.inl a)).congr (fun _ => by simp)
  obtain ⟨c, hc, hgraph⟩ := definable_relation_graph hZ a b
    (P := fun _ _ => True) htrue
  refine ⟨c, fun p => ⟨hc p, ?_⟩⟩
  rintro ⟨x, y, hx, hy, hp⟩
  obtain ⟨q, hq, hpq⟩ := (hgraph x y).mpr ⟨hx, hy, trivial⟩
  exact ((orderedPair_existsUnique hZ x y).unique hpq hp) ▸ hq

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L364
private theorem definable_choice_function (hZ : ModelsZFC E) {a b : M} {P : M → M → Prop}
    (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (htotal : ∀ x, E x a → ∃ y, E y b ∧ P x y) :
    ∃ f, FunctionFrom E f a b ∧ ∀ x y, Relates E f x y → P x y := by
  let Fiber (x s : M) := ∀ z, E z s ↔ E z b ∧ P x z
  have hFiber : FO E (fun v : Fin 2 → M => Fiber (v 0) (v 1)) :=
    ((fo_mem fresh (older (Sum.inr 1))).iff ((fo_mem fresh (Sum.inl b)).and
      (hP.eval₂ (older (Sum.inr 0)) fresh))).forall₁.congr (fun v => by simp [Fiber])
  have hex (x : M) : ∃! s, Fiber x s := by
    obtain ⟨s, hs⟩ := separate hZ (P := P x) (hP.eval₂ (Sum.inl x) (Sum.inr 0)) b
    exact ⟨s, hs, fun t ht => hZ.extensionality t s (fun z => (ht z).trans (hs z).symm)⟩
  obtain ⟨d, hd⟩ := hZ.separationAndReplacement.2 {p : M × M | Fiber p.1 p.2}
    hFiber.definable a (fun x _ => hex x)
  obtain ⟨u, g, _, hg, hchoice⟩ := hZ.choice d (fun s hs => by
    obtain ⟨x, hx, hxs⟩ := (hd s).mp hs
    obtain ⟨y, hy, hxy⟩ := htotal x hx
    exact ⟨y, (hxs y).mpr ⟨hy, hxy⟩⟩)
  let Select (x y : M) := ∃ s, Fiber x s ∧ Relates E g s y
  have hSelect : FO E (fun v : Fin 2 → M => Select (v 0) (v 1)) :=
    ((hFiber.eval₂ (older (Sum.inr 0)) fresh).and
      (fo_relates (Sum.inl g) fresh (older (Sum.inr 1)))).exists₁.congr
        (fun v => by simp [Select])
  have hfun (x : M) (hx : E x a) : ∃! y, E y b ∧ Select x y := by
    obtain ⟨s, hs, _⟩ := hex x
    obtain ⟨y, ⟨_, hsy⟩, _⟩ := hg.2 s ((hd s).mpr ⟨x, hx, hs⟩)
    refine ⟨y, ⟨((hs y).mp (hchoice s y hsy)).1, s, hs, hsy⟩, ?_⟩
    rintro y' ⟨_, t, ht, hty⟩
    obtain rfl := (hex x).unique ht hs
    exact functionFrom_value_unique hg hty hsy
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hSelect hfun
  refine ⟨f, hf, fun x y hxy => ?_⟩
  obtain ⟨_, _, s, hs, hsy⟩ := (hgraph x y).mp hxy
  exact ((hs y).mp (hchoice s y hsy)).2

private def InternalWellOrdered (r s : M) : Prop :=
  ∀ u, SubsetOf E u s → (∃ x, E x u) →
    ∃ x, E x u ∧ ∀ y, E y u → ¬ Relates E r y x

private def StrictBound (q r s b : M) : Prop :=
  E b q ∧ ∀ x, E x s → Relates E r x b

private def InternalNode (q r s : M) : Prop :=
  SubsetOf E s q ∧ InternalWellOrdered (E := E) r s ∧
    ∃ b, StrictBound (E := E) q r s b

private theorem successor_inj (hZ : ModelsZFC E) {w n m s : M} (hw : IsOrdinal E w)
    (hn : E n w) (hm : E m w) (hs : IsSuccessor (E := E) n s)
    (ht : IsSuccessor (E := E) m s) : n = m := by
  rcases ordinal_members_trichotomy hZ hw n m hn hm with h | hnm | hmn
  · exact h
  · rcases (hs m).mp ((ht m).mpr (Or.inr rfl)) with hmn | h
    · exact (mem_asymm hZ hnm hmn).elim
    · exact (mem_irrefl hZ _ (h ▸ hnm)).elim
  · rcases (ht n).mp ((hs n).mpr (Or.inr rfl)) with hnm | h
    · exact (mem_asymm hZ hnm hmn).elim
    · exact (mem_irrefl hZ _ (h ▸ hmn)).elim

private theorem injects_of_subset (hZ : ModelsZFC E) {a b c : M}
    (hab : SubsetOf E a b) (hbc : Injects E b c) : Injects E a c := by
  obtain ⟨g, hg, hinj⟩ := hbc
  have hdef : FO E (fun v : Fin 2 → M => Relates E g (v 0) (v 1)) :=
    fo_relates (Sum.inl g) (Sum.inr 0) (Sum.inr 1)
  obtain ⟨f, hf, hf'⟩ := definable_function_graph hZ hdef
    (fun x hx => hg.2 x (hab x hx))
  exact ⟨f, hf, fun x y z hx hy => hinj x y z ((hf' _ _).mp hx).2.2 ((hf' _ _).mp hy).2.2⟩

private theorem injects_trans (hZ : ModelsZFC E) {a b c : M}
    (hab : Injects E a b) (hbc : Injects E b c) : Injects E a c := by
  obtain ⟨f, hf, hf'⟩ := hab
  obtain ⟨g, hg, hg'⟩ := hbc
  let R (x z : M) := ∃ y, Relates E f x y ∧ Relates E g y z
  have hdef : FO E (fun v : Fin 2 → M => R (v 0) (v 1)) :=
    ((fo_relates (Sum.inl f) (older (Sum.inr 0)) fresh).and
      (fo_relates (Sum.inl g) fresh (older (Sum.inr 1)))).exists₁.congr
        (fun v => by simp [R])
  obtain ⟨p, hp, hgraph⟩ := definable_function_graph hZ hdef (fun x hx => by
    obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hf.2 x hx
    obtain ⟨z, ⟨hz, hyz⟩, _⟩ := hg.2 y hy
    refine ⟨z, ⟨hz, y, hxy, hyz⟩, ?_⟩
    rintro z' ⟨_, y', hxy', hy'z'⟩
    obtain rfl := functionFrom_value_unique hf hxy' hxy
    exact functionFrom_value_unique hg hy'z' hyz)
  refine ⟨p, hp, fun x y z hx hy => ?_⟩
  obtain ⟨v, hxv, hvz⟩ := ((hgraph _ _).mp hx).2.2
  obtain ⟨u, hyu, huz⟩ := ((hgraph _ _).mp hy).2.2
  obtain rfl := hg' v u z hvz huz
  exact hf' x y v hxv hyu

private theorem injects_adjoin_omega (hZ : ModelsZFC E) {w a z b : M} (hw : IsOmega E w)
    (h : Injects E a w) (hb : ∀ x, E x b ↔ E x a ∨ x = z) : Injects E b w := by
  classical
  obtain ⟨f, hf, hinj⟩ := h
  obtain ⟨zero, hz, hz'⟩ := hw.1.1
  let R (x n : M) := (x = z ∧ n = zero) ∨
    (x ≠ z ∧ ∃ m, Relates E f x m ∧ IsSuccessor (E := E) m n)
  have hR : FO E (fun v : Fin 2 → M => R (v 0) (v 1)) := by
    let x : M ⊕ Fin 2 := Sum.inr 0
    let n : M ⊕ Fin 2 := Sum.inr 1
    have h' := ((fo_relates (E := E) (Sum.inl f) (older x) fresh).and
      (fo_successor fresh (older n))).exists₁
    exact (((fo_eq x (Sum.inl z)).and (fo_eq n (Sum.inl zero))).or
      ((fo_eq x (Sum.inl z)).not.and h')).congr (fun v => by simp [R, x, n])
  have hnonzero {m n : M} (hs : IsSuccessor (E := E) m n) : n ≠ zero := by
    intro he
    exact hz' m (he ▸ (hs m).mpr (Or.inr rfl))
  have hfun (x : M) (hx : E x b) : ∃! n, E n w ∧ R x n := by
    by_cases h : x = z
    · refine ⟨zero, ⟨hz, Or.inl ⟨h, rfl⟩⟩, ?_⟩
      rintro n ⟨_, ⟨_, hn⟩ | ⟨hn, _⟩⟩
      · exact hn
      · exact (hn h).elim
    · obtain ⟨m, ⟨hm, hxm⟩, _⟩ := hf.2 x (((hb x).mp hx).resolve_right h)
      obtain ⟨n, hn, hs⟩ := hw.1.2 m hm
      refine ⟨n, ⟨hn, Or.inr ⟨h, m, hxm, hs⟩⟩, ?_⟩
      rintro n' ⟨_, ⟨he, _⟩ | ⟨_, m', hxm', hs'⟩⟩
      · exact (h he).elim
      · obtain rfl := functionFrom_value_unique hf hxm' hxm
        exact IsSuccessor.unique hZ hs' hs
  obtain ⟨g, hg, hgraph⟩ := definable_function_graph hZ hR hfun
  refine ⟨g, hg, fun x y n hx hy => ?_⟩
  rcases ((hgraph _ _).mp hx).2.2 with ⟨hxz, hn⟩ | ⟨_, m, hxm, hmn⟩ <;>
    rcases ((hgraph _ _).mp hy).2.2 with ⟨hyz, hn'⟩ | ⟨_, m', hym', hm'n⟩
  · exact hxz.trans hyz.symm
  · exact (hnonzero hm'n hn).elim
  · exact (hnonzero hmn hn').elim
  · have he := successor_inj hZ (omega_isOrdinal hZ hw)
      (functionFrom_relates hf hxm).2 (functionFrom_relates hf hym').2 hmn hm'n
    exact hinj x y m hxm (he.symm ▸ hym')

private theorem injects_refl (hZ : ModelsZFC E) (w : M) : Injects E w w := by
  have hR : FO E (fun v : Fin 2 → M => v 0 = v 1) := fo_eq (Sum.inr 0) (Sum.inr 1)
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hR (fun x hx =>
    ⟨x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩)
  exact ⟨f, hf, fun x y z hx hy => (((hgraph x z).mp hx).2.2).trans (((hgraph y z).mp hy).2.2).symm⟩

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean

private theorem fo_empty (x : M ⊕ V) :
    FO E (fun v => ∀ y, ¬ E y (value v x)) :=
  ((fo_mem fresh (older x)).not).forall₁.congr (fun v => by simp)

private theorem fo_inductiveSet (a : M ⊕ V) :
    FO E (fun v => InductiveSet E (value v a)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let hzero := ((fo_mem (E := E) x (older a)).and (fo_empty x)).exists₁
  let hsucc := ((fo_mem (E := E) fresh (older (older a))).and
    (fo_successor (older x) fresh)).exists₁
  exact (hzero.and ((fo_mem x (older a)).imp hsucc).forall₁).congr
    (fun v => by simp [InductiveSet, IsSuccessor, x])

private theorem exists_omega (hZ : ModelsZFC E) : ∃ w, IsOmega E w := by
  obtain ⟨a, ha⟩ := hZ.infinity
  let P (x : M) := ∀ b, InductiveSet E b → E x b
  have hP : FO E (fun v : Fin 1 → M => P (v 0)) :=
    ((fo_inductiveSet fresh).imp (fo_mem (older (Sum.inr 0)) fresh)).forall₁.congr
      (fun v => by simp [P])
  obtain ⟨w, hw⟩ := separate hZ hP a
  refine ⟨w, ⟨?_, ?_⟩, fun b hb x hx => ((hw x).mp hx).2 b hb⟩
  · obtain ⟨z, hz, hz'⟩ := ha.1
    refine ⟨z, (hw z).mpr ⟨hz, fun b hb => ?_⟩, hz'⟩
    obtain ⟨e, he, he'⟩ := hb.1
    have h : e = z := hZ.extensionality e z fun x =>
      ⟨fun hx => (he' x hx).elim, fun hx => (hz' x hx).elim⟩
    exact h ▸ he
  · intro x hx
    obtain ⟨hxa, hall⟩ := (hw x).mp hx
    obtain ⟨s, hs, hs'⟩ := ha.2 x hxa
    refine ⟨s, (hw s).mpr ⟨hs, fun b hb => ?_⟩, hs'⟩
    obtain ⟨t, ht, ht'⟩ := hb.2 x (hall b hb)
    exact (IsSuccessor.unique hZ ht' hs') ▸ ht

end Internal

namespace Ground

open FirstOrder

universe u

private abbrev membershipStructure {A : Type u} (D : A → A → Prop) : setLanguage.Structure A where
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
private noncomputable def collapse (hw : WellFounded E) : M → ZFSet.{0} :=
  hw.fix (fun a prev => ZFSet.range (fun b : {b // E b a} => prev b.val b.property))

private theorem mem_collapse (hw : WellFounded E) (a : M) (z : ZFSet.{0}) :
    z ∈ collapse hw a ↔ ∃ b, E b a ∧ collapse hw b = z := by
  have heq : collapse hw a = ZFSet.range (fun b : {b // E b a} => collapse hw b.val) :=
    hw.fix_eq _ a
  rw [heq, ZFSet.mem_range]
  exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.property, hb⟩, fun ⟨b, hb, hz⟩ => ⟨⟨b, hb⟩, hz⟩⟩

private theorem collapse_injective (hw : WellFounded E) (hZ : ModelsZFC E) :
    Function.Injective (collapse hw) := by
  intro a
  induction a using hw.induction with
  | h a ih =>
    intro b hab
    apply hZ.extensionality
    intro x
    constructor
    · intro hx
      have hxb : collapse hw x ∈ collapse hw b :=
        hab ▸ (mem_collapse hw a _).mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := (mem_collapse hw b _).mp hxb
      exact (ih x hx he.symm).symm ▸ hy
    · intro hx
      have hxa : collapse hw x ∈ collapse hw a :=
        hab.symm ▸ (mem_collapse hw b _).mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := (mem_collapse hw a _).mp hxa
      exact ih y hy he ▸ hy

/-- A membership-preserving representation of the model by a transitive collection of sets. -/
private structure TransitiveRepresentation {M : Type} (E : M → M → Prop) where
  toSet : M → ZFSet.{0}
  injective : Function.Injective toSet
  mem_iff : ∀ {a b}, toSet a ∈ toSet b ↔ E a b
  transitive : ∀ {a z}, z ∈ toSet a → ∃ b, toSet b = z

namespace TransitiveRepresentation

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

private theorem subset_iff {a b : M} : j.toSet a ⊆ j.toSet b ↔ SubsetOf E a b := by
  constructor
  · intro h x hx
    exact j.mem_iff.mp (h (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.mem_iff.mpr (h x (j.mem_iff.mp hz))

private theorem transitiveSet_iff {a : M} : (j.toSet a).IsTransitive ↔ TransitiveSet E a := by
  constructor
  · intro h x hx
    exact j.subset_iff.mp (h _ (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.subset_iff.mpr (h x (j.mem_iff.mp hz))

private theorem ordinal_iff {a : M} : (j.toSet a).IsOrdinal ↔ IsOrdinal E a := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  refine and_congr j.transitiveSet_iff ⟨?_, ?_⟩
  · intro h x hx
    exact j.transitiveSet_iff.mp (h _ (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.transitiveSet_iff.mpr (h x (j.mem_iff.mp hz))

private theorem pairOf_iff {p x y : M} : PairOf E p x y ↔ j.toSet p = {j.toSet x, j.toSet y} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      obtain ⟨a, rfl⟩ := j.transitive hz
      exact ((h a).mp (j.mem_iff.mp hz)).imp (congrArg j.toSet) (congrArg j.toSet)
    · rintro (rfl | rfl)
      · exact j.mem_iff.mpr ((h x).mpr (Or.inl rfl))
      · exact j.mem_iff.mpr ((h y).mpr (Or.inr rfl))
  · intro h z
    rw [← j.mem_iff, h, ZFSet.mem_pair]
    exact or_congr j.injective.eq_iff j.injective.eq_iff

private theorem orderedPairOf_iff {p x y : M} :
    OrderedPairOf E p x y ↔ j.toSet p = ZFSet.pair (j.toSet x) (j.toSet y) := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    rw [j.pairOf_iff.mp hp, j.pairOf_iff.mp hs, j.pairOf_iff.mp ht, ZFSet.pair_eq_singleton,
      ZFSet.pair]
  · intro h
    obtain ⟨s, hs⟩ := j.transitive (show ({j.toSet x} : ZFSet.{0}) ∈ j.toSet p by
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inl rfl)
    obtain ⟨t, ht⟩ := j.transitive (show ({j.toSet x, j.toSet y} : ZFSet.{0}) ∈ j.toSet p by
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inr rfl)
    exact ⟨s, t, j.pairOf_iff.mpr (hs.trans (ZFSet.pair_eq_singleton _).symm),
      j.pairOf_iff.mpr ht, j.pairOf_iff.mpr (by rw [h, hs, ht, ZFSet.pair])⟩

private theorem relates_iff {r x y : M} :
    Relates E r x y ↔ ZFSet.pair (j.toSet x) (j.toSet y) ∈ j.toSet r := by
  constructor
  · rintro ⟨p, hp, hop⟩
    rw [← j.orderedPairOf_iff.mp hop]
    exact j.mem_iff.mpr hp
  · intro h
    obtain ⟨p, hp⟩ := j.transitive h
    exact ⟨p, j.mem_iff.mp (hp.symm ▸ h), j.orderedPairOf_iff.mpr hp⟩

private theorem relationOn_iff {r a b : M} :
    RelationOn E r a b ↔ j.toSet r ⊆ (j.toSet a).prod (j.toSet b) := by
  constructor
  · intro h z hz
    obtain ⟨p, rfl⟩ := j.transitive hz
    obtain ⟨x, y, hx, hy, hp⟩ := h p (j.mem_iff.mp hz)
    exact ZFSet.mem_prod.mpr ⟨j.toSet x, j.mem_iff.mpr hx, j.toSet y, j.mem_iff.mpr hy,
      j.orderedPairOf_iff.mp hp⟩
  · intro h p hp
    obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.mp (h (j.mem_iff.mpr hp))
    obtain ⟨x', rfl⟩ := j.transitive hx
    obtain ⟨y', rfl⟩ := j.transitive hy
    exact ⟨x', y', j.mem_iff.mp hx, j.mem_iff.mp hy, j.orderedPairOf_iff.mpr he⟩

private theorem product_eq (hZ : ModelsZFC E) {a b p : M}
    (hp : ∀ z, E z p ↔ ∃ x y, E x a ∧ E y b ∧ OrderedPairOf E z x y) :
    j.toSet p = (j.toSet a).prod (j.toSet b) := by
  ext z
  rw [ZFSet.mem_prod]
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := j.transitive hz
    obtain ⟨x, y, hx, hy, he⟩ := (hp z).mp (j.mem_iff.mp hz)
    exact ⟨j.toSet x, j.mem_iff.mpr hx, j.toSet y, j.mem_iff.mpr hy, j.orderedPairOf_iff.mp he⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := j.transitive hx
    obtain ⟨y, rfl⟩ := j.transitive hy
    obtain ⟨z, hz, _⟩ := Internal.orderedPair_existsUnique hZ x y
    have he := j.orderedPairOf_iff.mp hz
    exact he ▸ j.mem_iff.mpr ((hp z).mpr ⟨x, y, j.mem_iff.mp hx, j.mem_iff.mp hy, hz⟩)

private theorem sep_eq {a b : M} {P : ZFSet.{0} → Prop}
    (h : ∀ x, E x a ↔ E x b ∧ P (j.toSet x)) : j.toSet a = (j.toSet b).sep P := by
  ext z
  rw [ZFSet.mem_sep]
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact (h x).mp (j.mem_iff.mp hz) |>.imp j.mem_iff.mpr id
  · rintro ⟨hz, hp⟩
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.mem_iff.mpr ((h x).mpr ⟨j.mem_iff.mp hz, hp⟩)

private theorem functionFrom_iff {f a b : M} :
    FunctionFrom E f a b ↔ ZFSet.IsFunc (j.toSet a) (j.toSet b) (j.toSet f) := by
  constructor
  · rintro ⟨hrel, hfun⟩
    refine ⟨j.relationOn_iff.mp hrel, fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := j.transitive hx
    obtain ⟨v, hv, huniq⟩ := hfun u (j.mem_iff.mp hx)
    refine ⟨j.toSet v, j.relates_iff.mp hv.2, fun y hy => ?_⟩
    have hyb := (ZFSet.pair_mem_prod.mp (j.relationOn_iff.mp hrel hy)).2
    obtain ⟨k, rfl⟩ := j.transitive hyb
    exact congrArg j.toSet (huniq k ⟨j.mem_iff.mp hyb, j.relates_iff.mpr hy⟩)
  · rintro ⟨hrel, hfun⟩
    refine ⟨j.relationOn_iff.mpr hrel, fun x hx => ?_⟩
    obtain ⟨y, hy, huniq⟩ := hfun _ (j.mem_iff.mpr hx)
    have hyb := (ZFSet.pair_mem_prod.mp (hrel hy)).2
    obtain ⟨v, rfl⟩ := j.transitive hyb
    exact ⟨v, ⟨j.mem_iff.mp hyb, j.relates_iff.mpr hy⟩,
      fun k hk => j.injective (huniq _ (j.relates_iff.mp hk.2))⟩

private theorem powerSetOf_iff {p a : M} :
    PowerSetOf E p a ↔ j.toSet p = (j.toSet a).powerset.sep (· ∈ Set.range j.toSet) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := j.transitive hz
      exact ⟨j.subset_iff.mpr ((h x).mp (j.mem_iff.mp hz)), ⟨x, rfl⟩⟩
    · rintro ⟨hz, x, rfl⟩
      exact j.mem_iff.mpr ((h x).mpr (j.subset_iff.mp hz))
  · intro h x
    rw [← j.mem_iff, h, ZFSet.mem_sep, ZFSet.mem_powerset, j.subset_iff]
    exact and_iff_left ⟨x, rfl⟩

private theorem injects_iff {a b : M} :
    Injects E a b ↔ ∃ g ∈ Set.range j.toSet,
      ZFSet.IsFunc (j.toSet a) (j.toSet b) g ∧
        ∀ x ∈ j.toSet a, ∀ y ∈ j.toSet a, ∀ z,
          ZFSet.pair x z ∈ g → ZFSet.pair y z ∈ g → x = y := by
  constructor
  · rintro ⟨g, hg, hi⟩
    refine ⟨j.toSet g, ⟨g, rfl⟩, j.functionFrom_iff.mp hg, ?_⟩
    intro x hx y hy z hxz hyz
    have hz : z ∈ j.toSet b := (ZFSet.pair_mem_prod.mp ((j.functionFrom_iff.mp hg).1 hxz)).2
    obtain ⟨x', rfl⟩ := j.transitive hx
    obtain ⟨y', rfl⟩ := j.transitive hy
    obtain ⟨z', rfl⟩ := j.transitive hz
    exact congrArg j.toSet (hi x' y' z' (j.relates_iff.mpr hxz) (j.relates_iff.mpr hyz))
  · rintro ⟨_, ⟨g, rfl⟩, hg, hi⟩
    refine ⟨g, j.functionFrom_iff.mpr hg, fun x y z hx hy => ?_⟩
    have hx' := j.relates_iff.mp hx
    have hy' := j.relates_iff.mp hy
    exact j.injective (hi _ (ZFSet.pair_mem_prod.mp (hg.1 hx')).1 _
      (ZFSet.pair_mem_prod.mp (hg.1 hy')).1 _ hx' hy')

private theorem empty_iff {a : M} : j.toSet a = ∅ ↔ ∀ x, ¬ E x a := by
  constructor
  · intro h x hx
    exact ZFSet.notMem_empty (j.toSet x) (h ▸ j.mem_iff.mpr hx)
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := j.transitive hz
      exact (h x (j.mem_iff.mp hz)).elim
    · intro hz
      exact (ZFSet.notMem_empty z hz).elim

private theorem adjoin_eq {a x b : M} (h : ∀ z, E z b ↔ E z a ∨ z = x) :
    j.toSet b = insert (j.toSet x) (j.toSet a) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := j.transitive hz
    rcases (h y).mp (j.mem_iff.mp hz) with hya | rfl
    · exact Or.inr (j.mem_iff.mpr hya)
    · exact Or.inl rfl
  · rintro (rfl | hz)
    · exact j.mem_iff.mpr ((h x).mpr (Or.inr rfl))
    · obtain ⟨y, rfl⟩ := j.transitive hz
      exact j.mem_iff.mpr ((h y).mpr (Or.inl (j.mem_iff.mp hz)))

private theorem unionOf_iff {u a : M} : UnionOf E u a ↔ j.toSet u = ZFSet.sUnion (j.toSet a) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := j.transitive hz
      obtain ⟨y, hy, hx⟩ := (h x).mp (j.mem_iff.mp hz)
      exact ⟨j.toSet y, j.mem_iff.mpr hy, j.mem_iff.mpr hx⟩
    · rintro ⟨y, hy, hz⟩
      obtain ⟨a', rfl⟩ := j.transitive hy
      obtain ⟨z', rfl⟩ := j.transitive hz
      exact j.mem_iff.mpr ((h z').mpr ⟨a', j.mem_iff.mp hy, j.mem_iff.mp hz⟩)
  · intro h z
    rw [← j.mem_iff, h, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨x, hx, hz⟩
      obtain ⟨x', rfl⟩ := j.transitive hx
      exact ⟨x', j.mem_iff.mp hx, j.mem_iff.mp hz⟩
    · rintro ⟨x, hx, hz⟩
      exact ⟨j.toSet x, j.mem_iff.mpr hx, j.mem_iff.mpr hz⟩

private theorem omega_cases (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) :
    ∀ x, E x w → (∀ z, ¬ E z x) ∨ ∃ n, E n w ∧ Internal.IsSuccessor (E := E) n x := by
  let x : M ⊕ Fin 1 := Sum.inr 0
  have hf := (Internal.fo_mem (E := E) Internal.fresh (Sum.inl w)).and
    (Internal.fo_successor Internal.fresh (Internal.older x))
  refine Internal.omega_induction hZ hw ((Internal.fo_empty x).or
    (hf.exists₁.congr (fun v => by simp [x]))) ?_ ?_
  · exact fun _ h => Or.inl h
  · exact fun n _ hn _ h => Or.inr ⟨n, hn, h⟩

private theorem mem_omega_exists_nat {x : ZFSet.{0}} (hx : x ∈ ZFSet.omega) :
    ∃ n : ℕ, ZFSet.mk (PSet.ofNat n) = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨⟨n⟩, hn⟩ := ZFSet.mk_mem_iff.mp hx
    exact ⟨n, (ZFSet.sound hn).symm⟩

/-- A transitive representation sends the model's natural numbers to the actual von Neumann ω. -/
private theorem omega_eq (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) : j.toSet w = ZFSet.omega := by
  have hzero : (∅ : ZFSet.{0}) ∈ j.toSet w := by
    obtain ⟨n, hn, hn'⟩ := hw.1.1
    rw [← j.empty_iff.mpr hn']
    exact j.mem_iff.mpr hn
  have hsucc {z : ZFSet.{0}} (hz : z ∈ j.toSet w) : insert z z ∈ j.toSet w := by
    obtain ⟨x, rfl⟩ := j.transitive hz
    obtain ⟨y, hy, hy'⟩ := hw.1.2 x (j.mem_iff.mp hz)
    rw [← j.adjoin_eq hy']
    exact j.mem_iff.mpr hy
  have hNat (n : ℕ) : ZFSet.mk (PSet.ofNat n) ∈ j.toSet w := by
    induction n with
    | zero => exact hzero
    | succ n ih => exact hsucc ih
  have hm (x : M) : E x w → j.toSet x ∈ ZFSet.omega := by
    have hwf : WellFounded E :=
      Subrelation.wf (fun {_ _} hab => j.mem_iff.mpr hab) (InvImage.wf j.toSet ZFSet.mem_wf)
    induction x using hwf.induction with
    | h x ih =>
      intro hx
      rcases omega_cases hZ hw x hx with h | ⟨n, hn, hs⟩
      · rw [j.empty_iff.mpr h]
        exact ZFSet.omega_zero
      · rw [j.adjoin_eq hs]
        exact ZFSet.omega_succ (ih n ((hs n).mpr (Or.inr rfl)) hn)
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact hm x (j.mem_iff.mp hz)
  · intro hz
    obtain ⟨n, rfl⟩ := mem_omega_exists_nat hz
    exact hNat n

private theorem wellFounded (j : TransitiveRepresentation E) : WellFounded E :=
  Subrelation.wf (fun {_ _} h => j.mem_iff.mpr h) (InvImage.wf j.toSet ZFSet.mem_wf)

private theorem internalWellOrdered_iff {r s : M} :
    Internal.InternalWellOrdered (E := E) r s ↔
      ∀ a ∈ Set.range j.toSet, a ⊆ j.toSet s → (∃ x, x ∈ a) →
        ∃ x ∈ a, ∀ y ∈ a, ZFSet.pair y x ∉ j.toSet r := by
  constructor
  · intro h a ha hsub hne
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨x, hx⟩ := hne
    obtain ⟨x', rfl⟩ := j.transitive hx
    obtain ⟨z, hz, hmin⟩ := h a' (j.subset_iff.mp hsub) ⟨x', j.mem_iff.mp hx⟩
    refine ⟨j.toSet z, j.mem_iff.mpr hz, fun y hy hyz => ?_⟩
    obtain ⟨y', rfl⟩ := j.transitive hy
    exact hmin y' (j.mem_iff.mp hy) (j.relates_iff.mpr hyz)
  · intro h a hsub hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz, hmin⟩ := h (j.toSet a) ⟨a, rfl⟩ (j.subset_iff.mpr hsub) ⟨_, j.mem_iff.mpr hx⟩
    obtain ⟨z', rfl⟩ := j.transitive hz
    exact ⟨z', j.mem_iff.mp hz, fun y hy hyz => hmin _ (j.mem_iff.mpr hy) (j.relates_iff.mp hyz)⟩

private theorem internalNode_iff {q r s : M} :
    Internal.InternalNode (E := E) q r s ↔
      j.toSet s ⊆ j.toSet q ∧
        (∀ a ∈ Set.range j.toSet, a ⊆ j.toSet s → (∃ x, x ∈ a) →
          ∃ x ∈ a, ∀ y ∈ a, ZFSet.pair y x ∉ j.toSet r) ∧
        ∃ b ∈ j.toSet q, ∀ x ∈ j.toSet s, ZFSet.pair x b ∈ j.toSet r := by
  refine and_congr j.subset_iff.symm (and_congr j.internalWellOrdered_iff ⟨?_, ?_⟩)
  · rintro ⟨b, hb, h⟩
    refine ⟨j.toSet b, j.mem_iff.mpr hb, fun x hx => ?_⟩
    obtain ⟨x', rfl⟩ := j.transitive hx
    exact j.relates_iff.mp (h x' (j.mem_iff.mp hx))
  · rintro ⟨b, hb, h⟩
    obtain ⟨b', rfl⟩ := j.transitive hb
    exact ⟨b', j.mem_iff.mp hb, fun x hx => j.relates_iff.mpr (h _ (j.mem_iff.mpr hx))⟩

end TransitiveRepresentation

end ZFSetModel

end Ground

end OMA.Mo271154

universe u w

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/ZFC/Class.lean#L32
private abbrev ZFClass := Set ZFSet

namespace FirstOrder.Language

private abbrev set : Language.{0, 0} := OMA.S_mo_271154.setLanguage

private instance : Language.set.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

private abbrev memSymb : Language.set.Relations 2 := OMA.S_mo_271154.SetRelation.mem

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L257
private instance _root_.ZFClass.instSetStructure (M : ZFClass.{u}) : Language.set.Structure M :=
  ⟨fun f _ => Empty.elim f, fun r => OMA.S_mo_271154.SetRelation.casesOn (motive := fun n _ => (Fin n → M) → Prop) r fun v => (v 0).1 ∈ (v 1).1⟩

end FirstOrder.Language

namespace ZFClass

open FirstOrder FirstOrder.Language

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L71
private def IsTransitiveClass (M : ZFClass.{u}) : Prop :=
  ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ∈ x → y ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L136
private def IsRudimentaryClosed (M : ZFClass.{u}) : Prop :=
  ∅ ∈ M ∧ ZFSet.omega ∈ M ∧ (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) ∧
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L225
private def SatisfiesComprehension (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ φ : Language.set.Formula (M ⊕ Fin 1),
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L270
private def SatisfiesPowerset (M : ZFClass.{u}) : Prop := ∀ x ∈ M, x.powerset.sep (· ∈ M) ∈ M

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L284
private def SatisfiesReplacement (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ ψ : Language.set.Formula (M ⊕ Fin 2),
    (∀ a : M, a.1 ∈ x → ∃! b : M, ψ.Realize (Sum.elim id ![a, b])) →
    ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
      ∃ hz : z ∈ M, ∃ a : M, a.1 ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, hz⟩])

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L320
private def IsZFModel (M : ZFClass.{u}) : Prop :=
  M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.SatisfiesPowerset ∧
    M.SatisfiesComprehension ∧ M.SatisfiesReplacement

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L605
private def SatisfiesChoice (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
    ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L620
private def IsZFCModel (M : ZFClass.{u}) : Prop := M.IsZFModel ∧ M.SatisfiesChoice

end ZFClass
namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 FirstOrder

section PaperLibBridge

variable {M : Type} {E : M → M → Prop}

private noncomputable def TransitiveRepresentation.classEquiv (j : TransitiveRepresentation E) :
    M ≃ Set.range j.toSet :=
  Equiv.ofInjective j.toSet j.injective

private noncomputable def TransitiveRepresentation.classLanguageEquiv (j : TransitiveRepresentation E) :
    @Language.Equiv setLanguage M (Set.range j.toSet) (interpretation E) inferInstance := by
  let := interpretation E
  exact {
    toEquiv := j.classEquiv
    map_fun' := fun {_} f _ => nomatch f
    map_rel' := fun {_} r _ => by cases r; exact j.mem_iff }

private theorem TransitiveRepresentation.realize_class
    (j : TransitiveRepresentation E) {V : Type*} (φ : setLanguage.Formula V) (v : V → M) :
    @Language.Formula.Realize setLanguage M (interpretation E) _ φ v ↔
      φ.Realize (j.classEquiv ∘ v) := by
  let := interpretation E
  exact (Language.StrongHomClass.realize_formula j.classLanguageEquiv φ).symm

private theorem TransitiveRepresentation.schemes_iff (j : TransitiveRepresentation E) :
    Schemes E ↔ ZFClass.SatisfiesComprehension (Set.range j.toSet) ∧
      ZFClass.SatisfiesReplacement (Set.range j.toSet) := by
  let := interpretation E
  let C := Set.range j.toSet
  let e := j.classEquiv
  have he (a : M) : (e a).val = j.toSet a := rfl
  have heval {n : ℕ} (v : Fin n → M) :
      e ∘ (Sum.elim id v ∘ Sum.map e.symm id) = Sum.elim id (e ∘ v) := by
    funext i
    cases i <;> simp
  let toUniv (x : M) : (Set.univ : Set M) := ⟨x, Set.mem_univ _⟩
  have hsub {n : ℕ} (v : Fin n → M) :
      Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) v ∘ Sum.map toUniv id =
        Sum.elim id v := by
    funext i
    cases i <;> rfl
  have heSymm (x : C) : j.toSet (e.symm x) = x.val :=
    (he (e.symm x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
  constructor
  · rintro ⟨hsep, hrep⟩
    constructor
    · rintro _ ⟨a, rfl⟩ φ
      let φ' := φ.relabel (Sum.map e.symm id)
      have hφ (v : Fin 1 → M) :
          φ'.Realize (Sum.elim id v) ↔ φ.Realize (Sum.elim id (e ∘ v)) := by
        rw [Language.Formula.realize_relabel]
        refine (j.realize_class _ _).trans ?_
        rw [heval]
      let s : Set M := {x | φ.Realize (Sum.elim id ![e x])}
      have hd : (Set.univ : Set M).Definable₁ setLanguage s := by
        apply Set.definable_iff_exists_formula_sum.mpr
        refine ⟨φ'.relabel (Sum.map toUniv id), ?_⟩
        ext v
        simp only [Set.mem_ofPred_eq, s, Language.Formula.realize_relabel, hsub, hφ]
        have hv : ![e (v 0)] = e ∘ v := by
          funext i
          fin_cases i
          rfl
        rw [hv]
      obtain ⟨b, hb⟩ := hsep s hd a
      refine ⟨b, ZFSet.ext fun z => ?_⟩
      rw [ZFSet.mem_sep]
      constructor
      · intro hz
        obtain ⟨x, rfl⟩ := j.transitive hz
        obtain ⟨hxa, hx⟩ := (hb x).mp (j.mem_iff.mp hz)
        exact ⟨j.mem_iff.mpr hxa, (e x).property, hx⟩
      · rintro ⟨hza, hz, hφz⟩
        obtain ⟨x, rfl⟩ := j.transitive hza
        exact j.mem_iff.mpr ((hb x).mpr ⟨j.mem_iff.mp hza, hφz⟩)
    · rintro _ ⟨a, rfl⟩ ψ hu
      let ψ' := ψ.relabel (Sum.map e.symm id)
      have hψ (v : Fin 2 → M) :
          ψ'.Realize (Sum.elim id v) ↔ ψ.Realize (Sum.elim id (e ∘ v)) := by
        rw [Language.Formula.realize_relabel]
        refine (j.realize_class _ _).trans ?_
        rw [heval]
      let r : Set (M × M) := {xy | ψ.Realize (Sum.elim id ![e xy.1, e xy.2])}
      have hd : (Set.univ : Set M).Definable₂ setLanguage r := by
        apply Set.definable_iff_exists_formula_sum.mpr
        refine ⟨ψ'.relabel (Sum.map toUniv id), ?_⟩
        ext v
        simp only [Set.mem_ofPred_eq, r, Language.Formula.realize_relabel, hsub, hψ]
        have hv : ![e (v 0), e (v 1)] = e ∘ v := by
          funext i
          fin_cases i <;> rfl
        rw [hv]
      have huniq (x : M) (hx : E x a) : ∃! y, (x, y) ∈ r := by
        obtain ⟨y, hy, huy⟩ := hu (e x) (j.mem_iff.mpr hx)
        refine ⟨e.symm y, ?_, fun z hz => e.injective ?_⟩
        · change ψ.Realize (Sum.elim id ![e x, e (e.symm y)])
          rw [e.apply_symm_apply]
          exact hy
        · exact (huy _ hz).trans (e.apply_symm_apply y).symm
      obtain ⟨b, hb⟩ := hrep r hd a huniq
      refine ⟨j.toSet b, ⟨b, rfl⟩, fun z => ?_⟩
      constructor
      · intro hz
        obtain ⟨y, rfl⟩ := j.transitive hz
        obtain ⟨x, hxa, hxy⟩ := (hb y).mp (j.mem_iff.mp hz)
        exact ⟨(e y).property, e x, j.mem_iff.mpr hxa, hxy⟩
      · rintro ⟨hz, x, hxa, hxy⟩
        let y : M := e.symm ⟨z, hz⟩
        have hy : e y = ⟨z, hz⟩ := e.apply_symm_apply _
        have hx : e (e.symm x) = x := e.apply_symm_apply x
        have hxy' : (e.symm x, y) ∈ r := by
          change ψ.Realize (Sum.elim id ![e (e.symm x), e y])
          rw [hx, hy]
          exact hxy
        have h₁ : E (e.symm x) a := j.mem_iff.mp (heSymm x ▸ hxa)
        have h₂ := j.mem_iff.mpr ((hb y).mpr ⟨e.symm x, h₁, hxy'⟩)
        have hySet : j.toSet y = z := heSymm ⟨z, hz⟩
        exact hySet ▸ h₂
  · rintro ⟨hsep, hrep⟩
    constructor
    · intro s hs a
      obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
      let ψ := φ.relabel
        (Sum.map (fun x : (Set.univ : Set M) => e x.val) id)
      have hψ (x : M) : ψ.Realize (Sum.elim id ![e x]) ↔ x ∈ s := by
        rw [Language.Formula.realize_relabel]
        have hval : Sum.elim id ![e x] ∘ Sum.map (fun z : (Set.univ : Set M) => e z.val) id =
            e ∘ Sum.elim Subtype.val ![x] := by
          funext i
          rcases i with z | k
          · rfl
          · fin_cases k
            rfl
        rw [hval, ← j.realize_class]
        change ![x] ∈ {v : Fin 1 → M | φ.Realize (Sum.elim Subtype.val v)} ↔ _
        rw [← hφ]
        rfl
      obtain ⟨b, hb⟩ := hsep (j.toSet a) ⟨a, rfl⟩ ψ
      refine ⟨b, fun x => ?_⟩
      rw [← j.mem_iff, hb, ZFSet.mem_sep, j.mem_iff]
      exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => (hψ x).mp h,
        fun h => ⟨(e x).property, (hψ x).mpr h⟩⟩
    · intro r hr a hu
      obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hr
      let ψ := φ.relabel
        (Sum.map (fun x : (Set.univ : Set M) => e x.val) id)
      have hψ (x y : M) : ψ.Realize (Sum.elim id ![e x, e y]) ↔ (x, y) ∈ r := by
        rw [Language.Formula.realize_relabel]
        have hval : Sum.elim id ![e x, e y] ∘ Sum.map (fun z : (Set.univ : Set M) => e z.val) id =
            e ∘ Sum.elim Subtype.val ![x, y] := by
          funext i
          rcases i with z | k
          · rfl
          · fin_cases k <;> rfl
        rw [hval, ← j.realize_class]
        change ![x, y] ∈ {v : Fin 2 → M | φ.Realize (Sum.elim Subtype.val v)} ↔ _
        rw [← hφ]
        rfl
      have hu' (x : C) (hx : x.val ∈ j.toSet a) :
          ∃! y : C, ψ.Realize (Sum.elim id ![x, y]) := by
        obtain ⟨y, hy, huy⟩ := hu (e.symm x) (j.mem_iff.mp (heSymm x ▸ hx))
        refine ⟨e y, ?_, fun z hz => ?_⟩
        · simpa only [e.apply_symm_apply] using (hψ (e.symm x) y).mpr hy
        · have hz' : (e.symm x, e.symm z) ∈ r := (hψ _ _).mp (by simpa only [e.apply_symm_apply])
          rw [← e.apply_symm_apply z, huy _ hz']
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hrep (j.toSet a) ⟨a, rfl⟩ ψ hu'
      refine ⟨b, fun y => ?_⟩
      rw [← j.mem_iff, hb]
      constructor
      · rintro ⟨hy, x, hxa, hxy⟩
        refine ⟨e.symm x, j.mem_iff.mp (heSymm x ▸ hxa), ?_⟩
        exact (hψ _ _).mp (by simpa only [e.apply_symm_apply])
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(e y).property, e x, j.mem_iff.mpr hx, (hψ x y).mpr hxy⟩

private theorem TransitiveRepresentation.paperLibModel_iff (j : TransitiveRepresentation E) :
    ZFClass.IsZFCModel (Set.range j.toSet) ↔ ModelsZFC E := by
  let C : ZFClass.{0} := Set.range j.toSet
  constructor
  · intro h
    obtain ⟨⟨htr, ⟨hempty, homega, hpair, hunion, _, _⟩, hpow, hsep, hrep⟩, hchoice⟩ := h
    obtain ⟨e, he⟩ := hempty
    refine ⟨?_, ⟨e, j.empty_iff.mp he⟩, ?_, ?_, ?_, ?_, ?_,
      j.schemes_iff.mpr ⟨hsep, hrep⟩, ?_⟩
    · intro a b hab
      apply j.injective
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨x, rfl⟩ := j.transitive hz
        exact j.mem_iff.mpr ((hab x).mp (j.mem_iff.mp hz))
      · intro hz
        obtain ⟨x, rfl⟩ := j.transitive hz
        exact j.mem_iff.mpr ((hab x).mpr (j.mem_iff.mp hz))
    · intro a b
      obtain ⟨p, hp⟩ := hpair (show j.toSet a ∈ C from ⟨a, rfl⟩) ⟨b, rfl⟩
      exact ⟨p, j.pairOf_iff.mpr hp⟩
    · intro a
      obtain ⟨b, hb⟩ := hunion (show j.toSet a ∈ C from ⟨a, rfl⟩)
      exact ⟨b, j.unionOf_iff.mpr hb⟩
    · intro a
      obtain ⟨b, hb⟩ := hpow (j.toSet a) ⟨a, rfl⟩
      exact ⟨b, j.powerSetOf_iff.mpr hb⟩
    · obtain ⟨w, hw⟩ := homega
      refine ⟨w, ⟨e, j.mem_iff.mp (by rw [he, hw]; exact ZFSet.omega_zero), j.empty_iff.mp he⟩, ?_⟩
      intro n hn
      have hno : j.toSet n ∈ ZFSet.omega := hw ▸ j.mem_iff.mpr hn
      have hso : insert (j.toSet n) (j.toSet n) ∈ ZFSet.omega := ZFSet.omega_succ hno
      obtain ⟨s, hs⟩ := j.transitive (hw.symm ▸ hso)
      refine ⟨s, j.mem_iff.mp (hs.symm ▸ hw.symm ▸ hso), fun y => ?_⟩
      rw [← j.mem_iff, hs, ZFSet.mem_insert_iff, j.mem_iff, j.injective.eq_iff, or_comm]
    · rintro a ⟨x, hx⟩
      have hne : j.toSet a ≠ ∅ :=
        fun h => (j.empty_iff.mp h x) hx
      obtain ⟨z, hz, hzdisj⟩ := ZFSet.regularity (j.toSet a) hne
      obtain ⟨b, rfl⟩ := j.transitive hz
      refine ⟨b, j.mem_iff.mp hz, fun y hy hya => ?_⟩
      exact ZFSet.notMem_empty (j.toSet y)
        (hzdisj ▸ ZFSet.mem_inter.mpr ⟨j.mem_iff.mpr hya, j.mem_iff.mpr hy⟩)
    · intro a ha
      have hne : (∅ : ZFSet.{0}) ∉ j.toSet a := by
        intro hz
        obtain ⟨y, hy⟩ := j.transitive hz
        obtain ⟨z, hzy⟩ := ha y (j.mem_iff.mp (hy.symm ▸ hz))
        exact j.empty_iff.mp hy z hzy
      obtain ⟨_, ⟨g, rfl⟩, hg, hgc⟩ := hchoice (j.toSet a) ⟨a, rfl⟩ hne
      obtain ⟨b, hb⟩ := hunion (show j.toSet a ∈ C from ⟨a, rfl⟩)
      have hg' := j.functionFrom_iff.mpr (show ZFSet.IsFunc (j.toSet a) (j.toSet b) (j.toSet g) from hb.symm ▸ hg)
      refine ⟨b, g, j.unionOf_iff.mpr hb, hg', fun x y hxy => ?_⟩
      exact j.mem_iff.mp (hgc (j.toSet x) (j.mem_iff.mpr (Internal.relates_mem hg'.1 hxy).1)
        (j.toSet y) (j.relates_iff.mp hxy))
  · intro hZ
    refine ⟨⟨?_, ?_, ?_, (j.schemes_iff.mp hZ.separationAndReplacement).1,
      (j.schemes_iff.mp hZ.separationAndReplacement).2⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ hz
      exact j.transitive hz
    · obtain ⟨e, he⟩ := hZ.emptySet
      obtain ⟨w, hw⟩ := Internal.exists_omega hZ
      refine ⟨⟨e, j.empty_iff.mpr he⟩, ⟨w, j.omega_eq hZ hw⟩, ?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        obtain ⟨p, hp⟩ := hZ.pairing a b
        exact ⟨p, j.pairOf_iff.mp hp⟩
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := hZ.unionSet a
        exact ⟨b, j.unionOf_iff.mp hb⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        let s : Set M := {x | ¬ E x b}
        have hs : Internal.FO E (fun v : Fin 1 → M => ¬ E (v 0) b) :=
          (Internal.fo_mem (Sum.inr 0) (Sum.inl b)).not
        obtain ⟨d, hd⟩ := hZ.separationAndReplacement.1 s hs.definable a
        refine ⟨d, ?_⟩
        change j.toSet d = (j.toSet a).sep (fun z => z ∉ j.toSet b)
        exact j.sep_eq (fun x => (hd x).trans (and_congr_right (fun _ => not_congr j.mem_iff.symm)))
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        obtain ⟨p, hp⟩ := Internal.exists_product hZ a b
        exact ⟨p, j.product_eq hZ hp⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hZ.powerSet a
      exact ⟨b, j.powerSetOf_iff.mp hb⟩
    · rintro _ ⟨a, rfl⟩ ha
      have hne (x : M) (hx : E x a) : ∃ y, E y x := by
        by_contra! h
        exact ha (j.empty_iff.mpr h ▸ j.mem_iff.mpr hx)
      obtain ⟨b, g, hb, hg, hgc⟩ := hZ.choice a hne
      refine ⟨j.toSet g, ⟨g, rfl⟩, ?_, fun x hx y hxy => ?_⟩
      · rw [← j.unionOf_iff.mp hb]
        exact j.functionFrom_iff.mp hg
      · have hy : y ∈ j.toSet b := (ZFSet.pair_mem_prod.mp ((j.functionFrom_iff.mp hg).1 hxy)).2
        obtain ⟨u, rfl⟩ := j.transitive hx
        obtain ⟨v, rfl⟩ := j.transitive hy
        exact j.mem_iff.mpr (hgc u v (j.relates_iff.mpr hxy))

private theorem modelsZFC_of_paperLibModel {C : ZFClass.{0}} (hC : ZFClass.IsZFCModel C) (e : M ≃ C) :
    ModelsZFC (fun x y : M => (e x).val ∈ (e y).val) := by
  have ht : ZFClass.IsTransitiveClass C := hC.1.1
  let j : TransitiveRepresentation (fun x y : M => (e x).val ∈ (e y).val) := {
    toSet := Subtype.val ∘ e
    injective := Subtype.val_injective.comp e.injective
    mem_iff := Iff.rfl
    transitive := fun {a z} hz =>
      ⟨e.symm ⟨z, ht (e a).property hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩ }
  have hC' : Set.range j.toSet = C := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  apply j.paperLibModel_iff.mp
  rw [hC']
  exact hC

end PaperLibBridge

end OMA.Mo271154.Ground

section GenericFilters

open scoped Ordinal

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L36
private def IsZFForcingPoset (pSet leSet one : ZFSet.{u}) : Prop :=
  one ∈ pSet ∧
  leSet ⊆ pSet.prod pSet ∧
  (∀ p ∈ pSet, pair p p ∈ leSet) ∧
  (∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet, pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet) ∧
  (∀ p ∈ pSet, pair p one ∈ leSet)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L55
private theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : pair σ p ∈ τ) : σ.rank < τ.rank :=
  (rank_lt_of_mem (mem_singleton.mpr rfl)).trans <|
    (rank_lt_of_mem (by rw [pair]; exact mem_insert _ _)).trans (rank_lt_of_mem h)

private noncomputable def nameVal (G : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ σ : ZFSet.{u}, ∃ p ∈ G, pair σ p = z.1 then
        {ih (Classical.choose h)
          (rank_lt_of_pair_mem ((Classical.choose_spec h).choose_spec.2 ▸ z.2))}
      else ∅

private theorem mem_nameVal_iff {G : Set ZFSet.{u}} {τ y : ZFSet.{u}} :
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

private noncomputable def checkName (one : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun x ih ↦
    ZFSet.iUnion fun y : x ↦ {pair (ih y.1 (rank_lt_of_mem y.2)) one}

private theorem nameVal_checkName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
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
private def IsGenericFilter (W : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (G : Set ZFSet.{u}) : Prop :=
  (∀ p ∈ G, p ∈ pSet) ∧ one ∈ G ∧
  (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
  ∀ D ∈ W, D ⊆ pSet → (∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet) → ∃ d ∈ G, d ∈ D

private def genericExtension (W : ZFClass.{u}) (G : Set ZFSet.{u}) : ZFClass.{u} :=
  {y : ZFSet.{u} | ∃ τ ∈ W, ZFSet.nameVal G τ = y}

@[simp] private theorem mem_genericExtension_iff {W : ZFClass.{u}} {G : Set ZFSet.{u}}
    {y : ZFSet.{u}} :
    y ∈ W.genericExtension G ↔ ∃ τ ∈ W, ZFSet.nameVal G τ = y := Iff.rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L252
private theorem exists_isGenericFilter_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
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
private theorem countable_genericExtension_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    (G : Set ZFSet.{u}) : (M.genericExtension G).Countable := by
  have hEq : M.genericExtension G = ZFSet.nameVal G '' M := by
    ext y
    rw [mem_genericExtension_iff, Set.mem_image]
  rw [hEq]
  exact hMcnt.image _

end ZFClass

end GenericFilters

section

variable [Fact OMA.R_mo_271154_R1_H2_R1_H2_R1.H1] [Fact OMA.R_mo_271154_R1_H2_R1_H2_R1.H2] [Fact OMA.R_mo_271154_R1_H2_R1_H2_R1.H3] [Fact OMA.R_mo_271154_R1_H2_R1_H2_R1.H4]

noncomputable section

open FirstOrder FirstOrder.Language Ordinal
open FirstOrder.Language.Structure (RelMap)
open scoped Ordinal Cardinal
universe u'

namespace FirstOrder.Language

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L270
@[simp] private theorem _root_.ZFClass.relMap_memSymb {M : ZFClass.{u}} (xs : Fin 2 → M) :
    RelMap (L := Language.set) memSymb xs ↔ (xs 0).1 ∈ (xs 1).1 := Iff.rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L278
private def Term.bdMem {α : Type u'} {n : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n := memSymb.boundedFormula₂ t₁ t₂

@[simp] private theorem Term.realize_bdMem {α : Type u'} {n : ℕ} {M : Type w} [Language.set.Structure M]
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (t₁.bdMem t₂).Realize v xs ↔
      RelMap (L := Language.set) memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by simp [Term.bdMem]

end FirstOrder.Language

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L98
private def iteratedSUnion : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, x => x
  | n + 1, x => ⋃₀ (iteratedSUnion n x)

@[simp]
private theorem iteratedSUnion_zero (x : ZFSet.{u}) : iteratedSUnion 0 x = x := by
  rfl

@[simp]
private theorem iteratedSUnion_succ (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (n + 1) x = ⋃₀ (iteratedSUnion n x) := by
  rfl

private noncomputable def transitiveClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x

private theorem transitiveClosure_def (x : ZFSet.{u}) :
    x.transitiveClosure = ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x := by
  rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L163
@[simp]
private theorem mem_transitiveClosure_iff {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ ∃ n : ℕ, z ∈ iteratedSUnion n x := by
  rw [transitiveClosure_def, mem_iUnion]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

private theorem iteratedSUnion_subset_transitiveClosure (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion n x ⊆ x.transitiveClosure := by
  intro z hz
  exact (mem_transitiveClosure_iff (z := z)).2 ⟨n, hz⟩

private theorem subset_transitiveClosure (x : ZFSet.{u}) : x ⊆ x.transitiveClosure :=
  iteratedSUnion_subset_transitiveClosure 0 x

private theorem mem_transitiveClosure_of_mem {x z : ZFSet.{u}} (h : z ∈ x) :
    z ∈ x.transitiveClosure :=
  subset_transitiveClosure x h

private theorem isTransitive_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.IsTransitive := by
  intro y hy z hz
  obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hy
  exact mem_transitiveClosure_iff.2 ⟨n + 1, mem_sUnion_of_mem hz hn⟩

private theorem transitiveClosure_subset_iff {x t : ZFSet.{u}} (ht : t.IsTransitive) :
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

private theorem transitiveClosure_subset {x t : ZFSet.{u}} (ht : t.IsTransitive) (hxt : x ⊆ t) :
    x.transitiveClosure ⊆ t :=
  (transitiveClosure_subset_iff ht).2 hxt

private theorem transitiveClosure_subset_of_mem {x y : ZFSet.{u}} (h : y ∈ x) :
    y.transitiveClosure ⊆ x.transitiveClosure :=
  (transitiveClosure_subset_iff (isTransitive_transitiveClosure x)).2 <|
    (isTransitive_transitiveClosure x).subset_of_mem (mem_transitiveClosure_of_mem h)

private theorem mem_transitiveClosure_of_mem_of_mem {x y z : ZFSet.{u}}
    (hz : z ∈ y.transitiveClosure) (hy : y ∈ x) : z ∈ x.transitiveClosure :=
  transitiveClosure_subset_of_mem hy hz

private theorem iteratedSUnion_succ_eq_iUnion (n : ℕ) (x : ZFSet.{u}) :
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

private theorem transitiveClosure_eq_self_union_iUnion (x : ZFSet.{u}) :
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

private theorem mem_transitiveClosure_iff_mem_or {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ z ∈ x ∨ ∃ w ∈ x, z ∈ w.transitiveClosure := by
  conv_lhs => rw [transitiveClosure_eq_self_union_iUnion]
  simp [Subtype.exists]

@[simp]
private theorem rank_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.rank = x.rank :=
  le_antisymm
    (subset_vonNeumann.1 <|
      (transitiveClosure_subset_iff (isTransitive_vonNeumann x.rank)).2 (subset_vonNeumann_self x))
    (rank_mono (subset_transitiveClosure x))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/CumulativeHierarchy/TransitiveClosure.lean#L538
@[simp]
private theorem mk_ofNat_eq_toZFSet (n : ℕ) :
    ZFSet.mk (PSet.ofNat n) = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero =>
    change (∅ : ZFSet.{u}) = ((0 : ℕ) : Ordinal.{u}).toZFSet
    rw [Nat.cast_zero, Ordinal.toZFSet_zero]
  | succ n ih =>
    change insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) =
      ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    rw [ih, Nat.cast_add_one, Ordinal.toZFSet_add_one]

private theorem omega_eq_toZFSet_omega0 :
    ZFSet.omega.{u} = (Ordinal.omega0 : Ordinal.{u}).toZFSet := by
  ext x
  rw [Ordinal.mem_toZFSet_iff]
  refine Quotient.inductionOn x fun p ↦ ?_
  change p ∈ PSet.omega ↔ ∃ a < Ordinal.omega0, a.toZFSet = ZFSet.mk p
  rw [PSet.omega, PSet.mem_def]
  refine ⟨fun ⟨⟨n⟩, hp⟩ ↦ ⟨n, Ordinal.lt_omega0.2 ⟨n, rfl⟩,
    (mk_ofNat_eq_toZFSet n).symm.trans (ZFSet.sound hp).symm⟩, fun ⟨a, ha, hax⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  exact ⟨⟨n⟩, ZFSet.exact ((mk_ofNat_eq_toZFSet n).trans hax).symm⟩

@[simp]
private theorem isOrdinal_omega : ZFSet.omega.{u}.IsOrdinal :=
  omega_eq_toZFSet_omega0 ▸ isOrdinal_toZFSet Ordinal.omega0

@[simp]
private theorem isTransitive_omega : ZFSet.omega.{u}.IsTransitive :=
  isOrdinal_omega.isTransitive

end ZFSet

namespace ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Defs.lean#L77
private theorem IsTransitiveClass.mem_of_mem {M : ZFClass.{u}} (hM : IsTransitiveClass M)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hyx : y ∈ x) : y ∈ M := hM hx hyx

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L132
variable {M : ZFClass.{u}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L156
private theorem IsRudimentaryClosed.empty_mem (hM : M.IsRudimentaryClosed) : (∅ : ZFSet.{u}) ∈ M := hM.1

private theorem IsRudimentaryClosed.omega_mem (hM : M.IsRudimentaryClosed) : ZFSet.omega ∈ M := hM.2.1

private theorem IsRudimentaryClosed.upair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := hM.2.2.1 hx hy

private theorem IsRudimentaryClosed.sUnion_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ZFSet.sUnion x ∈ M := hM.2.2.2.1 hx

private theorem IsRudimentaryClosed.sdiff_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x \ y ∈ M := hM.2.2.2.2.1 hx hy

private theorem IsRudimentaryClosed.prod_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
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

private theorem satisfiesComprehension_iff_boundedFormula :
    M.SatisfiesComprehension ↔ ∀ x ∈ M, ∀ φ : Language.set.BoundedFormula M 1,
      x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M := by
  refine ⟨fun h x hx φ ↦ ?_, fun h x hx φ ↦ ?_⟩
  · convert h x hx φ.toFormula using 2 with z
    simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  · convert h x hx (BoundedFormula.relabel (id : M ⊕ Fin 1 → M ⊕ Fin 1) φ) using 2 with z
    simp only [realize_relabel_id_iff]

private theorem SatisfiesComprehension.sep_boundedFormula_mem (hM : M.SatisfiesComprehension)
    {x : ZFSet.{u}} (hx : x ∈ M) (φ : Language.set.BoundedFormula M 1) :
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M :=
  satisfiesComprehension_iff_boundedFormula.mp hM x hx φ

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L302
private theorem satisfiesReplacement_iff_boundedFormula :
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
private theorem IsZFModel.isTransitiveClass (hM : M.IsZFModel) : M.IsTransitiveClass := hM.1

private theorem IsZFModel.isRudimentaryClosed (hM : M.IsZFModel) : M.IsRudimentaryClosed := hM.2.1

private theorem IsZFModel.satisfiesPowerset (hM : M.IsZFModel) : M.SatisfiesPowerset := hM.2.2.1

private theorem IsZFModel.satisfiesComprehension (hM : M.IsZFModel) : M.SatisfiesComprehension :=
  hM.2.2.2.1

private theorem IsZFModel.satisfiesReplacement (hM : M.IsZFModel) : M.SatisfiesReplacement := hM.2.2.2.2

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L410
variable {M : ZFClass.{u}}

private theorem IsRudimentaryClosed.singleton_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M :=
  (show ({x, x} : ZFSet.{u}) = {x} by ext; simp) ▸ hM.upair_mem hx hx

private theorem IsRudimentaryClosed.union_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M :=
  ZFSet.sUnion_pair x y ▸ hM.sUnion_mem (hM.upair_mem hx hy)

private theorem IsRudimentaryClosed.inter_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M :=
  (show x \ (x \ y) = x ∩ y by ext; simp; tauto) ▸ hM.sdiff_mem hx (hM.sdiff_mem hx hy)

private theorem IsRudimentaryClosed.insert_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M :=
  ZFSet.insert_eq x y ▸ hM.union_mem (hM.singleton_mem hx) hy

private theorem IsRudimentaryClosed.pair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.upair_mem (hM.singleton_mem hx) (hM.upair_mem hx hy)

private theorem IsRudimentaryClosed.succ_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : insert x x ∈ M := hM.insert_mem hx hx

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L627
private theorem IsZFCModel.isZFModel {M : ZFClass.{u}} (hM : M.IsZFCModel) : M.IsZFModel := hM.1

private theorem IsZFCModel.satisfiesChoice {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.SatisfiesChoice := hM.2

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/LevyReflection.lean#L910

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelDefinability.lean#L37
namespace FirstOrder.Language.BoundedFormula

private def reindexTerm {α : Type*} {m n : ℕ} (f : Fin m → Fin n) :
    Language.set.Term (α ⊕ Fin m) → Language.set.Term (α ⊕ Fin n) :=
  Term.relabel (Sum.map id f)

private def liftMap {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last n)

private def reindex {α : Type*} : ∀ {m n : ℕ}, (Fin m → Fin n) →
    Language.set.BoundedFormula α m → Language.set.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (reindexTerm f t₁) (reindexTerm f t₂)
  | _, _, f, .rel R ts => .rel R (fun i ↦ reindexTerm f (ts i))
  | _, _, f, .imp φ₁ φ₂ => .imp (reindex f φ₁) (reindex f φ₂)
  | _, _, f, .all φ => .all (reindex (liftMap f) φ)

@[simp]
private theorem realize_reindexTerm {α M : Type*} [Language.set.Structure M] {m n : ℕ}
    (f : Fin m → Fin n) (t : Language.set.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin n → M) :
    (reindexTerm f t).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ f)) := by
  rw [reindexTerm, Term.realize_relabel]
  exact congrArg t.realize (funext fun x ↦ by cases x <;> rfl)

@[simp]
private theorem realize_reindex {α M : Type*} [Language.set.Structure M] {m n : ℕ}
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

private def mapFree {α β : Type*} (g : α → β) :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → Language.set.BoundedFormula β n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map g id))
  | _, .imp φ₁ φ₂ => .imp (mapFree g φ₁) (mapFree g φ₂)
  | _, .all φ => .all (mapFree g φ)

@[simp]
private theorem realize_mapFree {α β M : Type*} [Language.set.Structure M] (g : α → β) {n : ℕ}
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

end FirstOrder.Language.BoundedFormula

/-! ### 2. Check-Name Membership API -/

namespace ZFSet

private theorem mem_checkName_iff {one x z : ZFSet.{u}} :
    z ∈ checkName one x ↔ ∃ y ∈ x, z = pair (checkName one y) one := by
  have hfix : checkName one x = iUnion fun y : x ↦ {pair (checkName one y.1) one} :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u})))
      (fun u ih ↦ iUnion fun y : u ↦ {pair (ih y.1 (rank_lt_of_mem y.2)) one}) x
  rw [hfix, mem_iUnion]
  exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, mem_singleton.mp hz⟩,
    fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, mem_singleton.mpr hz⟩⟩

private theorem left_mem_sUnion_sUnion {a b s : ZFSet.{u}} (h : pair a b ∈ s) :
    a ∈ s.sUnion.sUnion :=
  mem_sUnion.mpr ⟨{a}, mem_sUnion.mpr ⟨pair a b, h, mem_insert _ _⟩, mem_singleton.mpr rfl⟩

private theorem right_mem_sUnion_sUnion {a b s : ZFSet.{u}} (h : pair a b ∈ s) :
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

private def ZFDef (n : ℕ) (P : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.BoundedFormula Empty n,
    ∀ (M : ZFClass.{u}) (hM : M.IsZFModel) (xs : Fin n → M),
      P M hM xs ↔ φ.Realize Empty.elim xs

private def IsDef (M : ZFClass.{u}) (n : ℕ) (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Language.set.BoundedFormula M n, ∀ xs : Fin n → M, P xs ↔ φ.Realize id xs

section ZFDefOps

variable {n m : ℕ}
variable {P Q : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin n → M) → Prop}

private theorem ZFDef.congr (h : ∀ (M : ZFClass.{u}) (hM : M.IsZFModel) xs, P M hM xs ↔ Q M hM xs)
    (hQ : ZFDef n Q) : ZFDef n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun M hM xs ↦ (h M hM xs).trans (hφ M hM xs)⟩

private theorem ZFDef.relabel (f : Fin m → Fin n)
    {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin m → M) → Prop} (hR : ZFDef m R) :
    ZFDef n (fun M hM xs ↦ R M hM (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨BoundedFormula.reindex f φ, fun M hM xs ↦ (hφ M hM (xs ∘ f)).trans
    (BoundedFormula.realize_reindex f φ Empty.elim xs).symm⟩

private theorem ZFDef.of_eq (i j : Fin n) : ZFDef.{u} n (fun _ _ xs ↦ (xs i).1 = (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j)), fun _ _ _ ↦ by
    simp [Subtype.ext_iff]⟩

private theorem ZFDef.of_mem (i j : Fin n) : ZFDef.{u} n (fun _ _ xs ↦ (xs i).1 ∈ (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j)), fun _ _ _ ↦ by simp⟩

private theorem ZFDef.not (hP : ZFDef n P) : ZFDef n (fun M hM xs ↦ ¬ P M hM xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ.not, fun M hM xs ↦ by simp [hφ M hM xs]⟩

private theorem ZFDef.and (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ∧ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

private theorem ZFDef.or (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ∨ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

private theorem ZFDef.imp (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs → Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

private theorem ZFDef.iff (hP : ZFDef n P) (hQ : ZFDef n Q) :
    ZFDef n (fun M hM xs ↦ P M hM xs ↔ Q M hM xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun M hM xs ↦ by simp [hφ M hM xs, hψ M hM xs]⟩

private theorem ZFDef.all_snoc {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∀ a : M, R M hM (Fin.snoc xs a)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.all, fun M hM xs ↦ by simp [hφ M hM]⟩

private theorem ZFDef.ex_snoc {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∃ a : M, R M hM (Fin.snoc xs a)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨φ.ex, fun M hM xs ↦ by simp [hφ M hM]⟩

private theorem ZFDef.all {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∀ a : M, R M hM (Matrix.vecCons a xs)) :=
  (hR.relabel (consToSnoc n)).all_snoc.congr fun _ _ xs ↦
    forall_congr' fun a ↦ by rw [snoc_comp_consToSnoc]

private theorem ZFDef.ex {R : ∀ (M : ZFClass.{u}), M.IsZFModel → (Fin (n + 1) → M) → Prop}
    (hR : ZFDef (n + 1) R) :
    ZFDef n (fun M hM xs ↦ ∃ a : M, R M hM (Matrix.vecCons a xs)) :=
  (hR.relabel (consToSnoc n)).ex_snoc.congr fun _ _ xs ↦
    exists_congr fun a ↦ by rw [snoc_comp_consToSnoc]

private theorem ZFDef.toIsDef (hP : ZFDef n P) {M : ZFClass.{u}} (hM : M.IsZFModel) :
    IsDef M n (P M hM) :=
  let ⟨φ, hφ⟩ := hP
  ⟨BoundedFormula.mapFree Empty.elim φ, fun xs ↦ (hφ M hM xs).trans <| by
    rw [BoundedFormula.realize_mapFree]
    exact iff_of_eq (congrArg (fun f ↦ φ.Realize f xs) (funext fun e ↦ e.elim))⟩

end ZFDefOps

section IsDefOps

variable {M : ZFClass.{u}} {n m : ℕ} {P Q : (Fin n → M) → Prop}

private theorem IsDef.congr (h : ∀ xs, P xs ↔ Q xs) (hQ : IsDef M n Q) : IsDef M n P :=
  let ⟨φ, hφ⟩ := hQ; ⟨φ, fun xs ↦ (h xs).trans (hφ xs)⟩

private theorem IsDef.relabel (f : Fin m → Fin n) {R : (Fin m → M) → Prop} (hR : IsDef M m R) :
    IsDef M n (fun xs ↦ R (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hR
  ⟨BoundedFormula.reindex f φ, fun xs ↦ (hφ (xs ∘ f)).trans
    (BoundedFormula.realize_reindex f φ id xs).symm⟩

private theorem IsDef.of_eq (i j : Fin n) : IsDef M n (fun xs ↦ (xs i).1 = (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j)), fun _ ↦ by simp [Subtype.ext_iff]⟩

private theorem IsDef.of_mem (i j : Fin n) : IsDef M n (fun xs ↦ (xs i).1 ∈ (xs j).1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j)), fun _ ↦ by simp⟩

private theorem IsDef.of_const_eq (i : Fin n) (c : M) : IsDef M n (fun xs ↦ (xs i).1 = c.1) :=
  ⟨(Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inl c)), fun _ ↦ by simp [Subtype.ext_iff]⟩

private theorem IsDef.of_mem_const (i : Fin n) (c : M) : IsDef M n (fun xs ↦ (xs i).1 ∈ c.1) :=
  ⟨(Term.var (Sum.inr i)).bdMem (Term.var (Sum.inl c)), fun _ ↦ by simp⟩

private theorem IsDef.not (hP : IsDef M n P) : IsDef M n (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ.not, fun xs ↦ by simp [hφ xs]⟩

private theorem IsDef.and (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊓ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

private theorem IsDef.or (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ ⊔ ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

private theorem IsDef.imp (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.imp ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

private theorem IsDef.iff (hP : IsDef M n P) (hQ : IsDef M n Q) : IsDef M n (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ; ⟨φ.iff ψ, fun xs ↦ by simp [hφ xs, hψ xs]⟩

private theorem IsDef.all {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) :
    IsDef M n (fun xs ↦ ∀ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR.relabel (consToSnoc n)
  ⟨φ.all, fun xs ↦ by
    simp only [BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ by
      have h := hφ (Fin.snoc xs a)
      dsimp only at h
      rwa [snoc_comp_consToSnoc] at h⟩

private theorem IsDef.ex {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) :
    IsDef M n (fun xs ↦ ∃ a : M, R (Matrix.vecCons a xs)) :=
  let ⟨φ, hφ⟩ := hR.relabel (consToSnoc n)
  ⟨φ.ex, fun xs ↦ by
    simp only [BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ by
      have h := hφ (Fin.snoc xs a)
      dsimp only at h
      rwa [snoc_comp_consToSnoc] at h⟩

private theorem IsDef.fix {R : (Fin (n + 1) → M) → Prop} (hR : IsDef M (n + 1) R) (c : M) :
    IsDef M n (fun xs ↦ R (Matrix.vecCons c xs)) :=
  IsDef.congr (fun _ ↦ ⟨fun h ↦ ⟨c, rfl, h⟩, fun ⟨_, he, h⟩ ↦ (Subtype.ext he) ▸ h⟩)
    (IsDef.ex ((IsDef.of_const_eq 0 c).and hR))

private theorem IsDef.fixRight {k : ℕ} : ∀ {m : ℕ} {R : (Fin (k + m) → M) → Prop},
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

private theorem IsDef.fixLeft {k m : ℕ} {R : (Fin (m + k) → M) → Prop} (hR : IsDef M (m + k) R)
    (cs : Fin m → M) : IsDef M k (fun xs ↦ R (Fin.addCases cs xs)) :=
  (IsDef.fixRight (hR.relabel (Fin.addCases (Fin.natAdd k) (Fin.castAdd m))) cs).congr fun xs ↦
    iff_of_eq (congrArg R (funext fun i ↦
      Fin.addCases (fun r ↦ by simp) (fun s ↦ by simp) i))

private theorem IsDef.sep_mem (hM : M.IsTransitiveClass) (hcomp : M.SatisfiesComprehension)
    {a : ZFSet.{u}} (ha : a ∈ M) {P : ZFSet.{u} → Prop}
    (hP : IsDef M 1 (fun xs ↦ P (xs 0).1)) : a.sep P ∈ M := by
  obtain ⟨φ, hφ⟩ := hP
  have hEq : a.sep P = a.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) := by
    ext z; simp only [ZFSet.mem_sep]
    exact and_congr_right fun hza ↦ let hz := hM.mem_of_mem ha hza
      ⟨fun h ↦ ⟨hz, (hφ ![⟨z, hz⟩]).mp h⟩, fun ⟨_, h⟩ ↦ (hφ ![⟨z, hz⟩]).mpr h⟩
  exact hEq ▸ hcomp.sep_boundedFormula_mem ha φ

private theorem IsDef.replacement (hrep : M.SatisfiesReplacement) {a : ZFSet.{u}} (ha : a ∈ M)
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

private theorem IsDef.ex_mem (htr : M.IsTransitiveClass) (c : M) {P : ZFSet.{u} → (Fin n → M) → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs 0).1 (xs ∘ Fin.succ)) :
    IsDef M n fun xs ↦ ∃ a ∈ c.1, P a xs :=
  (IsDef.ex ((IsDef.of_mem_const 0 c).and hP)).congr fun _ ↦
    ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem c.2 ha⟩, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a.1, ha, hp⟩⟩

private theorem IsTransitiveClass.isDef_eq_of_mem_iff (htr : M.IsTransitiveClass)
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

private theorem IsZFModel.sep_mem_param (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : (Fin n → M) → ZFSet.{u} → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1) (ps : Fin n → M) :
    A.sep (P ps) ∈ M :=
  (((hP.relabel (Fin.cases (Fin.castAdd n 0) (Fin.natAdd 1))).fixRight ps).congr fun ys ↦ by
    have h1 : (Fin.addCases ys ps ∘ Fin.cases (Fin.castAdd n 0) (Fin.natAdd 1)) 0 = ys 0 := by
      simp
    have h2 : (Fin.addCases ys ps ∘ Fin.cases (Fin.castAdd n 0) (Fin.natAdd 1)) ∘ Fin.succ = ps :=
      funext fun i ↦ by simp
    exact iff_of_eq (by simp only [h1, h2])).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension hAM

private theorem IsZFModel.isDef_eq_sep (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : (Fin n → M) → ZFSet.{u} → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1) :
    IsDef M (n + 1) fun xs ↦ (xs 0).1 = A.sep (P (xs ∘ Fin.succ)) :=
  hM.isTransitiveClass.isDef_eq_of_mem_iff (Q := fun ps z ↦ z ∈ A ∧ P ps z)
    (hM.sep_mem_param hAM hP) ((IsDef.of_mem_const 0 ⟨A, hAM⟩).and hP) (fun _ _ ↦ ZFSet.mem_sep)

end IsDefOps

section BasicZFDef

private theorem pair_left_mem_of_isTransitive {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert _ _)) (ZFSet.mem_singleton.mpr rfl)

private theorem pair_right_mem_of_isTransitive {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem h (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private theorem zfDef_sub : ZFDef.{u} 2 (fun _ _ xs ↦ (xs 0).1 ⊆ (xs 1).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h _ ha ↦ h ha, fun h z hz ↦ h ⟨z, hM.isTransitiveClass.mem_of_mem (xs 0).2 hz⟩ hz⟩)
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.of_mem 0 2)))

private theorem zfDef_isUpair : ZFDef.{u} 3 (fun _ _ xs ↦ (xs 2).1 = {(xs 0).1, (xs 1).1}) :=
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

private theorem zfDef_isPair : ZFDef.{u} 3 (fun _ _ xs ↦ (xs 2).1 = ZFSet.pair (xs 0).1 (xs 1).1) :=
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

private theorem zfDef_pairMem : ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.pair (xs 0).1 (xs 1).1 ∈ (xs 2).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isTransitiveClass.mem_of_mem (xs 2).2 h⟩, h, rfl⟩,
      fun ⟨_, hp, e⟩ ↦ e ▸ hp⟩)
    (ZFDef.ex ((ZFDef.of_mem 0 3).and (zfDef_isPair.relabel ![1, 2, 0])))

private theorem isDef_pairMem_const {M : ZFClass.{u}} (hM : M.IsZFModel) (c : M) {n : ℕ} (i j : Fin n) :
    IsDef M n (fun xs ↦ ZFSet.pair (xs i).1 (xs j).1 ∈ c.1) :=
  ((((zfDef_pairMem.toIsDef hM).relabel ![1, 2, 0]).fix c).relabel ![i, j]).congr fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem isDef_pairMem_fixedRight {M : ZFClass.{u}} (hM : M.IsZFModel) (c r : M) :
    IsDef M 1 (fun xs ↦ ZFSet.pair (xs 0).1 r.1 ∈ c.1) :=
  (((isDef_pairMem_const hM c 1 0).fix r).congr fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one])

private theorem zfDef_isTrans : ZFDef.{u} 1 (fun _ _ xs ↦ (xs 0).1.IsTransitive) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ht a ha b hb ↦ ht.mem_trans hb ha, fun h {a} ha {b} hb ↦
      h ⟨a, hM.isTransitiveClass.mem_of_mem (xs 0).2 ha⟩ ha
        ⟨b, hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem (xs 0).2 ha) hb⟩ hb⟩)
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.of_mem 0 2)))))

private theorem zfDef_isOrd : ZFDef.{u} 1 (fun _ _ xs ↦ (xs 0).1.IsOrdinal) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    exact and_congr_right fun _ ↦
      ⟨fun h a ha ↦ h a.1 ha, fun h a ha ↦ h ⟨a, hM.isTransitiveClass.mem_of_mem (xs 0).2 ha⟩ ha⟩)
    (zfDef_isTrans.and (ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_isTrans.relabel ![0]))))

private theorem zfDef_isFunc : ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.IsFunc (xs 0).1 (xs 1).1 (xs 2).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦
        let ⟨a, ha, b, hb, hEq⟩ := ZFSet.mem_prod.mp (hsub hp)
        ⟨⟨a, htr.mem_of_mem (xs 0).2 ha⟩, ha, ⟨b, htr.mem_of_mem (xs 1).2 hb⟩, hb, hEq⟩,
      fun a ha ↦ let ⟨b, hpb, hu⟩ := hfun a.1 ha
        let hb := (ZFSet.pair_mem_prod.mp (hsub hpb)).2
        ⟨⟨b, htr.mem_of_mem (xs 1).2 hb⟩, hb, hpb, fun c _ hpc ↦ hu c.1 hpc⟩⟩,
      fun ⟨hsub, hfun⟩ ↦ ⟨fun p hp ↦
        let ⟨a, ha, b, hb, hEq⟩ := hsub ⟨p, htr.mem_of_mem (xs 2).2 hp⟩ hp
        (show p = _ from hEq) ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩,
      fun a ha ↦ let ⟨b, _, hpb, hu⟩ := hfun ⟨a, htr.mem_of_mem (xs 0).2 ha⟩ ha
        ⟨b.1, hpb, fun c hpc ↦
          let ⟨_, _, c', hc', hEq⟩ := hsub ⟨_, htr.mem_of_mem (xs 2).2 hpc⟩ hpc
          (ZFSet.pair_injective hEq).2.trans (hu c' hc' ((ZFSet.pair_injective hEq).2 ▸ hpc))⟩⟩⟩)
    ((ZFDef.all ((ZFDef.of_mem 0 3).imp (ZFDef.ex ((ZFDef.of_mem 0 2).and
      (ZFDef.ex ((ZFDef.of_mem 0 4).and (zfDef_isPair.relabel ![1, 0, 2]))))))).and
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.ex ((ZFDef.of_mem 0 3).and
      ((zfDef_pairMem.relabel ![1, 0, 4]).and (ZFDef.all ((ZFDef.of_mem 0 4).imp
        ((zfDef_pairMem.relabel ![2, 0, 5]).imp (ZFDef.of_eq 0 1))))))))))

private theorem zfDef_isPairPair :
    ZFDef.{u} 4 (fun _ _ xs ↦ (xs 3).1 = ZFSet.pair (xs 0).1 (ZFSet.pair (xs 1).1 (xs 2).1)) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isRudimentaryClosed.pair_mem (xs 1).2 (xs 2).2⟩, rfl, h⟩,
      fun ⟨_, hq, hp⟩ ↦ hq ▸ hp⟩)
    (ZFDef.ex ((zfDef_isPair.relabel ![2, 3, 0]).and (zfDef_isPair.relabel ![1, 0, 4])))

private theorem zfDef_pairPairMem :
    ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.pair (xs 0).1 (ZFSet.pair (xs 1).1 (xs 2).1) ∈ (xs 3).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hM.isTransitiveClass.mem_of_mem (xs 3).2 h⟩, h, rfl⟩,
      fun ⟨_, hp, hq⟩ ↦ hq ▸ hp⟩)
    (ZFDef.ex ((ZFDef.of_mem 0 4).and (zfDef_isPairPair.relabel ![1, 2, 3, 0])))

end BasicZFDef

section TransitiveClosureAndRecursion

private def IsMinTransContaining (M : ZFClass.{u}) (w D : ZFSet.{u}) : Prop :=
  w ∈ D ∧ D.IsTransitive ∧ ∀ D' : M, D'.1 ⊆ D → w ∈ D'.1 → D'.1.IsTransitive → D'.1 = D

private theorem zfDef_isMinTransContaining :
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

private theorem IsZFModel.insert_transitiveClosure_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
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

private theorem IsZFModel.transitiveClosure_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} (hx : x ∈ M) : x.transitiveClosure ∈ M :=
  (hM.insert_transitiveClosure_mem hx).2

private noncomputable def wfRecStep (step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun u ih ↦
    step u (ZFSet.iUnion fun w : u.transitiveClosure ↦
      {ZFSet.pair w.1
        (ih w.1 ((ZFSet.rank_lt_of_mem w.2).trans_eq (ZFSet.rank_transitiveClosure u)))})

private theorem wfRecStep_eq (step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (u : ZFSet.{u}) :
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

private theorem IsZFModel.wfRecStep_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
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

private theorem IsZFModel.checkName_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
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

private theorem IsZFModel.checkName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one : ZFSet.{u}} (hone : one ∈ M) {x : ZFSet.{u}} (hx : x ∈ M) :
    ZFSet.checkName one x ∈ M :=
  (hM.checkName_mem_and_def hone).1 x hx

private theorem IsZFModel.nameVal_mem_and_def {N : ZFClass.{u}} (hN : N.IsZFModel)
    {G : Set ZFSet.{u}} {gSet : ZFSet.{u}} (hgSet : gSet ∈ N)
    (hcode : ∀ p, p ∈ gSet ↔ p ∈ G) :
    (∀ τ ∈ N, ZFSet.nameVal G τ ∈ N) ∧
    IsDef N 2 (fun xs ↦ (xs 1).val = ZFSet.nameVal G (xs 0).val) := by
  let htr := hN.isTransitiveClass
  let Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun u g v ↦
    ∃ σ p, ZFSet.pair σ p ∈ u ∧ p ∈ gSet ∧ ZFSet.pair σ v ∈ g
  have hQdef : IsDef N 3 fun xs ↦ Q (xs 0).1 (xs 1).1 (xs 2).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [Q, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨σ, p, hσp, hpG, hσv⟩ ↦
          ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩,
           ⟨p, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 0).2 hσp)⟩, hσp, hpG, hσv⟩,
        fun ⟨σ, p, hσp, hpG, hσv⟩ ↦ ⟨σ.1, p.1, hσp, hpG, hσv⟩⟩) <|
    IsDef.ex (IsDef.ex (((zfDef_pairMem.toIsDef hN).relabel ![1, 0, 2]).and
      ((IsDef.of_mem_const 0 ⟨gSet, hgSet⟩).and ((zfDef_pairMem.toIsDef hN).relabel ![1, 4, 3]))))
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦ g.sUnion.sUnion.sep (Q u g)
  have hrecEq : ∀ u : ZFSet.{u}, wfRecStep step u = ZFSet.nameVal G u := fun u ↦ by
    induction u using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h u ih =>
      rw [wfRecStep_eq]; ext v; rw [ZFSet.mem_nameVal_iff]; simp only [step, Q, ZFSet.mem_sep]
      constructor
      · rintro ⟨_, σ, p, hσp, hpG, hpair⟩
        obtain ⟨⟨σ', _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hpair
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        exact ⟨σ, p, (hcode p).mp hpG, hσp, (ih σ (ZFSet.rank_lt_of_pair_mem hσp)).symm⟩
      · rintro ⟨σ, p, hpG, hσp, rfl⟩
        have hσtc : σ ∈ u.transitiveClosure :=
          (ZFSet.isTransitive_transitiveClosure u).mem_trans (ZFSet.mem_singleton.mpr rfl) <|
            (ZFSet.isTransitive_transitiveClosure u).mem_trans (ZFSet.mem_insert _ _)
              (ZFSet.subset_transitiveClosure u hσp)
        have hpair : ZFSet.pair σ (ZFSet.nameVal G σ) ∈ ZFSet.iUnion
            (fun y : u.transitiveClosure ↦ {ZFSet.pair y.1 (wfRecStep step y.1)}) :=
          ZFSet.mem_iUnion.mpr ⟨⟨σ, hσtc⟩,
            ZFSet.mem_singleton.mpr (by rw [ih σ (ZFSet.rank_lt_of_pair_mem hσp)])⟩
        exact ⟨ZFSet.right_mem_sUnion_sUnion hpair, σ, p, hσp, (hcode p).mpr hpG, hpair⟩
  obtain ⟨hmem, hdef⟩ := wfRecStep_sep hN (B := fun g ↦ g.sUnion.sUnion) (Q := Q)
    (fun _ hg ↦ hN.isRudimentaryClosed.sUnion_mem (hN.isRudimentaryClosed.sUnion_mem hg))
    hQdef (fun _ _ _ _ _ _ ⟨_, _, _, _, hσv⟩ ↦ ZFSet.right_mem_sUnion_sUnion hσv)
  exact ⟨fun τ hτ => hrecEq τ ▸ hmem τ hτ, hdef.congr fun xs => by rw [hrecEq]⟩

private theorem IsZFModel.nameVal_mem {N : ZFClass.{u}} (hN : N.IsZFModel)
    {G : Set ZFSet.{u}} {gSet : ZFSet.{u}} (hgSet : gSet ∈ N)
    (hcode : ∀ p, p ∈ gSet ↔ p ∈ G) {τ : ZFSet.{u}} (hτ : τ ∈ N) :
    ZFSet.nameVal G τ ∈ N :=
  (hN.nameVal_mem_and_def hgSet hcode).1 τ hτ

end TransitiveClosureAndRecursion

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingSyntax.lean#L31

/-! ### 2. Uniform First-Order Definability of `ForcesEq`, `ForcesMem`, and `Forces` -/

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingExtension.lean#L33
namespace ZFSet

private theorem isOrdinal_sUnion {A : ZFSet.{u}} (h : ∀ z ∈ A, z.IsOrdinal) : A.sUnion.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨fun u hu v hvu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact mem_sUnion.mpr ⟨α, hαA, (h α hαA).isTransitive.mem_trans hvu huα⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact ((h α hαA).mem huα).isTransitive

private theorem nameVal_upair {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G) (a b : ZFSet.{u}) :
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

private def pairName (one a b : ZFSet.{u}) : ZFSet.{u} :=
  {pair {pair a one} one, pair {pair a one, pair b one} one}

@[simp]
private theorem nameVal_pairName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (a b : ZFSet.{u}) :
    nameVal G (pairName one a b) = pair (nameVal G a) (nameVal G b) := by
  have hsing : ∀ x : ZFSet.{u}, nameVal G {pair x one} = {nameVal G x} := fun x ↦ by
    have h := nameVal_upair hone x x
    simpa [ZFSet.ext_iff] using h
  rw [pairName, nameVal_upair hone, hsing, nameVal_upair hone, pair]

end ZFSet

namespace ZFClass

private theorem subset_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M ⊆ M.genericExtension G := fun x hx ↦
  mem_genericExtension_iff.mpr
    ⟨ZFSet.checkName one x, hM.checkName_mem honeM hx, ZFSet.nameVal_checkName hG.2.1 x⟩

/-! ### 3. Relativized $\mathrm{ZF}$ Axioms in $M[G]$ -/

private theorem IsRudimentaryClosed.pairName_mem {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed)
    {one a b : ZFSet.{u}} (honeM : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) :
    ZFSet.pairName one a b ∈ M :=
  hrud.upair_mem (hrud.pair_mem (hrud.singleton_mem (hrud.pair_mem haM honeM)) honeM)
    (hrud.pair_mem (hrud.upair_mem (hrud.pair_mem haM honeM) (hrud.pair_mem hbM honeM)) honeM)

private theorem isDef_pairName {M : ZFClass.{u}} (hM : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M) :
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

private theorem isZFModel_genericExtension {M : ZFClass.{0}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{0}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFModel :=
  ((Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H2) ZFClass.IsZFModel (fun _ => Iff.rfl) M pSet leSet one ZFSet.nameVal (M.IsGenericFilter pSet leSet one) hM hpM hleM honeM hP (fun _ => Iff.rfl) (fun _ _ _ => ZFSet.mem_nameVal_iff)).1 G hG

private theorem exists_gSet_and_minimal {M : ZFClass.{0}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{0}} (hpM : pSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{0}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∃ gSet ∈ M.genericExtension G,
      (∀ p, p ∈ gSet ↔ p ∈ G) ∧
      ∀ N : ZFClass.{0}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N := by
  let hrud := hM.isRudimentaryClosed
  have hdG : IsDef M 2 (fun xs ↦
      ∃ c : M, c.1 = ZFSet.checkName one (xs 0).1 ∧ (xs 1).1 = ZFSet.pair c.1 (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (((hM.checkName_mem_and_def honeM).2.relabel ![1, 0]).and
      ((zfDef_isPair.toIsDef hM).relabel ![0, 1, 2]))
  have huniq : ∀ p : M, p.1 ∈ pSet → ∃! z : M,
      ∃ c : M, c.1 = ZFSet.checkName one p.1 ∧ z.1 = ZFSet.pair c.1 p.1 := fun p _ ↦ by
    have hcM := hM.checkName_mem honeM p.2
    refine ⟨⟨_, hrud.pair_mem hcM p.2⟩, ⟨⟨_, hcM⟩, rfl, rfl⟩,
      fun z ⟨c, hc, hz⟩ ↦ Subtype.ext (by dsimp only; rw [hz, hc])⟩
  obtain ⟨Gdot, hGdotM, hGdot⟩ := hdG.replacement hM.satisfiesReplacement hpM huniq
  let gSet : ZFSet.{0} := ZFSet.nameVal G Gdot
  have hcode : ∀ p, p ∈ gSet ↔ p ∈ G := fun p ↦ by
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨σ, q, hqG, hpair, rfl⟩
      obtain ⟨_, q', _, c, hc, hEq⟩ := (hGdot _).mp hpair
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rw [hc, ZFSet.nameVal_checkName hG.2.1]; exact hqG
    · intro hpG
      have hpp := hG.1 p hpG
      have hpM' := hM.isTransitiveClass.mem_of_mem hpM hpp
      have hcM := hM.checkName_mem honeM hpM'
      exact ⟨ZFSet.checkName one p, p, hpG,
        (hGdot _).mpr ⟨hrud.pair_mem hcM hpM', ⟨p, hpM'⟩, hpp, ⟨_, hcM⟩, rfl, rfl⟩,
        ZFSet.nameVal_checkName hG.2.1 p⟩
  refine ⟨gSet, mem_genericExtension_iff.mpr ⟨Gdot, hGdotM, rfl⟩, hcode,
    fun N hN hMN hgSetN y hy ↦ ?_⟩
  obtain ⟨τ, hτM, rfl⟩ := mem_genericExtension_iff.mp hy
  exact hN.isZFModel.nameVal_mem hgSetN hcode (hMN hτM)

end ZFClass

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L349
private def IsZFInjection (x y f : ZFSet.{0}) : Prop :=
  IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂

@[simp] private theorem isZFInjection_iff {x y f : ZFSet.{0}} : IsZFInjection x y f ↔
    IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂ := Iff.rfl

private theorem isZFInjection_empty (y : ZFSet.{0}) : IsZFInjection (∅ : ZFSet.{0}) y ∅ :=
  ⟨⟨empty_subset _, fun _ hz ↦ (notMem_empty _ hz).elim⟩, fun _ hz ↦ (notMem_empty _ hz).elim⟩

private def IsZFBijection (x y f : ZFSet.{0}) : Prop :=
  IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
  ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

@[simp] private theorem isZFBijection_iff {x y f : ZFSet.{0}} : IsZFBijection x y f ↔
    IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
    ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := Iff.rfl

private theorem IsZFBijection.isZFInjection {x y f : ZFSet.{0}} (hf : IsZFBijection x y f) :
    IsZFInjection x y f := ⟨hf.1, hf.2.1⟩

private theorem card_eq_of_isZFBijection {x y f : ZFSet.{0}} (hf : IsZFBijection x y f) :
    x.card = y.card := by
  classical
  have hex : ∀ a : x, ∃ b : y, pair a.1 b.1 ∈ f := fun a ↦
    let ⟨b, hp, _⟩ := hf.1.2 a.1 a.2; ⟨⟨b, (pair_mem_prod.mp (hf.1.1 hp)).2⟩, hp⟩
  let g : x → y := fun a ↦ Classical.choose (hex a)
  have hbij : Function.Bijective g :=
    ⟨fun a₁ a₂ h ↦ Subtype.ext <| hf.2.1 a₁.1 a₁.2 a₂.1 a₂.2 (g a₁).1
        (Classical.choose_spec (hex a₁)) (h ▸ Classical.choose_spec (hex a₂)),
     fun b ↦ let ⟨a, ha, hp⟩ := hf.2.2 b.1 b.2
        ⟨⟨a, ha⟩, Subtype.ext ((hf.1.2 a ha).unique (Classical.choose_spec (hex ⟨a, ha⟩)) hp)⟩⟩
  have hmk := Cardinal.mk_congr (Equiv.ofBijective g hbij)
  rw [cardinalMk_coe_sort, cardinalMk_coe_sort] at hmk; exact Cardinal.lift_inj.mp hmk

private def IsZFOrdRelIso (f ξ B R : ZFSet.{0}) : Prop :=
  ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
  ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
    pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R)

@[simp] private theorem isZFOrdRelIso_iff {f ξ B R : ZFSet.{0}} : IsZFOrdRelIso f ξ B R ↔
    ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
    ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
      pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R) := Iff.rfl

private theorem IsZFOrdRelIso.unique {f₁ f₂ ξ₁ ξ₂ B R : ZFSet.{0}}
    (h₁ : IsZFOrdRelIso f₁ ξ₁ B R) (h₂ : IsZFOrdRelIso f₂ ξ₂ B R) : ξ₁ = ξ₂ ∧ f₁ = f₂ := by
  have key : ∀ α : Ordinal.{0}, ∀ u₁ ∈ ξ₁, u₁.rank = α → ∀ u₂ ∈ ξ₂, ∀ v ∈ B,
      pair u₁ v ∈ f₁ → pair u₂ v ∈ f₂ → u₁ = u₂ := by
    intro α; induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro a₁ ha₁ hr₁ a₂ ha₂ b hb ha₁b ha₂b
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have hw₁ := h₁.1.isTransitive.mem_trans hw ha₁
        obtain ⟨c, hwc, _⟩ := h₁.2.1.2 w hw₁; have hcB := (pair_mem_prod.mp (h₁.2.1.1 hwc)).2
        obtain ⟨w', hw'₂, hw'c⟩ := h₂.2.2.1 c hcB
        exact (ih w.rank (hr₁ ▸ rank_lt_of_mem hw) w hw₁ rfl w' hw'₂ c hcB hwc hw'c) ▸
          (h₂.2.2.2 _ hw'₂ _ ha₂ _ hcB _ hb hw'c ha₂b).mpr
            ((h₁.2.2.2 _ hw₁ _ ha₁ _ hcB _ hb hwc ha₁b).mp hw)
      · have hw₂ := h₂.1.isTransitive.mem_trans hw ha₂
        obtain ⟨c, hwc, _⟩ := h₂.2.1.2 w hw₂; have hcB := (pair_mem_prod.mp (h₂.2.1.1 hwc)).2
        obtain ⟨w', hw'₁, hw'c⟩ := h₁.2.2.1 c hcB
        have hw'a₁ := (h₁.2.2.2 _ hw'₁ _ ha₁ _ hcB _ hb hw'c ha₁b).mpr
          ((h₂.2.2.2 _ hw₂ _ ha₂ _ hcB _ hb hwc ha₂b).mp hw)
        exact (ih w'.rank (hr₁ ▸ rank_lt_of_mem hw'a₁) w' hw'₁ rfl w hw₂ c hcB hw'c hwc).symm ▸
          hw'a₁
  have hsub : ∀ {g₁ g₂ η₁ η₂}, IsZFOrdRelIso g₁ η₁ B R → IsZFOrdRelIso g₂ η₂ B R →
      (∀ u₁ ∈ η₁, ∀ u₂ ∈ η₂, ∀ v ∈ B, pair u₁ v ∈ g₁ → pair u₂ v ∈ g₂ → u₁ = u₂) →
      η₁ ⊆ η₂ ∧ g₁ ⊆ g₂ := fun hg₁ hg₂ hk ↦
    ⟨fun u hu₁ ↦ let ⟨v, hp₁, _⟩ := hg₁.2.1.2 u hu₁
        let ⟨u₂, hu₂, hp₂⟩ := hg₂.2.2.1 v (pair_mem_prod.mp (hg₁.2.1.1 hp₁)).2
        hk u hu₁ u₂ hu₂ v (pair_mem_prod.mp (hg₁.2.1.1 hp₁)).2 hp₁ hp₂ ▸ hu₂,
     fun p hp₁ ↦ let ⟨u, hu₁, v, hv, hpeq⟩ := mem_prod.mp (hg₁.2.1.1 hp₁)
        let ⟨u₂, hu₂, hp₂⟩ := hg₂.2.2.1 v hv
        hpeq ▸ hk u hu₁ u₂ hu₂ v hv (hpeq ▸ hp₁) hp₂ ▸ hp₂⟩
  have h12 := hsub h₁ h₂ fun u₁ hu₁ ↦ key _ u₁ hu₁ rfl
  have h21 := hsub h₂ h₁ fun u₂ hu₂ u₁ hu₁ v hv hp₂ hp₁ ↦
    (key _ u₁ hu₁ rfl u₂ hu₂ v hv hp₁ hp₂).symm
  exact ⟨subset_antisymm h12.1 h21.1, subset_antisymm h12.2 h21.2⟩

end ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L30
namespace ZFClass

section BasicModelHelpers

private theorem zfDef_isZFInjection :
    ZFDef.{0} 3 (fun _ _ xs ↦ ZFSet.IsZFInjection (xs 0).1 (xs 1).1 (xs 2).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    have htr := hM.isTransitiveClass
    simp only [ZFSet.isZFInjection_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦
      ⟨fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦ h a₁.1 ha₁ a₂.1 ha₂ b.1 hb₁ hb₂,
       fun h a₁ ha₁ a₂ ha₂ b hb₁ hb₂ ↦
        h ⟨a₁, htr.mem_of_mem (xs 0).2 ha₁⟩ ha₁ ⟨a₂, htr.mem_of_mem (xs 0).2 ha₂⟩ ha₂
          ⟨b, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 2).2 hb₁)⟩ hb₁ hb₂⟩)
    (zfDef_isFunc.and (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 2).imp
      (ZFDef.all ((zfDef_pairMem.relabel ![2, 0, 5]).imp
        ((zfDef_pairMem.relabel ![1, 0, 5]).imp (ZFDef.of_eq 2 1)))))))))

private theorem zfDef_isZFOrdRelIso :
    ZFDef.{0} 4 (fun _ _ xs ↦ ZFSet.IsZFOrdRelIso (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
  ZFDef.congr (fun _ hM xs ↦ by
    have htr := hM.isTransitiveClass
    simp only [ZFSet.isZFOrdRelIso_iff, and_assoc, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
      ⟨fun h v hv ↦ let ⟨u, hu, hp⟩ := h v.1 hv; ⟨⟨u, htr.mem_of_mem (xs 1).2 hu⟩, hu, hp⟩,
       fun h v hv ↦ let ⟨u, hu, hp⟩ := h ⟨v, htr.mem_of_mem (xs 2).2 hv⟩ hv; ⟨u.1, hu, hp⟩⟩
      ⟨fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h u₁.1 hu₁ u₂.1 hu₂ v₁.1 hv₁ v₂.1 hv₂ hp₁ hp₂,
       fun h u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hp₁ hp₂ ↦
        h ⟨u₁, htr.mem_of_mem (xs 1).2 hu₁⟩ hu₁ ⟨u₂, htr.mem_of_mem (xs 1).2 hu₂⟩ hu₂
          ⟨v₁, htr.mem_of_mem (xs 2).2 hv₁⟩ hv₁ ⟨v₂, htr.mem_of_mem (xs 2).2 hv₂⟩ hv₂ hp₁ hp₂⟩)
    (((zfDef_isOrd.relabel ![1]).and (zfDef_isFunc.relabel ![1, 2, 0])).and
      ((ZFDef.all ((ZFDef.of_mem 0 3).imp
          (ZFDef.ex ((ZFDef.of_mem 0 3).and (zfDef_pairMem.relabel ![0, 1, 2]))))).and
        (ZFDef.all ((ZFDef.of_mem 0 2).imp (ZFDef.all ((ZFDef.of_mem 0 3).imp
          (ZFDef.all ((ZFDef.of_mem 0 5).imp (ZFDef.all ((ZFDef.of_mem 0 6).imp
            ((zfDef_pairMem.relabel ![3, 1, 4]).imp
              ((zfDef_pairMem.relabel ![2, 0, 4]).imp
                ((ZFDef.of_mem 3 2).iff (zfDef_pairMem.relabel ![1, 0, 7]))))))))))))))

private theorem IsZFModel.toZFSet_mem_of_le {M : ZFClass.{0}} (hM : M.IsZFModel)
    {α β : Ordinal.{0}} (hα : α.toZFSet ∈ M) (hβα : β ≤ α) : β.toZFSet ∈ M := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hα
  · exact hM.isTransitiveClass.mem_of_mem hα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

private theorem IsZFModel.add_one_toZFSet_mem {M : ZFClass.{0}} (hM : M.IsZFModel)
    {α : Ordinal.{0}} (hα : α.toZFSet ∈ M) : (α + 1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact hM.isRudimentaryClosed.insert_mem hα hα

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L135
end BasicModelHelpers

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L258
section WellOrdering

private theorem IsZFModel.exists_hartogs_ord {M : ZFClass.{0}} (hM : M.IsZFModel)
    {S : ZFSet.{0}} (hSM : S ∈ M) :
    ∃ η : Ordinal.{0}, η.toZFSet ∈ M ∧ ¬ ∃ f ∈ M, ZFSet.IsZFInjection η.toZFSet S f := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let hcomp := hM.satisfiesComprehension
  let W := (S.powerset.sep (· ∈ M)).prod ((S.prod S).powerset.sep (· ∈ M))
  have hWM : W ∈ M := hrud.prod_mem (hM.satisfiesPowerset S hSM)
    (hM.satisfiesPowerset (S.prod S) (hrud.prod_mem hSM hSM))
  let HartogsRel : M → M → Prop := fun w ξ ↦
    (∃ A R f : M, w.1 = ZFSet.pair A.1 R.1 ∧ ZFSet.IsZFOrdRelIso f.1 ξ.1 A.1 R.1) ∨
    ((¬ ∃ A R f η : M, w.1 = ZFSet.pair A.1 R.1 ∧ ZFSet.IsZFOrdRelIso f.1 η.1 A.1 R.1) ∧
      ξ.1 = ∅)
  have hdIso := zfDef_isZFOrdRelIso.toIsDef hM
  have hdPair := zfDef_isPair.toIsDef hM
  have hdHas : IsDef M 1 (fun xs ↦ ∃ A R f η : M,
      (xs 0).1 = ZFSet.pair A.1 R.1 ∧ ZFSet.IsZFOrdRelIso f.1 η.1 A.1 R.1) :=
    IsDef.congr (fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex
      ((hdPair.relabel ![3, 2, 4]).and (hdIso.relabel ![1, 0, 3, 2])))))
  have hdH : IsDef M 2 (fun xs ↦ HartogsRel (xs 0) (xs 1)) :=
    IsDef.congr (fun _ ↦ by
      simp only [HartogsRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    (IsDef.ex (IsDef.ex (IsDef.ex
      ((hdPair.relabel ![2, 1, 3]).and (hdIso.relabel ![0, 4, 2, 1]))))).or
      ((hdHas.relabel ![0]).not.and (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩))
  have huniq : ∀ w : M, w.1 ∈ W → ∃! ξ : M, HartogsRel w ξ := fun w _ ↦ by
    by_cases h : ∃ A R f η : M, w.1 = ZFSet.pair A.1 R.1 ∧ ZFSet.IsZFOrdRelIso f.1 η.1 A.1 R.1
    · obtain ⟨A, R, f, η, hw, hiso⟩ := h
      refine ⟨η, .inl ⟨A, R, f, hw, hiso⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A', R', f', hw', hiso'⟩ | ⟨hno, _⟩
      · obtain ⟨hA, hR⟩ := ZFSet.pair_injective (hw.symm.trans hw')
        rw [← hA, ← hR] at hiso'; exact Subtype.ext (hiso'.unique hiso).1
      · exact (hno ⟨A, R, f, η, hw, hiso⟩).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨h, rfl⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A, R, f, hw, hiso⟩ | ⟨_, h0⟩
      · exact (h ⟨A, R, f, ξ, hw, hiso⟩).elim
      · exact Subtype.ext h0
  obtain ⟨H, hHM, hH⟩ := hdH.replacement hM.satisfiesReplacement hWM huniq
  have hHord : ∀ z ∈ H, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, hrel⟩ := (hH z).mp hz
    rcases hrel with ⟨_, _, _, _, hiso⟩ | ⟨_, rfl⟩
    · exact hiso.1
    · exact Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0
  let U := H.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hHM
  have hUord : U.IsOrdinal := ZFSet.isOrdinal_sUnion hHord
  let η : Ordinal.{0} := U.rank + 1
  have hηM : η.toZFSet ∈ M := hM.add_one_toZFSet_mem (hUord.toZFSet_rank_eq.symm ▸ hUM)
  refine ⟨η, hηM, ?_⟩
  rintro ⟨g, hgM, hg⟩
  let A := S.sep (fun s ↦ ∃ α : M, α.1 ∈ η.toZFSet ∧ ZFSet.pair α.1 s ∈ g)
  have hAM : A ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsDef.ex ((IsDef.of_mem_const 0 ⟨_, hηM⟩).and
      (isDef_pairMem_const hM ⟨g, hgM⟩ 0 1))).sep_mem htr hcomp hSM
  let R := (S.prod S).sep (fun p ↦ ∃ a b α β : M,
    p = ZFSet.pair a.1 b.1 ∧ α.1 ∈ η.toZFSet ∧ β.1 ∈ η.toZFSet ∧ α.1 ∈ β.1 ∧
    ZFSet.pair α.1 a.1 ∈ g ∧ ZFSet.pair β.1 b.1 ∈ g)
  have hRM : R ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![3, 2, 4]).and <| (IsDef.of_mem_const 1 ⟨_, hηM⟩).and <|
      (IsDef.of_mem_const 0 ⟨_, hηM⟩).and <| (IsDef.of_mem 1 0).and <|
      (isDef_pairMem_const hM ⟨g, hgM⟩ 1 3).and
      (isDef_pairMem_const hM ⟨g, hgM⟩ 0 2))))).sep_mem htr hcomp (hrud.prod_mem hSM hSM)
  have hgIso : ZFSet.IsZFOrdRelIso g η.toZFSet A R := by
    refine ⟨ZFSet.isOrdinal_toZFSet η, ⟨fun p hp ↦ ?_, hg.1.2⟩,
      fun _ hv ↦ let ⟨_, u, hu, huv⟩ := ZFSet.mem_sep.mp hv; ⟨u.1, hu, huv⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.mem_sep.mpr
        ⟨hv, ⟨u, htr.mem_of_mem hηM hu⟩, hu, hp⟩⟩
    · rw [ZFSet.mem_sep]
      exact ⟨fun hlt ↦ ⟨ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.mem_sep.mp hv₁).1, (ZFSet.mem_sep.mp hv₂).1⟩,
          ⟨v₁, htr.mem_of_mem hAM hv₁⟩, ⟨v₂, htr.mem_of_mem hAM hv₂⟩,
          ⟨u₁, htr.mem_of_mem hηM hu₁⟩, ⟨u₂, htr.mem_of_mem hηM hu₂⟩,
          rfl, hu₁, hu₂, hlt, h1, h2⟩,
        fun ⟨_, a, b, α', β', hp, hα', hβ', hlt, ha, hb⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
          exact (hg.2 α'.1 hα' u₁ hu₁ a.1 ha h1) ▸ (hg.2 β'.1 hβ' u₂ hu₂ b.1 hb h2) ▸ hlt⟩
  have hηH : η.toZFSet ∈ H := (hH η.toZFSet).mpr
    ⟨hηM, ⟨ZFSet.pair A R, hrud.pair_mem hAM hRM⟩, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hAM⟩,
         ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hRM⟩⟩,
      .inl ⟨⟨A, hAM⟩, ⟨R, hRM⟩, ⟨g, hgM⟩, rfl, hgIso⟩⟩
  exact ZFSet.mem_irrefl U (by
    have h := ZFSet.mem_sUnion.mpr
      ⟨η.toZFSet, hηH, Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one U.rank)⟩
    rwa [hUord.toZFSet_rank_eq] at h)

private theorem IsZFCModel.exists_ord_bijection {M : ZFClass.{0}} (hM : M.IsZFCModel)
    {S : ZFSet.{0}} (hSM : S ∈ M) :
    ∃ α : Ordinal.{0}, α.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet S f := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  obtain ⟨η, hηM, hno⟩ := hZF.exists_hartogs_ord hSM
  let P := (S.powerset.sep (· ∈ M)).sep (fun A ↦ A ≠ ∅)
  have hPM : P ∈ M := (IsDef.congr (fun _ ↦ by simp) <|
    (IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).sep_mem htr hcomp
      (hZF.satisfiesPowerset S hSM)
  obtain ⟨c, hcM, hcF, hcMem⟩ :=
    hM.satisfiesChoice P hPM (fun h ↦ (ZFSet.mem_sep.mp h).2 rfl)
  let rem : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} := fun u g ↦
    S.sep (fun s ↦ ¬ ∃ w ∈ u, ZFSet.pair w s ∈ g)
  have hdefNotMem : IsDef M 3 fun xs ↦ ¬ ∃ w ∈ (xs 1).1, ZFSet.pair w (xs 0).1 ∈ (xs 2).1 :=
    (IsDef.ex ((IsDef.of_mem 0 2).and ((zfDef_pairMem.toIsDef hZF).relabel ![0, 1, 3]))).not.congr
      fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact not_congr ⟨fun ⟨w, hwu, hws⟩ ↦ ⟨⟨w, htr.mem_of_mem (xs 1).2 hwu⟩, hwu, hws⟩,
          fun ⟨w, hwu, hws⟩ ↦ ⟨w.1, hwu, hws⟩⟩
  have hdefNotMem' : IsDef M 3 fun xs ↦
      ¬ ∃ w ∈ ((xs ∘ Fin.succ) 0).1, ZFSet.pair w (xs 0).1 ∈ ((xs ∘ Fin.succ) 1).1 :=
    hdefNotMem.congr fun _ ↦ by
      simp only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hremM : ∀ u ∈ M, ∀ g ∈ M, rem u g ∈ M := fun u hu g hg ↦
    hZF.sep_mem_param hSM (P := fun ps s ↦ ¬ ∃ w ∈ (ps 0).1, ZFSet.pair w s ∈ (ps 1).1)
      hdefNotMem' ![⟨u, hu⟩, ⟨g, hg⟩]
  have hdefRem : IsDef M 3 fun xs ↦ (xs 0).1 = rem (xs 1).1 (xs 2).1 :=
    (hZF.isDef_eq_sep hSM (P := fun ps s ↦ ¬ ∃ w ∈ (ps 0).1, ZFSet.pair w s ∈ (ps 1).1)
      hdefNotMem').congr fun _ ↦ by
      simp only [rem, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  let step : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} := fun u g ↦
    if h : rem u g ∈ P then Classical.choose (hcF.2 (rem u g) h) else S
  have hstep_mem : ∀ u ∈ M, ∀ g ∈ M, step u g ∈ M := fun u hu g hg ↦ by
    dsimp only [step]; split_ifs with h
    · exact pair_right_mem_of_isTransitive htr
        (htr.mem_of_mem hcM (Classical.choose_spec (hcF.2 (rem u g) h)).1)
    · exact hSM
  have hstep_def : IsDef M 3 (fun xs ↦ (xs 2).1 = step (xs 0).1 (xs 1).1) := by
    refine IsDef.congr (fun xs ↦ ?_) <|
      IsDef.ex ((hdefRem.relabel ![0, 1, 2]).and <|
        (((IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and (IsDef.of_const_eq 3 ⟨S, hSM⟩)).or
         (((IsDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).and
           (isDef_pairMem_const hZF ⟨c, hcM⟩ 0 3))))
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hremP : rem (xs 0).1 (xs 1).1 ∈ P ↔ rem (xs 0).1 (xs 1).1 ≠ ∅ := by
      simp only [P, ZFSet.mem_sep, ZFSet.mem_powerset]
      exact ⟨(·.2), fun hne ↦ ⟨⟨ZFSet.sep_subset, hremM _ (xs 0).2 _ (xs 1).2⟩, hne⟩⟩
    constructor
    · intro hEq
      refine ⟨⟨rem (xs 0).1 (xs 1).1, hremM _ (xs 0).2 _ (xs 1).2⟩, rfl, ?_⟩
      dsimp only [step] at hEq; by_cases hp : rem (xs 0).1 (xs 1).1 ∈ P
      · simp only [hp, ↓reduceDIte] at hEq
        exact .inr ⟨hremP.mp hp, hEq ▸ (Classical.choose_spec (hcF.2 _ hp)).1⟩
      · simp only [hp, ↓reduceDIte] at hEq
        exact .inl ⟨not_not.mp (mt hremP.mpr hp), hEq⟩
    · rintro ⟨_, hw, ⟨h0, hS⟩ | ⟨hne, hmem⟩⟩
      · rw [hw] at h0; dsimp only [step]
        have hnot : rem (xs 0).1 (xs 1).1 ∉ P := mt hremP.mp (not_not.mpr h0)
        simp only [hnot, ↓reduceDIte]; exact hS
      · rw [hw] at hne hmem; dsimp only [step]
        have hp : rem (xs 0).1 (xs 1).1 ∈ P := hremP.mpr hne
        simp only [hp, ↓reduceDIte]
        exact (hcF.2 _ hp).unique hmem (Classical.choose_spec (hcF.2 _ hp)).1
  obtain ⟨hrecM, hrecDef⟩ := hZF.wfRecStep_mem_and_def hstep_mem hstep_def
  let f : Ordinal.{0} → ZFSet.{0} := fun β ↦ wfRecStep step β.toZFSet
  have hrem_f : ∀ β : Ordinal.{0}, ∀ s : ZFSet.{0},
      s ∈ rem β.toZFSet (ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
        {ZFSet.pair w.1 (wfRecStep step w.1)}) ↔ s ∈ S ∧ ∀ γ < β, f γ ≠ s := fun β s ↦ by
    simp only [rem, ZFSet.mem_sep, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    refine and_congr_right fun _ ↦ ⟨fun h γ hγ hEq ↦ ?_, fun h ⟨w, hwβ, ⟨w', _⟩, hpeq⟩ ↦ ?_⟩
    · have hγm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ
      exact h ⟨γ.toZFSet, hγm, ⟨γ.toZFSet, ZFSet.subset_transitiveClosure _ hγm⟩,
        congrArg (ZFSet.pair γ.toZFSet) hEq.symm⟩
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpeq
      obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwβ
      exact h γ hγβ rfl
  have hgraph_mem : ∀ A ∈ M, ∃ F ∈ M, ∀ p, p ∈ F ↔ ∃ u ∈ A, p = ZFSet.pair u (wfRecStep step u) :=
    fun A hAM ↦ by
      have hd : IsDef M 2 (fun xs ↦ (xs 1).1 = ZFSet.pair (xs 0).1 (wfRecStep step (xs 0).1)) :=
        IsDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun h ↦ ⟨⟨_, hrecM _ (xs 0).2⟩, rfl, h⟩, fun ⟨_, hv, hp⟩ ↦ hv ▸ hp⟩) <|
        IsDef.ex ((hrecDef.relabel ![1, 0]).and ((zfDef_isPair.toIsDef hZF).relabel ![1, 0, 2]))
      obtain ⟨F, hFM, hF⟩ := hd.replacement
        (P := fun u p ↦ p.1 = ZFSet.pair u.1 (wfRecStep step u.1)) hZF.satisfiesReplacement hAM
        (fun u _ ↦ ⟨⟨_, hrud.pair_mem u.2 (hrecM _ u.2)⟩, rfl, fun _ h ↦ Subtype.ext h⟩)
      exact ⟨F, hFM, fun p ↦ (hF p).trans ⟨fun ⟨_, u, hu, hp⟩ ↦ ⟨u.1, hu, hp⟩,
        fun ⟨u, hu, hp⟩ ↦ let huM := htr.mem_of_mem hAM hu
          ⟨hp ▸ hrud.pair_mem huM (hrecM _ huM), ⟨u, huM⟩, hu, hp⟩⟩⟩
  have hf_cases : ∀ β < η, (rem β.toZFSet (ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
      {ZFSet.pair w.1 (wfRecStep step w.1)}) = ∅ ∧ f β = S) ∨
      (f β ∈ S ∧ ∀ γ < β, f γ ≠ f β) := fun β hβη ↦ by
    let g := ZFSet.iUnion fun w : β.toZFSet.transitiveClosure ↦
      {ZFSet.pair w.1 (wfRecStep step w.1)}
    have hβM := hZF.toZFSet_mem_of_le hηM hβη.le
    have hfEq : f β = step β.toZFSet g := wfRecStep_eq step β.toZFSet
    have hgM : g ∈ M := by
      obtain ⟨G, hGM, hG⟩ := hgraph_mem _ (hZF.transitiveClosure_mem hβM)
      exact (ZFSet.ext fun p ↦ by rw [hG, ZFSet.mem_iUnion]; exact
        ⟨fun ⟨⟨w, hw⟩, hp⟩ ↦ ⟨w, hw, ZFSet.mem_singleton.mp hp⟩,
         fun ⟨w, hw, hp⟩ ↦ ⟨⟨w, hw⟩, ZFSet.mem_singleton.mpr hp⟩⟩ : g = G) ▸ hGM
    by_cases h0 : rem β.toZFSet g = ∅
    · refine .inl ⟨h0, ?_⟩
      rw [hfEq]; dsimp only [step]
      have hnot : rem β.toZFSet g ∉ P := fun hp ↦ (ZFSet.mem_sep.mp hp).2 h0
      simp only [hnot, ↓reduceDIte]
    · have hp : rem β.toZFSet g ∈ P := ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hremM _ hβM _ hgM⟩, h0⟩
      have hmem : f β ∈ rem β.toZFSet g := by
        rw [hfEq]; dsimp only [step]; simp only [hp, ↓reduceDIte]
        exact hcMem _ hp _ (Classical.choose_spec (hcF.2 _ hp)).1
      exact .inr ((hrem_f β (f β)).mp hmem)
  obtain ⟨F, hFM, hF⟩ := hgraph_mem _ hηM
  have hFiff : ∀ p, p ∈ F ↔ ∃ β < η, p = ZFSet.pair β.toZFSet (f β) := fun p ↦
    (hF p).trans ⟨fun ⟨_, hu, hp⟩ ↦ let ⟨β, hβ, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
        ⟨β, hβ, hp.trans (by rw [← e])⟩,
      fun ⟨β, hβ, hp⟩ ↦ ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, hp⟩⟩
  have hInjOn : ∀ γ ≤ η, (∀ β < γ, f β ≠ S) →
      ZFSet.IsZFInjection γ.toZFSet S ((γ.toZFSet.prod S).sep (· ∈ F)) := fun γ hγη hnotS ↦ by
    refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ h1 h2 ↦ ?_⟩
    · obtain ⟨β, hβγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      rcases hf_cases β (hβγ.trans_le hγη) with ⟨_, hEq⟩ | ⟨hS, _⟩
      · exact (hnotS β hβγ hEq).elim
      · refine ⟨f β, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hS⟩,
            (hFiff _).mpr ⟨β, hβγ.trans_le hγη, rfl⟩⟩, fun y hy ↦ ?_⟩
        obtain ⟨_, _, hp⟩ := (hFiff _).mp (ZFSet.mem_sep.mp hy).2
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hp
        rw [h2, Ordinal.toZFSet_injective h1]
    · obtain ⟨β₁, hβ₁, hp1⟩ := (hFiff _).mp (ZFSet.mem_sep.mp h1).2
      obtain ⟨β₂, hβ₂, hp2⟩ := (hFiff _).mp (ZFSet.mem_sep.mp h2).2
      obtain ⟨ea1, eb1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ea2, eb2⟩ := ZFSet.pair_injective hp2
      have h12 : β₁ = β₂ := by
        rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
        · rcases hf_cases β₂ hβ₂ with ⟨_, hEq⟩ | ⟨_, hne⟩
          · exact (hnotS β₂ (Ordinal.toZFSet_mem_toZFSet_iff.mp (ea2 ▸ ha₂)) hEq).elim
          · exact (hne β₁ hlt (eb1.symm.trans eb2)).elim
        · rfl
        · rcases hf_cases β₁ hβ₁ with ⟨_, hEq⟩ | ⟨_, hne⟩
          · exact (hnotS β₁ (Ordinal.toZFSet_mem_toZFSet_iff.mp (ea1 ▸ ha₁)) hEq).elim
          · exact (hne β₂ hgt (eb2.symm.trans eb1)).elim
      exact ea1.trans ((congrArg Ordinal.toZFSet h12).trans ea2.symm)
  let Hit : Set Ordinal.{0} := {β : Ordinal.{0} | β < η ∧ f β = S}
  have hexHit : Hit.Nonempty := by
    by_contra hne
    exact hno ⟨(η.toZFSet.prod S).sep (· ∈ F),
      (IsDef.of_mem_const 0 ⟨F, hFM⟩).sep_mem htr hcomp (hrud.prod_mem hηM hSM),
      hInjOn η le_rfl fun β hβη hEq ↦ hne ⟨β, hβη, hEq⟩⟩
  let α : Ordinal.{0} := WellFounded.min (wellFounded_lt (α := Ordinal.{0})) Hit hexHit
  obtain ⟨hαη, hfα⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{0})) Hit hexHit
  have hαM := hZF.toZFSet_mem_of_le hηM hαη.le
  have heInj := hInjOn α hαη.le fun β hβα hEq ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{0})) Hit ⟨hβα.trans hαη, hEq⟩ hβα
  refine ⟨α, hαM, (α.toZFSet.prod S).sep (· ∈ F),
    (IsDef.of_mem_const 0 ⟨F, hFM⟩).sep_mem htr hcomp (hrud.prod_mem hαM hSM),
    heInj.1, heInj.2, fun s hs ↦ ?_⟩
  rcases hf_cases α hαη with ⟨h0, _⟩ | ⟨hS, _⟩
  · have hsNot : s ∉ rem α.toZFSet (ZFSet.iUnion fun w : α.toZFSet.transitiveClosure ↦
        {ZFSet.pair w.1 (wfRecStep step w.1)}) := h0.symm ▸ ZFSet.notMem_empty s
    rw [hrem_f] at hsNot; push Not at hsNot
    obtain ⟨β, hβα, hβEq⟩ := hsNot hs
    exact ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, hs⟩,
        (hFiff _).mpr ⟨β, hβα.trans hαη, by rw [hβEq]⟩⟩⟩
  · exact (ZFSet.mem_irrefl S (hfα ▸ hS)).elim

private theorem IsZFModel.exists_isFunc_of_ord_surj {M : ZFClass.{0}} (hM : M.IsZFModel)
    {A B F : ZFSet.{0}} {α : Ordinal.{0}} (hAM : A ∈ M) (hBM : B ∈ M) (hFM : F ∈ M)
    (hαM : α.toZFSet ∈ M)
    (hFuniq : ∀ β y₁ y₂, ZFSet.pair β y₁ ∈ F → ZFSet.pair β y₂ ∈ F → y₁ = y₂)
    (hFsurj : ∀ y ∈ B, ∃ β < α, ZFSet.pair β.toZFSet y ∈ F)
    {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hdR : IsDef M 2 (fun xs ↦ R (xs 0).1 (xs 1).1))
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) :
    ∃ g ∈ M, ZFSet.IsFunc A B g ∧ ∀ a b, ZFSet.pair a b ∈ g → R a b := by
  let htr := hM.isTransitiveClass
  let g := (A.prod B).sep fun p ↦ ∃ a b β : M, p = ZFSet.pair a.1 b.1 ∧ a.1 ∈ A ∧ b.1 ∈ B ∧
    R a.1 b.1 ∧ β.1 ∈ α.toZFSet ∧ ZFSet.pair β.1 b.1 ∈ F ∧
    ∀ γ : M, γ.1 ∈ β.1 → ∀ b' : M, b'.1 ∈ B → ZFSet.pair γ.1 b'.1 ∈ F → ¬ R a.1 b'.1
  have hgM : g ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      ((zfDef_isPair.toIsDef hM).relabel ![2, 1, 3]).and <|
      (IsDef.of_mem_const 2 ⟨A, hAM⟩).and <|
      (IsDef.of_mem_const 1 ⟨B, hBM⟩).and <|
      (hdR.relabel ![2, 1]).and <|
      (IsDef.of_mem_const 0 ⟨_, hαM⟩).and <|
      (isDef_pairMem_const hM ⟨F, hFM⟩ 0 1).and <|
      IsDef.all ((IsDef.of_mem 0 1).imp <| IsDef.all ((IsDef.of_mem_const 0 ⟨B, hBM⟩).imp <|
        (isDef_pairMem_const hM ⟨F, hFM⟩ 1 0).imp (hdR.relabel ![4, 0]).not))))).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hBM)
  refine ⟨g, hgM, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · let Sa : Set Ordinal.{0} := {β | β < α ∧ ∃ b ∈ B, R a b ∧ ZFSet.pair β.toZFSet b ∈ F}
    have hSne : Sa.Nonempty := let ⟨b, hbB, hab⟩ := htot a ha; let ⟨β, hβα, hβb⟩ := hFsurj b hbB
      ⟨β, hβα, b, hbB, hab, hβb⟩
    let β := WellFounded.min (wellFounded_lt (α := Ordinal.{0})) Sa hSne
    obtain ⟨hβα, b, hbB, hab, hβb⟩ :=
      WellFounded.min_mem (wellFounded_lt (α := Ordinal.{0})) Sa hSne
    have hβm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα
    have hmin : ∀ γ : M, γ.1 ∈ β.toZFSet → ∀ b' : M, b'.1 ∈ B → ZFSet.pair γ.1 b'.1 ∈ F →
        ¬ R a b'.1 := fun γ hγ b' hb'B hγb' hab' ↦
      let ⟨δ, hδβ, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{0})) Sa
        ⟨hδβ.trans hβα, b'.1, hb'B, hab', hδEq ▸ hγb'⟩ hδβ
    refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hbB⟩,
        ⟨a, htr.mem_of_mem hAM ha⟩, ⟨b, htr.mem_of_mem hBM hbB⟩, ⟨_, htr.mem_of_mem hαM hβm⟩,
        rfl, ha, hbB, hab, hβm, hβb, hmin⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨_, a', b'', β', hpEq, _, hb''B, hab'', hβ'α, hβ'b'', hmin'⟩ := ZFSet.mem_sep.mp hb'
    obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hpEq
    rw [← haEq] at hab'' hmin'
    obtain ⟨δ, _, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ'α
    have hδβ : δ = β := by
      rcases lt_trichotomy δ β with hlt | hEq | hgt
      · exact (hmin β' (hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) b'' hb''B hβ'b'' hab'').elim
      · exact hEq
      · exact (hmin' ⟨_, htr.mem_of_mem hαM hβm⟩ (hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
          ⟨b, htr.mem_of_mem hBM hbB⟩ hbB hβb hab).elim
    exact hbEq.trans (hFuniq β.toZFSet b''.1 b ((hδβ ▸ hδEq) ▸ hβ'b'') hβb)
  · obtain ⟨_, a', b', _, hpEq, _, _, hab', _, _, _⟩ := ZFSet.mem_sep.mp hab
    obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hpEq
    exact haEq ▸ hbEq ▸ hab'

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L773
end WellOrdering

section GenericChoice

private theorem satisfiesChoice_genericExtension {M : ZFClass.{0}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{0}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesChoice := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hN := isZFModel_genericExtension hZF hP hpM hleM honeM hG
  let hrudN := hN.isRudimentaryClosed
  let hsub := subset_genericExtension hZF honeM hG
  intro x hxN h0notx
  have hsuN : x.sUnion ∈ M.genericExtension G := hrudN.sUnion_mem hxN
  obtain ⟨τ, hτM, hτEq⟩ := mem_genericExtension_iff.mp hsuN
  let D := τ.sUnion.sUnion
  have hDM : D ∈ M := hrud.sUnion_mem (hrud.sUnion_mem hτM)
  obtain ⟨α, hαM, e, heM, he⟩ := hM.exists_ord_bijection hDM
  have hdPair := zfDef_isPair.toIsDef hZF
  have hdCheck := (hZF.checkName_mem_and_def honeM).2
  have hdPN := isDef_pairName hZF honeM
  have hdefFdot : IsDef M 2 (fun xs ↦ ∃ β σ b pn : M,
      (xs 0).1 = ZFSet.pair β.1 σ.1 ∧ b.1 = ZFSet.checkName one β.1 ∧
      pn.1 = ZFSet.pairName one b.1 σ.1 ∧ (xs 1).1 = ZFSet.pair pn.1 one) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![3, 2, 4]).and <|
      (hdCheck.relabel ![3, 1]).and <|
      (hdPN.relabel ![1, 2, 0]).and
      ((hdPair.relabel ![1, 0, 2]).fix ⟨one, honeM⟩ |>.relabel ![0, 5]))))
  have huniqE : ∀ u : M, u.1 ∈ e → ∃! v : M, ∃ β σ b pn : M,
      u.1 = ZFSet.pair β.1 σ.1 ∧ b.1 = ZFSet.checkName one β.1 ∧
      pn.1 = ZFSet.pairName one b.1 σ.1 ∧ v.1 = ZFSet.pair pn.1 one := fun u hu ↦ by
    obtain ⟨β, hβα, σ, hσD, huEq⟩ := ZFSet.mem_prod.mp (he.1.1 hu)
    have hβM := htr.mem_of_mem hαM hβα
    have hσM := htr.mem_of_mem hDM hσD
    have hbM := hZF.checkName_mem honeM hβM
    have hpnM := hrud.pairName_mem honeM hbM hσM
    refine ⟨⟨ZFSet.pair (ZFSet.pairName one (ZFSet.checkName one β) σ) one,
        hrud.pair_mem hpnM honeM⟩,
      ⟨⟨β, hβM⟩, ⟨σ, hσM⟩, ⟨_, hbM⟩, ⟨_, hpnM⟩, huEq, rfl, rfl, rfl⟩,
      fun v ⟨β', σ', b', pn', huEq', hb', hpn', hv'⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (huEq.symm.trans huEq')
    exact Subtype.ext (by dsimp only; rw [hv', hpn', hb'])
  obtain ⟨Fdot, hFdotM, hFdot⟩ := hdefFdot.replacement hZF.satisfiesReplacement heM huniqE
  let F := ZFSet.nameVal G Fdot
  have hFN : F ∈ M.genericExtension G := mem_genericExtension_iff.mpr ⟨Fdot, hFdotM, rfl⟩
  have hFiff : ∀ β y, ZFSet.pair β y ∈ F ↔
      ∃ σ, ZFSet.pair β σ ∈ e ∧ ZFSet.nameVal G σ = y := fun β y ↦ by
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨π, q, _, hπq, hval⟩
      obtain ⟨_, u, hue, β', σ', b', pn', huEq, hb', hpn', hpEq⟩ := (hFdot _).mp hπq
      obtain ⟨hπEq, _⟩ := ZFSet.pair_injective hpEq
      rw [hπEq, hpn', hb', ZFSet.nameVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1] at hval
      obtain ⟨hβEq, hyEq⟩ := ZFSet.pair_injective hval
      exact ⟨σ'.1, hβEq.symm ▸ huEq ▸ hue, hyEq⟩
    · rintro ⟨σ, hβσ, rfl⟩
      have hβM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem heM hβσ)
      have hσM := pair_right_mem_of_isTransitive htr (htr.mem_of_mem heM hβσ)
      have hbM := hZF.checkName_mem honeM hβM
      have hpnM := hrud.pairName_mem honeM hbM hσM
      refine ⟨ZFSet.pairName one (ZFSet.checkName one β) σ, one, hG.2.1,
        (hFdot _).mpr ⟨hrud.pair_mem hpnM honeM, ⟨ZFSet.pair β σ, htr.mem_of_mem heM hβσ⟩, hβσ,
          ⟨β, hβM⟩, ⟨σ, hσM⟩, ⟨_, hbM⟩, ⟨_, hpnM⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [ZFSet.nameVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1]
  have hFuniq : ∀ β y₁ y₂, ZFSet.pair β y₁ ∈ F → ZFSet.pair β y₂ ∈ F → y₁ = y₂ :=
    fun β y₁ y₂ h1 h2 ↦ by
      obtain ⟨σ₁, he1, rfl⟩ := (hFiff β y₁).mp h1
      obtain ⟨σ₂, he2, rfl⟩ := (hFiff β y₂).mp h2
      rw [(he.1.2 β (ZFSet.pair_mem_prod.mp (he.1.1 he1)).1).unique he1 he2]
  have hFsurj : ∀ y ∈ x.sUnion, ∃ β < α, ZFSet.pair β.toZFSet y ∈ F := fun y hy ↦ by
    rw [← hτEq, ZFSet.mem_nameVal_iff] at hy
    obtain ⟨σ, p, _, hσp, rfl⟩ := hy
    obtain ⟨u, huα, huσ⟩ := he.2.2 σ (ZFSet.left_mem_sUnion_sUnion hσp)
    obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp huα
    exact ⟨β, hβα, (hFiff _ _).mpr ⟨σ, huσ, rfl⟩⟩
  obtain ⟨c, hcN, hcF, hcR⟩ := hN.exists_isFunc_of_ord_surj hxN hsuN hFN (hsub hαM) hFuniq hFsurj
    (R := fun a y ↦ y ∈ a) (IsDef.of_mem 1 0) fun a ha ↦ by
      have hne : ∃ y, y ∈ a := by
        by_contra! hemp
        exact h0notx ((ZFSet.ext fun z ↦ ⟨fun hz ↦ (hemp z hz).elim,
          fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩) ▸ ha)
      obtain ⟨y, hya⟩ := hne
      exact ⟨y, ZFSet.mem_sUnion.mpr ⟨a, ha, hya⟩, hya⟩
  exact ⟨c, hcN, hcF, fun a _ y hay ↦ hcR a y hay⟩

private theorem isZFCModel_genericExtension_proof {M : ZFClass.{0}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{0}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFCModel :=
  ⟨isZFModel_genericExtension hM.isZFModel hP hpM hleM honeM hG,
   satisfiesChoice_genericExtension hM hP hpM hleM honeM hG⟩

end GenericChoice

end ZFClass

end

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

private theorem exists_countable_representation {C : ZFClass.{0}} (hc : C.Countable)
    (hC : C.IsZFCModel) :
    ∃ (N : Type) (D : N → N → Prop), Countable N ∧ ModelsZFC D ∧
      ∃ k : TransitiveRepresentation D, Set.range k.toSet = C := by
  have : Countable C := hc.to_subtype
  let N := Shrink.{0} C
  let e : N ≃ C := (equivShrink.{0, 1} C).symm
  let D (x y : N) : Prop := (e x).val ∈ (e y).val
  let k : TransitiveRepresentation D := {
    toSet := Subtype.val ∘ e
    injective := Subtype.val_injective.comp e.injective
    mem_iff := Iff.rfl
    transitive := fun {a z} hz =>
      ⟨e.symm ⟨z, hC.isZFModel.isTransitiveClass (e a).property hz⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩ }
  refine ⟨N, D, e.injective.countable, modelsZFC_of_paperLibModel hC e, k, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hz
    exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem exists_countable_generic_model {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hM : Countable M) (hZ : ModelsZFC E)
    {pSet leSet one p₀ : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ Set.range j.toSet) (hleM : leSet ∈ Set.range j.toSet)
    (honeM : one ∈ Set.range j.toSet) (hp₀ : p₀ ∈ pSet) :
    ∃ G : Set ZFSet.{0}, p₀ ∈ G ∧ ZFClass.IsGenericFilter (Set.range j.toSet) pSet leSet one G ∧
      ∃ (N : Type) (D : N → N → Prop), Countable N ∧ ModelsZFC D ∧
        ∃ k : TransitiveRepresentation D,
          Set.range k.toSet = ZFClass.genericExtension (Set.range j.toSet) G ∧
          Set.range j.toSet ⊆ Set.range k.toSet ∧
          ∃ g : N, ∀ p : ZFSet.{0}, p ∈ k.toSet g ↔ p ∈ G := by
  let C : ZFClass.{0} := Set.range j.toSet
  have hc : C.Countable := Set.countable_range _
  have hC := j.paperLibModel_iff.mpr hZ
  obtain ⟨G, hpG, hG⟩ := ZFClass.exists_isGenericFilter_of_countable (M := C) hc hP hp₀
  let W : ZFClass.{0} := ZFClass.genericExtension C G
  have hW := ZFClass.isZFCModel_genericExtension_proof hC hP hpM hleM honeM hG
  have hCW : C ⊆ W := ZFClass.subset_genericExtension hC.isZFModel honeM hG
  obtain ⟨N, D, hNc, hNZ, k, hk⟩ := exists_countable_representation
    (ZFClass.countable_genericExtension_of_countable hc G) hW
  obtain ⟨g, hg, hgG, _⟩ := ZFClass.exists_gSet_and_minimal hC.isZFModel hpM honeM hG
  obtain ⟨g', he⟩ : g ∈ Set.range k.toSet := hk.symm ▸ hg
  exact ⟨G, hpG, hG, N, D, hNc, hNZ, k, hk, hk.symm ▸ hCW, g', fun p => he.symm ▸ hgG p⟩

end OMA.Mo271154.Ground
section FiniteConditions

open scoped Ordinal Cardinal

namespace ZFClass

variable {M : ZFClass.{0}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L443
private theorem IsRudimentaryClosed.natCast_toZFSet_mem (hrud : M.IsRudimentaryClosed) :
    ∀ n : ℕ, (n : Ordinal.{0}).toZFSet ∈ M
  | 0 => by simpa using hrud.empty_mem
  | n + 1 => by
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hrud.succ_mem (hrud.natCast_toZFSet_mem n)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelCombinatorics.lean#L90
private def IsModelFinite (M : ZFClass.{0}) (x : ZFSet.{0}) : Prop :=
  x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f

@[simp]
private theorem isModelFinite_iff {x : ZFSet.{0}} :
    M.IsModelFinite x ↔
      x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f := Iff.rfl

private theorem IsRudimentaryClosed.finite_subset_mem (hC : M.IsRudimentaryClosed)
    {X : ZFSet.{0}} (hfin : (X : Set ZFSet.{0}).Finite) (hsub : (X : Set ZFSet.{0}) ⊆ M) :
    X ∈ M := by
  classical
  have build (s : Finset ZFSet.{0}) : (↑s : Set ZFSet.{0}) ⊆ M →
      ∃ Y ∈ M, ∀ x, x ∈ Y ↔ x ∈ s := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, hC.empty_mem, by simp⟩
    | insert a s _ ih =>
      intro h
      obtain ⟨Y, hY, hmem⟩ := ih (fun x hx => h (Finset.mem_insert_of_mem hx))
      exact ⟨insert a Y, hC.insert_mem (h (Finset.mem_insert_self _ _)) hY, fun x => by
        rw [ZFSet.mem_insert_iff, Finset.mem_insert, hmem]⟩
  obtain ⟨Y, hY, hmem⟩ := build hfin.toFinset (by simpa using hsub)
  have he : Y = X := ZFSet.ext (fun x => (hmem x).trans hfin.mem_toFinset)
  exact he ▸ hY

private theorem IsZFModel.exists_bij_nat_of_card_eq (hC : M.IsZFModel)
    (n : ℕ) {X : ZFSet.{0}} (hX : X ∈ M) (hcard : X.card = (n : Cardinal.{0})) :
    ∃ f ∈ M, ZFSet.IsZFBijection X (n : Ordinal.{0}).toZFSet f := by
  classical
  let N := (n : Ordinal.{0}).toZFSet
  have hN := hC.isRudimentaryClosed.natCast_toZFSet_mem n
  have he : Cardinal.mk X = Cardinal.mk N := by
    rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Ordinal.card_nat, hcard]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  have hfin : Finite X := by
    apply Cardinal.mk_lt_aleph0_iff.mp
    rw [ZFSet.cardinalMk_coe_sort, hcard, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  let F (a : X) := ZFSet.pair a.val (e a).val
  let f := ZFSet.range F
  have hF {a b : ZFSet.{0}} : ZFSet.pair a b ∈ f ↔ ∃ x : X, x.val = a ∧ (e x).val = b := by
    rw [ZFSet.mem_range]
    exact exists_congr (fun _ => ZFSet.pair_inj)
  have hf : f ∈ M := hC.isRudimentaryClosed.finite_subset_mem
    (by simpa [f, ZFSet.coe_range] using Set.finite_range F)
    (fun z hz => by
      obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hz
      exact hC.isRudimentaryClosed.pair_mem (hC.isTransitiveClass hX a.property)
        (hC.isTransitiveClass hN (e a).property))
  refine ⟨f, hf, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨a.property, (e a).property⟩
  · intro a ha
    refine ⟨(e ⟨a, ha⟩).val, hF.mpr ⟨⟨a, ha⟩, rfl, rfl⟩, ?_⟩
    rintro b hb
    obtain ⟨x, hx, rfl⟩ := hF.mp hb
    exact congrArg (fun z : X => (e z).val) (Subtype.ext hx)
  · intro a ha b hb k hak hbk
    obtain ⟨x, rfl, h1⟩ := hF.mp hak
    obtain ⟨y, rfl, h2⟩ := hF.mp hbk
    exact congrArg Subtype.val (e.injective (Subtype.ext (h1.trans h2.symm)))
  · intro b hb
    let a := e.symm ⟨b, hb⟩
    exact ⟨a, a.property, hF.mpr ⟨a, rfl, congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩⟩

private theorem IsZFModel.isModelFinite_iff_card_lt_aleph0 (hZF : M.IsZFModel) {x : ZFSet.{0}} :
    M.IsModelFinite x ↔ x ∈ M ∧ x.card < ℵ₀ := by
  constructor
  · rintro ⟨hxM, m, hmω, f, _, hf⟩
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    have hc := ZFSet.card_eq_of_isZFBijection hf
    rw [Ordinal.card_toZFSet, Ordinal.card_nat] at hc
    exact ⟨hxM, hc ▸ Cardinal.natCast_lt_aleph0⟩
  · rintro ⟨hxM, hlt⟩
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    obtain ⟨f, hfM, hf⟩ := hZF.exists_bij_nat_of_card_eq n hxM hn
    exact ⟨hxM, (n : Ordinal.{0}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), f, hfM, hf⟩

end ZFClass

end FiniteConditions

namespace ZFClass

universe v

open scoped Cardinal Ordinal

private theorem zfDef_isEmpty : ZFDef.{0} 1 (fun _ _ xs => (xs 0).val = ∅) := by
  refine ((ZFDef.of_mem 0 1).not.all).congr fun _ hC xs => ?_
  symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h => ZFSet.ext fun z => iff_of_false
      (fun hz => h ⟨z, hC.isTransitiveClass (xs 0).property hz⟩ hz) (ZFSet.notMem_empty z),
    fun h z => h ▸ ZFSet.notMem_empty z.val⟩

private theorem zfDef_isSucc : ZFDef.{0} 2 (fun _ _ xs => (xs 1).val = insert (xs 0).val (xs 0).val) := by
  refine ((ZFDef.of_mem 0 2).iff ((ZFDef.of_eq 0 1).or (ZFDef.of_mem 0 1))).all.congr fun _ hC xs => ?_
  symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun h => ZFSet.ext fun z => ?_, fun h z => h ▸ ZFSet.mem_insert_iff⟩
  rw [ZFSet.mem_insert_iff]
  exact ⟨fun hz => (h ⟨z, hC.isTransitiveClass (xs 1).property hz⟩).mp hz,
    fun hz => (h ⟨z, hz.elim (fun he => he.symm ▸ (xs 0).property)
      (fun h => hC.isTransitiveClass (xs 0).property h)⟩).mpr hz⟩

private def InductiveSet (x : ZFSet.{0}) : Prop :=
  (∅ : ZFSet.{0}) ∈ x ∧ ∀ a ∈ x, insert a a ∈ x

private theorem zfDef_inductiveSet : ZFDef.{0} 1 (fun _ _ xs => InductiveSet (xs 0).val) := by
  refine ((ZFDef.ex ((zfDef_isEmpty.relabel ![0]).and (ZFDef.of_mem 0 1))).and
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.ex
      ((zfDef_isSucc.relabel ![1, 0]).and (ZFDef.of_mem 0 2)))))).congr fun _ hC xs => ?_
  symm
  simp only [InductiveSet, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr ⟨fun ⟨_, he, hx⟩ => he ▸ hx,
    fun hx => ⟨⟨_, hC.isRudimentaryClosed.empty_mem⟩, rfl, hx⟩⟩ ⟨?_, ?_⟩
  · intro h a ha
    obtain ⟨_, he, h⟩ := h ⟨a, hC.isTransitiveClass (xs 0).property ha⟩ ha
    exact he ▸ h
  · intro h a ha
    exact ⟨⟨_, hC.isRudimentaryClosed.insert_mem a.property a.property⟩, rfl, h _ ha⟩

private theorem zfDef_isOmega : ZFDef.{0} 1 (fun _ _ xs => (xs 0).val = ZFSet.omega) := by
  have hω : InductiveSet ZFSet.omega.{0} := ⟨ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩
  have hle {a : ZFSet.{0}} (ha : InductiveSet a) : ZFSet.omega ⊆ a := by
    intro x hx
    rw [ZFSet.omega_eq_toZFSet_omega0] at hx
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ
    clear hξ hx
    induction n with
    | zero => simpa using ha.1
    | succ n =>
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
      exact ha.2 _ ‹(n : Ordinal.{0}).toZFSet ∈ a›
  refine (zfDef_inductiveSet.and (ZFDef.all
    ((zfDef_inductiveSet.relabel ![0]).imp (zfDef_sub.relabel ![1, 0])))).congr fun _ hC xs => ?_
  symm
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨h, hmin⟩ => le_antisymm (hmin ⟨_, hC.isRudimentaryClosed.omega_mem⟩ hω) (hle h),
    fun h => ⟨h.symm ▸ hω, fun a ha => h.symm ▸ hle ha⟩⟩

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L673
private theorem zfDef_isZFBijection :
    ZFDef.{0} 3 (fun _ _ xs => ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) := by
  refine (zfDef_isZFInjection.and (ZFDef.all ((ZFDef.of_mem 0 2).imp
    (ZFDef.ex ((ZFDef.of_mem 0 2).and (zfDef_pairMem.relabel ![0, 1, 4])))))).congr fun _ hC xs => ?_
  symm
  simp only [ZFSet.isZFBijection_iff, ZFSet.isZFInjection_iff, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h b hb => let ⟨a, ha, h⟩ := h ⟨b, hC.isTransitiveClass (xs 1).property hb⟩ hb
      ⟨a.val, ha, h⟩,
     fun h b hb => let ⟨a, ha, h⟩ := h b.val hb
      ⟨⟨a, hC.isTransitiveClass (xs 0).property ha⟩, ha, h⟩⟩

private theorem zfDef_card_lt_aleph0 : ZFDef.{0} 1 (fun _ _ xs => (xs 0).val.card < ℵ₀) := by
  have hd := ZFDef.ex (n := 1) ((zfDef_isOmega.relabel ![0]).and (ZFDef.ex
    ((ZFDef.of_mem 0 1).and (ZFDef.ex (zfDef_isZFBijection.relabel ![3, 1, 0])))))
  refine hd.congr fun C hC xs => ?_
  symm
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_⟩
  · rintro ⟨o, ho, n, hn, f, hf⟩
    have hfin : C.IsModelFinite (xs 0).val := ⟨(xs 0).property, n.val,
      ZFSet.omega_eq_toZFSet_omega0 ▸ ho ▸ hn, f.val, f.property, hf⟩
    exact (hC.isModelFinite_iff_card_lt_aleph0.mp hfin).2
  · intro hf
    obtain ⟨_, n, hn, f, hfC, hf'⟩ := hC.isModelFinite_iff_card_lt_aleph0.mpr ⟨(xs 0).property, hf⟩
    have hn' := ZFSet.omega_eq_toZFSet_omega0.symm ▸ hn
    have hωC := hC.isRudimentaryClosed.omega_mem
    exact ⟨⟨_, hωC⟩, rfl, ⟨n, hC.isTransitiveClass hωC hn'⟩, hn', ⟨f, hfC⟩, hf'⟩

private theorem exists_finite_subset_name {G : Set ZFSet.{0}} {one B T : ZFSet.{0}}
    (hone : one ∈ G) (hT : T.card < ℵ₀)
    (hcover : ∀ y ∈ T, ∃ σ ∈ B, ZFSet.nameVal G σ = y) :
    ∃ τ, τ ⊆ B.prod {one} ∧ τ.card < ℵ₀ ∧ ZFSet.nameVal G τ = T := by
  classical
  have hfin : Finite T := Cardinal.mk_lt_aleph0_iff.mp (by
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt])
  choose a haB haVal using fun y : T => hcover y.val y.property
  let f (y : T) := (ZFSet.pair (a y) one)
  let τ := ZFSet.range f
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨haB y, ZFSet.mem_singleton.mpr rfl⟩
  · have hd : (τ : Set ZFSet.{0}).Finite := by
      simpa only [τ, ZFSet.coe_range] using Set.finite_range f
    have h : Cardinal.mk τ < ℵ₀ := Cardinal.mk_lt_aleph0_iff.mpr hd.to_subtype
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt] at h
  · ext z
    rw [ZFSet.mem_nameVal_iff]
    refine ⟨?_, fun hz => ⟨a ⟨z, hz⟩, one, hone, ZFSet.mem_range.mpr ⟨⟨z, hz⟩, rfl⟩,
      haVal ⟨z, hz⟩⟩⟩
    rintro ⟨σ, p, _, hσp, rfl⟩
    obtain ⟨y, he⟩ := ZFSet.mem_range.mp hσp
    have hσ := (ZFSet.pair_injective he).1
    rw [← hσ, haVal y]
    exact y.property

private theorem IsZFModel.exists_finite_subset_names {C : ZFClass.{0}} (hC : C.IsZFModel)
    {one B : ZFSet.{0}} (hone : one ∈ C) (hB : B ∈ C) :
    ∃ A ∈ C, (∀ τ, τ ∈ A ↔ τ ⊆ B.prod {one} ∧ τ.card < ℵ₀) ∧
      ∀ {G : Set ZFSet.{0}}, one ∈ G → ∀ T : ZFSet.{0}, T.card < ℵ₀ →
        (∀ y ∈ T, ∃ σ ∈ B, ZFSet.nameVal G σ = y) →
          ∃ τ ∈ A, ZFSet.nameVal G τ = T := by
  let P := B.prod {one}
  let Pow := P.powerset.sep (· ∈ C)
  let A := Pow.sep (fun z => z.card < ℵ₀)
  let hr := hC.isRudimentaryClosed
  have hP : P ∈ C := hr.prod_mem hB (hr.singleton_mem hone)
  have hA : A ∈ C := (zfDef_card_lt_aleph0.toIsDef hC).sep_mem hC.isTransitiveClass
    hC.satisfiesComprehension (hC.satisfiesPowerset P hP)
  have ha (τ : ZFSet.{0}) : τ ∈ A ↔ τ ⊆ P ∧ τ.card < ℵ₀ := by
    simp only [A, Pow, ZFSet.mem_sep, ZFSet.mem_powerset]
    refine ⟨fun ⟨⟨hp, _⟩, hf⟩ => ⟨hp, hf⟩, fun ⟨hp, hf⟩ => ⟨⟨hp, ?_⟩, hf⟩⟩
    have hfin : Finite τ := Cardinal.mk_lt_aleph0_iff.mp (by
      rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt])
    exact hr.finite_subset_mem (Set.toFinite _) (fun _ hz => hC.isTransitiveClass hP (hp hz))
  refine ⟨A, hA, ha, fun hG T hT hcover => ?_⟩
  obtain ⟨τ, hsub, hf, he⟩ := exists_finite_subset_name hG hT hcover
  exact ⟨τ, (ha τ).mpr ⟨hsub, hf⟩, he⟩

end ZFClass

namespace OMA.Mo271154.Ground

open scoped Cardinal Ordinal

private def ZFEndExt (r s t : ZFSet.{0}) : Prop :=
  s ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, ZFSet.pair y x ∈ r → y ∈ s

private def SpecializationCondition (t r p : ZFSet.{0}) : Prop :=
  p ⊆ t.prod ZFSet.omega ∧ p.card < ℵ₀ ∧
  (∀ x i j, ZFSet.pair x i ∈ p → ZFSet.pair x j ∈ p → i = j) ∧
  ∀ x y i, ZFEndExt r x y → ZFSet.pair x i ∈ p → ZFSet.pair y i ∈ p → x = y

private theorem SpecializationCondition.extend {t r p a : ZFSet.{0}}
    (hp : SpecializationCondition t r p) (ha : a ∈ t) :
    ∃ q, SpecializationCondition t r q ∧ p ⊆ q ∧ ∃ i, ZFSet.pair a i ∈ q := by
  classical
  by_cases h : ∃ i, ZFSet.pair a i ∈ p
  · exact ⟨p, hp, le_rfl, h⟩
  have hex : ∃ i ∈ ZFSet.omega, ∀ x, ZFSet.pair x i ∉ p := by
    by_contra! hbad
    have hfin : Finite p := by
      apply Cardinal.mk_lt_aleph0_iff.mp
      rw [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}]
      exact Cardinal.lift_lt.mpr hp.2.1
    let f (i : ZFSet.omega.{0}) : p := ⟨_, (hbad i.val i.property).choose_spec⟩
    have hfin' : Finite ZFSet.omega.{0} := Finite.of_injective f fun x y he =>
      Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val he)).2
    have hinj : Function.Injective (fun n : ℕ =>
        (⟨(n : Ordinal.{0}).toZFSet, by
          rw [ZFSet.omega_eq_toZFSet_omega0]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)⟩ : ZFSet.omega.{0})) := by
      intro m n he
      exact Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val he))
    exact @not_finite ℕ inferInstance (Finite.of_injective _ hinj)
  obtain ⟨i, hi, hi'⟩ := hex
  let q := insert (ZFSet.pair a i) p
  have hm {x j : ZFSet.{0}} : ZFSet.pair x j ∈ q ↔
      (x = a ∧ j = i) ∨ ZFSet.pair x j ∈ p := by
    rw [ZFSet.mem_insert_iff, ZFSet.pair_inj]
  have hcard : q.card < ℵ₀ := by
    rw [ZFSet.card_insert (hi' a)]
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hp.2.1
    rw [hn, ← Nat.cast_add_one]
    exact Cardinal.natCast_lt_aleph0
  refine ⟨q, ⟨?_, hcard, ?_, ?_⟩, fun _ hx => ZFSet.mem_insert_of_mem _ hx, i,
    ZFSet.mem_insert _ _⟩
  · intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨ha, hi⟩
    · exact hp.1 hz
  · intro x j k hj hk
    rcases hm.mp hj with ⟨rfl, rfl⟩ | hj'
    · rcases hm.mp hk with ⟨_, rfl⟩ | hk'
      · rfl
      · exact (h ⟨_, hk'⟩).elim
    · rcases hm.mp hk with ⟨rfl, rfl⟩ | hk'
      · exact (h ⟨_, hj'⟩).elim
      · exact hp.2.2.1 _ _ _ hj' hk'
  · intro x y j hxy hx hy
    rcases hm.mp hx with ⟨rfl, rfl⟩ | hx'
    · rcases hm.mp hy with ⟨he, _⟩ | hy'
      · exact he.symm
      · exact (hi' _ hy').elim
    · rcases hm.mp hy with ⟨rfl, rfl⟩ | hy'
      · exact (hi' _ hx').elim
      · exact hp.2.2.2 _ _ _ hxy hx' hy'

private theorem generic_specialization_union {C : ZFClass.{0}} {t r P L g : ZFSet.{0}}
    {G : Set ZFSet.{0}} (hG : ZFClass.IsGenericFilter C P L ∅ G)
    (hP : ∀ p, p ∈ P ↔ SpecializationCondition t r p)
    (hL : ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p)
    (hd : ∀ a ∈ t, (P.sep fun p => ∃ i, ZFSet.pair a i ∈ p) ∈ C)
    (hg : ∀ p, p ∈ g ↔ p ∈ G) :
    ZFSet.IsFunc t ZFSet.omega (ZFSet.sUnion g) ∧
      ∀ x y i, ZFEndExt r x y → ZFSet.pair x i ∈ ZFSet.sUnion g →
        ZFSet.pair y i ∈ ZFSet.sUnion g → x = y := by
  have hdir {x y : ZFSet.{0}} (hx : x ∈ ZFSet.sUnion g) (hy : y ∈ ZFSet.sUnion g) :
      ∃ s ∈ P, x ∈ s ∧ y ∈ s := by
    obtain ⟨p, hp, hxp⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨q, hq, hyq⟩ := ZFSet.mem_sUnion.mp hy
    have hpG := (hg _).mp hp
    have hqG := (hg _).mp hq
    obtain ⟨s, hsG, hsp, hsq⟩ := hG.2.2.2.1 p hpG q hqG
    have hs := hG.1 s hsG
    exact ⟨s, hs, (hL s hs p (hG.1 p hpG)).mp hsp hxp,
      (hL s hs q (hG.1 q hqG)).mp hsq hyq⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hzp⟩ := ZFSet.mem_sUnion.mp hz
    exact ((hP _).mp (hG.1 _ ((hg _).mp hp))).1 hzp
  · intro a ha
    let D := P.sep fun p => ∃ i, ZFSet.pair a i ∈ p
    have hdense : ∀ p ∈ P, ∃ d ∈ D, ZFSet.pair d p ∈ L := by
      intro p hp
      obtain ⟨q, hq, hsub, hi⟩ := ((hP _).mp hp).extend ha
      have hqP := (hP _).mpr hq
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hqP, hi⟩, (hL _ hqP _ hp).mpr hsub⟩
    obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D (hd a ha) ZFSet.sep_subset hdense
    obtain ⟨_, i, hi⟩ := ZFSet.mem_sep.mp hqD
    have hai : ZFSet.pair a i ∈ ZFSet.sUnion g := ZFSet.mem_sUnion.mpr ⟨q, (hg _).mpr hqG, hi⟩
    refine ⟨i, hai, fun j haj => ?_⟩
    obtain ⟨s, hs, hjs, his⟩ := hdir haj hai
    exact ((hP _).mp hs).2.2.1 _ _ _ hjs his
  · intro x y i hxy hx hy
    obtain ⟨s, hs, hxs, hys⟩ := hdir hx hy
    exact ((hP _).mp hs).2.2.2 _ _ _ hxy hxs hys

end OMA.Mo271154.Ground

namespace ZFClass

universe v

variable {C : ZFClass.{0}}

private theorem IsZFModel.isDef_isZFBijection (hC : C.IsZFModel) :
    IsDef C 3 (fun xs => ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) :=
  zfDef_isZFBijection.toIsDef hC

end ZFClass

namespace ZFClass

universe v

private theorem zfDef_subset_prod : ZFDef.{0} 3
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

open ZFClass OMA.S_mo_271154
open scoped Cardinal

private theorem zfDef_endExt :
    ZFDef.{0} 3 (fun _ _ xs => ZFEndExt (xs 0).val (xs 1).val (xs 2).val) := by
  refine ((zfDef_sub.relabel ![1, 2]).and
    (ZFDef.all (ZFDef.all ((ZFDef.of_mem 1 3).imp ((ZFDef.of_mem 0 4).imp
      ((zfDef_pairMem.relabel ![0, 1, 2]).imp (ZFDef.of_mem 0 3))))))).congr fun _ hC xs => ?_
  simp only [ZFEndExt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let ht := hC.isTransitiveClass
  exact and_congr_right fun _ => ⟨fun h x y hx hy => h x.val hx y.val hy,
    fun h x hx y hy => h ⟨x, ht (xs 1).property hx⟩ ⟨y, ht (xs 2).property hy⟩ hx hy⟩

private theorem zfDef_specializationCondition :
    ZFDef.{0} 3 (fun _ _ xs => SpecializationCondition (xs 1).val (xs 2).val (xs 0).val) := by
  have hdsub : ZFDef.{0} 3 (fun _ _ xs => (xs 0).val ⊆ (xs 1).val.prod ZFSet.omega) := by
    refine (ZFDef.ex ((zfDef_isOmega.relabel ![0]).and
      (zfDef_subset_prod.relabel ![1, 2, 0]))).congr fun _ hC xs => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h => ⟨⟨_, hC.isRudimentaryClosed.omega_mem⟩, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  refine (hdsub.and ((zfDef_card_lt_aleph0.relabel ![0]).and
    ((ZFDef.all (ZFDef.all (ZFDef.all
      ((zfDef_pairMem.relabel ![2, 1, 3]).imp ((zfDef_pairMem.relabel ![2, 0, 3]).imp
        (ZFDef.of_eq 1 0)))))).and
      (ZFDef.all (ZFDef.all (ZFDef.all
        ((zfDef_endExt.relabel ![5, 2, 1]).imp ((zfDef_pairMem.relabel ![2, 0, 3]).imp
          ((zfDef_pairMem.relabel ![1, 0, 3]).imp (ZFDef.of_eq 2 1)))))))))).congr fun C hC xs => ?_
  simp only [SpecializationCondition, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine ⟨fun h (x i j : C) => h x.val i.val j.val, fun h x i j hi hj => ?_⟩
    let ht := hC.isTransitiveClass
    have hi' := ht (xs 0).property hi
    have hj' := ht (xs 0).property hj
    exact h ⟨x, pair_left_mem_of_isTransitive ht hi'⟩ ⟨i, pair_right_mem_of_isTransitive ht hi'⟩
      ⟨j, pair_right_mem_of_isTransitive ht hj'⟩ hi hj
  · refine ⟨fun h (x y i : C) => h x.val y.val i.val, fun h x y i he hx hy => ?_⟩
    let ht := hC.isTransitiveClass
    have hx' := ht (xs 0).property hx
    have hy' := ht (xs 0).property hy
    exact h ⟨x, pair_left_mem_of_isTransitive ht hx'⟩ ⟨y, pair_left_mem_of_isTransitive ht hy'⟩
      ⟨i, pair_right_mem_of_isTransitive ht hx'⟩ he hx hy

/-- Bounded well-ordered subsets as seen by a transitive model. -/
private def ClassNode (C : ZFClass.{0}) (w r s : ZFSet.{0}) : Prop :=
  s ⊆ w ∧
    (∀ a : C, a.val ⊆ s → (∃ x : C, x.val ∈ a.val) →
      ∃ x : C, x.val ∈ a.val ∧ ∀ y : C, y.val ∈ a.val → (ZFSet.pair y.val x.val) ∉ r) ∧
    ∃ b : C, b.val ∈ w ∧ ∀ x : C, x.val ∈ s → (ZFSet.pair x.val b.val) ∈ r

private theorem zfDef_classNode : ZFDef.{0} 3
    (fun C _ xs => ClassNode C (xs 1).val (xs 2).val (xs 0).val) := by
  refine ((zfDef_sub.relabel ![0, 1]).and
    ((ZFDef.all ((zfDef_sub.relabel ![0, 1]).imp
      ((ZFDef.ex (ZFDef.of_mem 0 1)).imp
        (ZFDef.ex ((ZFDef.of_mem 0 1).and
          (ZFDef.all ((ZFDef.of_mem 0 2).imp (zfDef_pairMem.relabel ![0, 1, 5]).not))))))).and
      (ZFDef.ex ((ZFDef.of_mem 0 2).and
        (ZFDef.all ((ZFDef.of_mem 0 2).imp (zfDef_pairMem.relabel ![0, 1, 4]))))))).congr
      fun _ _ _ => by
    simp only [ClassNode, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem TransitiveRepresentation.classNode_iff {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) {w r s : M} :
    ClassNode (Set.range j.toSet) (j.toSet w) (j.toSet r) (j.toSet s) ↔
      Internal.InternalNode (E := E) w r s := by
  let C : ZFClass.{0} := Set.range j.toSet
  have ht : C.IsTransitiveClass := by
    rintro _ ⟨a, rfl⟩ _ hz
    exact j.transitive hz
  rw [j.internalNode_iff, ClassNode]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine ⟨?_, ?_⟩
    · rintro h a ha has ⟨x, hx⟩
      obtain ⟨b, hb, hmin⟩ := h ⟨a, ha⟩ has ⟨⟨x, ht ha hx⟩, hx⟩
      exact ⟨b.val, hb, fun y hy => hmin ⟨y, ht ha hy⟩ hy⟩
    · rintro h a has ⟨x, hx⟩
      obtain ⟨b, hb, hmin⟩ := h a.val a.property has ⟨x.val, hx⟩
      exact ⟨⟨b, ht a.property hb⟩, hb, fun y => hmin y.val⟩
  · exact ⟨fun ⟨b, hb, h⟩ => ⟨b.val, hb, fun x hx => h ⟨x, j.transitive hx⟩ hx⟩,
      fun ⟨b, hb, h⟩ => ⟨⟨b, j.transitive hb⟩, hb, fun x => h x.val⟩⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem IsDef.exists_sep_prod {C : ZFClass.{0}} (hC : C.IsZFModel) {A B : ZFSet.{0}}
    (hA : A ∈ C) (hB : B ∈ C) {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val)) :
    ∃ g ∈ C, g ⊆ A.prod B ∧ ∀ a b, ZFSet.pair a b ∈ g ↔ a ∈ A ∧ b ∈ B ∧ R a b := by
  let g := (A.prod B).sep (fun p => ∃ a b : C, p = ZFSet.pair a.val b.val ∧ R a.val b.val)
  have ht := hC.isTransitiveClass
  have hd : IsDef C 1 (fun xs => ∃ a b : C,
      (xs 0).val = ZFSet.pair a.val b.val ∧ R a.val b.val) := by
    exact IsDef.congr (fun _ => by simp) <|
      IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]).and
        (hR.relabel ![1, 0])))
  refine ⟨g, hd.sep_mem ht hC.satisfiesComprehension (hC.isRudimentaryClosed.prod_mem hA hB),
    ZFSet.sep_subset, fun a b => ?_⟩
  simp only [g, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨?_, fun ⟨ha, hb, hab⟩ => ⟨⟨ha, hb⟩, ⟨a, ht hA ha⟩, ⟨b, ht hB hb⟩, rfl, hab⟩⟩
  rintro ⟨⟨ha, hb⟩, a', b', he, hr⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective he
  exact ⟨ha, hb, h1.symm ▸ h2.symm ▸ hr⟩

private theorem IsZFModel.exists_reverse_subset_order {C : ZFClass.{0}}
    (hC : C.IsZFModel) {P : ZFSet.{0}} (hP : P ∈ C) (hEmpty : (∅ : ZFSet.{0}) ∈ P) :
    ∃ L ∈ C, ZFSet.IsZFForcingPoset P L ∅ ∧
      ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p := by
  obtain ⟨L, hL, hsub, hLmem⟩ := IsDef.exists_sep_prod hC hP hP (R := fun p q => q ⊆ p)
    ((zfDef_sub.toIsDef hC).relabel ![1, 0])
  have hOrder (p : ZFSet.{0}) (hp : p ∈ P) (q : ZFSet.{0}) (hq : q ∈ P) :
      ZFSet.pair p q ∈ L ↔ q ⊆ p := (hLmem p q).trans (by simp [hp, hq])
  refine ⟨L, hL, ⟨hEmpty, hsub, fun p hp => (hOrder p hp p hp).mpr le_rfl, ?_,
    fun p hp => (hOrder p hp ∅ hEmpty).mpr (ZFSet.empty_subset _)⟩, hOrder⟩
  intro p hp q hq r hr hpq hqr
  exact (hOrder p hp r hr).mpr (((hOrder q hq r hr).mp hqr).trans ((hOrder p hp q hq).mp hpq))

end ZFClass

namespace OMA.Mo271154.Ground

open scoped Cardinal
open ZFClass

section SpecializingForcing

variable {C : ZFClass.{0}} (hC : ZFClass.IsZFModel C)

include hC

private theorem exists_specialization_forcing {t r : ZFSet.{0}} (ht : t ∈ C) (hr : r ∈ C) :
    ∃ P ∈ C, ∃ L ∈ C, ZFSet.IsZFForcingPoset P L ∅ ∧
      (∀ p, p ∈ P ↔ SpecializationCondition t r p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) ∧
      ∀ a ∈ t, (P.sep fun p => ∃ i, ZFSet.pair a i ∈ p) ∈ C := by
  classical
  let htr := hC.isTransitiveClass
  let hru := hC.isRudimentaryClosed
  let sep := hC.satisfiesComprehension
  let A := t.prod ZFSet.omega
  have hA : A ∈ C := hru.prod_mem ht hru.omega_mem
  let B := A.powerset.sep (· ∈ C)
  have hB : B ∈ C := hC.satisfiesPowerset _ hA
  let P := B.sep (SpecializationCondition t r)
  have hd : IsDef C 1 (fun xs => SpecializationCondition t r (xs 0).val) :=
    (((zfDef_specializationCondition.toIsDef hC).relabel ![2, 0, 1]).fix ⟨t, ht⟩).fix ⟨r, hr⟩
  have hPC : P ∈ C := hd.sep_mem htr sep hB
  have hpIff (p : ZFSet.{0}) : p ∈ P ↔ SpecializationCondition t r p := by
    rw [ZFSet.mem_sep]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    have hfin : Finite p := by
      apply Cardinal.mk_lt_aleph0_iff.mp
      rw [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}]
      exact Cardinal.lift_lt.mpr hp.2.1
    have hpC : p ∈ C := hru.finite_subset_mem (Set.toFinite _) (fun z hz => htr hA (hp.1 hz))
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hp.1, hpC⟩
  have h₀ : (∅ : ZFSet.{0}) ∈ P := (hpIff _).mpr
    ⟨ZFSet.empty_subset _, by rw [ZFSet.card_empty]; exact Cardinal.aleph0_pos, fun _ _ _ h => (ZFSet.notMem_empty _ h).elim,
      fun _ _ _ _ h => (ZFSet.notMem_empty _ h).elim⟩
  obtain ⟨L, hLC, hposet, hLIff⟩ := hC.exists_reverse_subset_order hPC h₀
  refine ⟨P, hPC, L, hLC, hposet, hpIff, hLIff, fun a ha => ?_⟩
  have aC := htr ht ha
  have hd : IsDef C 1 (fun xs => ∃ i, ZFSet.pair a i ∈ (xs 0).val) := by
    exact IsDef.congr (fun xs => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, pair_right_mem_of_isTransitive htr (htr (xs 0).property hi)⟩, hi⟩,
        fun ⟨i, hi⟩ => ⟨i.val, hi⟩⟩) <|
      IsDef.ex ((zfDef_pairMem.toIsDef hC).fix ⟨a, aC⟩)
  exact hd.sep_mem htr sep hPC

end SpecializingForcing

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} {V : Type}

private def OneToOne (f : M) : Prop :=
  ∀ x y z, Relates E f x z → Relates E f y z → x = y

private theorem fo_oneToOne (f : M ⊕ V) :
    FO E (fun v => OneToOne (E := E) (value v f)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let y : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let z : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let f' := older (older (older f))
  exact ((fo_relates (E := E) f' (older (older x)) z).imp
    ((fo_relates f' (older y) z).imp (fo_eq (older (older x)) (older y)))).forall₁.forall₁.forall₁.congr
      (fun v => by simp [OneToOne, x, y, z, f'])

private theorem injects_union_of_countable (hZ : ModelsZFC E) {A U K w : M}
    (hU : UnionOf E U A) (hA : Injects E A K)
    (hcount : ∀ a, E a A → Injects E a w)
    (hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n K ∧ E m w ∧ OrderedPairOf E z n m) →
      Injects E p K) : Injects E U K := by
  obtain ⟨k, hk, hkinj⟩ := hA
  obtain ⟨uw, huw⟩ := exists_product hZ U w
  obtain ⟨B, hB⟩ := hZ.powerSet uw
  let Good (a f : M) := FunctionFrom E f a w ∧ OneToOne (E := E) f
  have hd : FO E (fun v : Fin 2 → M => Good (v 0) (v 1)) :=
    ((fo_functionFrom (E := E) (Sum.inr 1) (Sum.inr 0) (Sum.inl w)).and
      (fo_oneToOne (Sum.inr 1))).congr (fun _ => Iff.rfl)
  obtain ⟨F, hF, hFGood⟩ := definable_choice_function hZ hd
    (a := A) (b := B) (fun a ha => by
      obtain ⟨f, hf, hi⟩ := hcount a ha
      refine ⟨f, (hB f).mpr ?_, hf, hi⟩
      intro p hp
      obtain ⟨x, y, hx, hy, hxy⟩ := hf.1 p hp
      exact (huw p).mpr ⟨x, y, (hU x).mpr ⟨a, ha, hx⟩, hy, hxy⟩)
  obtain ⟨S, hS, hSmem⟩ := definable_choice_function hZ
    (a := U) (b := A) (P := fun x a => E x a)
    (fo_mem (Sum.inr 0) (Sum.inr 1)) (fun x hx => (hU x).mp hx)
  obtain ⟨kw, hkw⟩ := exists_product hZ K w
  let Code (x p : M) := ∃ a f n m, Relates E S x a ∧ Relates E F a f ∧
    Relates E k a n ∧ Relates E f x m ∧ OrderedPairOf E p n m
  have hCode : FO E (fun v : Fin 2 → M => Code (v 0) (v 1)) := by
    let a : M ⊕ (Fin 2 ⊕ Unit) := fresh
    let f : M ⊕ ((Fin 2 ⊕ Unit) ⊕ Unit) := fresh
    let n : M ⊕ (((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
    let m : M ⊕ ((((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
    let a' := older (older (older a))
    let f' := older (older f)
    let x := older (older (older (older (Sum.inr (0 : Fin 2) : M ⊕ Fin 2))))
    let p := older (older (older (older (Sum.inr (1 : Fin 2) : M ⊕ Fin 2))))
    have h := (fo_relates (E := E) (Sum.inl S) x a').and
      ((fo_relates (Sum.inl F) a' f').and ((fo_relates (Sum.inl k) a' (older n)).and
        ((fo_relates f' x m).and (fo_orderedPair p (older n) m))))
    exact h.exists₁.exists₁.exists₁.exists₁.congr
      (fun _ => by simp [Code, a', f', x, p, a, f, n, m])
  obtain ⟨g, hg, hg'⟩ := definable_function_graph hZ hCode (a := U) (b := kw)
    (fun x hx => by
      obtain ⟨a, ⟨ha, hxa⟩, _⟩ := hS.2 x hx
      obtain ⟨f, ⟨_, haf⟩, _⟩ := hF.2 a ha
      obtain ⟨n, ⟨hn, han⟩, _⟩ := hk.2 a ha
      obtain ⟨m, ⟨hm, hxm⟩, _⟩ := (hFGood a f haf).1.2 x (hSmem x a hxa)
      obtain ⟨p, hp, huniq⟩ := orderedPair_existsUnique hZ n m
      refine ⟨p, ⟨(hkw p).mpr ⟨n, m, hn, hm, hp⟩, a, f, n, m, hxa, haf, han, hxm, hp⟩, ?_⟩
      rintro q ⟨_, b, f', n', m', hxb, hbf', hbn', hxm', hq⟩
      have he := functionFrom_value_unique hS hxb hxa
      subst b
      have he := functionFrom_value_unique hF hbf' haf
      subst f'
      have he := functionFrom_value_unique hk hbn' han
      subst n'
      have he := functionFrom_value_unique (hFGood a f haf).1 hxm' hxm
      subst m'
      exact huniq q hq)
  apply injects_trans hZ _ (hpair kw hkw)
  refine ⟨g, hg, fun x y p hx hy => ?_⟩
  obtain ⟨a, f, n, m, hxa, haf, han, hxm, hp⟩ := ((hg' _ _).mp hx).2.2
  obtain ⟨b, f', n', m', hyb, hbf', hbn', hym', hp'⟩ := ((hg' _ _).mp hy).2.2
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp hp'
  have he := hkinj a b _ han hbn'
  subst b
  have he := functionFrom_value_unique hF hbf' haf
  subst f'
  exact (hFGood a f haf).2 x y m hxm hym'

end OMA.Mo271154.Internal

open FirstOrder FirstOrder.Language

namespace ZFClass

section Covering

universe v

variable {C : ZFClass.{0}}

private def HasCodedCCC (C : ZFClass.{0}) (P L : ZFSet.{0}) : Prop :=
  ∀ U ∈ C, U ⊆ P →
    (∀ p ∈ U, ∀ q ∈ U, p ≠ q →
      ¬ ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L) →
    ∃ g ∈ C, ZFSet.IsZFInjection U ZFSet.omega g

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L743
private theorem IsZFCModel.exists_isFunc_of_isDef_rel (hC : C.IsZFCModel)
    {A B : ZFSet.{0}} (hA : A ∈ C) (hB : B ∈ C)
    {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val))
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) :
    ∃ g ∈ C, ZFSet.IsFunc A B g ∧ ∀ a b, ZFSet.pair a b ∈ g → R a b := by
  obtain ⟨α, hαM, F, hFM, hF⟩ := hC.exists_ord_bijection hB
  exact hC.isZFModel.exists_isFunc_of_ord_surj hA hB hFM hαM
    (fun β _ _ h1 h2 =>
      (hF.1.2 β (ZFSet.pair_mem_prod.mp (hF.1.1 h1)).1).unique h1 h2)
    (fun y hy =>
      let ⟨z, hz, hzy⟩ := hF.2.2 y hy
      let ⟨β, hβα, he⟩ := Ordinal.mem_toZFSet_iff.mp hz
      ⟨β, hβα, he ▸ hzy⟩) hR htot

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingPreservation.lean#L183

private theorem IsZFModel.exists_function_composition {C : ZFClass.{0}} (hC : C.IsZFModel)
    {A B D f g : ZFSet.{0}}
    (hA : A ∈ C) (hB : B ∈ C) (hD : D ∈ C) (hfC : f ∈ C) (hgC : g ∈ C)
    (hf : ZFSet.IsFunc A B f) (hg : ZFSet.IsFunc B D g) :
    ∃ k ∈ C, ZFSet.IsFunc A D k ∧ ∀ a d, ZFSet.pair a d ∈ k ↔ ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b d ∈ g := by
  let R (a d : ZFSet.{0}) := ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b d ∈ g
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) :=
    IsDef.ex_mem (P := fun b xs => ZFSet.pair (xs 0).val b ∈ f ∧ ZFSet.pair b (xs 1).val ∈ g)
      hC.isTransitiveClass ⟨B, hB⟩ ((isDef_pairMem_const hC ⟨f, hfC⟩ 1 0).and
        (isDef_pairMem_const hC ⟨g, hgC⟩ 0 2))
  obtain ⟨k, hkC, hksub, hk⟩ := IsDef.exists_sep_prod hC hA hD hd
  have hgraph (a d : ZFSet.{0}) : ZFSet.pair a d ∈ k ↔ R a d := by
    refine (hk a d).trans ⟨fun ⟨_, _, h⟩ => h, fun ⟨b, hb, h₁, h₂⟩ => ?_⟩
    exact ⟨(ZFSet.pair_mem_prod.mp (hf.1 h₁)).1, (ZFSet.pair_mem_prod.mp (hg.1 h₂)).2, b, hb, h₁, h₂⟩
  refine ⟨k, hkC, ⟨hksub, ?_⟩, hgraph⟩
  intro a ha
  obtain ⟨b, hab, _⟩ := hf.2 a ha
  have hb := (ZFSet.pair_mem_prod.mp (hf.1 hab)).2
  obtain ⟨d, hbd, _⟩ := hg.2 b hb
  refine ⟨d, (hgraph _ _).mpr ⟨b, hb, hab, hbd⟩, fun d' hd' => ?_⟩
  obtain ⟨b', _, hab', hbd'⟩ := (hgraph a d').mp hd'
  have e := (hf.2 a ha).unique hab' hab
  exact (hg.2 b hb).unique (e ▸ hbd') hbd

private theorem compose_injections (hC : C.IsZFModel) {A B D f g : ZFSet.{0}}
    (hA : A ∈ C) (hB : B ∈ C) (hD : D ∈ C) (hfC : f ∈ C) (hgC : g ∈ C)
    (hf : ZFSet.IsZFInjection A B f) (hg : ZFSet.IsZFInjection B D g) :
    ∃ k ∈ C, ZFSet.IsZFInjection A D k := by
  obtain ⟨k, hk, hkf, hread⟩ := hC.exists_function_composition hA hB hD hfC hgC hf.1 hg.1
  refine ⟨k, hk, hkf, fun a ha a' ha' d had ha'd => ?_⟩
  obtain ⟨b, hb, hab, hbd⟩ := (hread a d).mp had
  obtain ⟨b', hb', ha'b', hb'd⟩ := (hread a' d).mp ha'd
  have he := hg.2 b hb b' hb' d hbd hb'd
  exact hf.2 a ha a' ha' b hab (he.symm ▸ ha'b')

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingPreservation.lean#L246
private theorem exists_countable_fiber_cover {M : Type} {E : M → M → Prop} (j : OMA.Mo271154.Ground.TransitiveRepresentation E)
    (hc : Countable M) (hZ : OMA.S_mo_271154.ModelsZFC E)
    {P L one A B τ : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ (Set.range j.toSet)) (hLC : L ∈ (Set.range j.toSet)) (hone : one ∈ (Set.range j.toSet)) (hcc : ZFClass.HasCodedCCC (Set.range j.toSet) P L)
    (hA : A ∈ (Set.range j.toSet)) (hB : B ∈ (Set.range j.toSet)) (hτ : τ ∈ (Set.range j.toSet))
    {G : Set ZFSet.{0}} (hG : ZFClass.IsGenericFilter (Set.range j.toSet) P L one G)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G τ)) :
    ∃ F ∈ (Set.range j.toSet), ZFSet.nameVal G τ ⊆ F ∧ F ⊆ A.prod B ∧
      ∀ a ∈ A, ∃ g ∈ (Set.range j.toSet), ZFSet.IsZFInjection
        (B.sep (fun b => ZFSet.pair a b ∈ F)) ZFSet.omega g :=
  ((Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H4) M E j.toSet _ rfl j.injective (fun a b => j.mem_iff) (fun a z => j.transitive) hZ P L one ZFSet.nameVal (ZFClass.IsGenericFilter (Set.range j.toSet) P L one) (fun x g => g ∈ (Set.range j.toSet) ∧ ZFSet.IsZFInjection x ZFSet.omega g) hPC hLC hone hP (fun _ => Iff.rfl) (fun _ _ _ => ZFSet.mem_nameVal_iff) (fun _ _ => Iff.rfl)).2 hc hcc A hA B hB τ hτ G hG hf

end Covering

end ZFClass

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

private theorem injects_range_of_countable_fibers (hZ : ModelsZFC E) {A B F U K w : M}
    (hU : ∀ y, E y U ↔ E y B ∧ ∃ x, E x A ∧ Relates E F x y)
    (hA : Injects E A K)
    (hcount : ∀ x, E x A → ∀ a, (∀ y, E y a ↔ E y B ∧ Relates E F x y) →
      Injects E a w)
    (hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n K ∧ E m w ∧ OrderedPairOf E z n m) →
      Injects E p K) : Injects E U K := by
  let Fiber (x a : M) := ∀ y, E y a ↔ E y B ∧ Relates E F x y
  have hd : FO E (fun v : Fin 2 → M => Fiber (v 0) (v 1)) :=
    ((fo_mem fresh (older (Sum.inr 1))).iff ((fo_mem fresh (Sum.inl B)).and
      (fo_relates (Sum.inl F) (older (Sum.inr 0)) fresh))).forall₁.congr
      (fun _ => by simp [Fiber])
  have huniq (x : M) : ∃! a, Fiber x a := by
    obtain ⟨a, ha⟩ := separate hZ (P := fun y => Relates E F x y)
      (fo_relates (Sum.inl F) (Sum.inl x) (Sum.inr 0)) B
    exact ⟨a, ha, fun b hb => hZ.extensionality b a (fun y => (hb y).trans (ha y).symm)⟩
  obtain ⟨C, hC⟩ := hZ.separationAndReplacement.2 {p : M × M | Fiber p.1 p.2}
    hd.definable A (fun x _ => huniq x)
  obtain ⟨g, hg, hg'⟩ := definable_choice_function hZ
    (a := C) (b := A) (P := fun a x => Fiber x a) (hd.eval₂ (Sum.inr 1) (Sum.inr 0))
    (fun a ha => (hC a).mp ha)
  have hCA : Injects E C A :=
    ⟨g, hg, fun a b x ha hb => (huniq x).unique (hg' a x ha) (hg' b x hb)⟩
  have hUC : UnionOf E U C := fun y => by
    rw [hU y]
    constructor
    · rintro ⟨hy, x, hx, hxy⟩
      obtain ⟨a, ha, _⟩ := huniq x
      exact ⟨a, (hC a).mpr ⟨x, hx, ha⟩, (ha y).mpr ⟨hy, hxy⟩⟩
    · rintro ⟨a, ha, hy⟩
      obtain ⟨x, hx, hxa⟩ := (hC a).mp ha
      obtain ⟨hyB, hxy⟩ := (hxa y).mp hy
      exact ⟨hyB, x, hx, hxy⟩
  apply injects_union_of_countable hZ hUC (injects_trans hZ hCA hA) _ hpair
  intro a ha
  obtain ⟨x, hx, hxa⟩ := (hC a).mp ha
  exact hcount x hx a hxa

end OMA.Mo271154.Internal

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

private theorem TransitiveRepresentation.relation_range_injects
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {A B R U : ZFSet.{0}} (hAC : A ∈ Set.range j.toSet) (hBC : B ∈ Set.range j.toSet)
    (hRC : R ∈ Set.range j.toSet) (hUC : U ∈ Set.range j.toSet) {K w : M}
    (hA : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection A (j.toSet K) f)
    (hU : ∀ y, y ∈ U ↔ y ∈ B ∧ ∃ x ∈ A, (ZFSet.pair x y) ∈ R)
    (hsmall : ∀ x ∈ A, ∃ f ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (B.sep (fun y => (ZFSet.pair x y) ∈ R)) (j.toSet w) f)
    (hsquare : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet K).prod (j.toSet w)) (j.toSet K) f) :
    ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection U (j.toSet K) f := by
  obtain ⟨A, rfl⟩ := hAC
  obtain ⟨B, rfl⟩ := hBC
  obtain ⟨R, rfl⟩ := hRC
  obtain ⟨U, rfl⟩ := hUC
  apply j.injects_iff.mp
  refine Internal.injects_range_of_countable_fibers hZ (A := A) (B := B) (F := R) (w := w)
    (fun y => ?_) (j.injects_iff.mpr hA) ?_ ?_
  · rw [← j.mem_iff, hU]
    refine and_congr ((j.mem_iff)) ?_
    exact ⟨fun ⟨x, hx, hr⟩ => by
      obtain ⟨a, rfl⟩ := j.transitive hx
      exact ⟨a, j.mem_iff.mp hx, j.relates_iff.mpr hr⟩,
      fun ⟨a, ha, hr⟩ => ⟨j.toSet a, j.mem_iff.mpr ha, j.relates_iff.mp hr⟩⟩
  · intro x hx a ha
    have he := j.sep_eq (P := fun y => ZFSet.pair (j.toSet x) y ∈ j.toSet R)
      (fun z => (ha z).trans (and_congr_right fun _ => j.relates_iff))
    exact j.injects_iff.mpr (he.symm ▸ hsmall _ (j.mem_iff.mpr hx))
  · intro p hp
    apply j.injects_iff.mpr
    rw [j.product_eq hZ hp]
    exact hsquare

private theorem exists_cover_of_range (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E)
    {P L one τ : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hτ : τ ∈ Set.range j.toSet)
    (hcc : ZFClass.HasCodedCCC (Set.range j.toSet) P L)
    {G : Set ZFSet.{0}} (hG : ZFClass.IsGenericFilter (Set.range j.toSet) P L one G)
    {A B K w : M} (hw : IsOmega E w) (hA : Injects E A K)
    (hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n K ∧ E m w ∧ OrderedPairOf E z n m) →
      Injects E p K)
    (hf : ZFSet.IsFunc (j.toSet A) (j.toSet B) (ZFSet.nameVal G τ)) :
    ∃ U : M, Injects E U K ∧ SubsetOf E U B ∧
      ∀ x y, ZFSet.pair x y ∈ ZFSet.nameVal G τ → y ∈ j.toSet U := by
  let C := Set.range j.toSet
  have hCc : C.Countable := Set.countable_range _
  let hC := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  obtain ⟨F, hF, hcover, _, hfib⟩ := ZFClass.exists_countable_fiber_cover j hc hZ hP
    hPC hLC hone hcc ⟨A, rfl⟩ ⟨B, rfl⟩ hτ hG hf
  let U := (j.toSet B).sep (fun y => ∃ x ∈ j.toSet A, ZFSet.pair x y ∈ F)
  have hd : ZFClass.IsDef C 1 (fun xs => ∃ x ∈ j.toSet A, ZFSet.pair x (xs 0).val ∈ F) :=
    ZFClass.IsDef.ex_mem (P := fun x (xs : Fin 1 → C) => ZFSet.pair x (xs 0).val ∈ F)
      hZF.isTransitiveClass ⟨j.toSet A, A, rfl⟩ (ZFClass.isDef_pairMem_const hZF ⟨F, hF⟩ 0 1)
  have hUC : U ∈ C := hd.sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension ⟨B, rfl⟩
  obtain ⟨d, hd⟩ := Internal.exists_product hZ K w
  have hπ := j.injects_iff.mp (hpair d hd)
  rw [j.product_eq hZ hd] at hπ
  have hinj := j.relation_range_injects hZ ⟨A, rfl⟩ ⟨B, rfl⟩ hF hUC
    (j.injects_iff.mp hA) (fun _ => ZFSet.mem_sep)
    (fun x hx => by rw [j.omega_eq hZ hw]; exact hfib x hx) hπ
  obtain ⟨u, hu⟩ := hUC
  refine ⟨u, j.injects_iff.mpr (hu.symm ▸ hinj), j.subset_iff.mp (hu.symm ▸ ZFSet.sep_subset), ?_⟩
  intro x y hxy
  obtain ⟨hx, hy⟩ := ZFSet.pair_mem_prod.mp (hf.1 hxy)
  exact hu.symm ▸ ZFSet.mem_sep.mpr ⟨hy, x, hx, hcover hxy⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem IsZFCModel.exists_reverse_surjection {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {A B f a₀ : ZFSet.{0}} (hA : A ∈ C) (hB : B ∈ C) (hfC : f ∈ C)
    (ha₀ : a₀ ∈ A) (hf : ZFSet.IsZFInjection A B f) :
    ∃ g ∈ C, ZFSet.IsFunc B A g ∧ ∀ a ∈ A, ∃ b ∈ B, ZFSet.pair b a ∈ g := by
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let R (b a : ZFSet.{0}) : Prop :=
    ZFSet.pair a b ∈ f ∨ (a = a₀ ∧ ¬ ∃ x ∈ A, ZFSet.pair x b ∈ f)
  have hhit : IsDef C 1 (fun xs => ∃ x ∈ A, ZFSet.pair x (xs 0).val ∈ f) :=
    IsDef.ex_mem (P := fun x xs => ZFSet.pair x (xs 0).val ∈ f)
      ht ⟨A, hA⟩ (isDef_pairMem_const hZ ⟨f, hfC⟩ 0 1)
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) :=
    (isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).or
      ((IsDef.of_const_eq 1 ⟨a₀, ht hA ha₀⟩).and (hhit.relabel ![0]).not)
  obtain ⟨g, hgC, hg, hgR⟩ := hC.exists_isFunc_of_isDef_rel hB hA (R := R) hd (by
    intro b _
    by_cases hb : ∃ x ∈ A, ZFSet.pair x b ∈ f
    · obtain ⟨x, hx, hxb⟩ := hb
      exact ⟨x, hx, .inl hxb⟩
    · exact ⟨a₀, ha₀, .inr ⟨rfl, hb⟩⟩)
  refine ⟨g, hgC, hg, fun a ha => ?_⟩
  obtain ⟨b, hab, _⟩ := hf.1.2 a ha
  have hb := (ZFSet.pair_mem_prod.mp (hf.1.1 hab)).2
  obtain ⟨a', hba', _⟩ := hg.2 b hb
  have ha' := (ZFSet.pair_mem_prod.mp (hg.1 hba')).2
  rcases hgR b a' hba' with h | ⟨_, h⟩
  · exact ⟨b, hb, (hf.2 a' ha' a ha b h hab) ▸ hba'⟩
  · exact (h ⟨a, ha, hab⟩).elim

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} {N : Type} {D : N → N → Prop}

section CCCCovering

variable (j : TransitiveRepresentation E) (hc : Countable M) (hZ : ModelsZFC E)
    {P L one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hcc : ZFClass.HasCodedCCC (Set.range j.toSet) P L)
    {G : Set ZFSet.{0}} (hG : ZFClass.IsGenericFilter (Set.range j.toSet) P L one G)
    {w K : M} (hw : IsOmega E w)
    (hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n K ∧ E m w ∧ OrderedPairOf E z n m) →
      Injects E p K)

include hc hZ hP hPC hLC hone hcc hG hw hpair

private theorem exists_cover_of_subset {B : M} {Y : ZFSet.{0}}
    (hY : Y ∈ ZFClass.genericExtension (Set.range j.toSet) G) (hYB : Y ⊆ j.toSet B)
    (hcount : ∃ e ∈ ZFClass.genericExtension (Set.range j.toSet) G,
      ZFSet.IsZFInjection Y (j.toSet K) e) :
    ∃ U : M, Injects E U K ∧ SubsetOf E U B ∧ Y ⊆ j.toSet U := by
  by_cases hempty : Y = ∅
  · obtain ⟨e, he⟩ := hZ.emptySet
    refine ⟨e, Internal.injects_of_subset hZ (fun x hx => (he x hx).elim)
      (Internal.injects_refl hZ K), fun x hx => (he x hx).elim, ?_⟩
    rw [hempty]
    exact ZFSet.empty_subset _
  obtain ⟨a₀, ha₀, _⟩ := ZFSet.regularity Y hempty
  obtain ⟨e, he, hefunc⟩ := hcount
  have hC := j.paperLibModel_iff.mpr hZ
  have hW := ZFClass.isZFCModel_genericExtension_proof hC hP hPC hLC hone hG
  obtain ⟨g, hg, hgfunc, hgsurj⟩ :=
    hW.exists_reverse_surjection hY
      (ZFClass.subset_genericExtension hC.isZFModel hone hG ⟨K, rfl⟩) he ha₀ hefunc
  obtain ⟨τ, hτ, rfl⟩ := ZFClass.mem_genericExtension_iff.mp hg
  have hf : ZFSet.IsFunc (j.toSet K) (j.toSet B) (ZFSet.nameVal G τ) := by
    refine ⟨?_, hgfunc.2⟩
    intro z hz
    obtain ⟨n, hn, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hgfunc.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hn, hYB hy⟩
  obtain ⟨U, hU, hUB, hcover⟩ := exists_cover_of_range j hc hZ hP hPC hLC hone
    hτ hcc hG hw (Internal.injects_refl hZ K) hpair hf
  refine ⟨U, hU, hUB, fun y hy => ?_⟩
  obtain ⟨n, _, hny⟩ := hgsurj y hy
  exact hcover n y hny

private theorem ccc_preserves_nextCardinal {H : M} (h₁ : NextCardinal E K H)
    (k : TransitiveRepresentation D)
    (hk : Set.range k.toSet = ZFClass.genericExtension (Set.range j.toSet) G)
    {K' H' : N} (hK : k.toSet K' = j.toSet K) (hH : k.toSet H' = j.toSet H) :
    NextCardinal D K' H' := by
  have hsubC : Set.range j.toSet ⊆ ZFClass.genericExtension (Set.range j.toSet) G :=
    ZFClass.subset_genericExtension (j.paperLibModel_iff.mpr hZ).isZFModel hone hG
  refine ⟨k.ordinal_iff.mp (hH.symm ▸ j.ordinal_iff.mpr h₁.1), ?_, ?_⟩
  · intro hinj
    obtain ⟨e, he, hef⟩ := k.injects_iff.mp hinj
    have hcount : ∃ e ∈ ZFClass.genericExtension (Set.range j.toSet) G,
        ZFSet.IsZFInjection (j.toSet H) (j.toSet K) e :=
      ⟨e, hk ▸ he, by
        rw [← hH, ← hK]
        exact ⟨hef.1, hef.2⟩⟩
    obtain ⟨U, hU, _, hcover⟩ := exists_cover_of_subset j hc hZ hP hPC hLC hone
      hcc hG hw hpair (B := H) (hsubC ⟨H, rfl⟩) le_rfl hcount
    exact h₁.2.1 (Internal.injects_of_subset hZ (j.subset_iff.mp hcover) hU)
  · intro a ha
    have ha' : k.toSet a ∈ j.toSet H := hH ▸ k.mem_iff.mpr ha
    obtain ⟨b, hb⟩ := j.transitive ha'
    obtain ⟨g, hg, hgf⟩ := j.injects_iff.mp (h₁.2.2 b (j.mem_iff.mp (hb.symm ▸ ha')))
    apply k.injects_iff.mpr
    refine ⟨g, hk.symm ▸ hsubC hg, ?_⟩
    rw [← hb, hK]
    exact hgf

end CCCCovering

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

private theorem exists_nextCardinal (hZ : ModelsZFC E) (hwf : WellFounded E) (a : M) :
    ∃ H, NextCardinal E a H := by
  let c := collapse hwf
  have hc := collapse_injective hwf hZ
  let j : TransitiveRepresentation E := {
    toSet := c
    injective := hc
    mem_iff := fun {x y} => (mem_collapse hwf y (c x)).trans
      ⟨fun ⟨b, hb, he⟩ => hc he ▸ hb, fun h => ⟨x, h, rfl⟩⟩
    transitive := fun {a z} hz => by
      obtain ⟨b, _, hb⟩ := (mem_collapse hwf a z).mp hz
      exact ⟨b, hb⟩ }
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  obtain ⟨β, hβ, hβbad⟩ := hC.exists_hartogs_ord (show j.toSet a ∈ C from ⟨a, rfl⟩)
  let S : Set Ordinal.{0} := {ξ | ¬ ∃ f ∈ C, ZFSet.IsZFInjection ξ.toZFSet (j.toSet a) f}
  have hne : S.Nonempty := ⟨β, hβbad⟩
  let α := (wellFounded_lt (α := Ordinal.{0})).min S hne
  have hα : α ∈ S := (wellFounded_lt (α := Ordinal.{0})).min_mem S hne
  have hleast {ξ : Ordinal.{0}} (hξ : ξ ∈ S) : ¬ ξ < α :=
    (wellFounded_lt (α := Ordinal.{0})).not_lt_min S hξ
  have hαβ : α ≤ β := le_of_not_gt (hleast hβbad)
  obtain ⟨H, hH⟩ := hC.toZFSet_mem_of_le hβ hαβ
  refine ⟨H, j.ordinal_iff.mp (hH.symm ▸ ZFSet.isOrdinal_toZFSet α), ?_, ?_⟩
  · intro hinj
    obtain ⟨f, hf, hf'⟩ := j.injects_iff.mp hinj
    exact hα ⟨f, hf, by rw [← hH]; exact ⟨hf'.1, hf'.2⟩⟩
  · intro x hx
    have hx' : j.toSet x ∈ α.toZFSet := hH ▸ j.mem_iff.mpr hx
    obtain ⟨ξ, hξ, hξx⟩ := Ordinal.mem_toZFSet_iff.mp hx'
    apply j.injects_iff.mpr
    by_contra h
    apply hleast _ hξ
    rintro ⟨f, hf, hf'⟩
    apply h
    refine ⟨f, hf, ?_⟩
    rw [← hξx]
    exact ⟨hf'.1, hf'.2⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

open scoped Ordinal

private theorem isDef_common_extension {C : ZFClass.{0}} (hC : C.IsZFModel)
    {P L : ZFSet.{0}} (hPC : P ∈ C) (hLC : L ∈ C) :
    IsDef C 2 (fun xs => ∃ r ∈ P,
      ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L) :=
  IsDef.ex_mem (P := fun r (xs : Fin 2 → C) =>
    ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L)
    hC.isTransitiveClass ⟨P, hPC⟩ ((isDef_pairMem_const hC ⟨L, hLC⟩ 0 1).and
      (isDef_pairMem_const hC ⟨L, hLC⟩ 0 2))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDeltaSystem.lean#L602
private theorem IsZFCModel.exists_maximal_antichain {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {P L one S : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C)
    (hLC : L ∈ C) (hSC : S ∈ C) (hS : S ⊆ P) :
    ∃ A ∈ C, A ⊆ S ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ¬ ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L) ∧
      ∀ p ∈ S, ∃ q ∈ A, ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L := by
  classical
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let hr := hZ.isRudimentaryClosed
  obtain ⟨θ, hθ, f, hfC, hf⟩ := hC.exists_ord_bijection hSC
  let bit : ZFSet.{0} := {∅}
  have hbC : bit ∈ C := hr.singleton_mem hr.empty_mem
  have h0bit : (∅ : ZFSet.{0}) ∈ bit := ZFSet.mem_singleton.mpr rfl
  have hbne : bit ≠ ∅ := fun h => ZFSet.notMem_empty ∅ (h ▸ h0bit)
  let Compat (p q : ZFSet.{0}) : Prop :=
    ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L
  have hdCompat : IsDef C 2 (fun xs => Compat (xs 0).val (xs 1).val) :=
    isDef_common_extension hZ hPC hLC
  have hcompSymm {p q : ZFSet.{0}} : Compat p q → Compat q p := fun ⟨r, hrP, h₁, h₂⟩ =>
    ⟨r, hrP, h₂, h₁⟩
  let Pick (a g : ZFSet.{0}) : Prop :=
    ∃ p : C, ZFSet.pair a p.val ∈ f ∧ ∀ b q : C,
      b.val ∈ a → ZFSet.pair b.val bit ∈ g → ZFSet.pair b.val q.val ∈ f →
        ¬ Compat p.val q.val
  have hdPick : IsDef C 2 (fun xs => Pick (xs 0).val (xs 1).val) := by
    have hpbit : IsDef C 2 (fun xs => ZFSet.pair (xs 0).val bit ∈ (xs 1).val) :=
      ((zfDef_pairMem.toIsDef hZ).relabel ![1, 0, 2]).fix ⟨bit, hbC⟩
    exact IsDef.congr (fun _ => by simp [Pick]) <|
      IsDef.ex ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).and
        (IsDef.all (IsDef.all ((IsDef.of_mem 1 3).imp
          ((hpbit.relabel ![1, 4]).imp ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).imp
            (hdCompat.relabel ![2, 0]).not))))))
  let step (a g : ZFSet.{0}) := if Pick a g then bit else ∅
  have hdStep : IsDef C 3 (fun xs => (xs 2).val = step (xs 0).val (xs 1).val) := by
    have h := hdPick.relabel (![0, 1] : Fin 2 → Fin 3)
    refine ((h.and (IsDef.of_const_eq 2 ⟨bit, hbC⟩)).or
      (h.not.and (IsDef.of_const_eq 2 ⟨∅, hr.empty_mem⟩))).congr (fun xs => ?_)
    by_cases hp : Pick (xs 0).val (xs 1).val <;> simp [step, hp]
  obtain ⟨_, hdRec⟩ := hZ.wfRecStep_mem_and_def
    (step := step) (fun a _ g _ => by
      by_cases h : Pick a g <;> simp [step, h, hbC, hr.empty_mem]) hdStep
  let Chosen (a : ZFSet.{0}) : Prop := bit = wfRecStep step a
  have hdChosen : IsDef C 1 (fun xs => Chosen (xs 0).val) :=
    (hdRec.relabel ![1, 0]).fix ⟨bit, hbC⟩
  let A := S.sep (fun p => ∃ a : C, a.val ∈ θ.toZFSet ∧ ZFSet.pair a.val p ∈ f ∧ Chosen a.val)
  have hAC : A ∈ C :=
    (IsDef.ex ((IsDef.of_mem_const 0 ⟨_, hθ⟩).and
      ((isDef_pairMem_const hZ ⟨f, hfC⟩ 0 1).and (hdChosen.relabel ![0])))).sep_mem
      ht hZ.satisfiesComprehension hSC
  let hist (a : ZFSet.{0}) :=
    ZFSet.iUnion (fun b : a.transitiveClosure => {ZFSet.pair b.val (wfRecStep step b.val)})
  have hhist {a b : ZFSet.{0}} (ha : a.IsOrdinal) :
      ZFSet.pair b bit ∈ hist a ↔ b ∈ a ∧ Chosen b := by
    have hSub : a.transitiveClosure ⊆ a := ZFSet.transitiveClosure_subset ha.isTransitive le_rfl
    dsimp only [hist]
    rw [ZFSet.mem_iUnion]
    constructor
    · rintro ⟨b', hb'⟩
      obtain ⟨he, he'⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hb')
      exact ⟨he.symm ▸ hSub b'.property, he.symm ▸ he'⟩
    · rintro ⟨hb, he⟩
      exact ⟨⟨b, ZFSet.subset_transitiveClosure a hb⟩,
        ZFSet.mem_singleton.mpr (congrArg (ZFSet.pair b) he)⟩
  have hpick (a : ZFSet.{0}) : Chosen a ↔ Pick a (hist a) := by
    change bit = wfRecStep step a ↔ _
    rw [wfRecStep_eq]
    change bit = step a (hist a) ↔ _
    by_cases h : Pick a (hist a) <;> simp [step, h, hbne]
  have hanti (a b p q : C) (hb : b.val ∈ θ.toZFSet)
      (hab : a.val ∈ b.val) (ha' : Chosen a.val) (hb' : Chosen b.val)
      (hap : ZFSet.pair a.val p.val ∈ f) (hbq : ZFSet.pair b.val q.val ∈ f) :
      ¬ Compat p.val q.val := by
    obtain ⟨r, hbr, hx⟩ := (hpick b.val).mp hb'
    have he := (hf.1.2 b.val hb).unique hbr hbq
    have hord := (ZFSet.isOrdinal_toZFSet θ).mem hb
    exact fun h => hx a p hab ((hhist hord).mpr ⟨hab, ha'⟩) hap (he.symm ▸ hcompSymm h)
  refine ⟨A, hAC, ZFSet.sep_subset, ?_, ?_⟩
  · intro p hp q hq hne hcompat
    obtain ⟨hpS, a, ha, hap, ha'⟩ := ZFSet.mem_sep.mp hp
    obtain ⟨hqS, b, hb, hbq, hb'⟩ := ZFSet.mem_sep.mp hq
    have hord := ZFSet.isOrdinal_toZFSet θ
    rcases (hord.mem ha).mem_trichotomous (hord.mem hb) with hab | hab | hab
    · exact hanti a b ⟨p, ht hSC hpS⟩ ⟨q, ht hSC hqS⟩ hb hab ha' hb' hap hbq hcompat
    · exact hne ((hf.1.2 a.val ha).unique hap (hab.symm ▸ hbq))
    · exact hanti b a ⟨q, ht hSC hqS⟩ ⟨p, ht hSC hpS⟩ ha hab hb' ha' hbq hap (hcompSymm hcompat)
  · intro p hp
    obtain ⟨a, ha, hap⟩ := hf.2.2 p hp
    have haC := ht hθ ha
    by_cases hc : Chosen a
    · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, ⟨a, haC⟩, ha, hap, hc⟩,
        p, hS hp, hP.2.2.1 p (hS hp), hP.2.2.1 p (hS hp)⟩
    · by_contra hnone
      apply hc
      apply (hpick a).mpr
      refine ⟨⟨p, ht hSC hp⟩, hap, fun b q hba hbit hbq hcompat => ?_⟩
      have hord := (ZFSet.isOrdinal_toZFSet θ).mem ha
      have hbθ := (ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hba ha
      have hqS := (ZFSet.pair_mem_prod.mp (hf.1.1 hbq)).2
      exact hnone ⟨q.val, ZFSet.mem_sep.mpr ⟨hqS, b, hbθ, hbq, ((hhist hord).mp hbit).2⟩,
        hcompat⟩

end ZFClass

namespace ZFClass

universe v

variable {C : ZFClass.{0}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ForcingTruth.lean#L53
private theorem exists_mem_generic_of_dense_below (hC : C.IsZFModel)
    {P L one p : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) {G : Set ZFSet.{0}}
    (hG : C.IsGenericFilter P L one G) (hpG : p ∈ G)
    {R : ZFSet.{0} → Prop} (hd : IsDef C 1 (fun xs => R (xs 0).val))
    (hdense : ∀ q ∈ P, ZFSet.pair q p ∈ L →
      ∃ r ∈ P, ZFSet.pair r q ∈ L ∧ R r) : ∃ d ∈ G, R d := by
  let ht := hC.isTransitiveClass
  have hpP := hG.1 p hpG
  let pC : C := ⟨p, ht hPC hpP⟩
  let Compat (q : ZFSet.{0}) : Prop :=
    ∃ r ∈ P, ZFSet.pair r q ∈ L ∧ ZFSet.pair r p ∈ L
  have hLe := isDef_pairMem_fixedRight hC ⟨L, hLC⟩ pC
  have hdComp : IsDef C 1 (fun xs => Compat (xs 0).val) :=
    ((isDef_common_extension hC hPC hLC).relabel (![1, 0] : Fin 2 → Fin 2)).fix pC
  let A := P.sep (fun q => ¬ Compat q ∨ (ZFSet.pair q p ∈ L ∧ R q))
  have hAC : A ∈ C := (hdComp.not.or (hLe.and hd)).sep_mem ht hC.satisfiesComprehension hPC
  have hA : ∀ q ∈ P, ∃ r ∈ A, ZFSet.pair r q ∈ L := by
    intro q hq
    by_cases h : Compat q
    · obtain ⟨s, hs, hsq, hsp⟩ := h
      obtain ⟨r, hr, hrs, hR⟩ := hdense s hs hsp
      exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨hP.2.2.2.1 r hr s hs p hpP hrs hsp, hR⟩⟩,
        hP.2.2.2.1 r hr s hs q hq hrs hsq⟩
    · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl h⟩, hP.2.2.1 q hq⟩
  obtain ⟨d, hdG, hdA⟩ := hG.2.2.2.2 A hAC ZFSet.sep_subset hA
  rcases (ZFSet.mem_sep.mp hdA).2 with h | h
  · obtain ⟨s, hs, hsd, hsp⟩ := hG.2.2.2.1 d hdG p hpG
    exact (h ⟨s, hG.1 s hs, hsd, hsp⟩).elim
  · exact ⟨d, hdG, h.2⟩

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/GenericExtension.lean#L647
private theorem exists_nice_subset_relation {M : Type} {E : M → M → Prop} (j : OMA.Mo271154.Ground.TransitiveRepresentation E)
    (hZ : OMA.S_mo_271154.ModelsZFC E) {P L one X τ : ZFSet.{0}}
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ (Set.range j.toSet)) (hLC : L ∈ (Set.range j.toSet)) (hone : one ∈ (Set.range j.toSet)) (hX : X ∈ (Set.range j.toSet)) (hτ : τ ∈ (Set.range j.toSet)) :
    ∃ R ∈ (Set.range j.toSet), R ⊆ X.prod P ∧
      (∀ x ∈ X, ∀ p q, ZFSet.pair x p ∈ R → ZFSet.pair x q ∈ R → p ≠ q →
        ¬ ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L) ∧
      ∀ G : Set ZFSet.{0}, ZFClass.IsGenericFilter (Set.range j.toSet) P L one G → ∀ x ∈ X,
        x ∈ ZFSet.nameVal G τ ↔ ∃ p ∈ G, ZFSet.pair x p ∈ R :=
  ((Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H4) M E j.toSet _ rfl j.injective (fun a b => j.mem_iff) (fun a z => j.transitive) hZ P L one ZFSet.nameVal (ZFClass.IsGenericFilter (Set.range j.toSet) P L one) (fun x g => g ∈ (Set.range j.toSet) ∧ ZFSet.IsZFInjection x ZFSet.omega g) hPC hLC hone hP (fun _ => Iff.rfl) (fun _ _ _ => ZFSet.mem_nameVal_iff) (fun _ _ => Iff.rfl)).1 X hX τ hτ

private theorem nice_relation_value_mem (hC : C.IsZFModel) {X R g Y : ZFSet.{0}}
    (hX : X ∈ C) (hR : R ∈ C) (hg : g ∈ C) (hYX : Y ⊆ X)
    (hRead : ∀ x ∈ X, x ∈ Y ↔ ∃ p ∈ g, ZFSet.pair x p ∈ R) :
    Y ∈ C := by
  have hd : IsDef C 1 (fun xs => ∃ p ∈ g, ZFSet.pair (xs 0).val p ∈ R) :=
    IsDef.ex_mem (P := fun p (xs : Fin 1 → C) => ZFSet.pair (xs 0).val p ∈ R)
      hC.isTransitiveClass ⟨g, hg⟩ (isDef_pairMem_const hC ⟨R, hR⟩ 1 0)
  have he : Y = X.sep (fun x => ∃ p ∈ g, ZFSet.pair x p ∈ R) := by
    ext x
    rw [ZFSet.mem_sep]
    exact ⟨fun hx => ⟨hYX hx, (hRead x (hYX hx)).mp hx⟩, fun ⟨hx, hp⟩ => (hRead x hx).mpr hp⟩
  rw [he]
  exact hd.sep_mem hC.isTransitiveClass hC.satisfiesComprehension hX

end ZFClass

namespace ZFClass

universe v

private theorem exists_code_of_small_real_family {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {A B : ZFSet.{0}} (hA : A ∈ C) (hB : B ∈ C)
    (hreal : ∀ x ∈ B, x ⊆ ZFSet.omega)
    (hcount : ∃ f ∈ C, ZFSet.IsZFInjection B A f) :
    ∃ Y ∈ C, Y ⊆ A.prod ZFSet.omega ∧
      ∀ {W : ZFClass.{0}}, W.IsZFModel → A ∈ W → Y ∈ W → ∀ x ∈ B, x ∈ W := by
  let hZ := hC.isZFModel
  by_cases hempty : B = ∅
  · exact ⟨∅, hZ.isRudimentaryClosed.empty_mem, ZFSet.empty_subset _,
      fun _ _ _ x hx => (ZFSet.notMem_empty x (hempty ▸ hx)).elim⟩
  obtain ⟨b, hb, _⟩ := ZFSet.regularity B hempty
  obtain ⟨f, hf, hinj⟩ := hcount
  obtain ⟨g, hg, hfun, hsurj⟩ := hC.exists_reverse_surjection hB hA hf hb hinj
  let Reads (i n : ZFSet.{0}) := ∃ x ∈ B, ZFSet.pair i x ∈ g ∧ n ∈ x
  have hd : IsDef C 2 (fun xs => Reads (xs 0).val (xs 1).val) :=
    IsDef.ex_mem (P := fun x (xs : Fin 2 → C) => ZFSet.pair (xs 0).val x ∈ g ∧ (xs 1).val ∈ x)
      hZ.isTransitiveClass ⟨B, hB⟩ ((isDef_pairMem_const hZ ⟨g, hg⟩ 1 0).and (IsDef.of_mem 2 0))
  obtain ⟨Y, hY, hYsub, hread⟩ := IsDef.exists_sep_prod hZ hA hZ.isRudimentaryClosed.omega_mem
    (R := Reads) hd
  refine ⟨Y, hY, hYsub, fun {W} hW hAW hYW x hx => ?_⟩
  obtain ⟨i, hi, hix⟩ := hsurj x hx
  have hiW : i ∈ W := hW.isTransitiveClass hAW hi
  have hEq : x = ZFSet.omega.sep (fun n => ZFSet.pair i n ∈ Y) := by
    ext n
    rw [ZFSet.mem_sep, hread]
    refine ⟨fun hn => ⟨hreal x hx hn, hi, hreal x hx hn, x, hx, hix, hn⟩, ?_⟩
    rintro ⟨_, _, _, y, _, hiy, hn⟩
    exact (hfun.2 i hi).unique hiy hix ▸ hn
  rw [hEq]
  exact ((isDef_pairMem_const hW ⟨Y, hYW⟩ 0 1).fix ⟨i, hiW⟩).sep_mem
    hW.isTransitiveClass hW.satisfiesComprehension hW.isRudimentaryClosed.omega_mem

end ZFClass

open scoped Cardinal

namespace ZFClass

universe v
variable {C : ZFClass.{0}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L200
private def IsModelCountable (C : ZFClass.{0}) (A : ZFSet.{0}) : Prop :=
  A ∈ C ∧ ∃ f ∈ C, ZFSet.IsZFInjection A ZFSet.omega f

private theorem IsZFModel.isDef_modelCountable (hC : C.IsZFModel) :
    IsDef C 1 (fun xs => C.IsModelCountable (xs 0).val) :=
  (IsDef.ex (((zfDef_isZFInjection.toIsDef hC).relabel ![2, 0, 1]).fix
    ⟨_, hC.isRudimentaryClosed.omega_mem⟩)).congr (fun xs => by
      simp only [IsModelCountable, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, (xs 0).property, true_and]
      exact ⟨fun ⟨f, hf, hi⟩ => ⟨⟨f, hf⟩, hi⟩, fun ⟨f, hf⟩ => ⟨f, f.property, hf⟩⟩)

private theorem IsZFModel.isModelCountable_of_inj (hC : C.IsZFModel) {A B f : ZFSet.{0}}
    (hA : A ∈ C) (hfC : f ∈ C) (hf : ZFSet.IsZFInjection A B f)
    (hB : C.IsModelCountable B) : C.IsModelCountable A := by
  obtain ⟨hBC, g, hgC, hg⟩ := hB
  exact ⟨hA, compose_injections hC hA hBC hC.isRudimentaryClosed.omega_mem hfC hgC hf hg⟩

private theorem IsZFModel.isModelCountable_mono (hC : C.IsZFModel) {A B : ZFSet.{0}}
    (hA : A ∈ C) (hAB : A ⊆ B) (hB : C.IsModelCountable B) :
    C.IsModelCountable A := by
  obtain ⟨_, f, hfC, hf⟩ := hB
  let W := A.prod ZFSet.omega
  let g := f ∩ W
  refine ⟨hA, g, hC.isRudimentaryClosed.inter_mem hfC
    (hC.isRudimentaryClosed.prod_mem hA hC.isRudimentaryClosed.omega_mem), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact fun _ h => (ZFSet.mem_inter.mp h).2
  · intro a ha
    obtain ⟨n, hn, hu⟩ := hf.1.2 a (hAB ha)
    exact ⟨n, ZFSet.mem_inter.mpr ⟨hn, ZFSet.pair_mem_prod.mpr
      ⟨ha, (ZFSet.pair_mem_prod.mp (hf.1.1 hn)).2⟩⟩,
      fun _ hm => hu _ (ZFSet.mem_inter.mp hm).1⟩
  · exact fun a ha b hb n hn hm =>
      hf.2 a (hAB ha) b (hAB hb) n (ZFSet.mem_inter.mp hn).1 (ZFSet.mem_inter.mp hm).1

private theorem IsZFModel.isModelCountable_of_finite (hC : C.IsZFModel) {A : ZFSet.{0}}
    (hA : A ∈ C) (hfin : A.card < ℵ₀) : C.IsModelCountable A := by
  obtain ⟨_, n, hn, f, hfC, hf⟩ := hC.isModelFinite_iff_card_lt_aleph0.mpr ⟨hA, hfin⟩
  have hs := (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive n hn
  have hs' : n ⊆ ZFSet.omega := ZFSet.omega_eq_toZFSet_omega0 ▸ hs
  exact ⟨hA, f, hfC, ⟨⟨fun p hp => by
    obtain ⟨a, ha, m, hm, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hs' hm⟩, hf.1.2⟩, hf.2.1⟩⟩

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

private theorem TransitiveRepresentation.modelCountable_iff (hZ : ModelsZFC E) {w a : M}
    (hw : IsOmega E w) :
    ZFClass.IsModelCountable (Set.range j.toSet) (j.toSet a) ↔ Injects E a w := by
  rw [j.injects_iff, j.omega_eq hZ hw, ZFClass.IsModelCountable]
  exact ⟨And.right, fun h => ⟨⟨a, rfl⟩, h⟩⟩

variable (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ
private theorem TransitiveRepresentation.modelCountable_sUnion {A : ZFSet.{0}}
    (hA : ZFClass.IsModelCountable (Set.range j.toSet) A)
    (hcnt : ∀ B ∈ A, ZFClass.IsModelCountable (Set.range j.toSet) B) :
    ZFClass.IsModelCountable (Set.range j.toSet) A.sUnion := by
  obtain ⟨a, ha⟩ := hA.1
  subst A
  obtain ⟨u, hu⟩ := hZ.unionSet a
  rw [← j.unionOf_iff.mp hu, j.modelCountable_iff hZ hw]
  apply Internal.injects_union_of_countable hZ hu ((j.modelCountable_iff hZ hw).mp hA)
  · exact fun b hb => (j.modelCountable_iff hZ hw).mp (hcnt _ (j.mem_iff.mpr hb))
  · intro p hp
    apply (j.modelCountable_iff hZ hw).mp
    rw [j.product_eq hZ hp, j.omega_eq hZ hw]
    exact ⟨(j.paperLibModel_iff.mpr hZ).isZFModel.isRudimentaryClosed.prod_mem
      (j.paperLibModel_iff.mpr hZ).isZFModel.isRudimentaryClosed.omega_mem
      (j.paperLibModel_iff.mpr hZ).isZFModel.isRudimentaryClosed.omega_mem, hπ⟩

private theorem TransitiveRepresentation.modelCountable_union {A B : ZFSet.{0}}
    (hA : ZFClass.IsModelCountable (Set.range j.toSet) A) (hB : ZFClass.IsModelCountable (Set.range j.toSet) B) :
    ZFClass.IsModelCountable (Set.range j.toSet) (A ∪ B) := by
  rw [← ZFSet.sUnion_pair]
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  apply j.modelCountable_sUnion hZ hw hπ
  · apply hC.isModelCountable_of_finite (hC.isRudimentaryClosed.upair_mem hA.1 hB.1)
    exact ZFSet.card_insert_le.trans_lt (by
      rw [ZFSet.card_singleton]
      exact Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 Cardinal.one_lt_aleph0)
  · intro X hX
    rcases ZFSet.mem_insert_iff.mp hX with rfl | hX
    · exact hA
    · rwa [ZFSet.mem_singleton.mp hX]

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ

private theorem TransitiveRepresentation.modelCountable_sep_exists {A B : ZFSet.{0}}
    (hA : IsModelCountable (Set.range j.toSet) A) (hB : B ∈ Set.range j.toSet)
    {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hd : IsDef (Set.range j.toSet) 2 (fun xs => R (xs 0).val (xs 1).val))
    (hc : ∀ a ∈ A, IsModelCountable (Set.range j.toSet) (B.sep (R a))) :
    IsModelCountable (Set.range j.toSet) (B.sep (fun b => ∃ a ∈ A, R a b)) := by
  let C : ZFClass.{0} := Set.range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  let fiber (a : ZFSet.{0}) := B.sep (R a)
  have hd' : IsDef C 2 (fun xs => (xs 0).val = fiber (xs 1).val) :=
    (hZF.isDef_eq_sep (n := 1) hB
      (P := fun as b => R (as 0).val b)
      (hd.relabel ![1, 0])).congr (fun _ => Iff.rfl)
  have hf (a : C) : fiber a.val ∈ C :=
    hZF.sep_mem_param (n := 1) hB (P := fun as b => R (as 0).val b)
      (hd.relabel ![1, 0]) ![a]
  obtain ⟨F, hF, hmem⟩ := (hd'.relabel ![1, 0]).replacement hZF.satisfiesReplacement hA.1
    (P := fun (a b : C) => b.val = fiber a.val)
    (fun a _ => ⟨⟨fiber a, hf a⟩, rfl, fun b he => Subtype.ext he⟩)
  obtain ⟨g, hgC, hg, hgR⟩ := hC.exists_isFunc_of_isDef_rel hF hA.1
    (R := fun b a => b = fiber a) hd' (by
    intro b hb
    obtain ⟨_, a, ha, h⟩ := (hmem b).mp hb
    exact ⟨a, ha, h⟩)
  have hFc : C.IsModelCountable F := hZF.isModelCountable_of_inj hF hgC
    ⟨hg, fun b _ b' _ a hab hab' => (hgR _ _ hab).trans (hgR _ _ hab').symm⟩ hA
  have hu : F.sUnion = B.sep (fun b => ∃ a ∈ A, R a b) := by
    ext b
    rw [ZFSet.mem_sUnion, ZFSet.mem_sep]
    constructor
    · rintro ⟨f, hf, hb⟩
      obtain ⟨_, a, ha, rfl⟩ := (hmem f).mp hf
      exact ⟨(ZFSet.mem_sep.mp hb).1, a, ha, (ZFSet.mem_sep.mp hb).2⟩
    · rintro ⟨hb, a, ha, hr⟩
      let a' : C := ⟨a, hZF.isTransitiveClass hA.1 ha⟩
      exact ⟨fiber a, (hmem _).mpr ⟨hf a', a', ha, rfl⟩, ZFSet.mem_sep.mpr ⟨hb, hr⟩⟩
  rw [← hu]
  apply j.modelCountable_sUnion hZ hw hπ hFc
  intro f hf
  obtain ⟨_, a, ha, rfl⟩ := (hmem f).mp hf
  exact hc _ ha

end OMA.Mo271154.Ground

namespace ZFClass

universe v

variable {C : ZFClass.{0}} {B : ZFSet.{0}} {R : ZFSet.{0} → ZFSet.{0} → Prop}

private theorem IsZFModel.sep_fiber_mem (hC : C.IsZFModel) (hB : B ∈ C)
    (hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val)) {a : ZFSet.{0}} (ha : a ∈ C) :
    B.sep (R a) ∈ C :=
  ((hd.fix ⟨a, ha⟩).congr (fun _ => Iff.rfl)).sep_mem
    hC.isTransitiveClass hC.satisfiesComprehension hB

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ

private theorem TransitiveRepresentation.exists_modelCountable_sup_finset {ι : Type*}
    (I : Finset ι) (D : ι → ZFSet.{0})
    (hD : ∀ i ∈ I, IsModelCountable (Set.range j.toSet) (D i)) :
    ∃ B, IsModelCountable (Set.range j.toSet) B ∧ ∀ i ∈ I, D i ⊆ B := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hC := (j.paperLibModel_iff.mpr hZ).isZFModel.isRudimentaryClosed
    exact ⟨∅, ⟨hC.empty_mem, ∅, hC.empty_mem, ZFSet.isZFInjection_empty _⟩, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B, hB, hcover⟩ := ih (fun k hk => hD k (Finset.mem_insert_of_mem hk))
    refine ⟨D i ∪ B, j.modelCountable_union hZ hw hπ
      (hD i (Finset.mem_insert_self _ _)) hB, ?_⟩
    intro k hk x hx
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ZFSet.mem_union.mpr (.inl hx)
    · exact ZFSet.mem_union.mpr (.inr (hcover k hk hx))

section Tree

variable {T : ZFSet.{0}} (hT : T ∈ Set.range j.toSet) {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hdR : IsDef (Set.range j.toSet) 2 (fun xs => R (xs 0).val (xs 1).val))
    (hRefl : ∀ x ∈ T, R x x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (hBelow : ∀ {x y z}, x ∈ T → y ∈ T → z ∈ T → R x z → R y z → R x y ∨ R y x)
    (hChains : ∀ S ∈ Set.range j.toSet, S ⊆ T →
      (∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) → IsModelCountable (Set.range j.toSet) S)

include hdR hRefl hTrans hBelow hChains

include hT

end Tree

end OMA.Mo271154.Ground

open scoped Cardinal Ordinal

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw

private theorem TransitiveRepresentation.modelCountable_omega :
    IsModelCountable (Set.range j.toSet) ZFSet.omega := by
  rw [← j.omega_eq hZ hw, j.modelCountable_iff hZ hw]
  exact Internal.injects_refl hZ w

include hπ

/-- A coded uncountable family of finite sets has a coded uncountable
subfamily of one finite size. -/
private theorem TransitiveRepresentation.exists_modelUncountable_const_card {A : ZFSet.{0}}
    (hA : A ∈ Set.range j.toSet) (hlarge : ¬ IsModelCountable (Set.range j.toSet) A)
    (hfin : ∀ a ∈ A, a.card < ℵ₀) :
    ∃ (n : ℕ) (U : ZFSet.{0}), U ∈ Set.range j.toSet ∧ U ⊆ A ∧
      ¬ IsModelCountable (Set.range j.toSet) U ∧ ∀ u ∈ U, u.card = (n : Cardinal.{0}) := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let R (n a : ZFSet.{0}) := ∃ f ∈ C, ZFSet.IsZFBijection a n f
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) := by
    apply (IsDef.ex (hC.isDef_isZFBijection.relabel ![2, 1, 0])).congr
    intro xs
    change _ ↔ ∃ z : C, ZFSet.IsZFBijection (xs 1).val (xs 0).val z.val
    exact ⟨fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩, fun ⟨f, h⟩ => ⟨f, f.property, h⟩⟩
  have hcover : A.sep (fun a => ∃ n ∈ ZFSet.omega, R n a) = A := by
    ext a
    refine ZFSet.mem_sep.trans ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
    obtain ⟨_, n, hn, f, hf, hbij⟩ :=
      hC.isModelFinite_iff_card_lt_aleph0.mpr ⟨hC.isTransitiveClass hA ha, hfin a ha⟩
    exact ⟨n, ZFSet.omega_eq_toZFSet_omega0.symm ▸ hn, f, hf, hbij⟩
  have hex : ∃ n ∈ ZFSet.omega, ¬ C.IsModelCountable (A.sep (R n)) := by
    by_contra! h
    apply hlarge
    rw [← hcover]
    exact j.modelCountable_sep_exists hZ hw hπ (j.modelCountable_omega hZ hw) hA hd h
  obtain ⟨n, hn, hnl⟩ := hex
  have hn' := ZFSet.omega_eq_toZFSet_omega0 ▸ hn
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hn'
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ
  refine ⟨k, A.sep (R _), hC.sep_fiber_mem hA hd (hC.isTransitiveClass
    hC.isRudimentaryClosed.omega_mem hn), ZFSet.sep_subset, hnl, ?_⟩
  intro u hu
  obtain ⟨_, f, _, hf⟩ := ZFSet.mem_sep.mp hu
  rw [ZFSet.card_eq_of_isZFBijection hf, Ordinal.card_toZFSet, Ordinal.card_nat]

omit hw hπ

/-- A maximal finite root leaves only countably many conditions containing
any fixed extra entry. -/
private theorem TransitiveRepresentation.exists_modelUncountable_root {U : ZFSet.{0}}
    (hU : U ∈ Set.range j.toSet) (hlarge : ¬ IsModelCountable (Set.range j.toSet) U)
    {n : ℕ} (hsize : ∀ p ∈ U, p.card ≤ (n : Cardinal.{0})) :
    ∃ root ∈ Set.range j.toSet, ∃ V ∈ Set.range j.toSet, V ⊆ U ∧
      ¬ IsModelCountable (Set.range j.toSet) V ∧ (∀ p ∈ V, root ⊆ p) ∧
      ∀ a, IsModelCountable (Set.range j.toSet) (V.sep (fun p => a ∈ p ∧ a ∉ root)) := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let P (k : ℕ) := ∃ root ∈ C, root.card = (k : Cardinal.{0}) ∧
    ¬ C.IsModelCountable (U.sep (fun p => root ⊆ p))
  have hZero : P 0 := by
    refine ⟨∅, hC.isRudimentaryClosed.empty_mem, by simp, ?_⟩
    have he : U.sep (fun p => (∅ : ZFSet.{0}) ⊆ p) = U := by
      ext p
      simp [ZFSet.mem_sep, ZFSet.empty_subset]
    rwa [he]
  obtain ⟨root, hrC, hcard, hroot⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hZero
  let V := U.sep (fun p => root ⊆ p)
  let m := Nat.findGreatest P n
  have hdef (r : C) : IsDef C 1 (fun xs => r.val ⊆ (xs 0).val) :=
    (((zfDef_sub.toIsDef hC).fix r).congr (fun _ => Iff.rfl))
  have hV : V ∈ C := (hdef ⟨root, hrC⟩).sep_mem
    hC.isTransitiveClass hC.satisfiesComprehension hU
  refine ⟨root, hrC, V, hV, ZFSet.sep_subset, hroot, fun p hp => (ZFSet.mem_sep.mp hp).2, ?_⟩
  intro a
  let W := V.sep (fun p => a ∈ p ∧ a ∉ root)
  by_cases haV : ∃ p ∈ W, True
  · obtain ⟨p, hp, _⟩ := haV
    obtain ⟨hpV, hap, har⟩ := ZFSet.mem_sep.mp hp
    have haC := hC.isTransitiveClass (hC.isTransitiveClass hV hpV) hap
    let r := insert a root
    have hr : r ∈ C := hC.isRudimentaryClosed.insert_mem haC hrC
    have he : W = U.sep (fun p => r ⊆ p) := by
      ext p
      simp only [W, V, ZFSet.mem_sep, har, not_false_eq_true, and_true]
      constructor
      · rintro ⟨⟨hpU, hp⟩, ha⟩
        exact ⟨hpU, fun z hz => (ZFSet.mem_insert_iff.mp hz).elim (fun h => h ▸ ha) (fun h => hp h)⟩
      · rintro ⟨hpU, hp⟩
        exact ⟨⟨hpU, fun z hz => hp (ZFSet.mem_insert_of_mem _ hz)⟩, hp (ZFSet.mem_insert _ _)⟩
    have hrcard : r.card = ((m + 1 : ℕ) : Cardinal.{0}) := by
      rw [ZFSet.card_insert har, hcard, Nat.cast_add, Nat.cast_one]
    have hrn : m + 1 ≤ n := by
      have h := (ZFSet.card_mono ((ZFSet.mem_sep.mp (he ▸ hp)).2)).trans
        (hsize p (ZFSet.sep_subset hpV))
      rw [hrcard] at h
      exact_mod_cast h
    by_contra hW
    have hP : P (m + 1) := ⟨r, hr, hrcard, by rwa [← he]⟩
    exact Nat.not_succ_le_self m (Nat.le_findGreatest hrn hP)
  · have he : W = ∅ := by
      ext p
      exact ⟨fun hp => (haV ⟨p, hp, trivial⟩).elim, fun hp => (ZFSet.notMem_empty p hp).elim⟩
    change C.IsModelCountable W
    rw [he]
    exact ⟨hC.isRudimentaryClosed.empty_mem, ∅, hC.isRudimentaryClosed.empty_mem,
      ZFSet.isZFInjection_empty _⟩

end OMA.Mo271154.Ground

open scoped Cardinal Ordinal

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

section Coordinates

variable {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {A T : ZFSet.{0}} (hA : A ∈ C) (hT : T ∈ C)
    (hsub : ∀ p ∈ A, p ⊆ T.prod ZFSet.omega)
    {n : ℕ} (hcard : ∀ p ∈ A, p.card = (n : Cardinal.{0}))

include hC hA hT hsub hcard

end Coordinates

private theorem TransitiveRepresentation.specialization_hasCodedCCC {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {w r t : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hnodes : ∀ y, E y t → Internal.InternalNode (E := E) w r y)
    {P L : ZFSet.{0}} (hP : ∀ p, p ∈ P ↔ SpecializationCondition (j.toSet t) (j.toSet r) p)
    (hL : ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) :
    HasCodedCCC (Set.range j.toSet) P L := by
  exact (Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H1).2 M E j.toSet j.injective (fun a b => j.mem_iff)
    (fun a z => j.transitive) hZ w r t hw hπ hlin hnodes P L hP hL

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem IsZFModel.exists_image_of_isDef {C : ZFClass.{0}} (hC : C.IsZFModel)
    {X : ZFSet.{0}} (hX : X ∈ C) {f : ZFSet.{0} → ZFSet.{0}}
    (hmem : ∀ x ∈ X, f x ∈ C) (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) :
    ∃ Y ∈ C, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = f x := by
  obtain ⟨Y, hY, hiff⟩ := hd.replacement (P := fun x y => y.val = f x.val) hC.satisfiesReplacement hX
    (fun x hx => ⟨⟨f x.val, hmem x.val hx⟩, rfl, fun z hz => Subtype.ext hz⟩)
  refine ⟨Y, hY, fun y => (hiff y).trans ?_⟩
  exact ⟨fun ⟨_, x, hx, hy⟩ => ⟨x.val, hx, hy⟩, fun ⟨x, hx, hy⟩ =>
    ⟨hy.symm ▸ hmem x hx, ⟨x, hC.isTransitiveClass hX hx⟩, hx, hy⟩⟩

/-- A definable relation gives a definable function by using the empty set
when the relation does not have a unique value. -/
private noncomputable def uniqueOrEmpty {C : ZFClass.{0}}
    (R : C → C → C → Prop) (a g : C) : ZFSet.{0} := by
  classical
  exact if h : ∃! s : C, R a g s then (Classical.choose h).val else ∅

private theorem isDef_uniqueOrEmpty {C : ZFClass.{0}} (hC : C.IsZFModel)
    {R : C → C → C → Prop} (hd : IsDef C 3 (fun xs => R (xs 0) (xs 1) (xs 2))) :
    IsDef C 3 (fun xs => (xs 2).val = uniqueOrEmpty R (xs 0) (xs 1)) := by
  have hd' : IsDef C 3 (fun xs => R (xs 0) (xs 1) (xs 2) ∧
      ∀ t : C, R (xs 0) (xs 1) t → t = xs 2) := by
    refine (hd.and (IsDef.all ((hd.relabel ![1, 2, 0]).imp (IsDef.of_eq 0 3)))).congr fun _ => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
  refine (hd'.or ((IsDef.ex (hd'.relabel ![1, 2, 0])).not.and
    ((zfDef_isEmpty.toIsDef hC).relabel ![2]))).congr fun xs => ?_
  classical
  let a := xs 0
  let g := xs 1
  let s := xs 2
  change s.val = uniqueOrEmpty R a g ↔
    (R a g s ∧ (∀ t : C, R a g t → t = s)) ∨ (¬ (∃! t : C, R a g t)) ∧ s.val = ∅
  by_cases h : ∃! t : C, R a g t
  · rw [uniqueOrEmpty, dif_pos h]
    simp only [h, not_true_eq_false, false_and, or_false]
    exact ⟨fun e => (Subtype.ext e : s = Classical.choose h).symm ▸ Classical.choose_spec h,
      fun hs => congrArg Subtype.val ((Classical.choose_spec h).2 s hs.1)⟩
  · rw [uniqueOrEmpty, dif_neg h]
    simp only [h, not_false_eq_true, true_and]
    exact ⟨Or.inr, fun hs => hs.elim (fun hs => (h ⟨s, hs⟩).elim) id⟩

private noncomputable def modelRecStep {C : ZFClass.{0}} (R : C → C → C → Prop)
    (a g : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if ha : a ∈ C then
    if hg : g ∈ C then uniqueOrEmpty R ⟨a, ha⟩ ⟨g, hg⟩ else ∅
  else ∅

private theorem IsZFModel.modelRecStep_mem_and_def {C : ZFClass.{0}} (hC : C.IsZFModel)
    {R : C → C → C → Prop} (hd : IsDef C 3 (fun xs => R (xs 0) (xs 1) (xs 2))) :
    (∀ a ∈ C, wfRecStep (modelRecStep R) a ∈ C) ∧
      IsDef C 2 (fun xs => (xs 1).val = wfRecStep (modelRecStep R) (xs 0).val) := by
  classical
  apply hC.wfRecStep_mem_and_def
  · intro a ha g hg
    simp only [modelRecStep, dif_pos ha, dif_pos hg, uniqueOrEmpty]
    split
    · exact (Classical.choose ‹∃! t : C, R ⟨a, ha⟩ ⟨g, hg⟩ t›).property
    · exact hC.isRudimentaryClosed.empty_mem
  · refine (isDef_uniqueOrEmpty hC hd).congr fun xs => ?_
    simp only [modelRecStep, dif_pos (xs 0).property, dif_pos (xs 1).property]

private theorem modelRecStep_eq {C : ZFClass.{0}} {R : C → C → C → Prop} {a g s : C}
    (hs : R a g s) (hu : ∀ t : C, R a g t → t = s) :
    modelRecStep R a.val g.val = s.val := by
  classical
  let h : ∃! t : C, R a g t := ⟨s, hs, hu⟩
  simp only [modelRecStep, dif_pos a.property, dif_pos g.property, uniqueOrEmpty, dif_pos h]
  exact congrArg Subtype.val (hu _ (Classical.choose_spec h).1)

end ZFClass

namespace ZFClass

universe v

private noncomputable def recHistory (f : ZFSet.{0} → ZFSet.{0}) (a : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.iUnion fun b : a.transitiveClosure => {ZFSet.pair b.val (f b.val)}

private theorem recHistory_mem {C : ZFClass.{0}} (hC : C.IsZFModel)
    {f : ZFSet.{0} → ZFSet.{0}} (hf : ∀ a ∈ C, f a ∈ C)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) {a : ZFSet.{0}} (ha : a ∈ C) :
    recHistory f a ∈ C := by
  have hpair : IsDef C 2 (fun xs => (xs 1).val = ZFSet.pair (xs 0).val (f (xs 0).val)) := by
    refine (IsDef.ex ((hd.relabel ![1, 0]).and
      ((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]))).congr fun xs => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun he => ⟨⟨_, hf _ (xs 0).property⟩, rfl, he⟩, fun ⟨_, he, hz⟩ => he ▸ hz⟩
  have ht := hC.transitiveClosure_mem ha
  obtain ⟨G, hG, hiff⟩ := hC.exists_image_of_isDef ht
    (fun b hb => let hbC := hC.isTransitiveClass ht hb; hC.isRudimentaryClosed.pair_mem hbC (hf b hbC)) hpair
  refine (show recHistory f a = G from ZFSet.ext fun z => ?_).symm ▸ hG
  rw [hiff, recHistory, ZFSet.mem_iUnion]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, b.property, ZFSet.mem_singleton.mp hb⟩,
    fun ⟨b, hb, he⟩ => ⟨⟨b, hb⟩, ZFSet.mem_singleton.mpr he⟩⟩

private theorem pair_mem_recHistory_iff {f : ZFSet.{0} → ZFSet.{0}} {a b s : ZFSet.{0}}
    (ha : a.IsOrdinal) : ZFSet.pair b s ∈ recHistory f a ↔ b ∈ a ∧ s = f b := by
  have htc : a.transitiveClosure = a :=
    le_antisymm ((ZFSet.transitiveClosure_subset_iff ha.isTransitive).mpr le_rfl) (ZFSet.subset_transitiveClosure a)
  rw [recHistory, ZFSet.mem_iUnion]
  refine ⟨?_, fun ⟨hb, he⟩ => ⟨⟨b, htc.symm ▸ hb⟩, ZFSet.mem_singleton.mpr (congrArg (ZFSet.pair b) he)⟩⟩
  rintro ⟨b', hs⟩
  obtain ⟨e, he⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hs)
  have hb := (ZFSet.transitiveClosure_subset_iff ha.isTransitive).mpr le_rfl b'.property
  exact ⟨e.symm ▸ hb, by simpa only [e] using he⟩

private theorem insert_self_injective : Function.Injective (fun x : ZFSet.{0} => insert x x) := by
  intro x y h
  change insert x x = insert y y at h
  by_contra hne
  have hx : x ∈ insert y y := h ▸ ZFSet.mem_insert x x
  have hy : y ∈ insert x x := h.symm ▸ ZFSet.mem_insert y y
  exact (ZFSet.rank_lt_of_mem ((ZFSet.mem_insert_iff.mp hx).resolve_left hne)).not_gt
    (ZFSet.rank_lt_of_mem ((ZFSet.mem_insert_iff.mp hy).resolve_left (Ne.symm hne)))

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass FirstOrder FirstOrder.Language Internal

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

end OMA.Mo271154.Internal

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

end OMA.Mo271154.Ground

open scoped Cardinal

namespace ZFClass

universe v

private theorem IsZFCModel.exists_injection_of_surjection {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {A B f : ZFSet.{0}} (hA : A ∈ C) (hB : B ∈ C) (hf : f ∈ C) (hfun : ZFSet.IsFunc A B f)
    (hsurj : ∀ y ∈ B, ∃ x ∈ A, (ZFSet.pair x y) ∈ f) :
    ∃ g ∈ C, ZFSet.IsZFInjection B A g := by
  obtain ⟨g, hg, hgf, hback⟩ := hC.exists_isFunc_of_isDef_rel hB hA
    (isDef_pairMem_const hC.isZFModel ⟨f, hf⟩ 1 0) hsurj
  refine ⟨g, hg, hgf, fun a _ b _ x hax hbx => ?_⟩
  have hf₁ := hback a x hax
  have hf₂ := hback b x hbx
  exact (hfun.2 x (ZFSet.pair_mem_prod.mp (hfun.1 hf₁)).1).unique hf₁ hf₂

end ZFClass

namespace OMA.Mo271154.Ground

open FirstOrder OMA.S_mo_271154 ZFClass
open scoped Cardinal

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

/-- Every countable transitive collection of sets is contained in the transitive
representation of a countable model of the target's ZFC axioms. -/
private theorem exists_countable_transitive_zfc_containing (s : Set ZFSet.{0}) (hs : s.Countable)
    (htr : ∀ x ∈ s, ∀ y ∈ x, y ∈ s) :
    ∃ (M : Type) (E : M → M → Prop), Countable M ∧ ModelsZFC E ∧
      ∃ j : TransitiveRepresentation E, s ⊆ Set.range j.toSet ∧
        ∀ b ∈ Set.range j.toSet, ZFSet.omega ⊆ b →
          ∃ g ∈ Set.range j.toSet, ZFSet.IsZFInjection (b.prod b) b g := by
  obtain ⟨M, E, t, hc, hZ, h1, h2, h3, hs', hsq⟩ := (Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H1).1 s hs htr
  exact ⟨M, E, hc, hZ, ⟨t, h1, fun {a b} => h2 a b, fun {a z} => h3 a z⟩, hs', hsq⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.omega_subset_of_nextCardinal {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {w K : M}
    (hw : IsOmega E w) (hK : NextCardinal E w K) :
    ZFSet.omega ⊆ j.toSet K := by
  have hw' := j.omega_eq hZ hw
  have hord := j.ordinal_iff.mpr hK.1
  rcases ZFSet.isOrdinal_omega.mem_trichotomous hord with hmem | he | hmem
  · exact fun _ hx => hord.isTransitive.mem_trans hx hmem
  · exact he ▸ le_rfl
  · exact (hK.2.1 (Internal.injects_of_subset hZ
      (j.subset_iff.mp (hw'.symm ▸ (fun _ hx => ZFSet.isTransitive_omega.mem_trans hx hmem)))
      (Internal.injects_refl hZ w))).elim

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem isGenericFilter_restrict_of_projection {C : ZFClass.{0}} (hC : C.IsZFModel)
    {P L Q K one : ZFSet.{0}} (hPC : P ∈ C) (hLC : L ∈ C)
    (hQ : ZFSet.IsZFForcingPoset Q K one) (hQP : Q ⊆ P)
    (hK : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.pair a b ∈ K ↔ ZFSet.pair a b ∈ L)
    (proj : ∀ p ∈ P, ∃ r ∈ Q, ZFSet.pair p r ∈ L ∧
      (∀ a ∈ Q, ZFSet.pair p a ∈ L → ZFSet.pair r a ∈ K) ∧
      ∀ a ∈ Q, ZFSet.pair a r ∈ K → ∃ q ∈ P, ZFSet.pair q p ∈ L ∧ ZFSet.pair q a ∈ L)
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G) :
    C.IsGenericFilter Q K one (G ∩ Q.toSet) := by
  refine ⟨fun _ h => h.2, ⟨hG.2.1, hQ.1⟩, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact ⟨hG.2.2.1 a ha.1 b (hQP hb) ((hK a ha.2 b hb).mp hab), hb⟩
  · intro a ha b hb
    obtain ⟨p, hp, hpa, hpb⟩ := hG.2.2.2.1 a ha.1 b hb.1
    obtain ⟨r, hr, hpr, hbelow, _⟩ := proj p (hG.1 p hp)
    exact ⟨r, ⟨hG.2.2.1 p hp r (hQP hr) hpr, hr⟩, hbelow a ha.2 hpa, hbelow b hb.2 hpb⟩
  · intro D hDC hDQ hDense
    let R (p : ZFSet.{0}) := ∃ a ∈ D, ZFSet.pair p a ∈ L
    let X := P.sep R
    have hDef : IsDef C 1 (fun xs => R (xs 0).val) :=
      IsDef.ex_mem (P := fun a xs => ZFSet.pair (xs 0).val a ∈ L)
        hC.isTransitiveClass ⟨D, hDC⟩ (isDef_pairMem_const hC ⟨L, hLC⟩ 1 0)
    have hXC : X ∈ C := hDef.sep_mem hC.isTransitiveClass hC.satisfiesComprehension hPC
    have hX : ∀ p ∈ P, ∃ q ∈ X, ZFSet.pair q p ∈ L := by
      intro p hp
      obtain ⟨r, hr, _, _, hLift⟩ := proj p hp
      obtain ⟨d, hd, hdr⟩ := hDense r hr
      obtain ⟨q, hq, hqp, hqd⟩ := hLift d (hDQ hd) hdr
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, d, hd, hqd⟩, hqp⟩
    obtain ⟨p, hpG, hpX⟩ := hG.2.2.2.2 X hXC ZFSet.sep_subset hX
    obtain ⟨_, d, hd, hpd⟩ := ZFSet.mem_sep.mp hpX
    exact ⟨d, ⟨hG.2.2.1 p hpG d (hQP (hDQ hd)) hpd, hDQ hd⟩, hd⟩

private theorem genericExtension_restrict_subset {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {P L Q K one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hQC : Q ∈ C) (hone : one ∈ C)
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G)
    (hH : C.IsGenericFilter Q K one (G ∩ Q.toSet)) :
    C.genericExtension (G ∩ Q.toSet) ⊆ C.genericExtension G := by
  let hZF := hC.isZFModel
  have hsub := subset_genericExtension hZF hone hG
  have hW := isZFCModel_genericExtension_proof hC hP hPC hLC hone hG
  obtain ⟨g, hg, hcode, _⟩ := exists_gSet_and_minimal hZF hPC hone hG
  obtain ⟨k, _, hk, hmin⟩ := exists_gSet_and_minimal hZF hQC hone hH
  have he : k = g ∩ Q := ZFSet.ext fun p => by rw [hk, ZFSet.mem_inter, hcode]; rfl
  exact hmin _ hW hsub (he.symm ▸ hW.isZFModel.isRudimentaryClosed.inter_mem hg (hsub hQC))

end ZFClass

namespace ZFClass

open FirstOrder
universe v

variable {C : ZFClass.{0}} {P L one : ZFSet.{0}}

/-- Semantic forcing for a predicate evaluated in the generic extension. -/
private def ForcesInModel (C : ZFClass.{0}) (P L one p : ZFSet.{0}) {n : ℕ}
    (F : ZFClass.{0} → (Fin n → ZFSet.{0}) → Prop) (τ : Fin n → ZFSet.{0}) : Prop :=
  ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G → p ∈ G → F (C.genericExtension G) (ZFSet.nameVal G ∘ τ)

section ForcesInModel

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : ZFClass.{0} → (Fin n → ZFSet.{0}) → Prop}

include hC hc hP hPC hLC hone

private theorem exists_forcesInModel_of_value (hF : ZFDef.{0} n (fun W _ xs => F W (Subtype.val ∘ xs)))
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G) (τ : Fin n → C)
    (h : F (C.genericExtension G) (ZFSet.nameVal G ∘ Subtype.val ∘ τ)) :
    ∃ p ∈ G, C.ForcesInModel P L one p F (Subtype.val ∘ τ) := by
  obtain ⟨φ, hφ⟩ := hF
  exact (((Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H2) ZFClass.IsZFModel (fun _ => Iff.rfl) C P L one ZFSet.nameVal (C.IsGenericFilter P L one) hC hPC hLC hone hP (fun _ => Iff.rfl) (fun _ _ _ => ZFSet.mem_nameVal_iff)).2 hc n F φ hφ).1 G hG τ h

private theorem isDef_forcesInModel (hF : ZFDef.{0} n (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 1) (fun xs => (xs 0).val ∈ P ∧
      C.ForcesInModel P L one (xs 0).val F (fun i => (xs i.succ).val)) := by
  obtain ⟨φ, hφ⟩ := hF
  exact (((Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H2) ZFClass.IsZFModel (fun _ => Iff.rfl) C P L one ZFSet.nameVal (C.IsGenericFilter P L one) hC hPC hLC hone hP (fun _ => Iff.rfl) (fun _ _ _ => ZFSet.mem_nameVal_iff)).2 hc n F φ hφ).2

end ForcesInModel

/-- Semantic forcing for a predicate of finitely many name values. -/
private def ForcesIn (C : ZFClass.{0}) (P L one p : ZFSet.{0}) {n : ℕ}
    (F : (Fin n → ZFSet.{0}) → Prop) (τ : Fin n → ZFSet.{0}) : Prop :=
  ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G → p ∈ G → F (ZFSet.nameVal G ∘ τ)

section ForcesIn

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : (Fin n → ZFSet.{0}) → Prop}

include hC hc hP hPC hLC hone

private theorem exists_forcesIn_of_value (hF : ZFDef.{0} n (fun _ _ xs => F (Subtype.val ∘ xs)))
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G) (τ : Fin n → C)
    (h : F (ZFSet.nameVal G ∘ Subtype.val ∘ τ)) :
    ∃ p ∈ G, C.ForcesIn P L one p F (Subtype.val ∘ τ) :=
  exists_forcesInModel_of_value hC hc hP hPC hLC hone hF hG τ h

private theorem isDef_forcesIn (hF : ZFDef.{0} n (fun _ _ xs => F (Subtype.val ∘ xs))) :
    IsDef C (n + 1) (fun xs => (xs 0).val ∈ P ∧
      C.ForcesIn P L one (xs 0).val F (fun i => (xs i.succ).val)) :=
  isDef_forcesInModel hC hc hP hPC hLC hone (F := fun _ => F) hF

end ForcesIn

end ZFClass

namespace ZFClass

universe v

private def valueMem (xs : Fin 2 → ZFSet.{0}) : Prop := xs 0 ∈ xs 1
private def valueLe (xs : Fin 3 → ZFSet.{0}) : Prop := (ZFSet.pair (xs 0) (xs 1)) ∈ xs 2

/-- A two-step forcing whose second coordinates range over a set of names. -/
private structure TwoStepPresentation (C : ZFClass.{0}) (P L one A Q K R S : ZFSet.{0}) : Prop where
  carrier_subset : R ⊆ P.prod A
  order_subset : S ⊆ R.prod R
  mem_iff (p σ : ZFSet.{0}) :
    (ZFSet.pair p σ) ∈ R ↔ p ∈ P ∧ σ ∈ A ∧ C.ForcesIn P L one p valueMem ![σ, Q]
  le_iff (p σ q τ : ZFSet.{0}) :
    (ZFSet.pair (ZFSet.pair p σ) (ZFSet.pair q τ)) ∈ S ↔
      (ZFSet.pair p σ) ∈ R ∧ (ZFSet.pair q τ) ∈ R ∧ (ZFSet.pair p q) ∈ L ∧
        C.ForcesIn P L one p valueLe ![σ, τ, K]

variable {C : ZFClass.{0}} {P L one A Q K R S : ZFSet.{0}}

private theorem isDef_forcesIn_mem (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hQ : Q ∈ C) :
    IsDef C 2 (fun xs => (xs 0).val ∈ P ∧ C.ForcesIn P L one (xs 0).val valueMem ![(xs 1).val, Q]) :=
  (((isDef_forcesIn hC hc hP hPC hLC hone (F := valueMem) (ZFDef.of_mem 0 1)).relabel
    ![1, 2, 0]).fix ⟨Q, hQ⟩).congr fun xs => by
    have he : (![(xs 1).val, Q] : Fin 2 → ZFSet.{0}) =
        (fun i => (Matrix.vecCons ⟨Q, hQ⟩ xs (![1, 2, 0] i.succ)).val) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    rfl

private theorem exists_twoStepPresentation (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) :
    ∃ R ∈ C, ∃ S ∈ C, TwoStepPresentation C P L one A Q K R S := by
  let Admit (p σ : ZFSet.{0}) := p ∈ P ∧ C.ForcesIn P L one p valueMem ![σ, Q]
  have hdA : IsDef C 2 (fun xs => Admit (xs 0).val (xs 1).val) :=
    isDef_forcesIn_mem hC hc hP hPC hLC hone hQ
  obtain ⟨R, hRC, hsub, hR⟩ := IsDef.exists_sep_prod hC hPC hA hdA
  let Below (p σ τ : ZFSet.{0}) :=
    p ∈ P ∧ C.ForcesIn P L one p valueLe ![σ, τ, K]
  have hdB : IsDef C 3 (fun xs => Below (xs 0).val (xs 1).val (xs 2).val) :=
    (((isDef_forcesIn hC hc hP hPC hLC hone (F := valueLe) zfDef_pairMem).relabel
      ![1, 2, 3, 0]).fix ⟨K, hK⟩).congr fun xs => by
      have he : (![(xs 1).val, (xs 2).val, K] : Fin 3 → ZFSet.{0}) =
          (fun i => (Matrix.vecCons ⟨K, hK⟩ xs (![1, 2, 3, 0] i.succ)).val) := by
        funext i
        fin_cases i <;> rfl
      dsimp only [Below]
      rw [he]
      rfl
  let Rel (c d : ZFSet.{0}) := ∃ p σ q τ : C,
    c = (ZFSet.pair p.val σ.val) ∧ d = (ZFSet.pair q.val τ.val) ∧ (ZFSet.pair p.val q.val) ∈ L ∧ Below p.val σ.val τ.val
  have hdR : IsDef C 2 (fun xs => Rel (xs 0).val (xs 1).val) := by
    have hdPair := zfDef_isPair.toIsDef hC
    refine IsDef.congr (fun _ => ?_) <|
      IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex ((hdPair.relabel ![0, 1, 4]).and
        ((hdPair.relabel ![2, 3, 5]).and
          ((isDef_pairMem_const hC ⟨L, hLC⟩ 0 2).and (hdB.relabel ![0, 1, 3])))))))
    simp only [Rel, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨p, σ, q, τ, h⟩ => ⟨τ, q, σ, p, h⟩, fun ⟨τ, q, σ, p, h⟩ => ⟨p, σ, q, τ, h⟩⟩
  obtain ⟨S, hSC, hSsub, hS⟩ := IsDef.exists_sep_prod hC hRC hRC hdR
  refine ⟨R, hRC, S, hSC, hsub, hSsub, fun p σ => ?_, fun p σ q τ => ?_⟩
  · refine (hR p σ).trans ?_
    exact ⟨fun ⟨hp, hσ, _, hf⟩ => ⟨hp, hσ, hf⟩, fun ⟨hp, hσ, hf⟩ => ⟨hp, hσ, hp, hf⟩⟩
  · rw [hS]
    refine and_congr_right fun hp => and_congr_right fun hq => ?_
    refine ⟨?_, fun ⟨hle, hforce⟩ => ?_⟩
    · rintro ⟨p', σ', q', τ', hleft, hright, hle, _, hforce⟩
      obtain ⟨hp', hσ'⟩ := ZFSet.pair_injective hleft
      obtain ⟨hq', hτ'⟩ := ZFSet.pair_injective hright
      exact ⟨hp'.symm ▸ hq'.symm ▸ hle, hp'.symm ▸ hσ'.symm ▸ hτ'.symm ▸ hforce⟩
    · obtain ⟨hpP, hσA⟩ := ZFSet.pair_mem_prod.mp (hsub hp)
      obtain ⟨hqP, hτA⟩ := ZFSet.pair_mem_prod.mp (hsub hq)
      let ht := hC.isTransitiveClass
      exact ⟨⟨p, ht hPC hpP⟩, ⟨σ, ht hA hσA⟩, ⟨q, ht hPC hqP⟩, ⟨τ, ht hA hτA⟩,
        rfl, rfl, hle, hpP, hforce⟩

namespace TwoStepPresentation

variable (h : TwoStepPresentation C P L one A Q K R S)
  (hP : ZFSet.IsZFForcingPoset P L one) {top : ZFSet.{0}}
  (htop : top ∈ A)
  (hQ : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G top))

include h htop hQ in
private theorem mem_top {p : ZFSet.{0}} (hp : p ∈ P) : (ZFSet.pair p top) ∈ R :=
  (h.mem_iff p top).mpr ⟨hp, htop, fun G hG _ => (hQ G hG).1⟩

include h hQ in
private theorem strengthen {p q σ : ZFSet.{0}} (hp : p ∈ P)
    (hpq : (ZFSet.pair p q) ∈ L) (hs : (ZFSet.pair q σ) ∈ R) :
    (ZFSet.pair p σ) ∈ R ∧ (ZFSet.pair (ZFSet.pair p σ) (ZFSet.pair q σ)) ∈ S := by
  obtain ⟨hq, hσ, hmem⟩ := (h.mem_iff q σ).mp hs
  have hmem' : C.ForcesIn P L one p valueMem ![σ, Q] :=
    fun G hG hpG => hmem G hG (hG.2.2.1 p hpG q hq hpq)
  have hpσ := (h.mem_iff p σ).mpr ⟨hp, hσ, hmem'⟩
  exact ⟨hpσ, (h.le_iff p σ q σ).mpr
    ⟨hpσ, hs, hpq, fun G hG hpG => (hQ G hG).2.2.1 _ (hmem' G hG hpG)⟩⟩

include h hP htop hQ in
private theorem isZFForcingPoset : ZFSet.IsZFForcingPoset R S (ZFSet.pair one top) := by
  refine ⟨h.mem_top htop hQ hP.1, h.order_subset, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hc)
    exact (h.strengthen hQ hp (hP.2.2.1 p hp) hc).2
  · intro c hc d hd e he hcd hde
    obtain ⟨p, hp, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hc)
    obtain ⟨q, hq, τ, hτ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hd)
    obtain ⟨r, hr, υ, hυ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset he)
    obtain ⟨_, _, hpq, hστ⟩ := (h.le_iff p σ q τ).mp hcd
    obtain ⟨_, _, hqr, hτυ⟩ := (h.le_iff q τ r υ).mp hde
    refine (h.le_iff p σ r υ).mpr ⟨hc, he, hP.2.2.2.1 p hp q hq r hr hpq hqr, ?_⟩
    intro G hG hpG
    have hqG := hG.2.2.1 p hpG q hq hpq
    have hrG := hG.2.2.1 q hqG r hr hqr
    exact (hQ G hG).2.2.2.1 _ (((h.mem_iff p σ).mp hc).2.2 G hG hpG)
      _ (((h.mem_iff q τ).mp hd).2.2 G hG hqG) _ (((h.mem_iff r υ).mp he).2.2 G hG hrG)
      (hστ G hG hpG) (hτυ G hG hqG)
  · intro c hc
    obtain ⟨p, hp, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hc)
    exact (h.le_iff p σ one top).mpr ⟨hc, h.mem_top htop hQ hP.1, hP.2.2.2.2 p hp,
      fun G hG hpG => (hQ G hG).2.2.2.2 _ (((h.mem_iff p σ).mp hc).2.2 G hG hpG)⟩

/-- The projection of a two-step generic to its first forcing. -/
private def firstFilter (J : Set ZFSet.{0}) : Set ZFSet.{0} := {p | ∃ σ, (ZFSet.pair p σ) ∈ J}

include h htop hQ in
private theorem firstFilter_generic (hC : C.IsZFModel) (hA : A ∈ C) (hR : R ∈ C)
    {J : Set ZFSet.{0}} (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) :
    C.IsGenericFilter P L one (firstFilter J) := by
  let hrud := hC.isRudimentaryClosed
  refine ⟨fun p ⟨σ, hp⟩ => ((h.mem_iff p σ).mp (hJ.1 _ hp)).1, ⟨top, hJ.2.1⟩, ?_, ?_, ?_⟩
  · rintro p ⟨σ, hp⟩ q hq hpq
    have hqtop := h.mem_top htop hQ hq
    have hpR := hJ.1 _ hp
    have hle := (h.le_iff p σ q top).mpr ⟨hpR, hqtop, hpq,
      fun G hG hpG => (hQ G hG).2.2.2.2 _ (((h.mem_iff p σ).mp hpR).2.2 G hG hpG)⟩
    exact ⟨top, hJ.2.2.1 _ hp _ hqtop hle⟩
  · rintro p ⟨σ, hp⟩ q ⟨τ, hq⟩
    obtain ⟨c, hcJ, hcp, hcq⟩ := hJ.2.2.2.1 _ hp _ hq
    obtain ⟨r, _, υ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset (hJ.1 c hcJ))
    exact ⟨r, ⟨υ, hcJ⟩, ((h.le_iff r υ p σ).mp hcp).2.2.1, ((h.le_iff r υ q τ).mp hcq).2.2.1⟩
  · intro D hDC hsub hdense
    let E := D.prod A ∩ R
    have hEC := hrud.inter_mem (hrud.prod_mem hDC hA) hR
    have hER : E ⊆ R := fun _ he => (ZFSet.mem_inter.mp he).2
    have hED : ∀ c ∈ R, ∃ d ∈ E, (ZFSet.pair d c) ∈ S := by
      intro c hc
      obtain ⟨p, hp, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hc)
      obtain ⟨q, hqD, hqp⟩ := hdense p hp
      obtain ⟨hqR, hqle⟩ := h.strengthen hQ (hsub hqD) hqp hc
      exact ⟨(ZFSet.pair q σ), ZFSet.mem_inter.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hqD, hσ⟩, hqR⟩, hqle⟩
    obtain ⟨c, hcJ, hcE⟩ := hJ.2.2.2.2 E hEC hER hED
    obtain ⟨p, hpD, σ, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_inter.mp hcE).1
    exact ⟨p, ⟨σ, hcJ⟩, hpD⟩

include h hP htop hQ in
private theorem pairTop_mem_generic {J : Set ZFSet.{0}}
    (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) {p : ZFSet.{0}} (hp : p ∈ firstFilter J) :
    (ZFSet.pair p top) ∈ J := by
  obtain ⟨σ, hpσ⟩ := hp
  have hpR := hJ.1 _ hpσ
  obtain ⟨hpP, _, hpMem⟩ := (h.mem_iff p σ).mp hpR
  have hptop := h.mem_top htop hQ hpP
  exact hJ.2.2.1 _ hpσ _ hptop <| (h.le_iff p σ p top).mpr ⟨hpR, hptop, hP.2.2.1 p hpP,
    fun G hG hpG => (hQ G hG).2.2.2.2 _ (hpMem G hG hpG)⟩

/-- The upward closure of the evaluated second coordinates. -/
private def secondFilter (Q K : ZFSet.{0}) (J : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {x | x ∈ ZFSet.nameVal (firstFilter J) Q ∧
    ∃ p σ, (ZFSet.pair p σ) ∈ J ∧ (ZFSet.pair (ZFSet.nameVal (firstFilter J) σ) x) ∈ ZFSet.nameVal (firstFilter J) K}

private def valueDense (xs : Fin 3 → ZFSet.{0}) : Prop :=
  xs 0 ⊆ xs 1 ∧ ∀ q ∈ xs 1, ∃ d ∈ xs 0, (ZFSet.pair d q) ∈ xs 2

private theorem zfDef_valueDense :
    ZFDef.{0} 3 (fun _ _ xs => valueDense (Subtype.val ∘ xs)) := by
  refine ZFDef.congr (fun M hM xs => ?_) <|
    ((zfDef_sub.relabel ![0, 1]).and
      (ZFDef.all ((ZFDef.of_mem 0 2).imp
        (ZFDef.ex ((ZFDef.of_mem 0 2).and (zfDef_pairMem.relabel ![0, 1, 4]))))))
  simp only [valueDense, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ => ?_
  let ht := hM.isTransitiveClass
  exact ⟨fun h q hq => by
    obtain ⟨d, hd, hle⟩ := h q.val hq
    exact ⟨⟨d, ht (xs 0).property hd⟩, hd, hle⟩,
    fun h q hq => by
      obtain ⟨d, hd, hle⟩ := h ⟨q, ht (xs 1).property hq⟩ hq
      exact ⟨d.val, hd, hle⟩⟩

private def valueWitness (xs : Fin 5 → ZFSet.{0}) : Prop :=
  xs 0 ∈ xs 1 ∧ xs 0 ∈ xs 2 ∧ (ZFSet.pair (xs 0) (xs 3)) ∈ xs 4

private theorem zfDef_valueWitness :
    ZFDef.{0} 5 (fun _ _ xs => valueWitness (Subtype.val ∘ xs)) :=
  ((ZFDef.of_mem 0 1).and ((ZFDef.of_mem 0 2).and (zfDef_pairMem.relabel ![0, 3, 4]))).congr
    fun _ _ _ => by simp [valueWitness]

include h hP htop hQ in
private theorem secondFilter_generic (hC : C.IsZFModel) (hc : C.Countable)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQC : Q ∈ C) (hKC : K ∈ C) (hR : R ∈ C) (hS : S ∈ C)
    (hcover : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
      ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    {J : Set ZFSet.{0}} (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) :
    (C.genericExtension (firstFilter J)).IsGenericFilter
      (ZFSet.nameVal (firstFilter J) Q) (ZFSet.nameVal (firstFilter J) K)
      (ZFSet.nameVal (firstFilter J) top) (secondFilter Q K J) := by
  let G := firstFilter J
  let val := ZFSet.nameVal G
  have hG := h.firstFilter_generic htop hQ hC hA hR hJ
  have hposet := hQ G hG
  have hmem {p σ : ZFSet.{0}} (hp : (ZFSet.pair p σ) ∈ J) : val σ ∈ val Q :=
    ((h.mem_iff p σ).mp (hJ.1 _ hp)).2.2 G hG ⟨σ, hp⟩
  have hle {p σ q τ : ZFSet.{0}} (hp : (ZFSet.pair p σ) ∈ J)
      (hpq : (ZFSet.pair (ZFSet.pair p σ) (ZFSet.pair q τ)) ∈ S) : (ZFSet.pair (val σ) (val τ)) ∈ val K :=
    ((h.le_iff p σ q τ).mp hpq).2.2.2 G hG ⟨σ, hp⟩
  refine ⟨fun _ hx => hx.1, ⟨hposet.1, one, top, hJ.2.1, hposet.2.2.1 _ hposet.1⟩, ?_, ?_, ?_⟩
  · rintro x ⟨hx, p, σ, hp, hs⟩ y hy hxy
    exact ⟨hy, p, σ, hp, hposet.2.2.2.1 _ (hmem hp) _ hx _ hy hs hxy⟩
  · rintro x ⟨hx, p, σ, hp, hs⟩ y ⟨hy, q, τ, hq, ht⟩
    obtain ⟨c, hcJ, hcp, hcq⟩ := hJ.2.2.2.1 _ hp _ hq
    obtain ⟨r, _, υ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset (hJ.1 _ hcJ))
    have hu := hmem hcJ
    exact ⟨val υ, ⟨hu, r, υ, hcJ, hposet.2.2.1 _ hu⟩,
      hposet.2.2.2.1 _ hu _ (hmem hp) _ hx (hle hcJ hcp) hs,
      hposet.2.2.2.1 _ hu _ (hmem hq) _ hy (hle hcJ hcq) ht⟩
  · rintro D ⟨δ, hδ, rfl⟩ hDsub hDdense
    let ht := hC.isTransitiveClass
    obtain ⟨p, hpG, hpForce⟩ := exists_forcesIn_of_value hC hc hP hPC hLC hone
      zfDef_valueDense hG ![⟨δ, hδ⟩, ⟨Q, hQC⟩, ⟨K, hKC⟩] (by exact ⟨hDsub, hDdense⟩)
    let Hit (c : ZFSet.{0}) := ∃ q τ : C, c = (ZFSet.pair q.val τ.val) ∧
      q.val ∈ P ∧ C.ForcesIn P L one q.val valueMem ![τ.val, δ]
    have hdHit : IsDef C 1 (fun xs => Hit (xs 0).val) := by
      have hdMem := isDef_forcesIn_mem hC hc hP hPC hLC hone hδ
      refine IsDef.congr (fun _ => ?_) <|
        IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hC).relabel ![0, 1, 2]).and
          (hdMem.relabel ![0, 1])))
      simp only [Hit, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨q, τ, h⟩ => ⟨τ, q, h⟩, fun ⟨τ, q, h⟩ => ⟨q, τ, h⟩⟩
    have hbelow : ∀ c ∈ R, (ZFSet.pair c (ZFSet.pair p top)) ∈ S →
        ∃ d ∈ R, (ZFSet.pair d c) ∈ S ∧ Hit d := by
      intro c hcR hcp
      obtain ⟨r, hrP, τ, hτ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hcR)
      have hrp := ((h.le_iff r τ p top).mp hcp).2.2.1
      obtain ⟨I, hrI, hI⟩ := exists_isGenericFilter_of_countable hc hP hrP
      have hpI := hI.2.2.1 r hrI p (hG.1 p hpG) hrp
      have hτQ := ((h.mem_iff r τ).mp hcR).2.2 I hI hrI
      obtain ⟨hsub, hdense⟩ := hpForce I hI hpI
      obtain ⟨x, hx, hxτ⟩ := hdense _ hτQ
      obtain ⟨σ, hσ, hσx⟩ := hcover I hI x (hsub hx)
      have hrσForm : valueWitness (ZFSet.nameVal I ∘
          ![σ, Q, δ, τ, K]) := by
        simp only [valueWitness, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨hσx.symm ▸ hsub hx, hσx.symm ▸ hx, hσx.symm ▸ hxτ⟩
      obtain ⟨a, haI, haForce⟩ := exists_forcesIn_of_value hC hc hP hPC hLC hone zfDef_valueWitness hI
        ![⟨σ, ht hA hσ⟩, ⟨Q, hQC⟩, ⟨δ, hδ⟩, ⟨τ, ht hA hτ⟩, ⟨K, hKC⟩] (by exact hrσForm)
      obtain ⟨b, hbI, hbr, hba⟩ := hI.2.2.2.1 r hrI a haI
      have hbP := hI.1 b hbI
      have hbrForce : C.ForcesIn P L one b valueWitness ![σ, Q, δ, τ, K] :=
        fun F hF hbF => haForce F hF (hF.2.2.1 b hbF a (hI.1 a haI) hba)
      have hbσ := (h.mem_iff b σ).mpr
        ⟨hbP, hσ, fun F hF hbF => (hbrForce F hF hbF).1⟩
      exact ⟨(ZFSet.pair b σ), hbσ, (h.le_iff b σ r τ).mpr
        ⟨hbσ, hcR, hbr, fun F hF hbF => (hbrForce F hF hbF).2.2⟩,
        ⟨⟨b, ht hPC hbP⟩, ⟨σ, ht hA hσ⟩, rfl, hbP, fun F hF hbF => (hbrForce F hF hbF).2.1⟩⟩
    have hpJ := h.pairTop_mem_generic hP htop hQ hJ hpG
    obtain ⟨c, hcJ, q, τ, rfl, _, hhit⟩ := exists_mem_generic_of_dense_below hC
      (h.isZFForcingPoset hP htop hQ) hR hS hJ hpJ hdHit hbelow
    exact ⟨val τ.val, ⟨hmem hcJ, q.val, τ.val, hcJ, hposet.2.2.1 _ (hmem hcJ)⟩,
      hhit G hG ⟨τ.val, hcJ⟩⟩

private theorem genericExtensions_subset_of_code {W : ZFClass.{0}} (hC : C.IsZFModel)
    (hW : W.IsZFCModel) (hCW : C ⊆ W) (hP : P ∈ C) (hone : one ∈ C)
    (hQ : Q ∈ C) (hK : K ∈ C) {j : ZFSet.{0}} (hj : j ∈ W)
    {J : Set ZFSet.{0}} (hcode : ∀ c, c ∈ j ↔ c ∈ J)
    (hG : C.IsGenericFilter P L one (firstFilter J)) :
    C.genericExtension (firstFilter J) ⊆ W ∧
      (C.genericExtension (firstFilter J)).genericExtension (secondFilter Q K J) ⊆ W := by
  let hZ := hW.isZFModel
  let ht := hZ.isTransitiveClass
  let G := firstFilter J
  let g := P.sep (fun p => ∃ σ : W, (ZFSet.pair p σ.val) ∈ j)
  have hg : g ∈ W := (IsDef.congr (fun _ => by simp) <|
    IsDef.ex (isDef_pairMem_const hZ ⟨j, hj⟩ 1 0)).sep_mem ht hZ.satisfiesComprehension (hCW hP)
  have hgcode (p : ZFSet.{0}) : p ∈ g ↔ p ∈ G := by
    rw [ZFSet.mem_sep]
    refine ⟨fun ⟨_, σ, hpσ⟩ => ⟨σ.val, (hcode _).mp hpσ⟩, ?_⟩
    rintro ⟨σ, hpσ⟩
    have hpσj := (hcode _).mpr hpσ
    exact ⟨hG.1 p ⟨σ, hpσ⟩, ⟨σ, pair_right_mem_of_isTransitive ht (ht hj hpσj)⟩, hpσj⟩
  obtain ⟨g₀, _, hg₀code, hgmin⟩ := exists_gSet_and_minimal hC hP hone hG
  have hg₀g : g₀ = g := ZFSet.ext fun p => (hg₀code p).trans (hgcode p).symm
  have hsub := hgmin W hW hCW (hg₀g.symm ▸ hg)
  refine ⟨hsub, ?_⟩
  obtain ⟨hval, hdVal⟩ := hZ.nameVal_mem_and_def hg hgcode
  let Qval := ZFSet.nameVal G Q
  let Kval := ZFSet.nameVal G K
  have hQV := hval Q (hCW hQ)
  have hKV := hval K (hCW hK)
  let Reads (x : ZFSet.{0}) := ∃ y σ p : W, (ZFSet.pair p.val σ.val) ∈ j ∧
    y.val = ZFSet.nameVal G σ.val ∧ (ZFSet.pair y.val x) ∈ Kval
  let k := Qval.sep Reads
  have hdReads : IsDef W 1 (fun xs => Reads (xs 0).val) := by
    exact IsDef.congr (fun _ => by simp [Reads]) <|
      IsDef.ex (IsDef.ex (IsDef.ex ((isDef_pairMem_const hZ ⟨j, hj⟩ 0 1).and
        ((hdVal.relabel ![1, 2]).and (isDef_pairMem_const hZ ⟨Kval, hKV⟩ 2 3)))))
  have hk : k ∈ W := hdReads.sep_mem ht hZ.satisfiesComprehension hQV
  have hkcode (x : ZFSet.{0}) : x ∈ k ↔ x ∈ secondFilter Q K J := by
    rw [ZFSet.mem_sep]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨y, σ, p, hpair, he, hle⟩
      exact ⟨p.val, σ.val, (hcode _).mp hpair, he ▸ hle⟩
    · rintro ⟨p, σ, hpair, hle⟩
      have hj' := ht hj ((hcode _).mpr hpair)
      have hpW := pair_left_mem_of_isTransitive ht hj'
      have hσW := pair_right_mem_of_isTransitive ht hj'
      exact ⟨⟨_, hval σ hσW⟩, ⟨σ, hσW⟩, ⟨p, hpW⟩, (hcode _).mpr hpair, rfl, hle⟩
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := mem_genericExtension_iff.mp hx
  exact hZ.nameVal_mem hk hkcode (hsub hτ)

end TwoStepPresentation

end ZFClass

namespace ZFClass

universe v

private def selectedName {n : ℕ} (C : ZFClass.{0}) (P L one A : ZFSet.{0})
    (cs : Fin n → ZFSet.{0}) (F : ZFClass.{0} → (Fin (n + 1) → ZFSet.{0}) → Prop) :
    ZFSet.{0} :=
  (A.prod P).sep fun z => ∃ σ p, z = ZFSet.pair σ p ∧
    ZFSet.IsZFForcingPoset P L one ∧ C.ForcesInModel P L one p F (Matrix.vecCons σ cs)

/-- Form a name for the values in a set of candidate names that satisfy a formula. -/
private theorem exists_name_of_definable_values_in_model {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {P L one A : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C)
    {n : ℕ} (cs : Fin n → C) {F : ZFClass.{0} → (Fin (n + 1) → ZFSet.{0}) → Prop}
    (hF : ZFDef.{0} (n + 1) (fun W _ xs => F W (Subtype.val ∘ xs))) :
    ∃ τ ∈ C, τ = selectedName C P L one A (Subtype.val ∘ cs) F ∧
      ∀ {G : Set ZFSet.{0}}, C.IsGenericFilter P L one G → ∀ x,
        x ∈ ZFSet.nameVal G τ ↔ ∃ σ ∈ A, ZFSet.nameVal G σ = x ∧
          F (C.genericExtension G) (Matrix.vecCons x (ZFSet.nameVal G ∘ Subtype.val ∘ cs)) := by
  let Args (σ : ZFSet.{0}) := Matrix.vecCons σ (Subtype.val ∘ cs)
  let Pred (σ p : ZFSet.{0}) := p ∈ P ∧ C.ForcesInModel P L one p F (Args σ)
  have hd₀ := isDef_forcesInModel hC hc hP hPC hLC hone hF
  let f : Fin (n + 1 + 1) → Fin (n + 2) :=
    Fin.cases (Fin.natAdd n 1) (Fin.cases (Fin.natAdd n 0) (Fin.castAdd 2))
  have hd : IsDef C 2 (fun xs => Pred (xs 0).val (xs 1).val) := by
    refine ((hd₀.relabel f).fixLeft cs).congr fun xs => ?_
    have hf₀ : Fin.addCases cs xs (f 0) = xs 1 := by simp [f]
    have ht : (fun i : Fin (n + 1) => (Fin.addCases cs xs (f i.succ) : C).val) = Args (xs 0).val := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show f (0 : Fin (n + 1)).succ = Fin.natAdd n 0 from rfl, Fin.addCases_right]
        rfl
      · rw [show f j.succ.succ = Fin.castAdd 2 j from rfl, Fin.addCases_left]
        simp [Args]
    simp only [Pred, Function.comp_apply, hf₀, ht]
  obtain ⟨τ, hτ, hsub, hτiff⟩ := IsDef.exists_sep_prod hC hA hPC hd
  have hEq : τ = selectedName C P L one A (Subtype.val ∘ cs) F := by
    ext z
    constructor
    · intro hz
      obtain ⟨σ, hσ, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
      exact ZFSet.mem_sep.mpr ⟨hsub hz, σ, p, rfl, hP, ((hτiff σ p).mp hz).2.2.2⟩
    · intro hz
      obtain ⟨hz, σ, p, rfl, _, hf⟩ := ZFSet.mem_sep.mp hz
      obtain ⟨hσ, hp⟩ := ZFSet.pair_mem_prod.mp hz
      exact (hτiff σ p).mpr ⟨hσ, hp, hp, hf⟩
  refine ⟨τ, hτ, hEq, fun {G} hG x => ?_⟩
  have heval (σ : ZFSet.{0}) : ZFSet.nameVal G ∘ Args σ =
      Matrix.vecCons (ZFSet.nameVal G σ) (ZFSet.nameVal G ∘ Subtype.val ∘ cs) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Args]
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hσp, rfl⟩
    obtain ⟨hσ, _, _, hf⟩ := (hτiff σ p).mp hσp
    exact ⟨σ, hσ, rfl, heval σ ▸ hf G hG hpG⟩
  · rintro ⟨σ, hσ, rfl, hFval⟩
    let σC : C := ⟨σ, hC.isTransitiveClass hA hσ⟩
    let as := Matrix.vecCons σC cs
    have ha : Subtype.val ∘ as = Args σ := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [as, Args, σC]
    have hform : F (C.genericExtension G) (ZFSet.nameVal G ∘ Subtype.val ∘ as) := by rw [ha, heval]; exact hFval
    obtain ⟨p, hpG, hp⟩ := exists_forcesInModel_of_value hC hc hP hPC hLC hone hF hG as hform
    exact ⟨σ, p, hpG, (hτiff σ p).mpr ⟨hσ, hG.1 p hpG, hG.1 p hpG, ha ▸ hp⟩, rfl⟩

/-- Form a name for the values in a set of candidate names that satisfy a formula. -/
private theorem exists_name_of_definable_values {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {P L one A : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C)
    {n : ℕ} (cs : Fin n → C) {F : (Fin (n + 1) → ZFSet.{0}) → Prop}
    (hF : ZFDef.{0} (n + 1) (fun _ _ xs => F (Subtype.val ∘ xs))) :
    ∃ τ ∈ C, τ = selectedName C P L one A (Subtype.val ∘ cs) (fun _ => F) ∧
      ∀ {G : Set ZFSet.{0}}, C.IsGenericFilter P L one G → ∀ x,
        x ∈ ZFSet.nameVal G τ ↔ ∃ σ ∈ A, ZFSet.nameVal G σ = x ∧
          F (Matrix.vecCons x (ZFSet.nameVal G ∘ Subtype.val ∘ cs)) :=
  exists_name_of_definable_values_in_model hC hc hP hPC hLC hone hA cs (F := fun _ => F) hF

end ZFClass

namespace ZFClass

universe v

private theorem IsZFModel.restrict_injection {C : ZFClass.{0}} (hC : C.IsZFModel)
    {A B X f : ZFSet.{0}} (hX : X ∈ C) (hB : B ∈ C) (hf : f ∈ C)
    (hsub : X ⊆ A) (hinj : ZFSet.IsZFInjection A B f) :
    ∃ g ∈ C, ZFSet.IsZFInjection X B g := by
  let hr := hC.isRudimentaryClosed
  let g := X.prod B ∩ f
  refine ⟨g, hr.inter_mem (hr.prod_mem hX hB) hf, ⟨fun _ h => (ZFSet.mem_inter.mp h).1, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, huy⟩ := hinj.1.2 x (hsub hx)
    have hyB := (ZFSet.pair_mem_prod.mp (hinj.1.1 hy)).2
    exact ⟨y, ZFSet.mem_inter.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hyB⟩, hy⟩,
      fun y' hz => huy y' (ZFSet.mem_inter.mp hz).2⟩
  · exact fun _ hx _ hy _ hxz hyz =>
      hinj.2 _ (hsub hx) _ (hsub hy) _ (ZFSet.mem_inter.mp hxz).2 (ZFSet.mem_inter.mp hyz).2

end ZFClass

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

private theorem bounded_subset_of_nextCardinal (hZ : ModelsZFC E) {B K H : M}
    (hH : NextCardinal E K H) (hB : SubsetOf E B H) (hBsmall : Injects E B K)
    (hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n K ∧ E m K ∧ OrderedPairOf E z n m) →
      Injects E p K) :
    ∃ a, E a H ∧ ∀ b, E b B → b = a ∨ E b a := by
  obtain ⟨U, hU⟩ := hZ.unionSet B
  have hu := injects_union_of_countable hZ hU hBsmall (fun b hb => hH.2.2 b (hB b hb)) hpair
  have hgap : ∃ a, E a H ∧ ¬ E a U := by
    by_contra! hall
    exact hH.2.1 (injects_of_subset hZ hall hu)
  obtain ⟨a, ha, haU⟩ := hgap
  refine ⟨a, ha, fun b hb => ?_⟩
  rcases ordinal_members_trichotomy hZ hH.1 b a (hB b hb) ha with h | h | h
  · exact .inl h
  · exact .inr h
  · exact (haU ((hU a).mpr ⟨b, hb, h⟩)).elim

end OMA.Mo271154.Internal

namespace ZFClass.TwoStepPresentation

universe v

private def valueCommon (xs : Fin 5 → ZFSet.{0}) : Prop :=
  xs 0 ∈ xs 1 ∧ (ZFSet.pair (xs 0) (xs 2)) ∈ xs 4 ∧ (ZFSet.pair (xs 0) (xs 3)) ∈ xs 4

private theorem zfDef_valueCommon :
    ZFDef.{0} 5 (fun _ _ xs => valueCommon (Subtype.val ∘ xs)) :=
  ((ZFDef.of_mem 0 1).and ((zfDef_pairMem.relabel ![0, 2, 4]).and
    (zfDef_pairMem.relabel ![0, 3, 4]))).congr fun _ _ _ => by simp [valueCommon]

variable {C : ZFClass.{0}} {P L one A Q K R S : ZFSet.{0}}
  (h : TwoStepPresentation C P L one A Q K R S)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/TwoStep/ChainCondition.lean#L95
include h in
private theorem compatible_of_value_compatible (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C)
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G)
    (hcover : ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    {p q σ τ : ZFSet.{0}} (hp : (ZFSet.pair p σ) ∈ R) (hq : (ZFSet.pair q τ) ∈ R)
    (hpG : p ∈ G) (hqG : q ∈ G)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.nameVal G Q)
    (hxσ : (ZFSet.pair x (ZFSet.nameVal G σ)) ∈ ZFSet.nameVal G K)
    (hxτ : (ZFSet.pair x (ZFSet.nameVal G τ)) ∈ ZFSet.nameVal G K) :
    ∃ c ∈ R, (ZFSet.pair c (ZFSet.pair p σ)) ∈ S ∧ (ZFSet.pair c (ZFSet.pair q τ)) ∈ S := by
  let ht := hC.isTransitiveClass
  obtain ⟨_, hσ, _⟩ := (h.mem_iff p σ).mp hp
  obtain ⟨_, hτ, _⟩ := (h.mem_iff q τ).mp hq
  obtain ⟨υ, hυ, hval⟩ := hcover x hx
  obtain ⟨s, hs, hsV⟩ := exists_forcesIn_of_value hC hc hP hPC hLC hone zfDef_valueCommon hG
    ![⟨υ, ht hA hυ⟩, ⟨Q, hQ⟩, ⟨σ, ht hA hσ⟩, ⟨τ, ht hA hτ⟩, ⟨K, hK⟩]
    (by simpa only [valueCommon, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hval] using (And.intro hx (And.intro hxσ hxτ)))
  obtain ⟨r, hr, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
  obtain ⟨b, hb, hbr, hbs⟩ := hG.2.2.2.1 r hr s hs
  have hbP := hG.1 b hb
  have hbV : C.ForcesIn P L one b valueCommon ![υ, Q, σ, τ, K] :=
    fun I hI hbI => hsV I hI (hI.2.2.1 b hbI s (hG.1 s hs) hbs)
  have hbR := (h.mem_iff b υ).mpr ⟨hbP, hυ, fun I hI hbI => (hbV I hI hbI).1⟩
  have hcomp (a : ZFSet.{0}) (ha : a ∈ G) (hra : (ZFSet.pair r a) ∈ L) : (ZFSet.pair b a) ∈ L :=
    hP.2.2.2.1 b hbP r (hG.1 r hr) a (hG.1 a ha) hbr hra
  exact ⟨(ZFSet.pair b υ), hbR, (h.le_iff b υ p σ).mpr
    ⟨hbR, hp, hcomp p hpG hrp, fun I hI hbI => (hbV I hI hbI).2.1⟩,
    (h.le_iff b υ q τ).mpr ⟨hbR, hq, hcomp q hqG hrq, fun I hI hbI => (hbV I hI hbI).2.2⟩⟩

include h in
private theorem exists_countable_active_antichain (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C)
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter P L one G) {top U : ZFSet.{0}}
    (hposet : ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) top)
    (hcover : ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    (hcc : (C.genericExtension G).HasCodedCCC (ZFSet.nameVal G Q) (ZFSet.nameVal G K))
    (hU : U ∈ C) (hUR : U ⊆ R)
    (hanti : ∀ c ∈ U, ∀ d ∈ U, c ≠ d → ¬ ∃ z ∈ R, (ZFSet.pair z c) ∈ S ∧ (ZFSet.pair z d) ∈ S) :
    ∃ T, (C.genericExtension G).IsModelCountable T ∧
      ∀ c, c ∈ T ↔ c ∈ U ∧ ∃ p ∈ G, ∃ σ, c = (ZFSet.pair p σ) := by
  let W := C.genericExtension G
  have hW := isZFCModel_genericExtension_proof hC hP hPC hLC hone hG
  let hZ := hW.isZFModel
  let ht := hZ.isTransitiveClass
  let val := ZFSet.nameVal G
  obtain ⟨g, hg, hgcode, _⟩ := exists_gSet_and_minimal hC.isZFModel hPC hone hG
  have hUW := subset_genericExtension hC.isZFModel hone hG hU
  have hQV : val Q ∈ W := ⟨Q, hQ, rfl⟩
  let Active (c : ZFSet.{0}) := ∃ σ p : W, p.val ∈ g ∧ c = (ZFSet.pair p.val σ.val)
  let T := U.sep Active
  have hdT : IsDef W 1 (fun xs => Active (xs 0).val) :=
    IsDef.congr (fun _ => by simp [Active]) <|
      IsDef.ex (IsDef.ex ((IsDef.of_mem_const 0 ⟨g, hg⟩).and ((zfDef_isPair.toIsDef hZ).relabel ![0, 1, 2])))
  have hT : T ∈ W := hdT.sep_mem ht hZ.satisfiesComprehension hUW
  have hTiff c : c ∈ T ↔ c ∈ U ∧ ∃ p ∈ G, ∃ σ, c = (ZFSet.pair p σ) := by
    rw [ZFSet.mem_sep]
    refine and_congr_right fun hcU => ⟨?_, ?_⟩
    · rintro ⟨σ, p, hp, he⟩
      exact ⟨p.val, (hgcode _).mp hp, σ.val, he⟩
    · rintro ⟨p, hp, σ, rfl⟩
      have hzW := ht hUW hcU
      exact ⟨⟨σ, pair_right_mem_of_isTransitive ht hzW⟩,
        ⟨p, pair_left_mem_of_isTransitive ht hzW⟩, (hgcode _).mpr hp, rfl⟩
  obtain ⟨_, hdVal⟩ := hZ.nameVal_mem_and_def hg hgcode
  let Reads (c x : ZFSet.{0}) := ∃ σ p : W, c = (ZFSet.pair p.val σ.val) ∧ x = val σ.val
  have hdReads : IsDef W 2 (fun xs => Reads (xs 0).val (xs 1).val) :=
    IsDef.congr (fun _ => by simp [Reads, val]) <| IsDef.ex (IsDef.ex
      (((zfDef_isPair.toIsDef hZ).relabel ![0, 1, 2]).and (hdVal.relabel ![1, 3])))
  let V := (val Q).sep (fun x => ∃ c ∈ T, Reads c x)
  have hdV : IsDef W 1 (fun xs => ∃ c ∈ T, Reads c (xs 0).val) :=
    IsDef.ex_mem ht ⟨T, hT⟩ hdReads
  have hV : V ∈ W := hdV.sep_mem ht hZ.satisfiesComprehension hQV
  have hreadUnique {c x y : ZFSet.{0}} (hx : Reads c x) (hy : Reads c y) : x = y := by
    obtain ⟨σ, p, e, hσ⟩ := hx
    obtain ⟨τ, q, e', hτ⟩ := hy
    exact hσ.trans ((congrArg val (ZFSet.pair_injective (e.symm.trans e')).2).trans hτ.symm)
  have hreadCompat {c d x y z : ZFSet.{0}} (hcT : c ∈ T) (hdT' : d ∈ T)
      (hx : Reads c x) (hy : Reads d y) (hz : z ∈ val Q)
      (hzx : (ZFSet.pair z x) ∈ val K) (hzy : (ZFSet.pair z y) ∈ val K) : c = d := by
    obtain ⟨hcU, p, hpG, σ, rfl⟩ := (hTiff c).mp hcT
    obtain ⟨hdU, q, hqG, τ, rfl⟩ := (hTiff d).mp hdT'
    obtain ⟨σ', p', e, hσ⟩ := hx
    obtain ⟨τ', q', e', hτ⟩ := hy
    have hx' : x = val σ := hσ.trans (congrArg val (ZFSet.pair_injective e).2.symm)
    have hy' : y = val τ := hτ.trans (congrArg val (ZFSet.pair_injective e').2.symm)
    have hzσ : (ZFSet.pair z (val σ)) ∈ val K := hx' ▸ hzx
    have hzτ : (ZFSet.pair z (val τ)) ∈ val K := hy' ▸ hzy
    by_contra hne
    exact hanti _ hcU _ hdU hne (h.compatible_of_value_compatible hC.isZFModel hc hP hPC hLC hone
      hA hQ hK hG hcover (hUR hcU) (hUR hdU) hpG hqG hz hzσ hzτ)
  have hVanti : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ¬ ∃ z ∈ val Q, (ZFSet.pair z x) ∈ val K ∧ (ZFSet.pair z y) ∈ val K := by
    rintro x hx y hy hne ⟨z, hz, hzx, hzy⟩
    obtain ⟨_, c, hcT, hcx⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨_, d, hdT', hdy⟩ := ZFSet.mem_sep.mp hy
    exact hne (hreadUnique hcx ((hreadCompat hcT hdT' hcx hdy hz hzx hzy).symm ▸ hdy))
  obtain ⟨f, hf, hfc⟩ := hW.exists_isFunc_of_isDef_rel hT hV hdReads (by
    intro c hcT
    obtain ⟨hcU, p, hpG, σ, rfl⟩ := (hTiff c).mp hcT
    have hz := ht hUW hcU
    have hread : Reads (ZFSet.pair p σ) (val σ) := ⟨⟨σ, pair_right_mem_of_isTransitive ht hz⟩,
      ⟨p, pair_left_mem_of_isTransitive ht hz⟩, rfl, rfl⟩
    have hσQ := ((h.mem_iff p σ).mp (hUR hcU)).2.2 G hG hpG
    exact ⟨_, ZFSet.mem_sep.mpr ⟨hσQ, _, hcT, hread⟩, hread⟩)
  have hfi : ZFSet.IsZFInjection T V f := ⟨hfc.1, fun c hcT d hdT' x hcx hdx => by
    have hx := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hfc.1.1 hcx)).2).1
    exact hreadCompat hcT hdT' (hfc.2 _ _ hcx) (hfc.2 _ _ hdx) hx
      (hposet.2.2.1 x hx) (hposet.2.2.1 x hx)⟩
  obtain ⟨i, hi, hii⟩ := hcc V hV ZFSet.sep_subset hVanti
  exact ⟨T, ⟨hT, compose_injections hZ hT hV hZ.isRudimentaryClosed.omega_mem hf hi hfi hii⟩, hTiff⟩

end ZFClass.TwoStepPresentation

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

private theorem TransitiveRepresentation.omegaOne_regular {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {w K : M}
    (hw : IsOmega E w) (hK : NextCardinal E w K)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π) :
    (∀ a ∈ j.toSet K, ZFClass.IsModelCountable (Set.range j.toSet) a) ∧
    (∀ a ∈ j.toSet K, ∃ b ∈ j.toSet K, a ∈ b) ∧
    ∀ B, ZFClass.IsModelCountable (Set.range j.toSet) B → B ⊆ j.toSet K →
      ∃ a ∈ j.toSet K, ∀ b ∈ B, b = a ∨ b ∈ a := by
  let hord := j.ordinal_iff.mpr hK.1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := j.transitive ha
    exact (j.modelCountable_iff hZ hw).mpr (hK.2.2 b (j.mem_iff.mp ha))
  · intro a ha
    obtain ⟨b, rfl⟩ := j.transitive ha
    obtain ⟨s, hs⟩ := Internal.exists_adjoin hZ b b
    have hsb := j.adjoin_eq hs
    have hsord : (j.toSet s).IsOrdinal := hsb.symm ▸ ZFSet.isOrdinal_succ (hord.mem ha)
    have hsK := Internal.injects_adjoin_omega hZ hw (hK.2.2 b (j.mem_iff.mp ha)) hs
    rcases hsord.mem_trichotomous hord with h | h | h
    · exact ⟨j.toSet s, h, hsb.symm ▸ ZFSet.mem_insert _ _⟩
    · exact (hK.2.1 (j.injective h ▸ hsK)).elim
    · exact (hK.2.1 (Internal.injects_of_subset hZ
        (j.subset_iff.mp (fun _ hy => hsord.isTransitive.mem_trans hy h)) hsK)).elim
  · intro B hB hsub
    obtain ⟨b, rfl⟩ := hB.1
    obtain ⟨π, hπC, hπ'⟩ := hπ
    have hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n w ∧ E m w ∧ OrderedPairOf E z n m) →
        Injects E p w := by
      intro p hp
      apply j.injects_iff.mpr
      refine ⟨π, hπC, ?_⟩
      rw [j.product_eq hZ hp, j.omega_eq hZ hw]
      exact hπ'
    obtain ⟨a, ha, hba⟩ := Internal.bounded_subset_of_nextCardinal hZ hK (j.subset_iff.mp hsub)
      ((j.modelCountable_iff hZ hw).mp hB) hpair
    refine ⟨j.toSet a, j.mem_iff.mpr ha, fun c hc => ?_⟩
    obtain ⟨c', rfl⟩ := j.transitive hc
    exact (hba c' (j.mem_iff.mp hc)).imp (congrArg j.toSet) j.mem_iff.mpr

end OMA.Mo271154.Ground

namespace ZFClass

universe v

/-- Some generic meets cofinally many entries of a coded sequence indexed by a regular ordinal. -/
private theorem exists_generic_unbounded_hits {C : ZFClass.{0}} (hC : C.IsZFCModel) (hc : C.Countable)
    {P L one K f : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hccc : C.HasCodedCCC P L)
    (hKC : K ∈ C) (hK : K.IsOrdinal)
    (hnext : ∀ a ∈ K, ∃ b ∈ K, a ∈ b)
    (hregular : ∀ B, C.IsModelCountable B → B ⊆ K → ∃ a ∈ K, ∀ b ∈ B, b = a ∨ b ∈ a)
    (hfC : f ∈ C) (hf : ZFSet.IsFunc K P f) :
    ∃ G : Set ZFSet.{0}, C.IsGenericFilter P L one G ∧
      ∀ a ∈ K, ∃ b ∈ K, a ∈ b ∧ ∃ q ∈ G, (ZFSet.pair b q) ∈ f := by
  classical
  by_contra! hnone
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let Compat (p q : ZFSet.{0}) := ∃ r ∈ P, (ZFSet.pair r p) ∈ L ∧ (ZFSet.pair r q) ∈ L
  let Block (p a : ZFSet.{0}) := ∀ b q : C, b.val ∈ K → a ∈ b.val → (ZFSet.pair b.val q.val) ∈ f → ¬ Compat p q.val
  have hdCompat : IsDef C 2 (fun xs => Compat (xs 0).val (xs 1).val) := isDef_common_extension hZ hPC hLC
  have hdBlock : IsDef C 2 (fun xs => Block (xs 0).val (xs 1).val) := by
    exact IsDef.congr (fun _ => by simp [Block]) <| IsDef.all (IsDef.all
      ((IsDef.of_mem_const 1 ⟨K, hKC⟩).imp ((IsDef.of_mem 3 1).imp
        ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).imp (hdCompat.relabel ![2, 0]).not))))
  have hblock_of_le {p r a : ZFSet.{0}} (hp : p ∈ P) (hr : r ∈ P) (hrp : (ZFSet.pair r p) ∈ L)
      (h : Block p a) : Block r a := by
    rintro b q hb hab hbq ⟨s, hs, hsr, hsq⟩
    exact h b q hb hab hbq ⟨s, hs, hP.2.2.2.1 s hs r hr p hp hsr hrp, hsq⟩
  let D := P.sep (fun p => ∃ a ∈ K, Block p a)
  have hdD : IsDef C 1 (fun xs => ∃ a ∈ K, Block (xs 0).val a) :=
    IsDef.ex_mem (P := fun a xs => Block (xs 0).val a) ht ⟨K, hKC⟩ (hdBlock.relabel ![1, 0])
  have hDC : D ∈ C := hdD.sep_mem ht hZ.satisfiesComprehension hPC
  have hDdense : ∀ p ∈ P, ∃ r ∈ D, (ZFSet.pair r p) ∈ L := by
    intro p hp
    obtain ⟨G, hpG, hG⟩ := exists_isGenericFilter_of_countable hc hP hp
    obtain ⟨a, haK, haB⟩ := hnone G hG
    let Skip (s : ZFSet.{0}) := ∃ b q : C, b.val ∈ K ∧ a ∈ b.val ∧ (ZFSet.pair b.val q.val) ∈ f ∧ (ZFSet.pair s q.val) ∈ L
    have hdSkip : IsDef C 1 (fun xs => Skip (xs 0).val) := by
      have hdMem : IsDef C 1 (fun xs => a ∈ (xs 0).val) :=
        (IsDef.of_mem (n := 2) 0 1).fix ⟨a, ht hKC haK⟩
      exact IsDef.congr (fun _ => by simp [Skip]) <| IsDef.ex (IsDef.ex
        ((IsDef.of_mem_const 1 ⟨K, hKC⟩).and ((hdMem.relabel ![1]).and
          ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).and (isDef_pairMem_const hZ ⟨L, hLC⟩ 2 0)))))
    let E := P.sep (fun s => Block s a ∨ Skip s)
    have hEC : E ∈ C :=
      ((hdBlock.relabel ![1, 0]).fix ⟨a, ht hKC haK⟩ |>.or hdSkip).sep_mem ht hZ.satisfiesComprehension hPC
    have hEdense : ∀ s ∈ P, ∃ r ∈ E, (ZFSet.pair r s) ∈ L := by
      intro s hs
      by_cases h : Block s a
      · exact ⟨s, ZFSet.mem_sep.mpr ⟨hs, .inl h⟩, hP.2.2.1 s hs⟩
      · unfold Block Compat at h
        push Not at h
        obtain ⟨b, q, hb, hab, hbq, r, hr, hrs, hrq⟩ := h
        exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨b, q, hb, hab, hbq, hrq⟩⟩, hrs⟩
    obtain ⟨s, hsG, hsE⟩ := hG.2.2.2.2 E hEC ZFSet.sep_subset hEdense
    have hs : Block s a := by
      rcases (ZFSet.mem_sep.mp hsE).2 with h | ⟨b, q, hbK, hab, hbq, hsq⟩
      · exact h
      · exact (haB b.val hbK hab q.val
          (hG.2.2.1 s hsG q.val (ZFSet.pair_mem_prod.mp (hf.1 hbq)).2 hsq) hbq).elim
    obtain ⟨r, hrG, hrs, hrp⟩ := hG.2.2.2.1 s hsG p hpG
    have hr := hG.1 r hrG
    exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, a, haK, hblock_of_le (hG.1 s hsG) hr hrs hs⟩, hrp⟩
  obtain ⟨A, hAC, hAD, hanti, hmax⟩ := hC.exists_maximal_antichain hP hPC hLC hDC ZFSet.sep_subset
  have hAP : A ⊆ P := hAD.trans ZFSet.sep_subset
  obtain ⟨i, hi, hii⟩ := hccc A hAC hAP hanti
  obtain ⟨g, hg, hgf, hgBlock⟩ := hC.exists_isFunc_of_isDef_rel hAC hKC hdBlock
    (fun p hp => (ZFSet.mem_sep.mp (hAD hp)).2)
  let B := K.sep (fun a => ∃ p ∈ A, (ZFSet.pair p a) ∈ g)
  have hdB : IsDef C 1 (fun xs => ∃ p ∈ A, (ZFSet.pair p ((xs 0).val)) ∈ g) :=
    IsDef.ex_mem (P := fun p (xs : Fin 1 → C) => (ZFSet.pair p ((xs 0).val)) ∈ g)
      ht ⟨A, hAC⟩ (isDef_pairMem_const hZ ⟨g, hg⟩ 0 1)
  have hBC : B ∈ C := hdB.sep_mem ht hZ.satisfiesComprehension hKC
  have hgf' : ZFSet.IsFunc A B g := by
    refine ⟨?_, hgf.2⟩
    intro z hz
    obtain ⟨p, hp, a, ha, rfl⟩ := ZFSet.mem_prod.mp (hgf.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.mem_sep.mpr ⟨ha, p, hp, hz⟩⟩
  obtain ⟨j, hj, hjj⟩ := hC.exists_injection_of_surjection hAC hBC hg hgf'
    (fun a ha => (ZFSet.mem_sep.mp ha).2)
  have hBcnt : C.IsModelCountable B :=
    ⟨hBC, compose_injections hZ hBC hAC hZ.isRudimentaryClosed.omega_mem hj hi hjj hii⟩
  obtain ⟨a, ha, habound⟩ := hregular B hBcnt ZFSet.sep_subset
  obtain ⟨b, hb, hab⟩ := hnext a ha
  obtain ⟨p, hbp, _⟩ := hf.2 b hb
  have hp := (ZFSet.pair_mem_prod.mp (hf.1 hbp)).2
  obtain ⟨r, hrD, hrp⟩ := hDdense p hp
  obtain ⟨s, hsA, t, htP, htr, hts⟩ := hmax r hrD
  obtain ⟨d, hsd, _⟩ := hgf'.2 s hsA
  have hdB := (ZFSet.pair_mem_prod.mp (hgf'.1 hsd)).2
  have hdb : d ∈ b := (habound d hdB).elim (fun e => e.symm ▸ hab) (fun e => (hK.mem hb).isTransitive.mem_trans e hab)
  exact hgBlock s d hsd ⟨b, ht hKC hb⟩ ⟨p, ht hPC hp⟩ hb hdb hbp
    ⟨t, htP, hts, hP.2.2.2.1 t htP r (ZFSet.sep_subset hrD) p hp htr hrp⟩

end ZFClass

namespace ZFClass.TwoStepPresentation

universe v

private def CountableSubsetsBounded (C : ZFClass.{0}) (κ : ZFSet.{0}) : Prop :=
  ∀ B, C.IsModelCountable B → B ⊆ κ → ∃ a ∈ κ, ∀ b ∈ B, b = a ∨ b ∈ a

private theorem hasCodedCCC {C : ZFClass.{0}} {P L one A Q K R S : ZFSet.{0}}
    (h : TwoStepPresentation C P L one A Q K R S)
    (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) (hccc : C.HasCodedCCC P L)
    {κ top : ZFSet.{0}} (hκC : κ ∈ C) (hκ : κ.IsOrdinal)
    (hnext : ∀ a ∈ κ, ∃ b ∈ κ, a ∈ b)
    (hsmall : ∀ a ∈ κ, C.IsModelCountable a)
    (hreg : CountableSubsetsBounded C κ)
    (hposet : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
      ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G top))
    (hcover : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
      ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    (hcccG : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
      (C.genericExtension G).HasCodedCCC (ZFSet.nameVal G Q) (ZFSet.nameVal G K))
    (hregG : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
      CountableSubsetsBounded (C.genericExtension G) κ) :
    C.HasCodedCCC R S := by
  intro U hU hUR hanti
  by_contra hUn
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  obtain ⟨θ, hθ, e, he, heBij⟩ := hC.exists_ord_bijection hU
  have hsub : κ ⊆ θ.toZFSet := by
    have hord := ZFSet.isOrdinal_toZFSet θ
    rcases hκ.mem_trichotomous hord with hlt | heq | hlt
    · exact fun _ hx => hord.isTransitive.mem_trans hx hlt
    · exact heq ▸ le_rfl
    · obtain ⟨i, hi, hii⟩ := hC.exists_injection_of_surjection hθ hU he heBij.1 heBij.2.2
      exact (hUn (hZ.isModelCountable_of_inj hU hi hii (hsmall _ hlt)).2).elim
  obtain ⟨j, hj, hjj⟩ := hZ.restrict_injection hκC hU he hsub heBij.isZFInjection
  let Proj (a p : ZFSet.{0}) := ∃ σ c : C, (ZFSet.pair a c.val) ∈ j ∧ c.val = (ZFSet.pair p σ.val)
  have hdProj : IsDef C 2 (fun xs => Proj (xs 0).val (xs 1).val) :=
    IsDef.congr (fun _ => by simp [Proj]) <| IsDef.ex (IsDef.ex
      ((isDef_pairMem_const hZ ⟨j, hj⟩ 2 0).and ((zfDef_isPair.toIsDef hZ).relabel ![3, 1, 0])))
  obtain ⟨f, hf, hff, hfProj⟩ := hC.exists_isFunc_of_isDef_rel hκC hPC hdProj (by
    intro a ha
    obtain ⟨c, hcJ, _⟩ := hjj.1.2 a ha
    have hcU := (ZFSet.pair_mem_prod.mp (hjj.1.1 hcJ)).2
    obtain ⟨p, hp, σ, hσ, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset (hUR hcU))
    exact ⟨p, hp, ⟨σ, ht hA hσ⟩, ⟨(ZFSet.pair p σ), ht hU hcU⟩, hcJ, rfl⟩)
  obtain ⟨G, hG, hcof⟩ := exists_generic_unbounded_hits hC hc hP hPC hLC hccc hκC hκ hnext hreg hf hff
  obtain ⟨T, ⟨hT, t, htW, hti⟩, hTiff⟩ := h.exists_countable_active_antichain
    hC hc hP hPC hLC hone hA hQ hK hG (hposet G hG) (hcover G hG) (hcccG G hG) hU hUR hanti
  let W := C.genericExtension G
  have hW := (isZFCModel_genericExtension_proof hC hP hPC hLC hone hG).isZFModel
  have hsW := subset_genericExtension hZ hone hG
  let Read (b : ZFSet.{0}) := ∃ c ∈ T, (ZFSet.pair b c) ∈ j
  let B := κ.sep Read
  have hdB : IsDef W 1 (fun xs => Read (xs 0).val) :=
    IsDef.ex_mem (P := fun c (xs : Fin 1 → W) => (ZFSet.pair ((xs 0).val) c) ∈ j)
      hW.isTransitiveClass ⟨T, hT⟩ (isDef_pairMem_const hW ⟨j, hsW hj⟩ 1 0)
  have hBC : B ∈ W := hdB.sep_mem hW.isTransitiveClass hW.satisfiesComprehension (hsW hκC)
  let k := B.prod T ∩ j
  have hkC : k ∈ W := hW.isRudimentaryClosed.inter_mem (hW.isRudimentaryClosed.prod_mem hBC hT) (hsW hj)
  have hki : ZFSet.IsZFInjection B T k := by
    refine ⟨⟨fun _ h => (ZFSet.mem_inter.mp h).1, ?_⟩, ?_⟩
    · intro b hb
      obtain ⟨hbκ, c, hcT, hbc⟩ := ZFSet.mem_sep.mp hb
      exact ⟨c, ZFSet.mem_inter.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hb, hcT⟩, hbc⟩,
        fun _ h => (hjj.1.2 b hbκ).unique (ZFSet.mem_inter.mp h).2 hbc⟩
    · exact fun b hb b' hb' c hbc hb'c => hjj.2 b (ZFSet.sep_subset hb) b' (ZFSet.sep_subset hb') c
        (ZFSet.mem_inter.mp hbc).2 (ZFSet.mem_inter.mp hb'c).2
  have hBcnt : W.IsModelCountable B := ⟨hBC, compose_injections hW hBC hT
    hW.isRudimentaryClosed.omega_mem hkC htW hki hti⟩
  obtain ⟨a, ha, hbound⟩ := hregG G hG B hBcnt ZFSet.sep_subset
  obtain ⟨b, hb, hab, p, hpG, hbp⟩ := hcof a ha
  obtain ⟨σ, c, hbc, hc⟩ := hfProj b p hbp
  have hcU := (ZFSet.pair_mem_prod.mp (hjj.1.1 hbc)).2
  have hcT := (hTiff c.val).mpr ⟨hcU, p, hpG, σ.val, hc⟩
  have hbB : b ∈ B := ZFSet.mem_sep.mpr ⟨hb, c.val, hcT, hbc⟩
  rcases hbound b hbB with e' | hba
  · exact ZFSet.mem_irrefl a (e' ▸ hab)
  · exact ZFSet.mem_irrefl a ((hκ.mem ha).isTransitive.mem_trans hab hba)

end ZFClass.TwoStepPresentation

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

private theorem TransitiveRepresentation.omegaOne_countable_subsets_bounded_in_genericExtension
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w K : M}
    (hw : IsOmega E w) (hK : NextCardinal E w K)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hccc : ZFClass.HasCodedCCC (Set.range j.toSet) P L)
    {G : Set ZFSet.{0}} (hG : ZFClass.IsGenericFilter (Set.range j.toSet) P L one G)
    {B : ZFSet.{0}} (hB : (ZFClass.genericExtension (Set.range j.toSet) G).IsModelCountable B)
    (hBK : B ⊆ j.toSet K) :
    ∃ a ∈ j.toSet K, ∀ b ∈ B, b = a ∨ b ∈ a := by
  have hpair : ∀ p, (∀ z, E z p ↔ ∃ n m, E n w ∧ E m w ∧ OrderedPairOf E z n m) →
      Injects E p w := by
    intro p hp
    rw [j.injects_iff, j.product_eq hZ hp, j.omega_eq hZ hw]
    exact hπ
  obtain ⟨U, hU, hUK, hBU⟩ := exists_cover_of_subset j hc hZ hP hPC hLC hone hccc hG hw hpair
    (K := w) (B := K) hB.1 hBK (by rw [j.omega_eq hZ hw]; exact hB.2)
  have hcnt := (j.modelCountable_iff hZ hw).mpr hU
  obtain ⟨a, ha, hbound⟩ := (j.omegaOne_regular hZ hw hK hπ).2.2
    (j.toSet U) hcnt (j.subset_iff.mpr hUK)
  exact ⟨a, ha, fun b hb => hbound b (hBU hb)⟩

private theorem TransitiveRepresentation.twoStep_hasCodedCCC {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hc : Countable M) (hZ : ModelsZFC E) {w κ : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L one A Q K R S top : ZFSet.{0}}
    (h : ZFClass.TwoStepPresentation (Set.range j.toSet) P L one A Q K R S)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ Set.range j.toSet)
    (hLC : L ∈ Set.range j.toSet) (hone : one ∈ Set.range j.toSet)
    (hA : A ∈ Set.range j.toSet) (hQ : Q ∈ Set.range j.toSet) (hK : K ∈ Set.range j.toSet)
    (hccc : ZFClass.HasCodedCCC (Set.range j.toSet) P L)
    (hposet : ∀ G : Set ZFSet.{0}, ZFClass.IsGenericFilter (Set.range j.toSet) P L one G →
      ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G top))
    (hcover : ∀ G : Set ZFSet.{0}, ZFClass.IsGenericFilter (Set.range j.toSet) P L one G →
      ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    (hcccG : ∀ G : Set ZFSet.{0}, ZFClass.IsGenericFilter (Set.range j.toSet) P L one G →
      (ZFClass.genericExtension (Set.range j.toSet) G).HasCodedCCC
        (ZFSet.nameVal G Q) (ZFSet.nameVal G K)) :
    ZFClass.HasCodedCCC (Set.range j.toSet) R S := by
  have : Countable M := hc
  obtain ⟨hsmall, hnext, hreg⟩ := j.omegaOne_regular hZ hw hκ hπ
  exact h.hasCodedCCC (j.paperLibModel_iff.mpr hZ) (Set.countable_range j.toSet)
    hP hPC hLC hone hA hQ hK hccc ⟨κ, rfl⟩ (j.ordinal_iff.mpr hκ.1) hnext hsmall hreg
    hposet hcover hcccG (fun _ hG _ hB hsub =>
      j.omegaOne_countable_subsets_bounded_in_genericExtension hc hZ hw hκ hπ
        hP hPC hLC hone hccc hG hB hsub)

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem IsZFCModel.countable_image_of_isDef {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {X Y : ZFSet.{0}} (hX : C.IsModelCountable X) (hY : Y ∈ C)
    {f : ZFSet.{0} → ZFSet.{0}}
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hy : ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = f x) : C.IsModelCountable Y := by
  obtain ⟨g, hg, hgf, hread⟩ := hC.exists_isFunc_of_isDef_rel hX.1 hY (R := fun x y => y = f x) hd
    (fun x hx => ⟨f x, (hy _).mpr ⟨x, hx, rfl⟩, rfl⟩)
  obtain ⟨i, hi, hii⟩ := hC.exists_injection_of_surjection hX.1 hY hg hgf (by
    intro y hyY
    obtain ⟨x, hx, hyx⟩ := (hy y).mp hyY
    obtain ⟨z, hxz, _⟩ := hgf.2 x hx
    exact ⟨x, hx, (hyx.trans (hread x z hxz).symm) ▸ hxz⟩)
  exact hC.isZFModel.isModelCountable_of_inj hY hi hii hX

private theorem IsZFModel.exists_checkName_image {C : ZFClass.{0}} (hC : C.IsZFModel)
    {X one : ZFSet.{0}} (hX : X ∈ C) (hone : one ∈ C) :
    ∃ Y ∈ C, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = ZFSet.checkName one x :=
  hC.exists_image_of_isDef hX (fun _ hx => hC.checkName_mem hone (hC.isTransitiveClass hX hx))
    (hC.checkName_mem_and_def hone).2

private theorem IsZFModel.exists_pairName_image {C : ZFClass.{0}} (hC : C.IsZFModel)
    {X Y one : ZFSet.{0}} (hX : X ∈ C) (hY : Y ∈ C) (hone : one ∈ C) :
    ∃ Z ∈ C, ∀ z, z ∈ Z ↔ ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pairName one x y := by
  let R (s z : C) := ∃ x y : C, s.val = (ZFSet.pair x.val y.val) ∧
    z.val = ZFSet.pairName one x.val y.val
  have hd : IsDef C 2 (fun xs => R (xs 0) (xs 1)) := by
    exact IsDef.congr (fun _ => by simp [R]) <| IsDef.ex (IsDef.ex
      (((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]).and
        ((isDef_pairName hC hone).relabel ![1, 0, 3])))
  let htr := hC.isTransitiveClass
  let hr := hC.isRudimentaryClosed
  have huniq (s : C) (hs : s.val ∈ X.prod Y) : ∃! z : C, R s z := by
    obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.mp hs
    let hxC := htr hX hx
    let hyC := htr hY hy
    refine ⟨⟨_, hr.pairName_mem hone hxC hyC⟩, ⟨⟨x, hxC⟩, ⟨y, hyC⟩, he, rfl⟩, ?_⟩
    rintro z ⟨a, b, hs', hz⟩
    obtain ⟨ea, eb⟩ := ZFSet.pair_injective (hs'.symm.trans he)
    exact Subtype.ext (by simpa only [ea, eb] using hz)
  obtain ⟨Z, hZ, hiff⟩ := hd.replacement hC.satisfiesReplacement (hr.prod_mem hX hY) huniq
  refine ⟨Z, hZ, fun z => (hiff z).trans ?_⟩
  constructor
  · rintro ⟨_, s, hs, a, b, hs', hz⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_mem_prod.mp (hs' ▸ hs)
    exact ⟨a, ha, b, hb, hz⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    let haC := htr hX ha
    let hbC := htr hY hb
    exact ⟨hr.pairName_mem hone haC hbC, ⟨(ZFSet.pair a b), hr.pair_mem haC hbC⟩,
      ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, ⟨a, haC⟩, ⟨b, hbC⟩, rfl, rfl⟩

/-- Replace each first coordinate in a coded relation by its check name. -/
private theorem IsZFModel.exists_name_of_relation {C : ZFClass.{0}} (hC : C.IsZFModel)
    {one R : ZFSet.{0}} (hone : one ∈ C) (hR : R ∈ C)
    (hpair : ∀ z ∈ R, ∃ x p, z = (ZFSet.pair x p)) :
    ∃ τ ∈ C, (∀ z, z ∈ τ ↔ ∃ x p, (ZFSet.pair x p) ∈ R ∧ z = (ZFSet.pair (ZFSet.checkName one x) p)) ∧
      (C.IsModelCountable R → C.IsZFCModel → C.IsModelCountable τ) := by
  let F (z t : ZFSet.{0}) := ∃ x p : C, z = (ZFSet.pair x.val p.val) ∧
    t = (ZFSet.pair (ZFSet.checkName one x.val) p.val)
  have hd : IsDef C 2 (fun xs => F (xs 0).val (xs 1).val) := by
    exact IsDef.congr (fun xs => by
      simp only [F, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨x, p, hz, ht⟩
        exact ⟨x, p, ⟨_, hC.checkName_mem hone x.property⟩, hz, rfl, ht⟩
      · rintro ⟨x, p, c, hz, hc, ht⟩
        exact ⟨x, p, hz, hc ▸ ht⟩) <| IsDef.ex (IsDef.ex (IsDef.ex
          (((zfDef_isPair.toIsDef hC).relabel ![2, 1, 3]).and
            (((hC.checkName_mem_and_def hone).2.relabel ![2, 0]).and
              ((zfDef_isPair.toIsDef hC).relabel ![0, 1, 4])))))
  have huniq (z : ZFSet.{0}) (hz : z ∈ R) : ∃! t, F z t := by
    obtain ⟨x, p, rfl⟩ := hpair z hz
    have hzC := hC.isTransitiveClass hR hz
    have hxC := pair_left_mem_of_isTransitive hC.isTransitiveClass hzC
    have hpC := pair_right_mem_of_isTransitive hC.isTransitiveClass hzC
    refine ⟨_, ⟨⟨x, hxC⟩, ⟨p, hpC⟩, rfl, rfl⟩, ?_⟩
    rintro t ⟨a, b, h, ht⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_injective h
    exact ha.symm ▸ hb.symm ▸ ht
  have hun (z : C) (hz : z.val ∈ R) : ∃! t : C, F z.val t.val := by
    obtain ⟨t, ht, hu⟩ := huniq z.val hz
    obtain ⟨a, p, hs, he⟩ := ht
    exact ⟨⟨t, he.symm ▸ hC.isRudimentaryClosed.pair_mem
      (hC.checkName_mem hone a.property) p.property⟩, ⟨a, p, hs, he⟩, fun y hy => Subtype.ext (hu _ hy)⟩
  obtain ⟨τ, hτ, hiff⟩ := hd.replacement hC.satisfiesReplacement hR hun
  have hval (t : ZFSet.{0}) :
      t ∈ τ ↔ ∃ x p, (ZFSet.pair x p) ∈ R ∧ t = (ZFSet.pair (ZFSet.checkName one x) p) := by
    rw [hiff]
    constructor
    · rintro ⟨_, z, hz, x, p, he, ht⟩
      exact ⟨x, p, he ▸ hz, ht⟩
    · rintro ⟨x, p, hxp, rfl⟩
      have hz := hC.isTransitiveClass hR hxp
      have hx := pair_left_mem_of_isTransitive hC.isTransitiveClass hz
      have hp := pair_right_mem_of_isTransitive hC.isTransitiveClass hz
      exact ⟨hC.isRudimentaryClosed.pair_mem (hC.checkName_mem hone hx) hp,
        ⟨_, hz⟩, hxp, ⟨x, hx⟩, ⟨p, hp⟩, rfl, rfl⟩
  refine ⟨τ, hτ, hval, fun hcnt hCZ => ?_⟩
  obtain ⟨g, hg, hgf, hread⟩ := hCZ.exists_isFunc_of_isDef_rel hR hτ hd (by
    intro z hz
    obtain ⟨t, ht, _⟩ := huniq z hz
    obtain ⟨x, p, he, ht'⟩ := ht
    exact ⟨t, (hval _).mpr ⟨x, p, he ▸ hz, ht'⟩, ⟨x, p, he, ht'⟩⟩)
  obtain ⟨i, hi, hii⟩ := hCZ.exists_injection_of_surjection hR hτ hg hgf (by
    intro t ht
    obtain ⟨x, p, hxp, rfl⟩ := (hval _).mp ht
    obtain ⟨z, hz, _⟩ := hgf.2 _ hxp
    have hz' := hread _ _ hz
    obtain ⟨a, b, he, hze⟩ := hz'
    obtain ⟨ha, hb⟩ := ZFSet.pair_injective he
    exact ⟨_, hxp, (show z = _ from ha.symm ▸ hb.symm ▸ hze) ▸ hz⟩)
  exact hC.isModelCountable_of_inj hτ hi hii hcnt

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.modelCountable_of_antichain_fibers
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {X P L R : ZFSet.{0}} (hX : IsModelCountable (Set.range j.toSet) X)
    (hP : P ∈ Set.range j.toSet) (hR : R ∈ Set.range j.toSet)
    (hsub : R ⊆ X.prod P) (hccc : HasCodedCCC (Set.range j.toSet) P L)
    (hanti : ∀ x ∈ X, ∀ p q, (ZFSet.pair x p) ∈ R → (ZFSet.pair x q) ∈ R → p ≠ q →
      ¬ ∃ r ∈ P, (ZFSet.pair r p) ∈ L ∧ (ZFSet.pair r q) ∈ L) :
    IsModelCountable (Set.range j.toSet) R := by
  let C : ZFClass.{0} := Set.range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  let ht := hZF.isTransitiveClass
  let Fiber (x : ZFSet.{0}) := R.sep (fun z => ∃ p : C, z = (ZFSet.pair x p.val))
  have hd : IsDef C 2 (fun xs => ∃ p : C, (xs 0).val = (ZFSet.pair ((xs 1).val) p.val)) := by
    exact IsDef.ex ((zfDef_isPair.toIsDef hZF).relabel ![2, 0, 1])
  have hmem (x : C) : Fiber x.val ∈ C := hZF.sep_mem_param (n := 1) hR
    (P := fun xs z => ∃ p : C, z = (ZFSet.pair ((xs 0).val) p.val)) hd ![x]
  have hdFiber : IsDef C 2 (fun xs => (xs 1).val = Fiber (xs 0).val) :=
    (hZF.isDef_eq_sep (n := 1) hR
      (P := fun xs z => ∃ p : C, z = (ZFSet.pair ((xs 0).val) p.val)) hd).relabel ![1, 0]
  obtain ⟨F, hF, hf⟩ := hZF.exists_image_of_isDef hX.1
    (f := Fiber) (fun x hx => hmem ⟨x, ht hX.1 hx⟩) hdFiber
  have hFcnt := hC.countable_image_of_isDef hX hF hdFiber hf
  apply hZF.isModelCountable_mono hR _ (j.modelCountable_sUnion hZ hw hπ hFcnt ?_)
  · intro z hz
    obtain ⟨x, hx, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
    exact ZFSet.mem_sUnion.mpr ⟨Fiber x, (hf _).mpr ⟨x, hx, rfl⟩,
      ZFSet.mem_sep.mpr ⟨hz, ⟨p, ht hP hp⟩, rfl⟩⟩
  · intro Y hY
    obtain ⟨x, hx, rfl⟩ := (hf Y).mp hY
    let D := P.sep (fun p => (ZFSet.pair x p) ∈ R)
    have hxC := ht hX.1 hx
    have hDC : D ∈ C := (isDef_pairMem_const hZF ⟨R, hR⟩ 0 1 |>.fix ⟨x, hxC⟩).sep_mem
      ht hZF.satisfiesComprehension hP
    have hDcnt : C.IsModelCountable D :=
      ⟨hDC, hccc D hDC ZFSet.sep_subset (fun p hp q hq =>
        hanti x hx p q (ZFSet.mem_sep.mp hp).2 (ZFSet.mem_sep.mp hq).2)⟩
    have hdY : IsDef C 2 (fun xs => (xs 1).val = (ZFSet.pair x ((xs 0).val))) :=
      (zfDef_isPair.toIsDef hZF).fix ⟨x, hxC⟩
    refine hC.countable_image_of_isDef hDcnt (hmem ⟨x, hxC⟩) hdY fun z => ?_
    constructor
    · intro hz
      obtain ⟨hzR, p, rfl⟩ := ZFSet.mem_sep.mp hz
      exact ⟨p.val, ZFSet.mem_sep.mpr ⟨(ZFSet.pair_mem_prod.mp (hsub hzR)).2, hzR⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hp).2, ⟨p, ht hDC hp⟩, rfl⟩

/-- Countable names supported on the check names of a fixed countable ground set. -/
private theorem TransitiveRepresentation.exists_countable_subset_names
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L one X : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hccc : HasCodedCCC (Set.range j.toSet) P L)
    (hX : IsModelCountable (Set.range j.toSet) X) :
    ∃ A ∈ Set.range j.toSet,
      (∀ τ, τ ∈ A ↔ IsModelCountable (Set.range j.toSet) τ ∧
        ∀ z ∈ τ, ∃ x ∈ X, ∃ p ∈ P, z = (ZFSet.pair (ZFSet.checkName one x) p)) ∧
      ∀ G : Set ZFSet.{0}, IsGenericFilter (Set.range j.toSet) P L one G →
        ∀ x ∈ genericExtension (Set.range j.toSet) G, x ⊆ X →
          ∃ τ ∈ A, ZFSet.nameVal G τ = x := by
  let C : ZFClass.{0} := Set.range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  let ht := hZF.isTransitiveClass
  obtain ⟨Y, hY, hy⟩ := hZF.exists_checkName_image hX.1 hone
  let B := Y.prod P
  have hB : B ∈ C := hZF.isRudimentaryClosed.prod_mem hY hPC
  let Pow := B.powerset.sep (· ∈ C)
  let A := Pow.sep (C.IsModelCountable ·)
  have hAC : A ∈ C := hZF.isDef_modelCountable.sep_mem ht
    hZF.satisfiesComprehension (hZF.satisfiesPowerset B hB)
  have ha (τ : ZFSet.{0}) : τ ∈ A ↔ C.IsModelCountable τ ∧
      ∀ z ∈ τ, ∃ x ∈ X, ∃ p ∈ P, z = (ZFSet.pair (ZFSet.checkName one x) p) := by
    simp only [A, Pow, ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcnt⟩
      refine ⟨hcnt, fun z hz => ?_⟩
      obtain ⟨y, hyY, p, hp, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
      obtain ⟨x, hx, rfl⟩ := (hy y).mp hyY
      exact ⟨x, hx, p, hp, rfl⟩
    · rintro ⟨hcnt, h⟩
      refine ⟨⟨fun z hz => ?_, hcnt.1⟩, hcnt⟩
      obtain ⟨x, hx, p, hp, rfl⟩ := h z hz
      exact ZFSet.pair_mem_prod.mpr ⟨(hy _).mpr ⟨x, hx, rfl⟩, hp⟩
  refine ⟨A, hAC, ha, fun G hG x hx hxX => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := mem_genericExtension_iff.mp hx
  obtain ⟨R, hR, hsub, hanti, hread⟩ := exists_nice_subset_relation j hZ hP hPC hLC hone hX.1 hσ
  have hRcnt := j.modelCountable_of_antichain_fibers hZ hw hπ hX hPC hR hsub hccc hanti
  obtain ⟨τ, _, hτ, hτcnt⟩ := hZF.exists_name_of_relation hone hR (by
    intro z hz
    obtain ⟨x, _, p, _, h⟩ := ZFSet.mem_prod.mp (hsub hz)
    exact ⟨x, p, h⟩)
  refine ⟨τ, (ha τ).mpr ⟨hτcnt hRcnt hC, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨a, p, hap, rfl⟩ := (hτ z).mp hz
    obtain ⟨haX, hp⟩ := ZFSet.pair_mem_prod.mp (hsub hap)
    exact ⟨a, haX, p, hp, rfl⟩
  · ext z
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨ρ, p, hp, hρp, rfl⟩
      obtain ⟨a, q, haq, he⟩ := (hτ _).mp hρp
      obtain ⟨hρ, rfl⟩ := ZFSet.pair_injective he
      rw [hρ, ZFSet.nameVal_checkName hG.2.1]
      exact (hread G hG a (ZFSet.pair_mem_prod.mp (hsub haq)).1).mpr ⟨p, hp, haq⟩
    · intro hz
      obtain ⟨p, hp, hzp⟩ := (hread G hG z (hxX hz)).mp hz
      exact ⟨_, p, hp, (hτ _).mpr ⟨z, p, hzp, rfl⟩, ZFSet.nameVal_checkName hG.2.1 z⟩

end OMA.Mo271154.Ground

namespace ZFSet

universe v

@[simp] private theorem nameVal_empty (G : Set ZFSet.{0}) : nameVal G ∅ = ∅ := by
  ext z
  rw [mem_nameVal_iff]
  simp

end ZFSet

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass
open scoped Cardinal

private def ReverseInclusionPairs (z D : ZFSet.{0}) : Prop :=
  ∃ p ∈ D, ∃ q ∈ D, z = (ZFSet.pair p q) ∧ q ⊆ p

private theorem zfDef_reverseInclusionPairs :
    ZFDef.{0} 2 (fun _ _ xs => ReverseInclusionPairs (xs 0).val (xs 1).val) := by
  refine (ZFDef.ex ((ZFDef.of_mem 0 2).and (ZFDef.ex
    ((ZFDef.of_mem 0 3).and ((zfDef_isPair.relabel ![1, 0, 2]).and
      (zfDef_sub.relabel ![0, 1])))))).congr fun _ hC xs => ?_
  simp only [ReverseInclusionPairs, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let ht := hC.isTransitiveClass
  exact ⟨fun ⟨p, hp, q, hq, he, h⟩ => ⟨⟨p, ht (xs 1).property hp⟩, hp,
      ⟨q, ht (xs 1).property hq⟩, hq, he, h⟩,
    fun ⟨p, hp, q, hq, he, h⟩ => ⟨p.val, hp, q.val, hq, he, h⟩⟩

/-- The ground-model sets used to construct the specialization names. -/
private def TreeSpecializationData (C : ZFClass.{0}) (P L one r A Q K : ZFSet.{0}) : Prop :=
  ∃ B N D T J : C,
    (∀ y : C, y.val ∈ N.val ↔ ∃ n ∈ ZFSet.omega, y.val = ZFSet.checkName one n) ∧
    (∀ τ : C, τ.val ∈ B.val ↔ C.IsModelCountable τ.val ∧ τ.val ⊆ N.val.prod P) ∧
    (∀ z : C, z.val ∈ D.val ↔ ∃ x ∈ B.val, ∃ y ∈ N.val, z.val = ZFSet.pairName one x y) ∧
    (∀ τ : C, τ.val ∈ A ↔ τ.val ⊆ D.val.prod {one} ∧ τ.val.card < ℵ₀) ∧
    T.val = selectedName C P L one B.val ![ZFSet.checkName one ZFSet.omega, ZFSet.checkName one r]
      (fun W xs => ClassNode W (xs 1) (xs 2) (xs 0)) ∧
    Q = selectedName C P L one A ![T.val, ZFSet.checkName one r]
      (fun _ xs => SpecializationCondition (xs 1) (xs 2) (xs 0)) ∧
    (∀ z : C, z.val ∈ J.val ↔ ∃ x ∈ A, ∃ y ∈ A, z.val = ZFSet.pairName one x y) ∧
    K = selectedName C P L one J.val ![Q] (fun _ xs => ReverseInclusionPairs (xs 0) (xs 1))

/-- Names for specializing all the nodes of the tree in a first generic extension. -/
private structure TreeSpecializationNames (C : ZFClass.{0}) (P L one r A Q K : ZFSet.{0}) : Prop where
  top_mem : (∅ : ZFSet.{0}) ∈ A
  cover : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
    ∀ x ∈ ZFSet.nameVal G Q, ∃ τ ∈ A, ZFSet.nameVal G τ = x
  eval : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L one G →
    ∃ T ∈ C.genericExtension G,
      (∀ x, x ∈ T ↔ x ∈ C.genericExtension G ∧ ClassNode (C.genericExtension G) ZFSet.omega r x) ∧
      (∀ p, p ∈ ZFSet.nameVal G Q ↔ SpecializationCondition T r p) ∧
      (∀ p ∈ ZFSet.nameVal G Q, ∀ q ∈ ZFSet.nameVal G Q,
        (ZFSet.pair p q) ∈ ZFSet.nameVal G K ↔ q ⊆ p) ∧
      (∀ a ∈ T, ((ZFSet.nameVal G Q).sep fun p => ∃ i, (ZFSet.pair a i) ∈ p) ∈ C.genericExtension G) ∧
      ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅)
  data : TreeSpecializationData C P L one r A Q K

private theorem TransitiveRepresentation.exists_treeSpecializationNames
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L one r : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hccc : HasCodedCCC (Set.range j.toSet) P L)
    (hr : r ∈ Set.range j.toSet) :
    ∃ A ∈ Set.range j.toSet, ∃ Q ∈ Set.range j.toSet, ∃ K ∈ Set.range j.toSet,
      TreeSpecializationNames (Set.range j.toSet) P L one r A Q K := by
  let C : ZFClass.{0} := Set.range j.toSet
  have : Countable M := hc
  have hcC : C.Countable := Set.countable_range _
  let hZFC := j.paperLibModel_iff.mpr hZ
  let hZF := hZFC.isZFModel
  let ht := hZF.isTransitiveClass
  have hω : C.IsModelCountable ZFSet.omega := by
    rw [← j.omega_eq hZ hw, j.modelCountable_iff hZ hw]
    exact Internal.injects_refl hZ w
  obtain ⟨B, hB, hBread, hBcover⟩ := j.exists_countable_subset_names hZ hw hπ hP hPC hLC hone hccc hω
  let wN : C := ⟨_, hZF.checkName_mem hone hω.1⟩
  let rN : C := ⟨_, hZF.checkName_mem hone hr⟩
  have hwN (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) :
      ZFSet.nameVal G wN.val = ZFSet.omega := ZFSet.nameVal_checkName hG.2.1 _
  have hrN (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) :
      ZFSet.nameVal G rN.val = r := ZFSet.nameVal_checkName hG.2.1 _
  obtain ⟨T, hT, hTe, hT'⟩ := exists_name_of_definable_values_in_model hZF hcC hP hPC hLC hone hB
    ![wN, rN] (F := fun W xs => ClassNode W (xs 1) (xs 2) (xs 0)) zfDef_classNode
  have hTval (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) (x : ZFSet.{0}) :
      x ∈ ZFSet.nameVal G T ↔ x ∈ C.genericExtension G ∧ ClassNode (C.genericExtension G) ZFSet.omega r x := by
    have h' := hT' hG x
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hwN G hG, hrN G hG] at h'
    rw [h']
    exact ⟨fun ⟨σ, hσ, hσx, hnode⟩ => ⟨⟨σ, ht hB hσ, hσx⟩, hnode⟩,
      fun ⟨hx, hnode⟩ => let ⟨σ, hσ, hσx⟩ := hBcover G hG x hx hnode.1
        ⟨σ, hσ, hσx, hnode⟩⟩
  obtain ⟨N, hN, hN'⟩ := hZF.exists_checkName_image hω.1 hone
  obtain ⟨D, hD, hD'⟩ := hZF.exists_pairName_image hB hN hone
  obtain ⟨A, hA, ha, hAcover⟩ := hZF.exists_finite_subset_names hone hD
  have hAtop : (∅ : ZFSet.{0}) ∈ A := (ha _).mpr
    ⟨ZFSet.empty_subset _, ZFSet.card_empty.symm ▸ Cardinal.aleph0_pos⟩
  have hcover (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) (p : ZFSet.{0})
      (hp : SpecializationCondition (ZFSet.nameVal G T) r p) :
      ∃ τ ∈ A, ZFSet.nameVal G τ = p := by
    refine hAcover hG.2.1 p hp.2.1 (fun z hz => ?_)
    obtain ⟨a, haT, n, hn, rfl⟩ := ZFSet.mem_prod.mp (hp.1 hz)
    obtain ⟨haW, haNode⟩ := (hTval G hG a).mp haT
    obtain ⟨σ, hσ, hσa⟩ := hBcover G hG a haW haNode.1
    refine ⟨_, (hD' _).mpr ⟨σ, hσ, _, (hN' _).mpr ⟨n, hn, rfl⟩, rfl⟩, ?_⟩
    rw [ZFSet.nameVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1, hσa]
  obtain ⟨Q, hQ, hQe, hQ'⟩ := exists_name_of_definable_values hZF hcC hP hPC hLC hone hA
    ![⟨T, hT⟩, rN] (F := fun xs => SpecializationCondition (xs 1) (xs 2) (xs 0))
    zfDef_specializationCondition
  have hQval (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) (p : ZFSet.{0}) :
      p ∈ ZFSet.nameVal G Q ↔ SpecializationCondition (ZFSet.nameVal G T) r p := by
    have hh := hQ' hG p
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hrN G hG] at hh
    rw [hh]
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => let ⟨σ, hσ, he⟩ := hcover G hG p h
      ⟨σ, hσ, he, h⟩⟩
  obtain ⟨B', hB', hb'⟩ := hZF.exists_pairName_image hA hA hone
  obtain ⟨K, hK, hKe, hK'⟩ := exists_name_of_definable_values hZF hcC hP hPC hLC hone hB'
    ![⟨Q, hQ⟩] (F := fun xs => ReverseInclusionPairs (xs 0) (xs 1)) zfDef_reverseInclusionPairs
  have hKval (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) (z : ZFSet.{0}) :
      z ∈ ZFSet.nameVal G K ↔ ReverseInclusionPairs z (ZFSet.nameVal G Q) := by
    have hh := hK' hG z
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
    rw [hh]
    refine ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ?_⟩
    obtain ⟨p, hp, q, hq, rfl, hqp⟩ := hz
    obtain ⟨σ, hσ, hσp⟩ := hcover G hG p ((hQval _ hG _).mp hp)
    obtain ⟨τ, hτ, hτq⟩ := hcover G hG q ((hQval _ hG _).mp hq)
    exact ⟨_, (hb' _).mpr ⟨σ, hσ, τ, hτ, rfl⟩, by rw [ZFSet.nameVal_pairName hG.2.1, hσp, hτq], ⟨p, hp, q, hq, rfl, hqp⟩⟩
  refine ⟨A, hA, Q, hQ, K, hK, hAtop,
    (fun G hG p hp => hcover G hG p ((hQval G hG p).mp hp)), (fun G hG => ?_), ?_⟩
  swap
  · refine ⟨⟨B, hB⟩, ⟨N, hN⟩, ⟨D, hD⟩, ⟨T, hT⟩, ⟨B', hB'⟩, fun y => hN' y,
      fun τ => (hBread τ).trans (and_congr_right fun _ => ?_),
      fun z => hD' z, fun τ => ha τ, hTe, hQe, fun z => hb' z, hKe⟩
    refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
    · obtain ⟨x, hx, p, hp, rfl⟩ := h z hz
      exact ZFSet.pair_mem_prod.mpr ⟨(hN' _).mpr ⟨x, hx, rfl⟩, hp⟩
    · obtain ⟨y, hy, p, hp, rfl⟩ := ZFSet.mem_prod.mp (h hz)
      obtain ⟨x, hx, rfl⟩ := (hN' _).mp hy
      exact ⟨x, hx, p, hp, rfl⟩
  have hW := isZFModel_genericExtension hZF hP hPC hLC hone hG
  have hTW : ZFSet.nameVal G T ∈ C.genericExtension G := ⟨T, hT, rfl⟩
  have hrW := subset_genericExtension hZF hone hG hr
  obtain ⟨U, _, V, _, hUV, hu, hv, hdense⟩ := exists_specialization_forcing hW hTW hrW
  have hU : U = ZFSet.nameVal G Q := ZFSet.ext fun p => (hu p).trans (hQval G hG p).symm
  have hV : V = ZFSet.nameVal G K := by
    ext z
    rw [hKval G hG z, ← hU]
    refine ⟨?_, ?_⟩
    · intro hz
      obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hUV.2.1 hz)
      exact ⟨p, hp, q, hq, rfl, (hv p hp q hq).mp hz⟩
    · rintro ⟨p, hp, q, hq, rfl, hqp⟩
      exact (hv p hp q hq).mpr hqp
  rw [hU, hV] at hUV hv
  rw [hU] at hdense
  exact ⟨_, hTW, hTval G hG, hQval G hG, hv, hdense, by simpa only [ZFSet.nameVal_empty] using hUV⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private noncomputable def TransitiveRepresentation.onMembersRelIso
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (a r : M) :
    OnMembers E a r ≃r (fun x y : j.toSet a => (ZFSet.pair x.val y.val) ∈ j.toSet r) := by
  let f (x : Members E a) : j.toSet a := ⟨j.toSet x.val, j.mem_iff.mpr x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (j.injective (congrArg Subtype.val he)), ?_⟩
    intro x
    obtain ⟨y, hy⟩ := j.transitive x.property
    exact ⟨⟨y, j.mem_iff.mp (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩
  exact ⟨Equiv.ofBijective f hf, j.relates_iff.symm⟩

private theorem TreeSpecializationNames.poset {C : ZFClass.{0}} {P L one r A Q K : ZFSet.{0}}
    (h : TreeSpecializationNames C P L one r A Q K)
    (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) :
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅) := by
  obtain ⟨_, _, _, _, _, _, hposet⟩ := h.eval G hG
  exact hposet

private theorem TreeSpecializationNames.hasCodedCCC {C : ZFClass.{0}} {P L one r A Q K : ZFSet.{0}}
    (h : TreeSpecializationNames C P L one r A Q K)
    (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hr : r ∈ C) (hlin : IsStrictTotalOrder ZFSet.omega (fun x y => (ZFSet.pair x.val y.val) ∈ r))
    (hπ : ∃ π ∈ C, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) :
    (C.genericExtension G).HasCodedCCC (ZFSet.nameVal G Q) (ZFSet.nameVal G K) := by
  obtain ⟨T, hT, ht, hp, hl, _, _⟩ := h.eval G hG
  have hW := isZFCModel_genericExtension_proof hC hP hPC hLC hone hG
  have hsub := subset_genericExtension hC.isZFModel hone hG
  obtain ⟨N, D, _, hNZ, k, hk⟩ := exists_countable_representation
    (countable_genericExtension_of_countable hc G) hW
  obtain ⟨w, hw⟩ := Internal.exists_omega hNZ
  obtain ⟨r', hr'⟩ : r ∈ Set.range k.toSet := hk.symm ▸ hsub hr
  obtain ⟨t, ht'⟩ : T ∈ Set.range k.toSet := hk.symm ▸ hT
  have hπ' : ∃ π ∈ Set.range k.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π := by
    obtain ⟨π, hπC, hπ⟩ := hπ
    exact ⟨π, hk.symm ▸ hsub hπC, hπ⟩
  have hw' := k.omega_eq hNZ hw
  have hl' : IsStrictTotalOrder (Members D w) (OnMembers D w r') := by
    have : IsStrictTotalOrder (k.toSet w) (fun x y => (ZFSet.pair x.val y.val) ∈ k.toSet r') := by
      rw [hr', hw']
      exact hlin
    exact (k.onMembersRelIso w r').toRelEmbedding.isStrictTotalOrder
  have hnodes : ∀ y, D y t → Internal.InternalNode (E := D) w r' y := by
    intro y hy
    have hyT : k.toSet y ∈ T := ht' ▸ k.mem_iff.mpr hy
    apply k.classNode_iff.mp
    rw [hk, hw', hr']
    exact ((ht _).mp hyT).2
  have hp' : ∀ p, p ∈ ZFSet.nameVal G Q ↔ SpecializationCondition (k.toSet t) (k.toSet r') p := by
    rw [ht', hr']
    exact hp
  rw [← hk]
  exact k.specialization_hasCodedCCC hNZ hw hπ' hl' hnodes hp' hl

/-- A ccc successor stage that specializes the entire tree of its first extension. -/
private theorem TransitiveRepresentation.exists_treeSpecialization_twoStep
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L one : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hccc : HasCodedCCC (Set.range j.toSet) P L) :
    ∃ A ∈ Set.range j.toSet, ∃ Q ∈ Set.range j.toSet, ∃ K ∈ Set.range j.toSet,
      ∃ R ∈ Set.range j.toSet, ∃ S ∈ Set.range j.toSet,
        TreeSpecializationNames (Set.range j.toSet) P L one (j.toSet r) A Q K ∧
        TwoStepPresentation (Set.range j.toSet) P L one A Q K R S ∧
        ZFSet.IsZFForcingPoset R S (ZFSet.pair one ∅) ∧ HasCodedCCC (Set.range j.toSet) R S := by
  have : Countable M := hc
  have hcC := Set.countable_range j.toSet
  have hC := j.paperLibModel_iff.mpr hZ
  obtain ⟨A, hA, Q, hQ, K, hK, hspec⟩ := j.exists_treeSpecializationNames hc hZ hw hπ
    hP hPC hLC hone hccc ⟨r, rfl⟩
  obtain ⟨R, hRC, S, hSC, hR⟩ := exists_twoStepPresentation hC.isZFModel hcC hP hPC hLC hone hA hQ hK
  have hlin' : IsStrictTotalOrder ZFSet.omega (fun x y => (ZFSet.pair x.val y.val) ∈ j.toSet r) := by
    rw [← j.omega_eq hZ hw]
    have := hlin
    exact (j.onMembersRelIso w r).symm.toRelEmbedding.isStrictTotalOrder
  exact ⟨A, hA, Q, hQ, K, hK, R, hRC, S, hSC, hspec, hR, hR.isZFForcingPoset hP hspec.top_mem hspec.poset,
    j.twoStep_hasCodedCCC hc hZ hw hκ hπ hR hP hPC hLC hone hA hQ hK hccc hspec.poset
      hspec.cover (hspec.hasCodedCCC hC hcC hP hPC hLC hone ⟨r, rfl⟩ hlin' hπ)⟩

private theorem TreeSpecializationNames.generic_specialization {C : ZFClass.{0}} {P L one r A Q K R S : ZFSet.{0}}
    (h : TreeSpecializationNames C P L one r A Q K) (hR : TwoStepPresentation C P L one A Q K R S)
    (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) (hRC : R ∈ C) (hSC : S ∈ C)
    {J : Set ZFSet.{0}} (hJ : C.IsGenericFilter R S (ZFSet.pair one ∅) J) :
    let W := C.genericExtension (TwoStepPresentation.firstFilter J)
    let W' := W.genericExtension (TwoStepPresentation.secondFilter Q K J)
    ∃ T ∈ W, (∀ x, x ∈ T ↔ x ∈ W ∧ ClassNode W ZFSet.omega r x) ∧
      ∃ f ∈ W', ZFSet.IsFunc T ZFSet.omega f ∧
        ∀ x y i, ZFEndExt r x y → (ZFSet.pair x i) ∈ f → (ZFSet.pair y i) ∈ f → x = y := by
  let G := TwoStepPresentation.firstFilter J
  let W := C.genericExtension G
  let H := TwoStepPresentation.secondFilter Q K J
  have hG := hR.firstFilter_generic h.top_mem h.poset hC hA hRC hJ
  have hH := hR.secondFilter_generic hP h.top_mem h.poset hC hc hPC hLC hone hA hQ hK hRC hSC h.cover hJ
  rw [ZFSet.nameVal_empty] at hH
  obtain ⟨T, hT, hnode, hp, hl, hdense, hposet⟩ := h.eval G hG
  rw [ZFSet.nameVal_empty] at hposet
  have hW := isZFModel_genericExtension hC hP hPC hLC hone hG
  have hQW : ZFSet.nameVal G Q ∈ W := ⟨Q, hQ, rfl⟩
  have hKW : ZFSet.nameVal G K ∈ W := ⟨K, hK, rfl⟩
  have hzero : (∅ : ZFSet.{0}) ∈ W := hW.isRudimentaryClosed.empty_mem
  obtain ⟨g, hg, hcode, _⟩ := exists_gSet_and_minimal hW hQW hzero hH
  have hW' := isZFModel_genericExtension hW hposet hQW hKW hzero hH
  exact ⟨T, hT, hnode, g.sUnion, hW'.isRudimentaryClosed.sUnion_mem hg,
    generic_specialization_union hH hp hl hdense hcode⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private structure ForcingImage (P L Q K : ZFSet.{0}) (f : ZFSet.{0} → ZFSet.{0}) : Prop where
  mem_iff (y : ZFSet.{0}) : y ∈ Q ↔ ∃ p ∈ P, y = f p
  injective (p : ZFSet.{0}) : p ∈ P → ∀ q ∈ P, f p = f q → p = q
  order_subset : K ⊆ Q.prod Q
  le_iff (p : ZFSet.{0}) : p ∈ P → ∀ q ∈ P, (ZFSet.pair (f p) (f q)) ∈ K ↔ (ZFSet.pair p q) ∈ L

variable {C : ZFClass.{0}} {P L Q K one : ZFSet.{0}} {f : ZFSet.{0} → ZFSet.{0}}

private theorem exists_forcingImage (hC : C.IsZFModel) (hP : P ∈ C) (hL : L ∈ C)
    (hmem : ∀ x ∈ P, f x ∈ C)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) :
    ∃ Q ∈ C, ∃ K ∈ C, ForcingImage P L Q K f := by
  obtain ⟨Q, hQ, hQiff⟩ := hC.exists_image_of_isDef hP hmem hd
  let R (x y : ZFSet.{0}) := ∃ p q : C, p.val ∈ P ∧ q.val ∈ P ∧
    x = f p.val ∧ y = f q.val ∧ (ZFSet.pair p.val q.val) ∈ L
  have hdR : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) := by
    refine IsDef.congr (fun _ => ?_) <| IsDef.ex (IsDef.ex
      ((IsDef.of_mem_const 0 ⟨P, hP⟩).and ((IsDef.of_mem_const 1 ⟨P, hP⟩).and
        ((hd.relabel ![0, 2]).and ((hd.relabel ![1, 3]).and
          (isDef_pairMem_const hC ⟨L, hL⟩ 0 1))))))
    simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact exists_comm
  obtain ⟨K, hK, hKsub, hKiff⟩ := IsDef.exists_sep_prod hC hQ hQ hdR
  refine ⟨Q, hQ, K, hK, hQiff, hinj, hKsub, fun p hp q hq => ?_⟩
  rw [hKiff]
  refine ⟨?_, fun hab => ⟨(hQiff _).mpr ⟨p, hp, rfl⟩, (hQiff _).mpr ⟨q, hq, rfl⟩,
    ⟨p, hC.isTransitiveClass hP hp⟩, ⟨q, hC.isTransitiveClass hP hq⟩, hp, hq, rfl, rfl, hab⟩⟩
  rintro ⟨_, _, x, y, hx, hy, e₁, e₂, he⟩
  exact (hinj p hp _ hx e₁).symm ▸ (hinj q hq _ hy e₂).symm ▸ he

private theorem ForcingImage.map_mem (h : ForcingImage P L Q K f) {p : ZFSet.{0}} (hp : p ∈ P) :
    f p ∈ Q := (h.mem_iff _).mpr ⟨p, hp, rfl⟩

private theorem ForcingImage.isZFForcingPoset (h : ForcingImage P L Q K f)
    (hP : ZFSet.IsZFForcingPoset P L one) : ZFSet.IsZFForcingPoset Q K (f one) := by
  refine ⟨h.map_mem hP.1, h.order_subset, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := (h.mem_iff a).mp ha
    exact (h.le_iff p hp p hp).mpr (hP.2.2.1 p hp)
  · intro a ha b hb c hc hab hbc
    obtain ⟨p, hp, rfl⟩ := (h.mem_iff a).mp ha
    obtain ⟨q, hq, rfl⟩ := (h.mem_iff b).mp hb
    obtain ⟨r, hr, rfl⟩ := (h.mem_iff c).mp hc
    exact (h.le_iff p hp r hr).mpr (hP.2.2.2.1 p hp q hq r hr
      ((h.le_iff p hp q hq).mp hab) ((h.le_iff q hq r hr).mp hbc))
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := (h.mem_iff a).mp ha
    exact (h.le_iff p hp one hP.1).mpr (hP.2.2.2.2 p hp)

private theorem IsZFModel.sep_preimage_mem (hC : C.IsZFModel) {U : ZFSet.{0}}
    (hP : P ∈ C) (hU : U ∈ C) (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) :
    (P.sep (fun p => f p ∈ U)) ∈ C := by
  have hd' : IsDef C 1 (fun xs => f (xs 0).val ∈ U) := by
    exact (IsDef.ex ((IsDef.of_mem_const 0 ⟨U, hU⟩).and (hd.relabel ![1, 0]))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ha => ⟨⟨_, hC.isTransitiveClass hU ha⟩, ha, rfl⟩,
        fun ⟨a, ha, he⟩ => he ▸ ha⟩
  exact hd'.sep_mem hC.isTransitiveClass hC.satisfiesComprehension hP

private theorem ForcingImage.hasCodedCCC (h : ForcingImage P L Q K f) (hC : C.IsZFCModel) (hP : P ∈ C)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hccc : C.HasCodedCCC P L) : C.HasCodedCCC Q K := by
  intro U hU hUQ hanti
  let V := P.sep (fun p => f p ∈ U)
  have hV : V ∈ C := hC.isZFModel.sep_preimage_mem hP hU hd
  have hVP : V ⊆ P := ZFSet.sep_subset
  have hantiV : ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      ¬ ∃ r ∈ P, (ZFSet.pair r p) ∈ L ∧ (ZFSet.pair r q) ∈ L := by
    rintro p hp q hq hne ⟨r, hr, hrp, hrq⟩
    exact hanti _ (ZFSet.mem_sep.mp hp).2 _ (ZFSet.mem_sep.mp hq).2
      (fun he => hne (h.injective p (hVP hp) q (hVP hq) he))
      ⟨f r, h.map_mem hr, (h.le_iff r hr p (hVP hp)).mpr hrp, (h.le_iff r hr q (hVP hq)).mpr hrq⟩
  obtain ⟨i, hi, hii⟩ := hccc V hV hVP hantiV
  obtain ⟨g, hg, hgf, hgRead⟩ := hC.exists_isFunc_of_isDef_rel hU hV
    (R := fun y p => y = f p) (hd.relabel ![1, 0]) (by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := (h.mem_iff y).mp (hUQ hy)
      exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, hpy ▸ hy⟩, hpy⟩)
  have hgi : ZFSet.IsZFInjection U V g := ⟨hgf, fun y _ z _ p hp hq =>
    (hgRead y p hp).trans (hgRead z p hq).symm⟩
  exact compose_injections hC.isZFModel hU hV hC.isZFModel.isRudimentaryClosed.omega_mem hg hi hgi hii

private theorem ForcingImage.generic_preimage (h : ForcingImage P L Q K f) (hC : C.IsZFModel)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hmem : ∀ p ∈ P, f p ∈ C)
    {G : Set ZFSet.{0}} (hG : C.IsGenericFilter Q K (f one) G) :
    C.IsGenericFilter P L one {p | p ∈ P ∧ f p ∈ G} := by
  refine ⟨fun _ h => h.1, ⟨hP.1, hG.2.1⟩, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    exact ⟨hq, hG.2.2.1 _ hp.2 _ (h.map_mem hq) ((h.le_iff p hp.1 q hq).mpr hpq)⟩
  · intro p hp q hq
    obtain ⟨a, ha, hap, haq⟩ := hG.2.2.2.1 _ hp.2 _ hq.2
    obtain ⟨r, hr, rfl⟩ := (h.mem_iff a).mp (hG.1 a ha)
    exact ⟨r, ⟨hr, ha⟩, (h.le_iff r hr p hp.1).mp hap, (h.le_iff r hr q hq.1).mp haq⟩
  · intro D hD hDP hDense
    obtain ⟨A, hA, hAiff⟩ := hC.exists_image_of_isDef hD (fun p hp => hmem p (hDP hp)) hd
    have hAQ : A ⊆ Q := fun a ha => let ⟨p, hp, he⟩ := (hAiff a).mp ha; he.symm ▸ h.map_mem (hDP hp)
    have hAdense : ∀ a ∈ Q, ∃ b ∈ A, (ZFSet.pair b a) ∈ K := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := (h.mem_iff a).mp ha
      obtain ⟨d, hdD, hdp⟩ := hDense p hp
      exact ⟨f d, (hAiff _).mpr ⟨d, hdD, rfl⟩, (h.le_iff d (hDP hdD) p hp).mpr hdp⟩
    obtain ⟨a, haG, haA⟩ := hG.2.2.2.2 A hA hAQ hAdense
    obtain ⟨p, hp, he⟩ := (hAiff a).mp haA
    exact ⟨p, ⟨hDP hp, he ▸ haG⟩, hp⟩

end ZFClass

namespace ZFClass

universe v

private theorem zfDef_isInsert : ZFDef.{0} 3
    (fun _ _ xs => (xs 2).val = insert (xs 0).val (xs 1).val) := by
  refine ((ZFDef.of_mem 0 3).iff ((ZFDef.of_eq 0 1).or (ZFDef.of_mem 0 2))).all.congr fun _ hC xs => ?_
  symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun h => ZFSet.ext fun z => ?_, fun h z => h ▸ ZFSet.mem_insert_iff⟩
  rw [ZFSet.mem_insert_iff]
  exact ⟨fun hz => (h ⟨z, hC.isTransitiveClass (xs 2).property hz⟩).mp hz,
    fun hz => (h ⟨z, hz.elim (fun he => he.symm ▸ (xs 0).property)
      (fun h => hC.isTransitiveClass (xs 1).property h)⟩).mpr hz⟩

/-- Add a nontrivial successor coordinate to a finite-support condition. -/
private noncomputable def appendCoordinate (a p σ : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if σ = ∅ then p else insert (ZFSet.pair a σ) p

@[simp] private theorem appendCoordinate_empty (a p : ZFSet.{0}) :
    appendCoordinate a p ∅ = p := by simp [appendCoordinate]

private theorem zfDef_appendCoordinate :
    ZFDef.{0} 4 (fun _ _ xs => (xs 3).val = appendCoordinate (xs 0).val (xs 1).val (xs 2).val) := by
  refine (((zfDef_isEmpty.relabel ![2]).and (ZFDef.of_eq 3 1)).or
    ((zfDef_isEmpty.relabel ![2]).not.and (ZFDef.ex
      ((zfDef_isPair.relabel ![1, 3, 0]).and (zfDef_isInsert.relabel ![0, 2, 4]))))).congr fun _ hC xs => ?_
  classical
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h : (xs 2).val = ∅
  · simp [appendCoordinate, h]
  · simp only [appendCoordinate, h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
    refine ⟨fun he => ⟨⟨_, hC.isRudimentaryClosed.pair_mem (xs 0).property (xs 2).property⟩, rfl, he⟩,
      fun ⟨k, hk, he⟩ => hk ▸ he⟩

/-- The finite-support representation of an ordinary two-step pair. -/
private noncomputable def flattenTwoStep (a c : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ p σ, c = (ZFSet.pair p σ) then appendCoordinate a
    (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else ∅

@[simp] private theorem flattenTwoStep_pair (a p σ : ZFSet.{0}) :
    flattenTwoStep a (ZFSet.pair p σ) = appendCoordinate a p σ := by
  classical
  let h : ∃ q τ, (ZFSet.pair p σ) = (ZFSet.pair q τ) := ⟨p, σ, rfl⟩
  rw [flattenTwoStep, dif_pos h]
  obtain ⟨hp, hσ⟩ := ZFSet.pair_injective (Classical.choose_spec (Classical.choose_spec h))
  exact congrArg₂ (appendCoordinate a) hp.symm hσ.symm

private theorem zfDef_flattenTwoStep : ZFDef.{0} 3
    (fun _ _ xs => (xs 2).val = flattenTwoStep (xs 0).val (xs 1).val) := by
  have hdPair : ZFDef.{0} 3 (fun C _ xs => ∃ p σ : C, (xs 1).val = (ZFSet.pair p.val σ.val)) :=
    (ZFDef.ex (ZFDef.ex (zfDef_isPair.relabel ![1, 0, 3]))).congr fun _ _ _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ((ZFDef.ex (ZFDef.ex ((zfDef_isPair.relabel ![1, 0, 3]).and
    (zfDef_appendCoordinate.relabel ![2, 1, 0, 4])))).or
    (hdPair.not.and (zfDef_isEmpty.relabel ![2]))).congr fun C hC xs => ?_
  classical
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases he : ∃ p σ, (xs 1).val = (ZFSet.pair p σ)
  · obtain ⟨p, σ, hpσ⟩ := he
    have hc : (ZFSet.pair p σ) ∈ C := hpσ ▸ (xs 1).property
    let pC : C := ⟨p, pair_left_mem_of_isTransitive hC.isTransitiveClass hc⟩
    let σC : C := ⟨σ, pair_right_mem_of_isTransitive hC.isTransitiveClass hc⟩
    refine ⟨fun h => .inl ⟨pC, σC, hpσ, ?_⟩, ?_⟩
    · rw [hpσ, flattenTwoStep_pair] at h
      exact h
    · rintro (⟨p', σ', hEq, hOut⟩ | ⟨hNot, _⟩)
      · rw [hEq, flattenTwoStep_pair]
        exact hOut
      · exact (hNot ⟨pC, σC, hpσ⟩).elim
  · rw [flattenTwoStep, dif_neg he]
    exact ⟨fun h => .inr ⟨fun ⟨p, σ, h⟩ => he ⟨p.val, σ.val, h⟩, h⟩,
      fun h => h.elim (fun ⟨p, σ, h, _⟩ => (he ⟨p.val, σ.val, h⟩).elim) And.right⟩

private theorem isDef_flattenTwoStep {C : ZFClass.{0}} (hC : C.IsZFModel) {a : ZFSet.{0}} (ha : a ∈ C) :
    IsDef C 2 (fun xs => (xs 1).val = flattenTwoStep a (xs 0).val) :=
  (zfDef_flattenTwoStep.toIsDef hC).fix ⟨a, ha⟩

private theorem IsRudimentaryClosed.flattenTwoStep_mem {C : ZFClass.{0}} (hC : C.IsRudimentaryClosed)
    {a p σ : ZFSet.{0}} (ha : a ∈ C) (hp : p ∈ C) (hσ : σ ∈ C) :
    flattenTwoStep a (ZFSet.pair p σ) ∈ C := by
  classical
  rw [flattenTwoStep_pair, appendCoordinate]
  split
  · exact hp
  · exact hC.insert_mem (hC.pair_mem ha hσ) hp

private theorem IsZFModel.flattenTwoStep_mem {C : ZFClass.{0}} (hC : C.IsZFModel)
    {a c : ZFSet.{0}} (ha : a ∈ C) (hc : c ∈ C) : flattenTwoStep a c ∈ C := by
  classical
  by_cases h : ∃ p σ, c = (ZFSet.pair p σ)
  · obtain ⟨p, σ, rfl⟩ := h
    exact hC.isRudimentaryClosed.flattenTwoStep_mem ha
      (pair_left_mem_of_isTransitive hC.isTransitiveClass hc)
      (pair_right_mem_of_isTransitive hC.isTransitiveClass hc)
  · simpa only [flattenTwoStep, dif_neg h] using hC.isRudimentaryClosed.empty_mem

private theorem appendCoordinate_inj {a p q σ τ : ZFSet.{0}}
    (hp : ∀ x, (ZFSet.pair a x) ∉ p) (hq : ∀ x, (ZFSet.pair a x) ∉ q)
    (h : appendCoordinate a p σ = appendCoordinate a q τ) : p = q ∧ σ = τ := by
  classical
  by_cases hs : σ = ∅ <;> by_cases ht : τ = ∅
  · exact ⟨by simpa [hs, ht] using h, hs.trans ht.symm⟩
  · simp only [appendCoordinate, hs, ht, ↓reduceIte] at h
    exact (hp τ (h.symm ▸ ZFSet.mem_insert _ _)).elim
  · simp only [appendCoordinate, hs, ht, ↓reduceIte] at h
    exact (hq σ (h ▸ ZFSet.mem_insert _ _)).elim
  · simp only [appendCoordinate, hs, ht, ↓reduceIte] at h
    have he : σ = τ := by
      have hm : (ZFSet.pair a σ) ∈ insert (ZFSet.pair a τ) q := h ▸ ZFSet.mem_insert _ _
      exact ((ZFSet.mem_insert_iff.mp hm).resolve_right (hq σ) |> ZFSet.pair_injective).2
    subst τ
    refine ⟨ZFSet.ext fun z => ⟨?_, ?_⟩, rfl⟩
    · intro hz
      have hm : z ∈ insert (ZFSet.pair a σ) q := h ▸ ZFSet.mem_insert_of_mem _ hz
      exact (ZFSet.mem_insert_iff.mp hm).resolve_left (fun he => hp σ (he ▸ hz))
    · intro hz
      have hm : z ∈ insert (ZFSet.pair a σ) p := h.symm ▸ ZFSet.mem_insert_of_mem _ hz
      exact (ZFSet.mem_insert_iff.mp hm).resolve_left (fun he => hq σ (he ▸ hz))

namespace TwoStepPresentation

variable {C : ZFClass.{0}} {P L A Q K R S : ZFSet.{0}}
  (h : TwoStepPresentation C P L ∅ A Q K R S)

include h in
private theorem exists_flattened {a : ZFSet.{0}} (hC : C.IsZFModel)
    (ha : a ∈ C) (hR : R ∈ C) (hS : S ∈ C)
    (hfresh : ∀ p ∈ P, ∀ σ, (ZFSet.pair a σ) ∉ p) :
    ∃ U ∈ C, ∃ V ∈ C, ForcingImage R S U V (flattenTwoStep a) := by
  refine exists_forcingImage hC hR hS (fun _ hc => hC.flattenTwoStep_mem ha (hC.isTransitiveClass hR hc))
    (isDef_flattenTwoStep hC ha) ?_
  intro c hc d hd he
  obtain ⟨p, hp, σ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hc)
  obtain ⟨q, hq, τ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hd)
  simp only [flattenTwoStep_pair] at he
  obtain ⟨rfl, rfl⟩ := appendCoordinate_inj (hfresh p hp) (hfresh q hq) he
  rfl

variable {a U V : ZFSet.{0}} (hi : ForcingImage R S U V (flattenTwoStep a))
  (hP : ZFSet.IsZFForcingPoset P L ∅) (htop : (∅ : ZFSet.{0}) ∈ A)
  (hposet : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L ∅ G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅))

include h hi htop hposet in
private theorem flattened_subset : P ⊆ U := by
  intro p hp
  simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hi.map_mem (h.mem_top htop hposet hp)

include h hi htop hposet in
private theorem flattened_le_iff {p q : ZFSet.{0}} (hp : p ∈ P) (hq : q ∈ P) :
    (ZFSet.pair p q) ∈ V ↔ (ZFSet.pair p q) ∈ L := by
  have hp' := h.mem_top htop hposet hp
  have hq' := h.mem_top htop hposet hq
  have hh := hi.le_iff (ZFSet.pair p ∅) hp' (ZFSet.pair q ∅) hq'
  simp only [flattenTwoStep_pair, appendCoordinate_empty] at hh
  refine hh.trans ((h.le_iff p ∅ q ∅).trans ⟨fun h => h.2.2.1, fun h => ⟨hp', hq', h, ?_⟩⟩)
  intro G hG _
  exact (hposet G hG).2.2.1 _ (hposet G hG).1

end TwoStepPresentation
end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TreeSpecializationNames.generic_specialization_flattened
    {C : ZFClass.{0}} {P L r A Q K R S U V a : ZFSet.{0}}
    (h : TreeSpecializationNames C P L ∅ r A Q K) (hR : TwoStepPresentation C P L ∅ A Q K R S)
    (hi : ForcingImage R S U V (flattenTwoStep a))
    (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L ∅) (hPC : P ∈ C) (hLC : L ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) (hRC : R ∈ C) (hSC : S ∈ C)
    (hU : U ∈ C) (hV : V ∈ C) (ha : a ∈ C)
    {I : Set ZFSet.{0}} (hI : C.IsGenericFilter U V ∅ I) :
    let W := C.genericExtension (I ∩ P.toSet)
    ∃ T ∈ W, (∀ x, x ∈ T ↔ x ∈ W ∧ ClassNode W ZFSet.omega r x) ∧
      ∃ f ∈ C.genericExtension I, ZFSet.IsFunc T ZFSet.omega f ∧
        ∀ x y i, ZFEndExt r x y → (ZFSet.pair x i) ∈ f → (ZFSet.pair y i) ∈ f → x = y := by
  let hZ := hC.isZFModel
  have hz : (∅ : ZFSet.{0}) ∈ C := hZ.isRudimentaryClosed.empty_mem
  let J : Set ZFSet.{0} := {c | c ∈ R ∧ flattenTwoStep a c ∈ I}
  have hraw := hR.isZFForcingPoset hP h.top_mem h.poset
  have hJ : C.IsGenericFilter R S (ZFSet.pair ∅ ∅) J := hi.generic_preimage hZ hraw
    (isDef_flattenTwoStep hZ ha) (fun _ hc => hZ.flattenTwoStep_mem ha (hZ.isTransitiveClass hRC hc))
    (by simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hI)
  have hG := hR.firstFilter_generic h.top_mem h.poset hZ hA hRC hJ
  have hG' : TwoStepPresentation.firstFilter J = I ∩ P.toSet := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hm := hR.pairTop_mem_generic hP h.top_mem h.poset hJ hp
      exact ⟨by simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hm.2, hG.1 p hp⟩
    · exact ⟨∅, hR.mem_top h.top_mem h.poset hp.2,
        by simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hp.1⟩
  have hpre : ZFSet.IsZFForcingPoset U V ∅ := by
    simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hi.isZFForcingPoset hraw
  let W' := C.genericExtension I
  have hW' := isZFCModel_genericExtension_proof hC hpre hU hV hz hI
  have hsub := subset_genericExtension hZ hz hI
  obtain ⟨g, hg, hgiff, _⟩ := exists_gSet_and_minimal hZ hU hz hI
  let gJ := R.sep (fun p => flattenTwoStep a p ∈ g)
  have hgJ : gJ ∈ W' := hW'.isZFModel.sep_preimage_mem (hsub hRC) hg
    (isDef_flattenTwoStep hW'.isZFModel (hsub ha))
  have hgJiff (p : ZFSet.{0}) : p ∈ gJ ↔ p ∈ J := ZFSet.mem_sep.trans (and_congr_right (fun _ => hgiff _))
  have hsub₂ := (TwoStepPresentation.genericExtensions_subset_of_code hZ hW' hsub hPC hz hQ hK hgJ hgJiff hG).2
  obtain ⟨T, hT, hnode, f, hf, hfun, hspecial⟩ := h.generic_specialization hR hZ hc hP hPC hLC hz
    hA hQ hK hRC hSC hJ
  rw [← hG']
  exact ⟨T, hT, hnode, f, hsub₂ hf, hfun, hspecial⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

/-- Adjoining one element costs no increase in a successor-closed ordinal bound. -/
private theorem IsZFCModel.exists_insert_injection {C : ZFClass.{0}} (hC : C.IsZFCModel)
    {F κ e z : ZFSet.{0}} (hF : F ∈ C) (hAdjoin : z ∈ C) (hκ : κ ∈ C) (he : e ∈ C) (hei : ZFSet.IsZFInjection F κ e)
    (hz : (∅ : ZFSet.{0}) ∈ κ) (hnext : ∀ a ∈ κ, insert a a ∈ κ) :
    ∃ k ∈ C, ZFSet.IsZFInjection (insert z F) κ k := by
  let hZ := hC.isZFModel
  let hr := hZ.isRudimentaryClosed
  let ht := hZ.isTransitiveClass
  let R (f y : ZFSet.{0}) := (f = z ∧ y = ∅) ∨
    (f ≠ z ∧ ∃ b : C, (ZFSet.pair f b.val) ∈ e ∧ y = insert b.val b.val)
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) := by
    let he₀ := zfDef_isEmpty.toIsDef hZ
    let hdMarker := IsDef.of_const_eq (0 : Fin 2) (⟨z, hAdjoin⟩ : C)
    exact IsDef.congr (fun _ => by simp [R]) <|
      (hdMarker.and (he₀.relabel ![1])).or
        (hdMarker.not.and (IsDef.ex ((isDef_pairMem_const hZ ⟨e, he⟩ 1 0).and
          ((zfDef_isSucc.toIsDef hZ).relabel ![0, 2]))))
  have htot (f : ZFSet.{0}) (hf : f ∈ insert z F) : ∃ y ∈ κ, R f y := by
    by_cases h : f = z
    · exact ⟨∅, hz, .inl ⟨h, rfl⟩⟩
    obtain ⟨b, hfb, _⟩ := hei.1.2 f ((ZFSet.mem_insert_iff.mp hf).resolve_left h)
    have hb := (ZFSet.pair_mem_prod.mp (hei.1.1 hfb)).2
    exact ⟨_, hnext b hb, .inr ⟨h, ⟨b, ht hκ hb⟩, hfb, rfl⟩⟩
  obtain ⟨k, hk, hkf, hread⟩ := hC.exists_isFunc_of_isDef_rel (hr.insert_mem hAdjoin hF) hκ hd htot
  refine ⟨k, hk, hkf, fun f _ g _ y hfy hgy => ?_⟩
  rcases hread f y hfy with ⟨hf₀, hy⟩ | ⟨_, b, hfb, hy⟩ <;>
    rcases hread g y hgy with ⟨hg₀, hy'⟩ | ⟨_, d, hgd, hy'⟩
  · exact hf₀.trans hg₀.symm
  · exact (ZFSet.notMem_empty d.val (hy ▸ hy'.symm ▸ ZFSet.mem_insert _ _)).elim
  · exact (ZFSet.notMem_empty b.val (hy' ▸ hy.symm ▸ ZFSet.mem_insert _ _)).elim
  · have hfF := (ZFSet.pair_mem_prod.mp (hei.1.1 hfb)).1
    have hgF := (ZFSet.pair_mem_prod.mp (hei.1.1 hgd)).1
    exact hei.2 f hfF g hgF b.val hfb ((insert_self_injective (hy.symm.trans hy')).symm ▸ hgd)

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.omegaOne_succ_mem {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {w κ : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hπ : ∃ π ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {a : ZFSet.{0}} (ha : a ∈ j.toSet κ) : insert a a ∈ j.toSet κ := by
  have hOrd := j.ordinal_iff.mpr hκ.1
  obtain ⟨b, hb, hab⟩ := (j.omegaOne_regular hZ hw hκ hπ).2.1 a ha
  rcases (ZFSet.isOrdinal_succ (hOrd.mem ha)).mem_trichotomous (hOrd.mem hb) with h | h | h
  · exact hOrd.isTransitive.mem_trans h hb
  · exact h.symm ▸ hb
  · rcases ZFSet.mem_insert_iff.mp h with h | h
    · exact (ZFSet.mem_irrefl a (h ▸ hab)).elim
    · exact (ZFSet.mem_irrefl b ((hOrd.mem hb).isTransitive.mem_trans h hab)).elim

end OMA.Mo271154.Ground

namespace ZFClass

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L742
private theorem zfDef_isZFForcingPoset : ZFDef.{0} 3
    (fun _ _ xs => ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val (xs 2).val) := by
  refine ((ZFDef.of_mem 2 0).and ((zfDef_subset_prod.relabel ![1, 0, 0]).and
    ((ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_pairMem.relabel ![0, 0, 2]))).and
      ((ZFDef.all (ZFDef.all (ZFDef.all ((ZFDef.of_mem 2 3).imp ((ZFDef.of_mem 1 3).imp
        ((ZFDef.of_mem 0 3).imp ((zfDef_pairMem.relabel ![2, 1, 4]).imp
          ((zfDef_pairMem.relabel ![1, 0, 4]).imp (zfDef_pairMem.relabel ![2, 0, 4]))))))))).and
        (ZFDef.all ((ZFDef.of_mem 0 1).imp (zfDef_pairMem.relabel ![0, 3, 2]))))))).congr fun C hC xs => ?_
  simp only [ZFSet.IsZFForcingPoset, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let asSub (p : ZFSet.{0}) (hp : p ∈ (xs 0).val) : C := ⟨p, hC.isTransitiveClass (xs 0).property hp⟩
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h p hp => h p.val hp, fun h p hp => h (asSub p hp) hp⟩
  · exact ⟨fun h p q r hp hq hr => h p.val hp q.val hq r.val hr,
      fun h p hp q hq r hr => h (asSub p hp) (asSub q hq) (asSub r hr) hp hq hr⟩
  · exact ⟨fun h p hp => h p.val hp, fun h p hp => h (asSub p hp) hp⟩

/-- The forcing predicate is definable with the forcing carrier, order, and top as variables. -/
private theorem isDef_forcesInModel_varying {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {n : ℕ} {F : ZFClass.{0} → (Fin n → ZFSet.{0}) → Prop}
    (hF : ZFDef.{0} n (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 4) (fun xs =>
      ZFSet.IsZFForcingPoset (xs 1).val (xs 2).val (xs 3).val ∧ (xs 0).val ∈ (xs 1).val ∧
      C.ForcesInModel (xs 1).val (xs 2).val (xs 3).val (xs 0).val F
        (fun i => (xs i.succ.succ.succ.succ).val)) := by
  obtain ⟨φ, hφ⟩ := hF
  exact (Fact.out : OMA.R_mo_271154_R1_H2_R1_H2_R1.H3) ZFClass.IsZFModel (fun _ => Iff.rfl) C ZFSet.nameVal ZFSet.IsZFForcingPoset
    C.IsGenericFilter hC hc (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ => ZFSet.mem_nameVal_iff) n F φ hφ

end ZFClass

namespace ZFClass

universe v

open scoped Cardinal

private theorem isDef_selectedName {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {n : ℕ} {F : ZFClass.{0} → (Fin (n + 1) → ZFSet.{0}) → Prop}
    (hF : ZFDef.{0} (n + 1) (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 5) (fun xs => (xs 4).val = selectedName C (xs 1).val (xs 2).val
      (xs 3).val (xs 0).val (fun i => (xs i.succ.succ.succ.succ.succ).val) F) := by
  let f : Fin (n + 5) → Fin (n + 8) :=
    Fin.cases 0 (Fin.cases 4 (Fin.cases 5 (Fin.cases 6 (Fin.cases 1
      (fun i => i.succ.succ.succ.succ.succ.succ.succ.succ)))))
  let Q (z : ZFSet.{0}) (xs : Fin (n + 5) → C) := ∃ σ p : C,
    z = (ZFSet.pair σ.val p.val) ∧ σ.val ∈ (xs 0).val ∧
      ZFSet.IsZFForcingPoset (xs 1).val (xs 2).val (xs 3).val ∧ p.val ∈ (xs 1).val ∧
      C.ForcesInModel (xs 1).val (xs 2).val (xs 3).val p.val F
        (Matrix.vecCons σ.val (fun i => (xs i.succ.succ.succ.succ.succ).val))
  have hd : IsDef C (n + 6) (fun xs => Q (xs 0).val (xs ∘ Fin.succ)) := by
    refine (IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]).and
      ((IsDef.of_mem 1 3).and ((isDef_forcesInModel_varying hC hc hF).relabel f))))).congr fun xs => ?_
    unfold Q
    refine exists_congr fun σ => exists_congr fun p => ?_
    have hargs :
        (fun i : Fin (n + 1) => ((Matrix.vecCons p (Matrix.vecCons σ xs))
          (f i.succ.succ.succ.succ)).val) =
        Matrix.vecCons σ.val (fun i => (xs i.succ.succ.succ.succ.succ.succ).val) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    change (_ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ F _) ↔
      (_ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ F
        (fun i : Fin (n + 1) => ((Matrix.vecCons p (Matrix.vecCons σ xs))
          (f i.succ.succ.succ.succ)).val))
    rw [hargs]
    rfl
  have hm (xs : Fin (n + 5) → C) (z : ZFSet.{0}) :
      z ∈ selectedName C (xs 1).val (xs 2).val (xs 3).val (xs 0).val
        (fun i => (xs i.succ.succ.succ.succ.succ).val) F ↔ Q z xs := by
    constructor
    · intro hz
      obtain ⟨hz, σ, p, he, hP, hF⟩ := ZFSet.mem_sep.mp hz
      obtain ⟨hσ, hp⟩ := ZFSet.pair_mem_prod.mp (he ▸ hz)
      exact ⟨⟨σ, hC.isTransitiveClass (xs 0).property hσ⟩,
        ⟨p, hC.isTransitiveClass (xs 1).property hp⟩, he, hσ, hP, hp, hF⟩
    · rintro ⟨σ, p, he, hσ, hP, hp, hF⟩
      exact ZFSet.mem_sep.mpr ⟨he.symm ▸ ZFSet.pair_mem_prod.mpr ⟨hσ, hp⟩, σ, p, he, hP, hF⟩
  refine (IsDef.all ((IsDef.of_mem 0 5).iff hd)).congr fun xs => ?_
  change _ ↔ ∀ z : C, z.val ∈ (xs 4).val ↔ Q z.val xs
  simp only [← hm]
  refine ⟨fun h z => h ▸ Iff.rfl, fun h => ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · exact (h ⟨z, hC.isTransitiveClass (xs 4).property hz⟩).mp hz
  · exact (h ⟨z, hC.isTransitiveClass (hC.isRudimentaryClosed.prod_mem (xs 0).property
      (xs 1).property) (ZFSet.mem_sep.mp hz).1⟩).mpr hz

private theorem isDef_checkNameImage {C : ZFClass.{0}} (hC : C.IsZFModel)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 2 (fun xs => ∀ y : C, y.val ∈ (xs 1).val ↔
      ∃ x ∈ (xs 0).val, y.val = ZFSet.checkName one x) := by
  refine (IsDef.all ((IsDef.of_mem 0 2).iff (IsDef.ex ((IsDef.of_mem 0 2).and
    ((hC.checkName_mem_and_def hone).2.relabel ![0, 1]))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact forall_congr' fun y => iff_congr Iff.rfl <|
    ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hC.isTransitiveClass (xs 0).property hx⟩, hx, he⟩,
      fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

private theorem isDef_pairNameImage {C : ZFClass.{0}} (hC : C.IsZFModel)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 3 (fun xs => ∀ z : C, z.val ∈ (xs 2).val ↔
      ∃ x ∈ (xs 0).val, ∃ y ∈ (xs 1).val, z.val = ZFSet.pairName one x y) := by
  refine (IsDef.all ((IsDef.of_mem 0 3).iff (IsDef.ex ((IsDef.of_mem 0 2).and
    (IsDef.ex ((IsDef.of_mem 0 4).and ((isDef_pairName hC hone).relabel ![1, 0, 2]))))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact forall_congr' fun z => iff_congr Iff.rfl <|
    ⟨fun ⟨x, hx, y, hy, he⟩ => ⟨⟨x, hC.isTransitiveClass (xs 0).property hx⟩, hx,
      ⟨y, hC.isTransitiveClass (xs 1).property hy⟩, hy, he⟩,
      fun ⟨x, hx, y, hy, he⟩ => ⟨x, hx, y, hy, he⟩⟩

private theorem isDef_countableNameCandidates {C : ZFClass.{0}} (hC : C.IsZFModel) :
    IsDef C 3 (fun xs => ∀ τ : C, τ.val ∈ (xs 2).val ↔
      C.IsModelCountable τ.val ∧ τ.val ⊆ (xs 0).val.prod (xs 1).val) :=
  (IsDef.all ((IsDef.of_mem 0 3).iff ((hC.isDef_modelCountable.relabel ![0]).and
    ((zfDef_subset_prod.toIsDef hC).relabel ![0, 1, 2])))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem isDef_finiteNameCandidates {C : ZFClass.{0}} (hC : C.IsZFModel)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 2 (fun xs => ∀ τ : C, τ.val ∈ (xs 1).val ↔
      τ.val ⊆ (xs 0).val.prod {one} ∧ τ.val.card < ℵ₀) := by
  let s : C := ⟨{one}, hC.isRudimentaryClosed.singleton_mem hone⟩
  have hd := (((zfDef_subset_prod.toIsDef hC).relabel (n := 3) ![1, 2, 0]).fix s)
  exact (IsDef.all ((IsDef.of_mem 0 2).iff ((hd.relabel (n := 3) ![0, 1]).and
    ((zfDef_card_lt_aleph0.toIsDef hC).relabel ![0])))).congr fun _ => by
      simp only [s, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end ZFClass

namespace OMA.Mo271154.Ground

open ZFClass
open scoped Cardinal

/-- The order relation on the reals is a parameter. The prior carrier and order are variables. -/
private theorem isDef_treeSpecializationData {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {r : ZFSet.{0}} (hr : r ∈ C) :
    IsDef C 5 (fun xs => TreeSpecializationData C (xs 0).val (xs 1).val ∅ r
      (xs 2).val (xs 3).val (xs 4).val) := by
  let h0 := hC.isRudimentaryClosed.empty_mem
  let hw := hC.isRudimentaryClosed.omega_mem
  let wName : C := ⟨_, hC.checkName_mem h0 hw⟩
  let rName : C := ⟨_, hC.checkName_mem h0 hr⟩
  let checkN := (isDef_checkNameImage hC h0).fix ⟨_, hw⟩
  let countB := isDef_countableNameCandidates hC
  let pairImage := isDef_pairNameImage hC h0
  let finiteA := isDef_finiteNameCandidates hC h0
  let selectT := ((isDef_selectedName hC hc
    (F := fun W xs => ClassNode W (xs 1) (xs 2) (xs 0)) zfDef_classNode).relabel (n := 7) ![3, 4, 5, 0, 6, 1, 2]).fix
    ⟨∅, h0⟩
  let selectQ := ((isDef_selectedName hC hc
    (F := fun _ xs => SpecializationCondition (xs 1) (xs 2) (xs 0)) zfDef_specializationCondition).relabel (n := 7) ![2, 3, 4, 0, 5, 6, 1]).fix
    ⟨∅, h0⟩
  let selectK := ((isDef_selectedName hC hc
    (F := fun _ xs => ReverseInclusionPairs (xs 0) (xs 1)) zfDef_reverseInclusionPairs).relabel (n := 6) ![1, 2, 3, 0, 4, 5]).fix
    ⟨∅, h0⟩
  let dT := (selectT.fix wName).fix rName
  let dQ := selectQ.fix rName
  refine (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex
    ((checkN.relabel ![4]).and ((countB.relabel ![4, 5, 3]).and ((pairImage.relabel ![3, 4, 2]).and
    ((finiteA.relabel ![2, 7]).and ((dT.relabel ![3, 5, 6, 1]).and ((dQ.relabel ![7, 5, 6, 8, 1]).and
      ((pairImage.relabel ![7, 7, 0]).and (selectK.relabel ![0, 5, 6, 9, 8]))))))))))))).congr fun xs => ?_
  simp only [TreeSpecializationData, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, wName, rName]
  refine ⟨fun ⟨B, N, D, T, J, hN, hB, hD, hA, hT, hQ, hJ, hK⟩ => ?_,
    fun ⟨N, B, D, T, J, hN, hB, hD, hA, hT, hQ, hJ, hK⟩ => ?_⟩
  · refine ⟨N, B, D, T, J, hN, hB, hD, hA, ?_, ?_, hJ, ?_⟩
    · convert hT using 2; funext i; fin_cases i <;> rfl
    · convert hQ using 2; funext i; fin_cases i <;> rfl
    · convert hK using 2; funext i; fin_cases i; rfl
  · refine ⟨B, N, D, T, J, hN, hB, hD, hA, ?_, ?_, hJ, ?_⟩
    · convert hT using 2; funext i; fin_cases i <;> rfl
    · convert hQ using 2; funext i; fin_cases i <;> rfl
    · convert hK using 2; funext i; fin_cases i; rfl

private theorem TreeSpecializationData.unique {C : ZFClass.{0}} (ht : C.IsTransitiveClass)
    {P L one r : ZFSet.{0}} {A Q K A' Q' K' : C}
    (h : TreeSpecializationData C P L one r A Q K)
    (h' : TreeSpecializationData C P L one r A' Q' K') : A = A' ∧ Q = Q' ∧ K = K' := by
  have extMem {x y : C} (h : ∀ z : C, z.val ∈ x.val ↔ z.val ∈ y.val) : x = y := by
    refine Subtype.ext (ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · exact (h ⟨z, ht x.property hz⟩).mp hz
    · exact (h ⟨z, ht y.property hz⟩).mpr hz
  obtain ⟨B, N, D, T, J, hn, hb, hd, ha, hT, hQ, hj, hK⟩ := h
  obtain ⟨B', N', D', T', J', hn', hb', hd', ha', hT', hQ', hj', hK'⟩ := h'
  have eN : N = N' := extMem fun z => (hn z).trans (hn' z).symm
  subst N'
  have eB : B = B' := extMem fun z => (hb z).trans (hb' z).symm
  subst B'
  have eD : D = D' := extMem fun z => (hd z).trans (hd' z).symm
  subst D'
  have eA : A = A' := extMem fun z => (ha z).trans (ha' z).symm
  subst A'
  have eT : T = T' := Subtype.ext (hT.trans hT'.symm)
  subst T'
  have eQ : Q = Q' := Subtype.ext (hQ.trans hQ'.symm)
  subst Q'
  have eJ : J = J' := extMem fun z => (hj z).trans (hj' z).symm
  subst J'
  exact ⟨rfl, rfl, Subtype.ext (hK.trans hK'.symm)⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

private theorem isDef_twoStepCarrier {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 5 (fun xs => ∀ z : C, z.val ∈ (xs 4).val ↔
      ∃ p σ : C, z.val = (ZFSet.pair p.val σ.val) ∧ p.val ∈ (xs 0).val ∧ σ.val ∈ (xs 2).val ∧
        ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val one ∧
        C.ForcesIn (xs 0).val (xs 1).val one p.val valueMem ![σ.val, (xs 3).val]) := by
  let hf := ((isDef_forcesInModel_varying hC hc (F := fun _ => valueMem) (ZFDef.of_mem 0 1)).relabel
    (n := 9) ![2, 4, 5, 0, 1, 7]).fix ⟨one, hone⟩
  refine (IsDef.all ((IsDef.of_mem 0 5).iff (IsDef.ex (IsDef.ex
    (((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]).and ((IsDef.of_mem 0 5).and hf)))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  refine exists_congr fun p => exists_congr fun σ => ?_
  have he : (fun i : Fin 2 => ((![p, (xs 0), (xs 1), ⟨one, hone⟩, σ, (xs 3)] :
      Fin 6 → C) i.succ.succ.succ.succ).val) = ![σ.val, (xs 3).val] := by
    funext i
    fin_cases i <;> rfl
  change (_ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ (fun _ => valueMem) _) ↔
    (_ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ (fun _ => valueMem)
      (fun i : Fin 2 => ((![p, xs 0, xs 1, ⟨one, hone⟩, σ, xs 3] : Fin 6 → C)
        i.succ.succ.succ.succ).val))
  rw [he]
  tauto

private theorem isDef_twoStepOrder {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 5 (fun xs => ∀ z : C, z.val ∈ (xs 4).val ↔
      ∃ p σ q τ x y : C, x.val = (ZFSet.pair p.val σ.val) ∧ y.val = (ZFSet.pair q.val τ.val) ∧
        z.val = (ZFSet.pair x.val y.val) ∧ x.val ∈ (xs 3).val ∧ y.val ∈ (xs 3).val ∧
        (ZFSet.pair p.val q.val) ∈ (xs 1).val ∧ ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val one ∧
        p.val ∈ (xs 0).val ∧ C.ForcesIn (xs 0).val (xs 1).val one p.val valueLe
          ![σ.val, τ.val, (xs 2).val]) := by
  let hf := ((isDef_forcesInModel_varying hC hc (F := fun _ => valueLe) zfDef_pairMem).relabel
    (n := 13) ![6, 8, 9, 0, 5, 3, 10]).fix ⟨one, hone⟩
  let hp := zfDef_isPair.toIsDef hC
  let hpm := zfDef_pairMem.toIsDef hC
  have hd := (hp.relabel ![5, 4, 1]).and ((hp.relabel ![3, 2, 0]).and
    ((hp.relabel ![1, 0, 6]).and ((IsDef.of_mem 1 10).and ((IsDef.of_mem 0 10).and
      ((hpm.relabel ![5, 3, 8]).and hf)))))
  refine (IsDef.all ((IsDef.of_mem 0 5).iff
    (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex hd)))))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  refine exists_congr fun p => exists_congr fun σ => exists_congr fun q => exists_congr fun τ =>
    exists_congr fun x => exists_congr fun y => ?_
  have he : (fun i : Fin 3 => ((![p, xs 0, xs 1, ⟨one, hone⟩, σ, τ, xs 2] :
      Fin 7 → C) i.succ.succ.succ.succ).val) = ![σ.val, τ.val, (xs 2).val] := by
    funext i
    fin_cases i <;> rfl
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ (fun _ => valueLe) _) ↔
    (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ C.ForcesInModel _ _ _ _ (fun _ => valueLe)
      (fun i : Fin 3 => ((![p, xs 0, xs 1, ⟨one, hone⟩, σ, τ, xs 2] : Fin 7 → C)
        i.succ.succ.succ.succ).val))
  rw [he]

private theorem isDef_twoStepPresentation {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{0}} (hone : one ∈ C) :
    IsDef C 7 (fun xs => ZFSet.IsZFForcingPoset (xs 0).val (xs 1).val one ∧
      TwoStepPresentation C (xs 0).val (xs 1).val one (xs 2).val (xs 3).val (xs 4).val
        (xs 5).val (xs 6).val) := by
  let hp := ((zfDef_isZFForcingPoset.toIsDef hC).relabel (n := 3) ![1, 2, 0]).fix ⟨one, hone⟩
  refine ((hp.relabel ![0, 1]).and
    (((isDef_twoStepCarrier hC hc hone).relabel ![0, 1, 2, 3, 5]).and
      ((isDef_twoStepOrder hC hc hone).relabel ![0, 1, 4, 5, 6]))).congr fun xs => ?_
  refine and_congr_right fun hP => ?_
  let ht := hC.isTransitiveClass
  constructor
  · intro h
    constructor
    · intro z
      constructor
      · intro hz
        obtain ⟨p, hp, σ, hσ, he⟩ := ZFSet.mem_prod.mp (h.carrier_subset hz)
        exact ⟨⟨p, ht (xs 0).property hp⟩, ⟨σ, ht (xs 2).property hσ⟩, he, hp, hσ,
          hP, ((h.mem_iff p σ).mp (he ▸ hz)).2.2⟩
      · rintro ⟨p, σ, he, hp, hσ, _, hf⟩
        exact he.symm ▸ (h.mem_iff _ _).mpr ⟨hp, hσ, hf⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.mp (h.order_subset hz)
        obtain ⟨p, hp, σ, hσ, hx'⟩ := ZFSet.mem_prod.mp (h.carrier_subset hx)
        obtain ⟨q, hq, τ, hτ, hy'⟩ := ZFSet.mem_prod.mp (h.carrier_subset hy)
        have hh := (h.le_iff p σ q τ).mp (hx' ▸ hy' ▸ he ▸ hz)
        exact ⟨⟨p, ht (xs 0).property hp⟩, ⟨σ, ht (xs 2).property hσ⟩,
          ⟨q, ht (xs 0).property hq⟩, ⟨τ, ht (xs 2).property hτ⟩,
          ⟨x, ht (xs 5).property hx⟩, ⟨y, ht (xs 5).property hy⟩, hx', hy', he,
          hx, hy, hh.2.2.1, hP, hp, hh.2.2.2⟩
      · rintro ⟨p, σ, q, τ, x, y, hx', hy', he, hx, hy, hl, _, _, hf⟩
        exact he.symm ▸ hx'.symm ▸ hy'.symm ▸ (h.le_iff _ _ _ _).mpr ⟨hx' ▸ hx, hy' ▸ hy, hl, hf⟩
  · rintro ⟨hR, hS⟩
    have hsub {z : ZFSet.{0}} (hz : z ∈ (xs 5).val) : z ∈ (xs 0).val.prod (xs 2).val := by
      obtain ⟨p, σ, he, hp, hσ, _, _⟩ := (hR ⟨z, ht (xs 5).property hz⟩).mp hz
      exact ZFSet.mem_prod.mpr ⟨p, hp, σ, hσ, he⟩
    refine ⟨fun _ => hsub, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, _, _, _, x, y, _, _, he, hx, hy, _⟩ := (hS ⟨z, ht (xs 6).property hz⟩).mp hz
      exact ZFSet.mem_prod.mpr ⟨x, hx, y, hy, he⟩
    · intro p σ
      constructor
      · intro hz
        obtain ⟨p', σ', he, hp, hσ, _, hf⟩ := (hR ⟨_, ht (xs 5).property hz⟩).mp hz
        obtain ⟨ep, eσ⟩ := ZFSet.pair_injective he
        exact ⟨ep.symm ▸ hp, eσ.symm ▸ hσ, ep.symm ▸ eσ.symm ▸ hf⟩
      · rintro ⟨hp, hσ, hf⟩
        let pC : C := ⟨p, ht (xs 0).property hp⟩
        let σC : C := ⟨σ, ht (xs 2).property hσ⟩
        exact (hR ⟨_, hC.isRudimentaryClosed.pair_mem pC.property σC.property⟩).mpr
          ⟨pC, σC, rfl, hp, hσ, hP, hf⟩
    · intro p σ q τ
      constructor
      · intro hz
        obtain ⟨p', σ', q', τ', x, y, hx', hy', he, hx, hy, hl, _, _, hf⟩ :=
          (hS ⟨_, ht (xs 6).property hz⟩).mp hz
        obtain ⟨ex, ey⟩ := ZFSet.pair_injective he
        obtain ⟨ep, eσ⟩ := ZFSet.pair_injective (ex.trans hx')
        obtain ⟨eq, eτ⟩ := ZFSet.pair_injective (ey.trans hy')
        exact ⟨ex.symm ▸ hx, ey.symm ▸ hy, ep.symm ▸ eq.symm ▸ hl, ep.symm ▸ eσ.symm ▸ eτ.symm ▸ hf⟩
      · rintro ⟨hx, hy, hl, hf⟩
        let x : C := ⟨_, ht (xs 5).property hx⟩
        let y : C := ⟨_, ht (xs 5).property hy⟩
        let pC : C := ⟨p, pair_left_mem_of_isTransitive ht x.property⟩
        let σC : C := ⟨σ, pair_right_mem_of_isTransitive ht x.property⟩
        let qC : C := ⟨q, pair_left_mem_of_isTransitive ht y.property⟩
        let τC : C := ⟨τ, pair_right_mem_of_isTransitive ht y.property⟩
        exact (hS ⟨_, hC.isRudimentaryClosed.pair_mem x.property y.property⟩).mpr
          ⟨pC, σC, qC, τC, x, y, rfl, rfl, rfl, hx, hy, hl, hP, (ZFSet.pair_mem_prod.mp (hsub hx)).1, hf⟩

end ZFClass

namespace ZFClass

universe v

private theorem isDef_forcingImage {C : ZFClass.{0}} (hC : C.IsZFModel) :
    IsDef C 5 (fun xs => ForcingImage (xs 1).val (xs 2).val (xs 3).val (xs 4).val
      (flattenTwoStep (xs 0).val)) := by
  let hd := zfDef_flattenTwoStep.toIsDef hC
  let hm := zfDef_pairMem.toIsDef hC
  have hdImage : IsDef C 5 (fun xs => ∀ y : C, y.val ∈ (xs 3).val ↔
      ∃ x : C, x.val ∈ (xs 1).val ∧ y.val = flattenTwoStep (xs 0).val x.val) :=
    (IsDef.all ((IsDef.of_mem 0 4).iff (IsDef.ex
      ((IsDef.of_mem 0 3).and (hd.relabel ![2, 0, 1]))))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdInj : IsDef C 5 (fun xs => ∀ p q y : C, p.val ∈ (xs 1).val → q.val ∈ (xs 1).val →
      y.val = flattenTwoStep (xs 0).val p.val → y.val = flattenTwoStep (xs 0).val q.val → p.val = q.val) :=
    (IsDef.all (IsDef.all (IsDef.all ((IsDef.of_mem 2 4).imp ((IsDef.of_mem 1 4).imp
      ((hd.relabel ![3, 2, 0]).imp ((hd.relabel ![3, 1, 0]).imp (IsDef.of_eq 2 1)))))))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdOrder : IsDef C 5 (fun xs => ∀ p q x y : C, p.val ∈ (xs 1).val → q.val ∈ (xs 1).val →
      x.val = flattenTwoStep (xs 0).val p.val → y.val = flattenTwoStep (xs 0).val q.val →
      ((ZFSet.pair x.val y.val) ∈ (xs 4).val ↔ (ZFSet.pair p.val q.val) ∈ (xs 2).val)) :=
    (IsDef.all (IsDef.all (IsDef.all (IsDef.all ((IsDef.of_mem 3 5).imp
      ((IsDef.of_mem 2 5).imp ((hd.relabel ![4, 3, 1]).imp ((hd.relabel ![4, 2, 0]).imp
        ((hm.relabel ![1, 0, 8]).iff (hm.relabel ![3, 2, 6])))))))))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine (hdImage.and (hdInj.and (((zfDef_subset_prod.toIsDef hC).relabel ![4, 3, 3]).and
    hdOrder))).congr fun xs => ?_
  let ht := hC.isTransitiveClass
  constructor
  · intro h
    refine ⟨?_, ?_, h.order_subset, ?_⟩
    · intro y
      rw [h.mem_iff]
      exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, ht (xs 1).property hx⟩, hx, he⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩
    · exact fun p q y hp hq e e' => h.injective p hp q hq (e.symm.trans e')
    · exact fun p q x y hp hq e e' => e.symm ▸ e'.symm ▸ h.le_iff p hp q hq
  · rintro ⟨hImage, hInj, hSub, hOrder⟩
    let map (x : C) : C := ⟨_, hC.flattenTwoStep_mem (xs 0).property x.property⟩
    let asSub (x : ZFSet.{0}) (hx : x ∈ (xs 1).val) : C := ⟨x, ht (xs 1).property hx⟩
    refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, ?_, hSub, ?_⟩
    · obtain ⟨p, hp, he⟩ := (hImage ⟨y, ht (xs 3).property hy⟩).mp hy
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hImage (map (asSub p hp))).mpr ⟨asSub p hp, hp, rfl⟩
    · intro p hp q hq e
      exact hInj (asSub p hp) (asSub q hq) (map (asSub p hp)) hp hq rfl e
    · intro p hp q hq
      exact hOrder (asSub p hp) (asSub q hq) (map (asSub p hp)) (map (asSub q hq)) hp hq rfl rfl

private theorem TwoStepPresentation.unique {C : ZFClass.{0}} {P L one A Q K R S R' S' : ZFSet.{0}}
    (h : TwoStepPresentation C P L one A Q K R S)
    (h' : TwoStepPresentation C P L one A Q K R' S') : R = R' ∧ S = S' := by
  have eR : R = R' := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨p, _, σ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hz)
      exact (h'.mem_iff _ _).mpr ((h.mem_iff _ _).mp hz)
    · obtain ⟨p, _, σ, _, rfl⟩ := ZFSet.mem_prod.mp (h'.carrier_subset hz)
      exact (h.mem_iff _ _).mpr ((h'.mem_iff _ _).mp hz)
  subst R'
  refine ⟨rfl, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (h.order_subset hz)
    obtain ⟨p, _, σ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hx)
    obtain ⟨q, _, τ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hy)
    exact (h'.le_iff _ _ _ _).mpr ((h.le_iff _ _ _ _).mp hz)
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (h'.order_subset hz)
    obtain ⟨p, _, σ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hx)
    obtain ⟨q, _, τ, _, rfl⟩ := ZFSet.mem_prod.mp (h.carrier_subset hy)
    exact (h.le_iff _ _ _ _).mpr ((h'.le_iff _ _ _ _).mp hz)

private theorem ForcingImage.unique {P L U V U' V' : ZFSet.{0}} {f : ZFSet.{0} → ZFSet.{0}}
    (h : ForcingImage P L U V f) (h' : ForcingImage P L U' V' f) : U = U' ∧ V = V' := by
  have eU : U = U' := ZFSet.ext fun z => (h.mem_iff z).trans (h'.mem_iff z).symm
  subst U'
  refine ⟨rfl, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (h.order_subset hz)
    obtain ⟨p, hp, rfl⟩ := (h.mem_iff x).mp hx
    obtain ⟨q, hq, rfl⟩ := (h.mem_iff y).mp hy
    exact (h'.le_iff _ hp _ hq).mpr ((h.le_iff _ hp _ hq).mp hz)
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (h'.order_subset hz)
    obtain ⟨p, hp, rfl⟩ := (h.mem_iff x).mp hx
    obtain ⟨q, hq, rfl⟩ := (h.mem_iff y).mp hy
    exact (h.le_iff _ hp _ hq).mpr ((h'.le_iff _ hp _ hq).mp hz)

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

/-- The finite-support successor as a functional relation over the ground model. -/
private def NormalizedSpecializationStep (C : ZFClass.{0}) (r : ZFSet.{0})
    (a P L U V : C) : Prop :=
  ZFSet.IsZFForcingPoset P.val L.val ∅ ∧
  ∃ A Q K R S : C,
    TreeSpecializationData C P.val L.val ∅ r A.val Q.val K.val ∧
    TwoStepPresentation C P.val L.val ∅ A.val Q.val K.val R.val S.val ∧
    ForcingImage R.val S.val U.val V.val (flattenTwoStep a.val)

private theorem isDef_normalizedSpecializationStep {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r : ZFSet.{0}} (hr : r ∈ C) :
    IsDef C 5 (fun xs => NormalizedSpecializationStep C r (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  let h0 := hC.isRudimentaryClosed.empty_mem
  let hp := ((zfDef_isZFForcingPoset.toIsDef hC).relabel (n := 3) ![1, 2, 0]).fix ⟨∅, h0⟩
  let hd := isDef_treeSpecializationData hC hc hr
  let ht := isDef_twoStepPresentation hC hc h0
  let hi := isDef_forcingImage hC
  refine ((hp.relabel ![1, 2]).and (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex
    ((hd.relabel ![6, 7, 4, 3, 2]).and ((ht.relabel ![6, 7, 4, 3, 2, 1, 0]).and
      (hi.relabel ![5, 1, 0, 8, 9]))))))))).congr fun xs => ?_
  refine and_congr_right fun hP => ?_
  exact ⟨fun ⟨A, Q, K, R, S, hd, ht, hi⟩ => ⟨A, Q, K, R, S, hd, ⟨hP, ht⟩, hi⟩,
    fun ⟨A, Q, K, R, S, hd, ht, hi⟩ => ⟨A, Q, K, R, S, hd, ht.2, hi⟩⟩

private theorem NormalizedSpecializationStep.unique {C : ZFClass.{0}} (ht : C.IsTransitiveClass)
    {r : ZFSet.{0}} {a P L U V U' V' : C}
    (h : NormalizedSpecializationStep C r a P L U V)
    (h' : NormalizedSpecializationStep C r a P L U' V') : U = U' ∧ V = V' := by
  obtain ⟨_, A, Q, K, R, S, hd, hr, hi⟩ := h
  obtain ⟨_, A', Q', K', R', S', hd', hr', hi'⟩ := h'
  obtain ⟨eA, eQ, eK⟩ := hd.unique ht hd'
  subst A' Q' K'
  obtain ⟨eR, eS⟩ := hr.unique hr'
  have eR' : R = R' := Subtype.ext eR
  have eS' : S = S' := Subtype.ext eS
  subst R' S'
  obtain ⟨eU, eV⟩ := hi.unique hi'
  exact ⟨Subtype.ext eU, Subtype.ext eV⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.normalizedSpecializationStep
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ π ∈ Set.range j.toSet, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {a P L : Set.range j.toSet} (hP : ZFSet.IsZFForcingPoset P.val L.val ∅)
    (hccc : HasCodedCCC (Set.range j.toSet) P.val L.val)
    (hfresh : ∀ p ∈ P.val, ∀ σ, (ZFSet.pair a.val σ) ∉ p) :
    ∃ U V : Set.range j.toSet, NormalizedSpecializationStep (Set.range j.toSet) (j.toSet r) a P L U V ∧
      ∃ (A Q K R S : Set.range j.toSet),
        TreeSpecializationNames (Set.range j.toSet) P.val L.val ∅ (j.toSet r) A.val Q.val K.val ∧
        TwoStepPresentation (Set.range j.toSet) P.val L.val ∅ A.val Q.val K.val R.val S.val ∧
        ForcingImage R.val S.val U.val V.val (flattenTwoStep a.val) ∧
        ZFSet.IsZFForcingPoset U.val V.val ∅ ∧ HasCodedCCC (Set.range j.toSet) U.val V.val := by
  let hC := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  obtain ⟨A, hA, Q, hQ, K, hK, R, hR, S, hS, hspec, htwo, hposet, hccc'⟩ :=
    j.exists_treeSpecialization_twoStep hc hZ hw hκ hlin hπ hP P.property L.property
      hZF.isRudimentaryClosed.empty_mem hccc
  obtain ⟨U, hU, V, hV, hi⟩ := htwo.exists_flattened hZF a.property hR hS hfresh
  have hposet' : ZFSet.IsZFForcingPoset U V ∅ := by
    simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hi.isZFForcingPoset hposet
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨hP, ⟨A, hA⟩, ⟨Q, hQ⟩, ⟨K, hK⟩, ⟨R, hR⟩, ⟨S, hS⟩,
      hspec.data, htwo, hi⟩,
    ⟨A, hA⟩, ⟨Q, hQ⟩, ⟨K, hK⟩, ⟨R, hR⟩, ⟨S, hS⟩, hspec, htwo, hi, hposet',
    hi.hasCodedCCC hC hR (isDef_flattenTwoStep hZF a.property) hccc'⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass
open OMA.S_mo_271154

private def trivialStage : ZFSet.{0} :=
  (ZFSet.pair ({∅}) ({(ZFSet.pair ∅ ∅)}))

private theorem trivialStage_mem {C : ZFClass.{0}} (hC : C.IsZFModel) : trivialStage ∈ C := by
  let hr := hC.isRudimentaryClosed
  exact hr.pair_mem (hr.singleton_mem hr.empty_mem)
    (hr.singleton_mem (hr.pair_mem hr.empty_mem hr.empty_mem))

private def IsSuccessor (a : ZFSet.{0}) : Prop :=
  ∃ b, b.IsOrdinal ∧ a = insert b b

private theorem isDef_isSuccessor {C : ZFClass.{0}} (hC : C.IsZFModel) :
    IsDef C 1 (fun xs => IsSuccessor (xs 0).val) := by
  refine (IsDef.ex (((zfDef_isOrd.toIsDef hC).relabel ![0]).and
    ((zfDef_isInsert.toIsDef hC).relabel ![0, 0, 1]))).congr fun xs => ?_
  simp only [IsSuccessor, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hm {b : ZFSet.{0}} (h : (xs 0).val = insert b b) : b ∈ C :=
    hC.isTransitiveClass (xs 0).property (h.symm ▸ ZFSet.mem_insert b b)
  exact ⟨fun ⟨b, hb, h⟩ => ⟨⟨b, hm h⟩, hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩⟩

private def StagePart {C : ZFClass.{0}} (a g : C) (left : Bool) (x : ZFSet.{0}) : Prop :=
  ∃ b U V : C, b.val ∈ a.val ∧ (ZFSet.pair b.val (ZFSet.pair U.val V.val)) ∈ g.val ∧
    x ∈ if left then U.val else V.val

private theorem isDef_stagePart {C : ZFClass.{0}} (hC : C.IsZFModel) (left : Bool) :
    IsDef C 3 (fun xs => StagePart (xs 0) (xs 1) left (xs 2).val) := by
  have hpair := zfDef_pairPairMem.toIsDef hC
  cases left
  · exact (IsDef.ex (IsDef.ex (IsDef.ex ((IsDef.of_mem 2 3).and
      ((hpair.relabel ![2, 1, 0, 4]).and (IsDef.of_mem 5 0)))))).congr fun _ => by
      simp only [StagePart, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (IsDef.ex (IsDef.ex (IsDef.ex ((IsDef.of_mem 2 3).and
      ((hpair.relabel ![2, 1, 0, 4]).and (IsDef.of_mem 5 1)))))).congr fun _ => by
      simp only [StagePart, ↓reduceIte, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]

private theorem stagePart_mem_bound {C : ZFClass.{0}} {a g : C} {left : Bool} {x : ZFSet.{0}}
    (h : StagePart a g left x) : x ∈ g.val.sUnion.sUnion.sUnion.sUnion.sUnion := by
  obtain ⟨b, U, V, _, h, hx⟩ := h
  have hp := ZFSet.right_mem_sUnion_sUnion h
  have hu : U.val ∈ g.val.sUnion.sUnion.sUnion.sUnion :=
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.mpr rfl)
      (ZFSet.mem_sUnion_of_mem (ZFSet.mem_insert _ _) hp)
  have hv : V.val ∈ g.val.sUnion.sUnion.sUnion.sUnion :=
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      (ZFSet.mem_sUnion_of_mem (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)) hp)
  cases left
  · exact ZFSet.mem_sUnion_of_mem hx hv
  · exact ZFSet.mem_sUnion_of_mem hx hu

private noncomputable def stageUnion {C : ZFClass.{0}} (a g : C) (left : Bool) : ZFSet.{0} :=
  g.val.sUnion.sUnion.sUnion.sUnion.sUnion.sep (StagePart a g left)

private theorem mem_stageUnion {C : ZFClass.{0}} (a g : C) (left : Bool) (x : ZFSet.{0}) :
    x ∈ stageUnion a g left ↔ StagePart a g left x :=
  ⟨fun h => (ZFSet.mem_sep.mp h).2, fun h => ZFSet.mem_sep.mpr ⟨stagePart_mem_bound h, h⟩⟩

private theorem stageUnion_mem {C : ZFClass.{0}} (hC : C.IsZFModel) (a g : C) (left : Bool) :
    stageUnion a g left ∈ C := by
  let hr := hC.isRudimentaryClosed
  exact (((isDef_stagePart hC left).fix a).fix g).sep_mem hC.isTransitiveClass
    hC.satisfiesComprehension (hr.sUnion_mem (hr.sUnion_mem (hr.sUnion_mem
      (hr.sUnion_mem (hr.sUnion_mem g.property)))))

private theorem isDef_stageUnion {C : ZFClass.{0}} (hC : C.IsZFModel) (left : Bool) :
    IsDef C 3 (fun xs => (xs 2).val = stageUnion (xs 0) (xs 1) left) :=
  (hC.isTransitiveClass.isDef_eq_of_mem_iff (fun xs => stageUnion_mem hC (xs 0) (xs 1) left)
    ((isDef_stagePart hC left).relabel ![1, 2, 0])
    (fun xs z => mem_stageUnion (xs 0) (xs 1) left z.val)).relabel ![2, 0, 1]

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass

private def SuccessorStageRel {C : ZFClass.{0}} (r : ZFSet.{0}) (a g s : C) : Prop :=
  ∃ b P L U V : C, b.val.IsOrdinal ∧ a.val = insert b.val b.val ∧
    (ZFSet.pair b.val (ZFSet.pair P.val L.val)) ∈ g.val ∧
    s.val = (ZFSet.pair U.val V.val) ∧ NormalizedSpecializationStep C r b P L U V

private def IterationStageRel {C : ZFClass.{0}} (r : ZFSet.{0}) (a g s : C) : Prop :=
  (a.val = ∅ ∧ s.val = trivialStage) ∨ SuccessorStageRel r a g s ∨
    (a.val ≠ ∅ ∧ ¬ IsSuccessor a.val ∧ s.val = (ZFSet.pair (stageUnion a g true) (stageUnion a g false)))

private theorem isDef_iterationStageRel {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {r : ZFSet.{0}} (hr : r ∈ C) :
    IsDef C 3 (fun xs => IterationStageRel r (xs 0) (xs 1) (xs 2)) := by
  let h0 := zfDef_isEmpty.toIsDef hC
  let hOrd := zfDef_isOrd.toIsDef hC
  let hInsert := zfDef_isInsert.toIsDef hC
  let hMem := zfDef_pairPairMem.toIsDef hC
  let hPair := zfDef_isPair.toIsDef hC
  have hbase := (h0.relabel (n := 3) ![0]).and (IsDef.of_const_eq 2 ⟨_, trivialStage_mem hC⟩)
  have hsucc' := (hOrd.relabel (n := 8) ![4]).and
    ((hInsert.relabel ![4, 4, 5]).and ((hMem.relabel ![4, 3, 2, 6]).and
      ((hPair.relabel ![1, 0, 7]).and ((isDef_normalizedSpecializationStep hC hc hr).relabel ![4, 3, 2, 1, 0]))))
  have hsucc : IsDef C 3 (fun xs => SuccessorStageRel r (xs 0) (xs 1) (xs 2)) :=
    (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex hsucc'))))).congr fun _ => by
      simp only [SuccessorStageRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
  have hlimPair := IsDef.ex (IsDef.ex (((isDef_stageUnion hC true).relabel (n := 5) ![2, 3, 1]).and
    (((isDef_stageUnion hC false).relabel ![2, 3, 0]).and (hPair.relabel ![1, 0, 4]))))
  have hlim : IsDef C 3 (fun xs => (xs 2).val = (ZFSet.pair (stageUnion (xs 0) (xs 1) true) (stageUnion (xs 0) (xs 1) false))) :=
    hlimPair.congr fun xs => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h => ⟨⟨_, stageUnion_mem hC (xs 0) (xs 1) true⟩,
        ⟨_, stageUnion_mem hC (xs 0) (xs 1) false⟩, rfl, rfl, h⟩,
        fun ⟨_, _, hU, hV, h⟩ => hU ▸ hV ▸ h⟩
  exact hbase.or (hsucc.or ((h0.relabel ![0]).not.and
    (((isDef_isSuccessor hC).relabel ![0]).not.and hlim)))

private noncomputable def specializationIteration (C : ZFClass.{0}) (r : ZFSet.{0}) (a : ZFSet.{0}) :
    ZFSet.{0} :=
  wfRecStep (modelRecStep (IterationStageRel (C := C) r)) a

private theorem specializationIteration_mem_and_def {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r : ZFSet.{0}} (hr : r ∈ C) :
    (∀ a ∈ C, specializationIteration C r a ∈ C) ∧
      IsDef C 2 (fun xs => (xs 1).val = specializationIteration C r (xs 0).val) :=
  hC.modelRecStep_mem_and_def (isDef_iterationStageRel hC hc hr)

private noncomputable def stageHistory (C : ZFClass.{0}) (r a : ZFSet.{0}) : ZFSet.{0} :=
  recHistory (specializationIteration C r) a

private theorem stageHistory_mem {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {r a : ZFSet.{0}} (hr : r ∈ C) (ha : a ∈ C) : stageHistory C r a ∈ C :=
  let h := specializationIteration_mem_and_def hC hc hr
  recHistory_mem hC h.1 h.2 ha

private theorem pair_mem_stageHistory_iff {C : ZFClass.{0}} {r a b s : ZFSet.{0}} (ha : a.IsOrdinal) :
    ZFSet.pair b s ∈ stageHistory C r a ↔ b ∈ a ∧ s = specializationIteration C r b :=
  pair_mem_recHistory_iff ha

private theorem specializationIteration_eq_step {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r a : ZFSet.{0}} (hr : r ∈ C) (ha : a ∈ C) (s : C)
    (hs : IterationStageRel r ⟨a, ha⟩ ⟨_, stageHistory_mem hC hc hr ha⟩ s)
    (hu : ∀ t : C, IterationStageRel r ⟨a, ha⟩ ⟨_, stageHistory_mem hC hc hr ha⟩ t → t = s) :
    specializationIteration C r a = s.val := by
  rw [specializationIteration, wfRecStep_eq]
  exact modelRecStep_eq hs hu

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass

private theorem isSuccessor_ne_empty {a : ZFSet.{0}} (ha : IsSuccessor a) : a ≠ ∅ := by
  rintro rfl
  obtain ⟨b, _, he⟩ := ha
  exact ZFSet.notMem_empty b (he.symm ▸ ZFSet.mem_insert b b)

private theorem specializationIteration_zero {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r : ZFSet.{0}} (hr : r ∈ C) :
    specializationIteration C r ∅ = trivialStage := by
  refine specializationIteration_eq_step hC hc hr hC.isRudimentaryClosed.empty_mem
    ⟨_, trivialStage_mem hC⟩ (.inl ⟨rfl, rfl⟩) ?_
  rintro t (⟨_, ht⟩ | hs | ⟨hne, _, _⟩)
  · exact Subtype.ext ht
  · obtain ⟨b, _, _, _, _, hb, he, _, _, _⟩ := hs
    exact (isSuccessor_ne_empty ⟨b, hb, he⟩ rfl).elim
  · exact (hne rfl).elim

private theorem specializationIteration_limit {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r a : ZFSet.{0}} (hr : r ∈ C) (ha : a ∈ C)
    (hne : a ≠ ∅) (hlim : ¬ IsSuccessor a) :
    let aC : C := ⟨a, ha⟩
    let g : C := ⟨stageHistory C r a, stageHistory_mem hC hc hr ha⟩
    specializationIteration C r a = (ZFSet.pair (stageUnion aC g true) (stageUnion aC g false)) := by
  intro aC g
  let s : C := ⟨_, hC.isRudimentaryClosed.pair_mem
    (stageUnion_mem hC aC g true) (stageUnion_mem hC aC g false)⟩
  refine specializationIteration_eq_step hC hc hr ha s (.inr (.inr ⟨hne, hlim, rfl⟩)) ?_
  rintro t (⟨he, _⟩ | hs | ⟨_, _, he⟩)
  · exact (hne he).elim
  · obtain ⟨b, _, _, _, _, hb, he, _, _, _⟩ := hs
    exact (hlim ⟨b, hb, he⟩).elim
  · exact Subtype.ext he

private theorem specializationIteration_succ {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r : ZFSet.{0}} (hr : r ∈ C)
    {b P L U V : C} (hb : b.val.IsOrdinal)
    (hbval : specializationIteration C r b.val = (ZFSet.pair P.val L.val))
    (hstep : NormalizedSpecializationStep C r b P L U V) :
    specializationIteration C r (insert b.val b.val) = (ZFSet.pair U.val V.val) := by
  let hR := hC.isRudimentaryClosed
  let a : C := ⟨_, hR.succ_mem b.property⟩
  let g : C := ⟨stageHistory C r a.val, stageHistory_mem hC hc hr a.property⟩
  have ha := ZFSet.isOrdinal_succ hb
  let s : C := ⟨_, hR.pair_mem U.property V.property⟩
  have hsucc : IsSuccessor a.val := ⟨b, hb, rfl⟩
  have hmem : (ZFSet.pair b.val (ZFSet.pair P.val L.val)) ∈ g.val :=
    (pair_mem_stageHistory_iff ha).mpr ⟨ZFSet.mem_insert _ _, hbval.symm⟩
  refine specializationIteration_eq_step hC hc hr a.property s
    (.inr (.inl ⟨b, P, L, U, V, hb, rfl, hmem, rfl, hstep⟩)) ?_
  rintro t (⟨he, _⟩ | ht | ⟨_, hlim, _⟩)
  · exact (isSuccessor_ne_empty hsucc he).elim
  · obtain ⟨b', P', L', U', V', hb', ha', hm', he, ht⟩ := ht
    have eb : b = b' := Subtype.ext (insert_self_injective ha')
    subst b'
    have ev := ((pair_mem_stageHistory_iff ha).mp hm').2.trans hbval
    obtain ⟨eP, eL⟩ := ZFSet.pair_injective ev
    have eP' : P' = P := Subtype.ext eP
    have eL' : L' = L := Subtype.ext eL
    subst P' L'
    obtain ⟨eU, eV⟩ := ht.unique hC.isTransitiveClass hstep
    subst U' V'
    exact Subtype.ext he
  · exact (hlim hsucc).elim

private theorem stageUnion_iff {C : ZFClass.{0}} (hC : C.IsZFModel)
    (hc : C.Countable) {r a : ZFSet.{0}} (hr : r ∈ C) (ha : a ∈ C)
    (hord : a.IsOrdinal) (left : Bool) (x : ZFSet.{0}) :
    x ∈ stageUnion (⟨a, ha⟩ : C) ⟨stageHistory C r a, stageHistory_mem hC hc hr ha⟩ left ↔
      ∃ b ∈ a, ∃ P L, specializationIteration C r b = (ZFSet.pair P L) ∧ x ∈ if left then P else L := by
  rw [mem_stageUnion]
  constructor
  · rintro ⟨b, P, L, _, hb, hx⟩
    have h := (pair_mem_stageHistory_iff hord).mp hb
    exact ⟨b, h.1, P, L, h.2.symm, hx⟩
  · rintro ⟨b, hb, P, L, he, hx⟩
    have hbC := hC.isTransitiveClass ha hb
    have hp := he ▸ (specializationIteration_mem_and_def hC hc hr).1 b hbC
    exact ⟨⟨b, hbC⟩, ⟨P, pair_left_mem_of_isTransitive hC.isTransitiveClass hp⟩,
      ⟨L, pair_right_mem_of_isTransitive hC.isTransitiveClass hp⟩, hb,
      (pair_mem_stageHistory_iff hord).mpr ⟨hb, he.symm⟩, hx⟩

end OMA.Mo271154.Ground

namespace ZFClass.TwoStepPresentation

universe v

variable {C : ZFClass.{0}} {P L A Q K R S U V a : ZFSet.{0}}
  (hR : TwoStepPresentation C P L ∅ A Q K R S)
  (hi : ForcingImage R S U V (flattenTwoStep a))
  (htop : (∅ : ZFSet.{0}) ∈ A)
  (hposet : ∀ G : Set ZFSet.{0}, C.IsGenericFilter P L ∅ G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅))

include hR hi htop hposet in
private theorem flattened_le_base {p q σ : ZFSet.{0}} (hpσ : (ZFSet.pair p σ) ∈ R) (hq : q ∈ P)
    (hpq : (ZFSet.pair p q) ∈ L) : (ZFSet.pair (appendCoordinate a p σ) q) ∈ V := by
  have hq₀ := hR.mem_top htop hposet hq
  have hrel := (hR.le_iff p σ q ∅).mpr ⟨hpσ, hq₀, hpq, fun G hG hpG =>
    (hposet G hG).2.2.2.2 _ (((hR.mem_iff p σ).mp hpσ).2.2 G hG hpG)⟩
  simpa only [flattenTwoStep_pair, appendCoordinate_empty] using (hi.le_iff _ hpσ _ hq₀).mpr hrel

include hR hi hposet in
private theorem flattened_strengthen {p q σ : ZFSet.{0}} (hq : q ∈ P)
    (hqp : (ZFSet.pair q p) ∈ L) (hpσ : (ZFSet.pair p σ) ∈ R) :
    appendCoordinate a q σ ∈ U ∧ (ZFSet.pair (appendCoordinate a q σ) (appendCoordinate a p σ)) ∈ V := by
  obtain ⟨hqσ, hle⟩ := hR.strengthen hposet hq hqp hpσ
  exact ⟨by simpa only [flattenTwoStep_pair] using hi.map_mem hqσ,
    by simpa only [flattenTwoStep_pair] using (hi.le_iff _ hqσ _ hpσ).mpr hle⟩

include hR hi htop hposet in
private theorem flattened_amalgamate {v p q σ τ : ZFSet.{0}} (hv : v ∈ P)
    (hpσ : (ZFSet.pair p σ) ∈ R) (hqτ : (ZFSet.pair q τ) ∈ R)
    (hvp : (ZFSet.pair v p) ∈ L) (hvq : (ZFSet.pair v q) ∈ L) (hd : σ = ∅ ∨ τ = ∅) :
    ∃ z ∈ U, (ZFSet.pair z (appendCoordinate a p σ)) ∈ V ∧ (ZFSet.pair z (appendCoordinate a q τ)) ∈ V := by
  rcases hd with rfl | rfl
  · obtain ⟨hv', hvq'⟩ := hR.flattened_strengthen hi hposet hv hvq hqτ
    obtain ⟨hvτ, _⟩ := hR.strengthen hposet hv hvq hqτ
    have hp := ((hR.mem_iff _ _).mp hpσ).1
    have h := hR.flattened_le_base hi htop hposet hvτ hp hvp
    exact ⟨_, hv', by simpa only [appendCoordinate_empty] using h, hvq'⟩
  · obtain ⟨hv', hvp'⟩ := hR.flattened_strengthen hi hposet hv hvp hpσ
    obtain ⟨hvσ, _⟩ := hR.strengthen hposet hv hvp hpσ
    have hq := ((hR.mem_iff _ _).mp hqτ).1
    have h := hR.flattened_le_base hi htop hposet hvσ hq hvq
    exact ⟨_, hv', hvp', by simpa only [appendCoordinate_empty] using h⟩

end ZFClass.TwoStepPresentation

namespace OMA.Mo271154.Ground

open ZFClass

private def supportedBelow (a p : ZFSet.{0}) : Prop :=
  (p : Set ZFSet.{0}).Finite ∧ ∀ z ∈ p, ∃ b ∈ a, ∃ σ, σ ≠ ∅ ∧ z = (ZFSet.pair b σ)

private theorem supportedBelow.fresh {a p : ZFSet.{0}} (hp : supportedBelow a p) :
    ∀ σ, (ZFSet.pair a σ) ∉ p := by
  intro σ h
  obtain ⟨b, hb, τ, _, e⟩ := hp.2 _ h
  exact ZFSet.mem_irrefl a ((ZFSet.pair_injective e).1.symm ▸ hb)

private theorem supportedBelow.mono {a b p : ZFSet.{0}} (hp : supportedBelow a p) (hab : a ⊆ b) :
    supportedBelow b p := ⟨hp.1, fun z hz => by
      obtain ⟨c, hc, σ, hs, he⟩ := hp.2 z hz
      exact ⟨c, hab hc, σ, hs, he⟩⟩

private theorem supportedBelow.empty (a : ZFSet.{0}) : supportedBelow a ∅ := by
  simp [supportedBelow]

private theorem supportedBelow.append {a p σ : ZFSet.{0}} (hp : supportedBelow a p) :
    supportedBelow (insert a a) (appendCoordinate a p σ) := by
  classical
  by_cases h : σ = ∅
  · rw [h, appendCoordinate_empty]
    exact hp.mono (fun _ hz => ZFSet.mem_insert_of_mem _ hz)
  · rw [appendCoordinate, if_neg h]
    refine ⟨by simpa only [ZFSet.coe_insert] using hp.1.insert (ZFSet.pair a σ), fun z hz => ?_⟩
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨a, ZFSet.mem_insert _ _, σ, h, rfl⟩
    · obtain ⟨b, hb, τ, hτ, he⟩ := hp.2 z hz
      exact ⟨b, ZFSet.mem_insert_of_mem _ hb, τ, hτ, he⟩

private noncomputable def restrictSupport (a p : ZFSet.{0}) : ZFSet.{0} :=
  p.sep fun z => ∃ b ∈ a, ∃ σ, z = (ZFSet.pair b σ)

private theorem restrictSupport_eq {a p : ZFSet.{0}} (hp : supportedBelow a p) :
    restrictSupport a p = p := by
  ext z
  exact ⟨fun hz => (ZFSet.mem_sep.mp hz).1, fun hz => by
    obtain ⟨b, hb, σ, _, he⟩ := hp.2 z hz
    exact ZFSet.mem_sep.mpr ⟨hz, b, hb, σ, he⟩⟩

private theorem restrictSupport_append {a b p σ : ZFSet.{0}} (hab : a ∉ b) :
    restrictSupport b (appendCoordinate a p σ) = restrictSupport b p := by
  classical
  by_cases h : σ = ∅
  · simp only [h, appendCoordinate_empty]
  · rw [appendCoordinate, if_neg h]
    ext z
    simp only [restrictSupport, ZFSet.mem_sep, ZFSet.mem_insert_iff]
    refine ⟨fun ⟨hz, c, hc, τ, he⟩ => ⟨hz.resolve_left (fun eq => ?_), c, hc, τ, he⟩,
      fun ⟨hz, hs⟩ => ⟨Or.inr hz, hs⟩⟩
    exact hab ((ZFSet.pair_injective (eq.symm.trans he)).1.symm ▸ hc)

private theorem restrictSupport_append_self {a p σ : ZFSet.{0}} (hp : supportedBelow a p) :
    restrictSupport a (appendCoordinate a p σ) = p :=
  (restrictSupport_append (ZFSet.mem_irrefl a)).trans (restrictSupport_eq hp)

private noncomputable def stageCarrier {C : ZFClass.{0}} (r a : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ P L, specializationIteration C r a = (ZFSet.pair P L) then Classical.choose h else ∅

private noncomputable def stageOrder {C : ZFClass.{0}} (r a : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ P L, specializationIteration C r a = (ZFSet.pair P L) then
    Classical.choose (Classical.choose_spec h) else ∅

private theorem stage_decode {C : ZFClass.{0}} {r a P L : ZFSet.{0}}
    (h : specializationIteration C r a = (ZFSet.pair P L)) :
    stageCarrier (C := C) r a = P ∧ stageOrder (C := C) r a = L := by
  classical
  let hx : ∃ P L, specializationIteration C r a = (ZFSet.pair P L) := ⟨P, L, h⟩
  rw [stageCarrier, stageOrder, dif_pos hx, dif_pos hx]
  exact ZFSet.pair_injective ((Classical.choose_spec (Classical.choose_spec hx)).symm.trans h)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass
open OMA.S_mo_271154

private theorem isZFForcingPoset_trivial :
    ZFSet.IsZFForcingPoset ({∅} : ZFSet.{0}) {(ZFSet.pair ∅ ∅)} ∅ := by
  refine ⟨ZFSet.mem_singleton.mpr rfl, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [ZFSet.mem_singleton.mp hz]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩
  · intro p hp
    simp only [ZFSet.mem_singleton.mp hp, ZFSet.mem_singleton]
  · intro p hp q hq r hr _ _
    simp only [ZFSet.mem_singleton.mp hp, ZFSet.mem_singleton.mp hr, ZFSet.mem_singleton]
  · intro p hp
    simp only [ZFSet.mem_singleton.mp hp, ZFSet.mem_singleton]

private theorem hasCodedCCC_trivial {C : ZFClass.{0}} (hC : C.IsZFModel) :
    HasCodedCCC C {∅} {(ZFSet.pair ∅ ∅)} := by
  intro A hA hsub _
  have hfin : (A : Set ZFSet.{0}).Finite := (Set.finite_singleton ∅).subset fun p hp =>
    Set.mem_singleton_iff.mpr (ZFSet.mem_singleton.mp (hsub hp))
  apply (hC.isModelCountable_of_finite hA ?_).2
  have h : Cardinal.mk (↥A) < Cardinal.aleph0 := Cardinal.mk_lt_aleph0_iff.mpr hfin.to_subtype
  rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt] at h

private theorem restrictSupport_mono_eq {a b p : ZFSet.{0}} (hab : a ⊆ b) :
    restrictSupport a (restrictSupport b p) = restrictSupport a p := by
  ext z
  simp only [restrictSupport, ZFSet.mem_sep]
  refine ⟨fun ⟨⟨hz, _⟩, h⟩ => ⟨hz, h⟩, fun ⟨hz, h⟩ => ⟨⟨hz, ?_⟩, h⟩⟩
  obtain ⟨c, hc, σ, he⟩ := h
  exact ⟨c, hab hc, σ, he⟩

private def DisjointAbove (b p q : ZFSet.{0}) : Prop :=
  ∀ c σ τ, (ZFSet.pair c σ) ∈ p → (ZFSet.pair c τ) ∈ q → c ∈ b

private theorem DisjointAbove.mono {a b p q : ZFSet.{0}} (h : DisjointAbove a p q) (hab : a ⊆ b) :
    DisjointAbove b p q := fun c σ τ hp hq => hab (h c σ τ hp hq)

private structure IterationInitial (P L : ZFSet.{0} → ZFSet.{0}) (a b : ZFSet.{0}) : Prop where
  carrier : P a ⊆ P b
  order : L a ⊆ L b
  restrict_mem : ∀ p ∈ P b, restrictSupport a p ∈ P a
  restrict_le : ∀ p q, (ZFSet.pair p q) ∈ L b → (ZFSet.pair (restrictSupport a p) (restrictSupport a q)) ∈ L a
  below : ∀ p ∈ P b, (ZFSet.pair p (restrictSupport a p)) ∈ L b
  strengthen : ∀ p ∈ P b, ∀ q ∈ P a, (ZFSet.pair q (restrictSupport a p)) ∈ L a →
    ∃ v ∈ P b, restrictSupport a v = q ∧ (ZFSet.pair v p) ∈ L b
  amalgamate : ∀ p ∈ P b, ∀ q ∈ P b, DisjointAbove a p q →
    ∀ v ∈ P a, (ZFSet.pair v (restrictSupport a p)) ∈ L a → (ZFSet.pair v (restrictSupport a q)) ∈ L a →
      ∃ z ∈ P b, (ZFSet.pair z p) ∈ L b ∧ (ZFSet.pair z q) ∈ L b

private theorem IterationInitial.refl {P L : ZFSet.{0} → ZFSet.{0}} {a : ZFSet.{0}}
    (hpos : ZFSet.IsZFForcingPoset (P a) (L a) ∅) (hs : ∀ p ∈ P a, supportedBelow a p) :
    IterationInitial P L a a := by
  have he (p : ZFSet.{0}) (hp : p ∈ P a) := restrictSupport_eq (hs p hp)
  refine ⟨le_rfl, le_rfl, fun p hp => (he p hp).symm ▸ hp, ?_, ?_, ?_, ?_⟩
  · intro p q hl
    obtain ⟨hp, hq⟩ := ZFSet.pair_mem_prod.mp (hpos.2.1 hl)
    rwa [he p hp, he q hq]
  · intro p hp
    rw [he p hp]
    exact hpos.2.2.1 p hp
  · intro p hp q hq hle
    exact ⟨q, hq, he q hq, by simpa only [he p hp] using hle⟩
  · intro p hp q hq _ v hv hvp hvq
    exact ⟨v, hv, by simpa only [he p hp] using hvp, by simpa only [he q hq] using hvq⟩

private theorem IterationInitial.trans {P L : ZFSet.{0} → ZFSet.{0}} {a b c : ZFSet.{0}}
    (hab : a ⊆ b) (h₁ : IterationInitial P L a b) (h₂ : IterationInitial P L b c)
    (hpos : ZFSet.IsZFForcingPoset (P c) (L c) ∅) :
    IterationInitial P L a c := by
  have he (p : ZFSet.{0}) := restrictSupport_mono_eq (p := p) hab
  refine ⟨h₁.carrier.trans h₂.carrier, h₁.order.trans h₂.order, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [he] using h₁.restrict_mem _ (h₂.restrict_mem p hp)
  · intro p q hpq
    simpa only [he] using h₁.restrict_le _ _ (h₂.restrict_le p q hpq)
  · intro p hp
    have hb := h₂.restrict_mem p hp
    have ha := h₁.restrict_mem _ hb
    have hba := h₂.order (h₁.below _ hb)
    rw [he] at ha hba
    exact hpos.2.2.2.1 _ hp _ (h₂.carrier hb) _ (h₂.carrier (h₁.carrier ha)) (h₂.below p hp) hba
  · intro p hp q hq hpq
    have hpb := h₂.restrict_mem p hp
    obtain ⟨v, hv, e, hle⟩ := h₁.strengthen _ hpb q hq (by simpa only [he] using hpq)
    obtain ⟨z, hz, ez, hzp⟩ := h₂.strengthen p hp v hv hle
    exact ⟨z, hz, (he z).symm.trans (congrArg (restrictSupport a) ez |>.trans e), hzp⟩
  · intro p hp q hq hd v hv hvp hvq
    have hp' := h₂.restrict_mem p hp
    have hq' := h₂.restrict_mem q hq
    have hd' : DisjointAbove a (restrictSupport b p) (restrictSupport b q) :=
      fun x σ τ hp hq => hd x σ τ (ZFSet.sep_subset hp) (ZFSet.sep_subset hq)
    obtain ⟨u, hu, hup, huq⟩ := h₁.amalgamate _ hp' _ hq' hd' _ hv
      (by simpa only [he] using hvp) (by simpa only [he] using hvq)
    exact h₂.amalgamate p hp q hq (hd.mono hab) u hu hup huq

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass

private theorem IterationInitial.of_flattened
    {C : ZFClass.{0}} {P L : ZFSet.{0} → ZFSet.{0}} {a A Q K R S : ZFSet.{0}}
    (hR : TwoStepPresentation C (P a) (L a) ∅ A Q K R S)
    (hi : ForcingImage R S (P (insert a a)) (L (insert a a)) (flattenTwoStep a))
    (hP : ZFSet.IsZFForcingPoset (P a) (L a) ∅)
    (hs : ∀ p ∈ P a, supportedBelow a p)
    (htop : (∅ : ZFSet.{0}) ∈ A)
    (hpos : ∀ G : Set ZFSet.{0}, C.IsGenericFilter (P a) (L a) ∅ G →
      ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅)) :
    IterationInitial P L a (insert a a) := by
  let Read (x p σ : ZFSet.{0}) := x = appendCoordinate a p σ ∧ (ZFSet.pair p σ) ∈ R
  have hread (x : ZFSet.{0}) (hx : x ∈ P (insert a a)) : ∃ p ∈ P a, ∃ σ, Read x p σ := by
    obtain ⟨z, hz, rfl⟩ := (hi.mem_iff x).mp hx
    obtain ⟨p, hp, σ, _, rfl⟩ := ZFSet.mem_prod.mp (hR.carrier_subset hz)
    exact ⟨p, hp, σ, flattenTwoStep_pair _ _ _, hz⟩
  have he (p : ZFSet.{0}) (hp : p ∈ P a) (σ : ZFSet.{0}) :
      restrictSupport a (appendCoordinate a p σ) = p := restrictSupport_append_self (hs p hp)
  refine ⟨hR.flattened_subset hi htop hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hP.2.1 hz)
    exact (hR.flattened_le_iff hi htop hpos hp hq).mpr hz
  · intro p hp
    obtain ⟨q, hq, σ, rfl, _⟩ := hread p hp
    exact (he q hq σ).symm ▸ hq
  · intro p q hpq
    obtain ⟨hp, hq⟩ := ZFSet.pair_mem_prod.mp (hi.order_subset hpq)
    obtain ⟨x, hx, σ, rfl, hxσ⟩ := hread p hp
    obtain ⟨y, hy, τ, rfl, hyτ⟩ := hread q hq
    rw [he x hx σ, he y hy τ]
    have h := (hi.le_iff _ hxσ _ hyτ).mp (by simpa only [flattenTwoStep_pair] using hpq)
    exact ((hR.le_iff x σ y τ).mp h).2.2.1
  · intro p hp
    obtain ⟨x, hx, σ, rfl, hxσ⟩ := hread p hp
    rw [he x hx σ]
    exact hR.flattened_le_base hi htop hpos hxσ hx (hP.2.2.1 x hx)
  · intro p hp q hq hpq
    obtain ⟨x, hx, σ, rfl, hxσ⟩ := hread p hp
    rw [he x hx σ] at hpq
    obtain ⟨hv, hvp⟩ := hR.flattened_strengthen hi hpos hq hpq hxσ
    exact ⟨_, hv, he q hq σ, hvp⟩
  · intro p hp q hq hd v hv hvp hvq
    obtain ⟨x, hx, σ, rfl, hxσ⟩ := hread p hp
    obtain ⟨y, hy, τ, rfl, hyτ⟩ := hread q hq
    rw [he x hx σ] at hvp
    rw [he y hy τ] at hvq
    have hst : σ = ∅ ∨ τ = ∅ := by
      classical
      by_cases hσ : σ = ∅
      · exact .inl hσ
      · refine .inr (by_contra fun hτ => ZFSet.mem_irrefl a (hd a σ τ ?_ ?_))
        · rw [appendCoordinate, if_neg hσ]
          exact ZFSet.mem_insert _ _
        · rw [appendCoordinate, if_neg hτ]
          exact ZFSet.mem_insert _ _
    exact hR.flattened_amalgamate hi htop hpos hv hxσ hyτ hvp hvq hst

private theorem IterationInitial.projection {P L : ZFSet.{0} → ZFSet.{0}} {a b : ZFSet.{0}}
    (h : IterationInitial P L a b)
    (hs : ∀ p ∈ P a, supportedBelow a p) :
    (∀ p ∈ P a, ∀ q ∈ P a, (ZFSet.pair p q) ∈ L a ↔ (ZFSet.pair p q) ∈ L b) ∧
    ∀ c ∈ P b, ∃ p ∈ P a, (ZFSet.pair c p) ∈ L b ∧
      (∀ q ∈ P a, (ZFSet.pair c q) ∈ L b → (ZFSet.pair p q) ∈ L a) ∧
      ∀ q ∈ P a, (ZFSet.pair q p) ∈ L a → ∃ d ∈ P b, (ZFSet.pair d c) ∈ L b ∧ (ZFSet.pair d q) ∈ L b := by
  refine ⟨fun p hp q hq => ⟨fun hle => h.order hle, fun hle => by
    simpa only [restrictSupport_eq (hs p hp), restrictSupport_eq (hs q hq)] using h.restrict_le p q hle⟩, ?_⟩
  intro c hc
  refine ⟨_, h.restrict_mem c hc, h.below c hc, ?_, ?_⟩
  · intro q hq hle
    simpa only [restrictSupport_eq (hs q hq)] using h.restrict_le c q hle
  · intro q hq hle
    obtain ⟨d, hd, he, hdc⟩ := h.strengthen c hc q hq hle
    exact ⟨d, hd, hdc, he ▸ h.below d hd⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open ZFClass
open OMA.S_mo_271154

private theorem isZFForcingPoset_of_stageUnion
    {P L : ZFSet.{0} → ZFSet.{0}} {a : ZFSet.{0}} (ha : a.IsOrdinal)
    (hne : a ≠ ∅) (hP : ∀ x, x ∈ P a ↔ ∃ b ∈ a, x ∈ P b)
    (hL : ∀ z, z ∈ L a ↔ ∃ b ∈ a, z ∈ L b)
    (hpos : ∀ b ∈ a, ZFSet.IsZFForcingPoset (P b) (L b) ∅)
    (hini : ∀ b ∈ a, ∀ c ∈ a, b ∈ c → IterationInitial P L b c) :
    ZFSet.IsZFForcingPoset (P a) (L a) ∅ := by
  have htop : ∃ b ∈ a, (∅ : ZFSet.{0}) ∈ P b := by
    have hnon : ∃ b, b ∈ a := by
      by_contra! h
      exact hne (ZFSet.ext fun b => ⟨fun hb => (h b hb).elim, fun hb => (ZFSet.notMem_empty b hb).elim⟩)
    obtain ⟨b, hb⟩ := hnon
    exact ⟨b, hb, (hpos b hb).1⟩
  refine ⟨(hP _).mpr htop, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, hb, hz⟩ := (hL z).mp hz
    obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp ((hpos b hb).2.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨(hP _).mpr ⟨b, hb, hp⟩, (hP _).mpr ⟨b, hb, hq⟩⟩
  · intro p hp
    obtain ⟨b, hb, hp⟩ := (hP p).mp hp
    exact (hL _).mpr ⟨b, hb, (hpos b hb).2.2.1 p hp⟩
  · intro p hp q hq r hr hpq hqr
    obtain ⟨b, hb, hpq⟩ := (hL _).mp hpq
    obtain ⟨c, hc, hqr⟩ := (hL _).mp hqr
    have hjoin : ∃ d ∈ a, (ZFSet.pair p q) ∈ L d ∧ (ZFSet.pair q r) ∈ L d := by
      rcases (ha.mem hb).mem_trichotomous (ha.mem hc) with hbc | rfl | hcb
      · exact ⟨c, hc, (hini b hb c hc hbc).order hpq, hqr⟩
      · exact ⟨b, hb, hpq, hqr⟩
      · exact ⟨b, hb, hpq, (hini c hc b hb hcb).order hqr⟩
    obtain ⟨d, hd, hpq, hqr⟩ := hjoin
    have h := hpos d hd
    obtain ⟨hp, hq⟩ := ZFSet.pair_mem_prod.mp (h.2.1 hpq)
    have hr := (ZFSet.pair_mem_prod.mp (h.2.1 hqr)).2
    exact (hL _).mpr ⟨d, hd, h.2.2.2.1 p hp q hq r hr hpq hqr⟩
  · intro p hp
    obtain ⟨b, hb, hp⟩ := (hP p).mp hp
    exact (hL _).mpr ⟨b, hb, (hpos b hb).2.2.2.2 p hp⟩

private theorem IterationInitial.of_stageUnion
    {P L : ZFSet.{0} → ZFSet.{0}} {a b : ZFSet.{0}} (ha : a.IsOrdinal) (hb : b ∈ a)
    (hP : ∀ x, x ∈ P a ↔ ∃ d ∈ a, x ∈ P d)
    (hL : ∀ z, z ∈ L a ↔ ∃ d ∈ a, z ∈ L d)
    (hpos : ∀ d ∈ a, ZFSet.IsZFForcingPoset (P d) (L d) ∅)
    (hsupp : ∀ d ∈ a, ∀ p ∈ P d, supportedBelow d p)
    (hini : ∀ d ∈ a, ∀ e ∈ a, d ∈ e → IterationInitial P L d e) :
    IterationInitial P L b a := by
  have stageJoin {p q : ZFSet.{0}} (hp : p ∈ P a) (hq : q ∈ P a) :
      ∃ d ∈ a, (b = d ∨ b ∈ d) ∧ p ∈ P d ∧ q ∈ P d := by
    obtain ⟨d, hd, hp⟩ := (hP p).mp hp
    obtain ⟨e, he, hq⟩ := (hP q).mp hq
    have hjoin : ∃ f ∈ a, p ∈ P f ∧ q ∈ P f := by
      rcases (ha.mem hd).mem_trichotomous (ha.mem he) with hde | rfl | hed
      · exact ⟨e, he, (hini d hd e he hde).carrier hp, hq⟩
      · exact ⟨d, hd, hp, hq⟩
      · exact ⟨d, hd, hp, (hini e he d hd hed).carrier hq⟩
    obtain ⟨f, hf, hp, hq⟩ := hjoin
    rcases (ha.mem hb).mem_trichotomous (ha.mem hf) with hbf | rfl | hfb
    · exact ⟨f, hf, Or.inr hbf, hp, hq⟩
    · exact ⟨b, hb, Or.inl rfl, hp, hq⟩
    · exact ⟨b, hb, Or.inl rfl, (hini f hf b hb hfb).carrier hp, (hini f hf b hb hfb).carrier hq⟩
  have step (d : ZFSet.{0}) (hd : d ∈ a) (hbd : b = d ∨ b ∈ d) : IterationInitial P L b d := by
    rcases hbd with rfl | h
    · exact IterationInitial.refl (hpos b hb) (hsupp b hb)
    · exact hini b hb d hd h
  have hPa : ∀ p ∈ P b, p ∈ P a := fun p hp => (hP p).mpr ⟨b, hb, hp⟩
  have hLa : ∀ z ∈ L b, z ∈ L a := fun z hz => (hL z).mpr ⟨b, hb, hz⟩
  refine ⟨fun _ => hPa _, fun _ => hLa _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨d, hd, hbd, hp, _⟩ := stageJoin hp hp
    exact (step d hd hbd).restrict_mem p hp
  · intro p q hl
    obtain ⟨d, hd, hl⟩ := (hL _).mp hl
    rcases (ha.mem hb).mem_trichotomous (ha.mem hd) with hbd | rfl | hdb
    · exact (hini b hb d hd hbd).restrict_le p q hl
    · exact (IterationInitial.refl (hpos b hb) (hsupp b hb)).restrict_le p q hl
    · exact (IterationInitial.refl (hpos b hb) (hsupp b hb)).restrict_le p q ((hini d hd b hb hdb).order hl)
  · intro p hp
    obtain ⟨d, hd, hbd, hp, _⟩ := stageJoin hp hp
    exact (hL _).mpr ⟨d, hd, (step d hd hbd).below p hp⟩
  · intro p hp q hq hpq
    obtain ⟨d, hd, hbd, hp, _⟩ := stageJoin hp hp
    obtain ⟨v, hv, he, hle⟩ := (step d hd hbd).strengthen p hp q hq hpq
    exact ⟨v, (hP _).mpr ⟨d, hd, hv⟩, he, (hL _).mpr ⟨d, hd, hle⟩⟩
  · intro p hp q hq hdis u hu hup huq
    obtain ⟨d, hd, hbd, hp, hq⟩ := stageJoin hp hq
    obtain ⟨v, hv, hvp, hvq⟩ := (step d hd hbd).amalgamate p hp q hq hdis u hu hup huq
    exact ⟨v, (hP _).mpr ⟨d, hd, hv⟩, (hL _).mpr ⟨d, hd, hvp⟩, (hL _).mpr ⟨d, hd, hvq⟩⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass
open scoped Cardinal

private noncomputable def conditionSupport (p : ZFSet.{0}) : ZFSet.{0} :=
  p.sUnion.sUnion.sep fun x => ∃ σ, (ZFSet.pair x σ) ∈ p

private theorem mem_conditionSupport {p x : ZFSet.{0}} :
    x ∈ conditionSupport p ↔ ∃ σ, (ZFSet.pair x σ) ∈ p :=
  ⟨fun h => (ZFSet.mem_sep.mp h).2, fun ⟨σ, h⟩ =>
    ZFSet.mem_sep.mpr ⟨ZFSet.left_mem_sUnion_sUnion h, σ, h⟩⟩

private theorem conditionSupport_mem {C : ZFClass.{0}} (hC : C.IsZFModel)
    {p : ZFSet.{0}} (hp : p ∈ C) : conditionSupport p ∈ C := by
  let ht := hC.isTransitiveClass
  let hr := hC.isRudimentaryClosed
  have hd : IsDef C 1 (fun xs => ∃ σ, (ZFSet.pair ((xs 0).val) σ) ∈ p) := by
    refine (IsDef.ex (isDef_pairMem_const hC ⟨p, hp⟩ 1 0)).congr fun xs => ?_
    exact ⟨fun ⟨σ, h⟩ => ⟨⟨σ, pair_right_mem_of_isTransitive ht (ht hp h)⟩, h⟩,
      fun ⟨σ, h⟩ => ⟨σ, h⟩⟩
  exact hd.sep_mem ht hC.satisfiesComprehension (hr.sUnion_mem (hr.sUnion_mem hp))

private theorem isDef_conditionSupport {C : ZFClass.{0}} (hC : C.IsZFModel) :
    IsDef C 2 (fun xs => (xs 1).val = conditionSupport (xs 0).val) := by
  let ht := hC.isTransitiveClass
  refine (ht.isDef_eq_of_mem_iff (fun xs => conditionSupport_mem hC (xs 0).property)
    (Q := fun xs z => ∃ σ, (ZFSet.pair z σ) ∈ (xs 0).val) ?_
    (fun _ _ => mem_conditionSupport)).relabel ![1, 0]
  refine (IsDef.ex ((zfDef_pairMem.toIsDef hC).relabel ![1, 0, 2])).congr fun xs => ?_
  exact ⟨fun ⟨σ, h⟩ => ⟨⟨σ, pair_right_mem_of_isTransitive ht (ht (xs 1).property h)⟩, h⟩,
    fun ⟨σ, h⟩ => ⟨σ, h⟩⟩

private theorem supportedBelow.support_finite {a p : ZFSet.{0}} (hp : supportedBelow a p) :
    (conditionSupport p : Set ZFSet.{0}).Finite := by
  classical
  let f (z : p) := Classical.choose (hp.2 z.val z.property)
  have := hp.1.to_subtype
  refine (Set.finite_range f).subset ?_
  intro x hx
  obtain ⟨σ, hσ⟩ := mem_conditionSupport.mp hx
  let z : p := ⟨_, hσ⟩
  obtain ⟨_, τ, _, he⟩ := Classical.choose_spec (hp.2 z.val z.property)
  exact ⟨z, (ZFSet.pair_injective he).1.symm⟩

private theorem supportedBelow.support_subset {a p : ZFSet.{0}} (hp : supportedBelow a p) :
    conditionSupport p ⊆ a := by
  intro x hx
  obtain ⟨σ, hσ⟩ := mem_conditionSupport.mp hx
  obtain ⟨b, hb, τ, _, he⟩ := hp.2 _ hσ
  exact (ZFSet.pair_injective he).1.symm ▸ hb

private theorem supportedBelow.of_support {a b p : ZFSet.{0}} (hp : supportedBelow a p)
    (hb : conditionSupport p ⊆ b) : supportedBelow b p := by
  refine ⟨hp.1, fun z hz => ?_⟩
  obtain ⟨c, _, σ, hσ, rfl⟩ := hp.2 z hz
  exact ⟨c, hb (mem_conditionSupport.mpr ⟨σ, hz⟩), σ, hσ, rfl⟩

private theorem finite_bounded_in_limit {a s : ZFSet.{0}} (ha : a.IsOrdinal)
    (hne : a ≠ ∅) (hlim : ¬ IsSuccessor a) (hs : (s : Set ZFSet.{0}).Finite)
    (hsa : s ⊆ a) : ∃ b ∈ a, s ⊆ b := by
  classical
  have hnon : ∃ b, b ∈ a := by
    by_contra! h
    exact hne (ZFSet.ext fun b => ⟨fun hb => (h b hb).elim, fun hb => (ZFSet.notMem_empty b hb).elim⟩)
  have hsucc (b : ZFSet.{0}) (hb : b ∈ a) : insert b b ∈ a := by
    rcases (ZFSet.isOrdinal_succ (ha.mem hb)).mem_trichotomous ha with hs | he | hs
    · exact hs
    · exact (hlim ⟨b, ha.mem hb, he.symm⟩).elim
    · rcases ZFSet.mem_insert_iff.mp hs with e | hs
      · exact (ZFSet.mem_irrefl a (e ▸ hb)).elim
      · exact (ZFSet.mem_irrefl a (ha.isTransitive.mem_trans hs hb)).elim
  have hb (F : Finset ZFSet.{0}) (hF : ∀ x ∈ F, x ∈ a) :
      ∃ b ∈ a, ∀ x ∈ F, x ∈ b := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨b, hb⟩ := hnon
      exact ⟨b, hb, by simp⟩
    | @insert x F hx ih =>
      have hxa := hF x (Finset.mem_insert_self _ _)
      obtain ⟨b, hb, hFb⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
      rcases (ha.mem hxa).mem_trichotomous (ha.mem hb) with hxb | rfl | hbx
      · exact ⟨b, hb, fun y hy => (Finset.mem_insert.mp hy).elim (fun h => h ▸ hxb) (hFb y)⟩
      · exact ⟨insert x x, hsucc x hxa, fun y hy => (Finset.mem_insert.mp hy).elim
          (fun h => h ▸ ZFSet.mem_insert _ _) (fun h => ZFSet.mem_insert_of_mem _ (hFb y h))⟩
      · exact ⟨insert x x, hsucc x hxa, fun y hy => (Finset.mem_insert.mp hy).elim
          (fun h => h ▸ ZFSet.mem_insert _ _) (fun h => ZFSet.mem_insert_of_mem _
            ((ha.mem hxa).isTransitive.mem_trans (hFb y h) hbx))⟩
  obtain ⟨b, hb, hFb⟩ := hb hs.toFinset (fun x hx => hsa (hs.mem_toFinset.mp hx))
  exact ⟨b, hb, fun x hx => hFb x (hs.mem_toFinset.mpr hx)⟩

private theorem restrictSupport_mem_model {C : ZFClass.{0}} (hC : C.IsZFModel)
    {b p : ZFSet.{0}} (hb : b ∈ C) (hp : p ∈ C) : restrictSupport b p ∈ C := by
  let ht := hC.isTransitiveClass
  have hd : IsDef C 1 (fun xs => ∃ c ∈ b, ∃ σ, (xs 0).val = (ZFSet.pair c σ)) := by
    refine (IsDef.ex (IsDef.ex ((IsDef.of_mem_const 1 ⟨b, hb⟩).and
      ((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2])))).congr fun xs => ?_
    exact ⟨fun ⟨c, hc, σ, he⟩ =>
      ⟨⟨c, ht hb hc⟩, ⟨σ, pair_right_mem_of_isTransitive ht (he ▸ (xs 0).property)⟩, hc, he⟩,
      fun ⟨c, σ, hc, he⟩ => ⟨c, hc, σ, he⟩⟩
  exact hd.sep_mem ht hC.satisfiesComprehension hp

private theorem isDef_restrictSupport {C : ZFClass.{0}} (hC : C.IsZFModel)
    {b : ZFSet.{0}} (hb : b ∈ C) :
    IsDef C 2 (fun xs => (xs 1).val = restrictSupport b (xs 0).val) := by
  let ht := hC.isTransitiveClass
  refine (ht.isDef_eq_of_mem_iff (fun xs => restrictSupport_mem_model hC hb (xs 0).property)
    (Q := fun xs z => z ∈ (xs 0).val ∧ ∃ c ∈ b, ∃ σ, z = (ZFSet.pair c σ)) ?_
    (fun _ _ => ZFSet.mem_sep)).relabel ![1, 0]
  refine ((IsDef.of_mem 0 1).and (IsDef.ex (IsDef.ex ((IsDef.of_mem_const 1 ⟨b, hb⟩).and
    ((zfDef_isPair.toIsDef hC).relabel ![1, 0, 2]))))).congr fun xs => ?_
  exact and_congr_right fun _ => ⟨fun ⟨c, hc, σ, he⟩ =>
      ⟨⟨c, ht hb hc⟩, ⟨σ, pair_right_mem_of_isTransitive ht (he ▸ (xs 0).property)⟩, hc, he⟩,
    fun ⟨c, σ, hc, he⟩ => ⟨c, hc, σ, he⟩⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass
open scoped Cardinal

private theorem TransitiveRepresentation.stageUnion_hasCodedCCC
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ π ∈ Set.range j.toSet, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {P L : ZFSet.{0} → ZFSet.{0}} {a : ZFSet.{0}}
    (ha : a.IsOrdinal) (hne : a ≠ ∅) (hlim : ¬ IsSuccessor a)
    (hcode : ∀ b ∈ a, b ∈ Set.range j.toSet ∧ P b ∈ Set.range j.toSet ∧ L b ∈ Set.range j.toSet)
    (hpos : ∀ b ∈ a, ZFSet.IsZFForcingPoset (P b) (L b) ∅)
    (hini : ∀ b ∈ a, IterationInitial P L b a)
    (hsupp : ∀ p ∈ P a, supportedBelow a p)
    (hccc : ∀ b ∈ a, HasCodedCCC (Set.range j.toSet) (P b) (L b)) :
    HasCodedCCC (Set.range j.toSet) (P a) (L a) := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  let hC := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  let ht := hF.isTransitiveClass
  intro A hA hAP hanti
  by_contra hcnt
  have hAl : ¬ C.IsModelCountable A := fun h => hcnt h.2
  let hd := isDef_conditionSupport hF
  obtain ⟨X, hX, hx⟩ := hF.exists_image_of_isDef hA
    (fun p hp => conditionSupport_mem hF (ht hA hp)) hd
  have hfinite (s : ZFSet.{0}) (hs : s ∈ X) : (s : Set ZFSet.{0}).Finite ∧ s ⊆ a := by
    obtain ⟨p, hp, rfl⟩ := (hx s).mp hs
    exact ⟨(hsupp p (hAP hp)).support_finite, (hsupp p (hAP hp)).support_subset⟩
  have hXl : ¬ C.IsModelCountable X := by
    intro hXs
    have hUnion := j.modelCountable_sep_exists hZ hw hπ hXs hA
      (R := fun s p => s = conditionSupport p) (hd.relabel ![1, 0]) (by
        intro s hs
        let B := A.sep (fun p => s = conditionSupport p)
        have hB : B ∈ C := hF.sep_fiber_mem hA (R := fun s p => s = conditionSupport p) (hd.relabel ![1, 0]) (ht hX hs)
        obtain ⟨b, hb, hsb⟩ := finite_bounded_in_limit ha hne hlim (hfinite s hs).1 (hfinite s hs).2
        have hsub : B ⊆ P b := by
          intro p hp
          obtain ⟨hpA, he⟩ := ZFSet.mem_sep.mp hp
          have hps := (hsupp p (hAP hpA)).of_support (he ▸ hsb)
          exact restrictSupport_eq hps ▸ (hini b hb).restrict_mem p (hAP hpA)
        exact ⟨hB, hccc b hb B hB hsub (fun p hp q hq hne hc => by
          obtain ⟨v, hv, hpv, hqv⟩ := hc
          exact hanti p (ZFSet.sep_subset hp) q (ZFSet.sep_subset hq) hne
            ⟨v, (hini b hb).carrier hv, (hini b hb).order hpv, (hini b hb).order hqv⟩)⟩)
    have hEq : A.sep (fun p => ∃ s ∈ X, s = conditionSupport p) = A := by
      ext p
      exact ⟨fun hp => ZFSet.sep_subset hp, fun hp => ZFSet.mem_sep.mpr ⟨hp, _, (hx _).mpr ⟨p, hp, rfl⟩, rfl⟩⟩
    exact hAl (hEq ▸ hUnion)
  obtain ⟨n, U, hU, hUX, hUl, hsize⟩ := j.exists_modelUncountable_const_card hZ hw hπ hX hXl (by
    intro s hs
    have h : Cardinal.mk (↥s) < ℵ₀ := Cardinal.mk_lt_aleph0_iff.mpr (hfinite s hs).1.to_subtype
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt] at h)
  obtain ⟨root, hroot, V, hV, hVU, hVl, hrV, hExtra⟩ :=
    j.exists_modelUncountable_root hZ hU hUl (fun s hs => (hsize s hs).le)
  have hVX := hVU.trans hUX
  have hnon : ∃ s₀, s₀ ∈ V := by
    by_contra! h
    have he : V = ∅ := ZFSet.ext fun z => ⟨fun hz => (h z hz).elim, fun hz => (ZFSet.notMem_empty z hz).elim⟩
    exact hVl ⟨hV, ∅, hF.isRudimentaryClosed.empty_mem, he.symm ▸ ZFSet.isZFInjection_empty _⟩
  obtain ⟨s₀, hs₀⟩ := hnon
  obtain ⟨b, hb, hrb⟩ := finite_bounded_in_limit ha hne hlim
    ((hfinite s₀ (hVX hs₀)).1.subset (fun _ hz => hrV s₀ hs₀ hz))
    ((hrV s₀ hs₀).trans (hfinite s₀ (hVX hs₀)).2)
  obtain ⟨hbC, hPb, hLb⟩ := hcode b hb
  let hdRes := isDef_restrictSupport hF hbC
  let A' := A.sep fun p => conditionSupport p ∈ V
  have hA' : A' ∈ C := by
    have hdef : IsDef C 1 (fun xs => conditionSupport (xs 0).val ∈ V) := by
      refine (IsDef.ex ((IsDef.of_mem_const 0 ⟨V, hV⟩).and (hd.relabel ![1, 0]))).congr fun xs => ?_
      exact ⟨fun h => ⟨⟨_, ht hV h⟩, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
    exact hdef.sep_mem ht hF.satisfiesComprehension hA
  obtain ⟨Y, hY, hy⟩ := hF.exists_image_of_isDef hA'
    (fun p hp => restrictSupport_mem_model hF hbC (ht hA' hp)) hdRes
  have hYP : Y ⊆ P b := by
    intro y hy'
    obtain ⟨p, hp, rfl⟩ := (hy y).mp hy'
    exact (hini b hb).restrict_mem p (hAP (ZFSet.sep_subset hp))
  obtain ⟨D, hD, hDY, hAnti, hMax⟩ := hC.exists_maximal_antichain (hpos b hb) hPb hLb hY hYP
  have hDcnt : C.IsModelCountable D := ⟨hD, hccc b hb D hD (hDY.trans hYP) hAnti⟩
  let Compatible (d t : ZFSet.{0}) := ∃ z ∈ P b, (ZFSet.pair z t) ∈ L b ∧ (ZFSet.pair z d) ∈ L b
  let R (d s : ZFSet.{0}) := ∃ p ∈ A', s = conditionSupport p ∧ Compatible d (restrictSupport b p)
  have hdR : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) := by
    let hcomp := isDef_common_extension hF hPb hLb
    have hcond : IsDef C 3 (fun xs => Compatible (xs 1).val (restrictSupport b (xs 0).val)) := by
      refine (IsDef.ex ((hdRes.relabel ![1, 0]).and (hcomp.relabel ![0, 2]))).congr fun xs => ?_
      exact ⟨fun h => ⟨⟨_, restrictSupport_mem_model hF hbC (xs 0).property⟩, rfl, h⟩,
        fun ⟨_, e, h⟩ => e ▸ h⟩
    exact (IsDef.ex_mem (n := 2) ht ⟨A', hA'⟩
      (P := fun p xs => (xs 1).val = conditionSupport p ∧ Compatible (xs 0).val (restrictSupport b p))
      ((hd.relabel ![0, 2]).and hcond)).congr (fun _ => Iff.rfl)
  have hcover : V.sep (fun s => ∃ d ∈ D, R d s) = V := by
    ext s
    exact ⟨fun hs => ZFSet.sep_subset hs, fun hs => by
      obtain ⟨p, hpA, he⟩ := (hx s).mp (hVX hs)
      have hp : p ∈ A' := ZFSet.mem_sep.mpr ⟨hpA, he ▸ hs⟩
      obtain ⟨d, hdD, z, hz, hzp, hzd⟩ := hMax _ ((hy _).mpr ⟨p, hp, rfl⟩)
      exact ZFSet.mem_sep.mpr ⟨hs, d, hdD, p, hp, he, z, hz, hzp, hzd⟩⟩
  obtain ⟨d, hdD, hWl⟩ : ∃ d ∈ D, ¬ C.IsModelCountable (V.sep (R d)) := by
    by_contra! h
    exact hVl (hcover ▸ j.modelCountable_sep_exists hZ hw hπ hDcnt hV hdR h)
  let W := V.sep (R d)
  have hW : W ∈ C := hF.sep_fiber_mem hV hdR (ht hD hdD)
  have outside (B : ZFSet.{0}) (hB : C.IsModelCountable B) : ∃ s ∈ W, s ∉ B := by
    by_contra! h
    exact hWl (hF.isModelCountable_mono hW (fun s hs => h s hs) hB)
  obtain ⟨p, hp, ed⟩ := (hy d).mp (hDY hdD)
  let s := conditionSupport p
  have hsV : s ∈ V := (ZFSet.mem_sep.mp hp).2
  let F := (hfinite s (hVX hsV)).1.toFinset
  let bad (x : ZFSet.{0}) := V.sep (fun t => x ∈ t ∧ x ∉ root)
  obtain ⟨B, hB, hBcov⟩ := j.exists_modelCountable_sup_finset hZ hw hπ F bad
    (fun x _ => hExtra x)
  have hsingle : C.IsModelCountable ({s} : ZFSet.{0}) :=
    hF.isModelCountable_of_finite (hF.isRudimentaryClosed.singleton_mem (ht hV hsV))
      (by rw [ZFSet.card_singleton]; exact Cardinal.one_lt_aleph0)
  obtain ⟨t, htW, htbad⟩ := outside (B ∪ {s}) (j.modelCountable_union hZ hw hπ hB hsingle)
  have hst : s ≠ t := fun he => htbad (ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mpr he.symm)))
  obtain ⟨q, hq, etq, u, hu, huq, hud⟩ := (ZFSet.mem_sep.mp htW).2
  have hnepq : p ≠ q := fun he => hst ((congrArg conditionSupport he).trans etq.symm)
  have hpP := hAP (ZFSet.sep_subset hp)
  have hqP := hAP (ZFSet.sep_subset hq)
  have hsep : DisjointAbove b p q := by
    intro x σ τ hσ hτ
    have hxs : x ∈ s := mem_conditionSupport.mpr ⟨σ, hσ⟩
    have hxt : x ∈ t := etq.symm ▸ mem_conditionSupport.mpr ⟨τ, hτ⟩
    apply hrb
    by_contra hxroot
    have hxF : x ∈ F := (hfinite s (hVX hsV)).1.mem_toFinset.mpr hxs
    exact htbad (ZFSet.mem_union.mpr (.inl (hBcov x hxF (ZFSet.mem_sep.mpr
      ⟨ZFSet.sep_subset htW, hxt, hxroot⟩))))
  exact hanti p (ZFSet.sep_subset hp) q (ZFSet.sep_subset hq) hnepq
    ((hini b hb).amalgamate p hpP q hqP hsep u hu (ed ▸ hud) huq)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private structure SpecializationStage (C : ZFClass.{0}) (r a : ZFSet.{0}) : Prop where
  code : specializationIteration C r a = (ZFSet.pair (stageCarrier (C := C) r a) (stageOrder (C := C) r a))
  poset : ZFSet.IsZFForcingPoset (stageCarrier (C := C) r a) (stageOrder (C := C) r a) ∅
  ccc : HasCodedCCC C (stageCarrier (C := C) r a) (stageOrder (C := C) r a)
  supports : ∀ p ∈ stageCarrier (C := C) r a, supportedBelow a p
  initial : ∀ b ∈ a, IterationInitial (stageCarrier (C := C) r) (stageOrder (C := C) r) b a

private theorem SpecializationStage.mem_model {C : ZFClass.{0}} (hC : C.IsZFModel) (hc : C.Countable)
    {r a : ZFSet.{0}} (hr : r ∈ C) (ha : a ∈ C) (hs : SpecializationStage C r a) :
    stageCarrier (C := C) r a ∈ C ∧ stageOrder (C := C) r a ∈ C := by
  have h := hs.code ▸ (specializationIteration_mem_and_def hC hc hr).1 a ha
  exact ⟨pair_left_mem_of_isTransitive hC.isTransitiveClass h,
    pair_right_mem_of_isTransitive hC.isTransitiveClass h⟩

private theorem TransitiveRepresentation.specializationIteration_stage
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ π ∈ Set.range j.toSet, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {a : ZFSet.{0}} (ha : a ∈ Set.range j.toSet) (hord : a.IsOrdinal) :
    SpecializationStage (Set.range j.toSet) (j.toSet r) a := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have := hc
  have hcC : C.Countable := Set.countable_range _
  let hC := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  let ht := hF.isTransitiveClass
  let hr : j.toSet r ∈ C := ⟨r, rfl⟩
  let P := stageCarrier (C := C) (j.toSet r)
  let L := stageOrder (C := C) (j.toSet r)
  change SpecializationStage C (j.toSet r) a
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    by_cases hzero : a = ∅
    · subst a
      have h := specializationIteration_zero hF hcC hr
      obtain ⟨hP, hL⟩ := stage_decode h
      refine ⟨by simpa only [hP, hL, trivialStage] using h, ?_, ?_, ?_, ?_⟩
      · simpa only [hP, hL] using isZFForcingPoset_trivial
      · simpa only [hP, hL] using hasCodedCCC_trivial hF
      · intro p hp
        have he : p = ∅ := ZFSet.mem_singleton.mp (hP ▸ hp)
        exact he.symm ▸ supportedBelow.empty _
      · intro b hb
        exact (ZFSet.notMem_empty b hb).elim
    · by_cases hsucc : IsSuccessor a
      · obtain ⟨b, hb, rfl⟩ := hsucc
        have hba := ZFSet.mem_insert b b
        have hbC := ht ha hba
        have hs := ih b hba hbC hb
        obtain ⟨hPC, hLC⟩ := hs.mem_model hF hcC hr hbC
        obtain ⟨U, V, hStep, A, Q, K, R, S, hspec, htwo, hi, hPos, hCCC⟩ :=
          j.normalizedSpecializationStep hc hZ hw hκ hlin hπ
            (a := ⟨b, hbC⟩) (P := ⟨_, hPC⟩) (L := ⟨_, hLC⟩) hs.poset hs.ccc
            (fun p hp => (hs.supports p hp).fresh)
        have h := specializationIteration_succ hF hcC hr hb hs.code hStep
        obtain ⟨hP, hL⟩ := stage_decode h
        change P (insert b b) = U.val at hP
        change L (insert b b) = V.val at hL
        have hPos' : ZFSet.IsZFForcingPoset (P (insert b b)) (L (insert b b)) ∅ := by rwa [hP, hL]
        have hi' : ForcingImage R.val S.val (P (insert b b)) (L (insert b b)) (flattenTwoStep b) := by
          rwa [hP, hL]
        have hinit := IterationInitial.of_flattened htwo hi' hs.poset hs.supports hspec.top_mem hspec.poset
        have hNewCode : specializationIteration C (j.toSet r) (insert b b) = (ZFSet.pair (P (insert b b)) (L (insert b b))) := by
          rwa [hP, hL]
        have hNewCCC : HasCodedCCC C (P (insert b b)) (L (insert b b)) := by rwa [hP, hL]
        refine ⟨hNewCode, hPos', hNewCCC, ?_, ?_⟩
        · intro p hp
          change p ∈ P (insert b b) at hp
          obtain ⟨z, hz, rfl⟩ := (hi'.mem_iff p).mp hp
          obtain ⟨q, hq, σ, _, rfl⟩ := ZFSet.mem_prod.mp (htwo.carrier_subset hz)
          rw [flattenTwoStep_pair]
          exact (hs.supports q hq).append
        · intro c hca
          rcases ZFSet.mem_insert_iff.mp hca with rfl | hcb
          · exact hinit
          · exact (hs.initial c hcb).trans (fun _ hz => hb.isTransitive.mem_trans hz hcb) hinit hPos'
      · let aC : C := ⟨a, ha⟩
        let g : C := ⟨stageHistory C (j.toSet r) a, stageHistory_mem hF hcC hr ha⟩
        have hh := specializationIteration_limit hF hcC hr ha hzero hsucc
        obtain ⟨hP, hL⟩ := stage_decode hh
        change P a = stageUnion aC g true at hP
        change L a = stageUnion aC g false at hL
        have hs (b : ZFSet.{0}) (hb : b ∈ a) : SpecializationStage C (j.toSet r) b :=
          ih b hb (ht ha hb) (hord.mem hb)
        have hlim (left : Bool) (z : ZFSet.{0}) : z ∈ stageUnion aC g left ↔
            ∃ b ∈ a, z ∈ if left then P b else L b := by
          rw [stageUnion_iff hF hcC hr ha hord]
          constructor
          · rintro ⟨b, hb, U, V, he, hz⟩
            obtain ⟨eP, eL⟩ := ZFSet.pair_injective ((hs b hb).code.symm.trans he)
            change P b = U at eP
            change L b = V at eL
            exact ⟨b, hb, by rwa [eP, eL]⟩
          · rintro ⟨b, hb, hz⟩
            exact ⟨b, hb, P b, L b, (hs b hb).code, hz⟩
        have hPa (p : ZFSet.{0}) : p ∈ P a ↔ ∃ b ∈ a, p ∈ P b := by
          rw [hP]
          exact hlim true p
        have hLa (z : ZFSet.{0}) : z ∈ L a ↔ ∃ b ∈ a, z ∈ L b := by
          rw [hL]
          exact hlim false z
        have hpos (b : ZFSet.{0}) (hb : b ∈ a) : ZFSet.IsZFForcingPoset (P b) (L b) ∅ := (hs b hb).poset
        have hsup (b : ZFSet.{0}) (hb : b ∈ a) : ∀ p ∈ P b, supportedBelow b p := (hs b hb).supports
        have hini (b : ZFSet.{0}) (hb : b ∈ a) (c : ZFSet.{0}) (hc : c ∈ a) (hbc : b ∈ c) :
            IterationInitial P L b c := (hs c hc).initial b hbc
        have hIni (b : ZFSet.{0}) (hb : b ∈ a) : IterationInitial P L b a :=
          IterationInitial.of_stageUnion hord hb hPa hLa hpos hsup hini
        have hsupA : ∀ p ∈ P a, supportedBelow a p := by
          intro p hp
          obtain ⟨b, hb, hp⟩ := (hPa p).mp hp
          exact (hsup b hb p hp).mono (fun _ hz => hord.isTransitive.mem_trans hz hb)
        have hNewCode : specializationIteration C (j.toSet r) a = (ZFSet.pair (P a) (L a)) := by rwa [hP, hL]
        refine ⟨hNewCode, isZFForcingPoset_of_stageUnion hord hzero hPa hLa hpos hini,
          ?_, hsupA, hIni⟩
        exact j.stageUnion_hasCodedCCC hZ hw hπ hord hzero hsucc
          (fun b hb => ⟨ht ha hb, (hs b hb).mem_model hF hcC hr (ht ha hb)⟩)
          hpos hIni hsupA (fun b hb => (hs b hb).ccc)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.specializationIteration_successor
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ π ∈ Set.range j.toSet, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {b : ZFSet.{0}} (hbC : b ∈ Set.range j.toSet) (hb : b.IsOrdinal) :
    let C : ZFClass.{0} := Set.range j.toSet
    let P := stageCarrier (C := C) (j.toSet r)
    let L := stageOrder (C := C) (j.toSet r)
    ∃ (A Q K R S : C),
      TreeSpecializationNames C (P b) (L b) ∅ (j.toSet r) A.val Q.val K.val ∧
      TwoStepPresentation C (P b) (L b) ∅ A.val Q.val K.val R.val S.val ∧
      ForcingImage R.val S.val (P (insert b b)) (L (insert b b)) (flattenTwoStep b) := by
  intro C P L
  have := hc
  have hcC : C.Countable := Set.countable_range _
  let hF := (j.paperLibModel_iff.mpr hZ).isZFModel
  let hr : j.toSet r ∈ C := ⟨r, rfl⟩
  have hs := j.specializationIteration_stage hc hZ hw hκ hlin hπ hbC hb
  obtain ⟨hPC, hLC⟩ := hs.mem_model hF hcC hr hbC
  obtain ⟨U, V, hStep, A, Q, K, R, S, hspec, htwo, hi, _, _⟩ :=
    j.normalizedSpecializationStep hc hZ hw hκ hlin hπ
      (a := ⟨b, hbC⟩) (P := ⟨_, hPC⟩) (L := ⟨_, hLC⟩) hs.poset hs.ccc
      (fun p hp => (hs.supports p hp).fresh)
  have he := stage_decode (specializationIteration_succ hF hcC hr hb hs.code hStep)
  obtain ⟨hP, hL⟩ := he
  change P (insert b b) = U.val at hP
  change L (insert b b) = V.val at hL
  exact ⟨A, Q, K, R, S, hspec, htwo, by rwa [hP, hL]⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.omegaTwo_succ_mem
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w κ θ : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ) (hθ : NextCardinal E κ θ)
    (hπ : ∃ π ∈ Set.range j.toSet, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega π)
    {b : ZFSet.{0}} (hb : b ∈ j.toSet θ) : insert b b ∈ j.toSet θ := by
  let C : ZFClass.{0} := Set.range j.toSet
  let hC := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  have hkC : j.toSet κ ∈ C := ⟨κ, rfl⟩
  have hhC : j.toSet θ ∈ C := ⟨θ, rfl⟩
  have h0 : (∅ : ZFSet.{0}) ∈ j.toSet κ := j.omega_subset_of_nextCardinal hZ hw hκ ZFSet.omega_zero
  have hOrd := j.ordinal_iff.mpr hθ.1
  have hbC := hF.isTransitiveClass hhC hb
  have hbig : ¬ ∃ f ∈ C, ZFSet.IsZFInjection (j.toSet θ) (j.toSet κ) f :=
    fun h => hθ.2.1 (j.injects_iff.mpr h)
  obtain ⟨e, heC, hei⟩ : ∃ e ∈ C, ZFSet.IsZFInjection b (j.toSet κ) e := by
    obtain ⟨x, rfl⟩ := j.transitive hb
    exact j.injects_iff.mp (hθ.2.2 x (j.mem_iff.mp hb))
  obtain ⟨f, hf, hfi⟩ := hC.exists_insert_injection hbC hbC hkC heC hei
    h0 (fun _ hz => j.omegaOne_succ_mem hZ hw hκ hπ hz)
  rcases (ZFSet.isOrdinal_succ (hOrd.mem hb)).mem_trichotomous hOrd with h | h | h
  · exact h
  · exact (hbig ⟨f, hf, h ▸ hfi⟩).elim
  · exact (hbig (hF.restrict_injection hhC hkC hf
      (fun _ hy => (ZFSet.isOrdinal_succ (hOrd.mem hb)).isTransitive.mem_trans hy h) hfi)).elim

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass
open scoped Cardinal

private theorem TransitiveRepresentation.bounded_of_injection {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {κ θ : M} (hθ : NextCardinal E κ θ)
    {U : ZFSet.{0}} (hU : U ∈ Set.range j.toSet) (hsub : U ⊆ j.toSet θ)
    (hi : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection U (j.toSet κ) f)
    (hκκ : ∃ f ∈ Set.range j.toSet,
      ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f) :
    ∃ b ∈ j.toSet θ, ∀ c ∈ U, c = b ∨ c ∈ b := by
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨b, hb, hbound⟩ := Internal.bounded_subset_of_nextCardinal hZ hθ
    (j.subset_iff.mp hsub) (j.injects_iff.mpr hi)
    (fun p hp => j.injects_iff.mpr (by rw [j.product_eq hZ hp]; exact hκκ))
  refine ⟨j.toSet b, j.mem_iff.mpr hb, fun c hc => ?_⟩
  obtain ⟨x, rfl⟩ := j.transitive hc
  exact (hbound x (j.mem_iff.mp hc)).imp (congrArg j.toSet) j.mem_iff.mpr

private theorem TransitiveRepresentation.conditions_bounded
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {w κ θ : M} (hw : IsOmega E w) (hθ : NextCardinal E κ θ)
    {B : ZFSet.{0}} (hB : B ∈ Set.range j.toSet)
    (hsmall : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection B (j.toSet κ) f)
    (hs : ∀ p ∈ B, supportedBelow (j.toSet θ) p)
    (hκω : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet w)) (j.toSet κ) f)
    (hκκ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f) :
    ∃ b ∈ j.toSet θ, ∀ p ∈ B, ∀ c ∈ conditionSupport p, c = b ∨ c ∈ b := by
  let C : ZFClass.{0} := Set.range j.toSet
  let hF : C.IsZFModel := (j.paperLibModel_iff.mpr hZ).isZFModel
  let ht := hF.isTransitiveClass
  have hθC : j.toSet θ ∈ C := ⟨θ, rfl⟩
  let hd := isDef_conditionSupport hF
  have hdR : IsDef C 2 (fun xs => (xs 1).val ∈ conditionSupport (xs 0).val) := by
    refine (IsDef.ex (((hd.relabel ![1, 0])).and (IsDef.of_mem 2 0))).congr fun xs => ?_
    exact ⟨fun h => ⟨⟨_, conditionSupport_mem hF (xs 0).property⟩, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  obtain ⟨R, hRC, _, hRiff⟩ := IsDef.exists_sep_prod hF hB hθC (R := fun p x => x ∈ conditionSupport p) hdR
  let U := (j.toSet θ).sep (fun c => ∃ p ∈ B, (ZFSet.pair p c) ∈ R)
  have hdU : IsDef C 1 (fun xs => ∃ p ∈ B, (ZFSet.pair p ((xs 0).val)) ∈ R) :=
    IsDef.ex_mem (P := fun p (xs : Fin 1 → C) => (ZFSet.pair p ((xs 0).val)) ∈ R)
      ht ⟨B, hB⟩ (isDef_pairMem_const hF ⟨R, hRC⟩ 0 1)
  have hUC : U ∈ C := hdU.sep_mem ht hF.satisfiesComprehension hθC
  have hfib (p : ZFSet.{0}) (hp : p ∈ B) :
      ∃ f ∈ C, ZFSet.IsZFInjection ((j.toSet θ).sep (fun c => (ZFSet.pair p c) ∈ R)) (j.toSet w) f := by
    have he : (j.toSet θ).sep (fun c => (ZFSet.pair p c) ∈ R) = conditionSupport p := by
      ext c
      rw [ZFSet.mem_sep, hRiff]
      exact ⟨fun h => h.2.2.2, fun hc => ⟨(hs p hp).support_subset hc, hp, (hs p hp).support_subset hc, hc⟩⟩
    rw [he, j.omega_eq hZ hw]
    have hfin : Cardinal.mk (↥(conditionSupport p)) < Cardinal.aleph0 :=
      Cardinal.mk_lt_aleph0_iff.mpr (hs p hp).support_finite.to_subtype
    exact (hF.isModelCountable_of_finite (conditionSupport_mem hF (ht hB hp)) (by
      rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt] at hfin)).2
  have hInj : ∃ f ∈ C, ZFSet.IsZFInjection U (j.toSet κ) f :=
    j.relation_range_injects hZ (A := B) (B := j.toSet θ) (R := R) (U := U)
      hB hθC hRC hUC hsmall (fun _ => ZFSet.mem_sep) hfib hκω
  obtain ⟨b, hb, hbound⟩ := j.bounded_of_injection hZ hθ hUC ZFSet.sep_subset hInj hκκ
  refine ⟨b, hb, fun p hp c hc => hbound c ?_⟩
  have hcθ := (hs p hp).support_subset hc
  exact ZFSet.mem_sep.mpr ⟨hcθ, p, hp, (hRiff p c).mpr ⟨hp, hcθ, hc⟩⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.nice_relation_support_bound
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {w κ θ r : M} (hw : IsOmega E w) (hθ : NextCardinal E κ θ)
    (hκω : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet w)) (j.toSet κ) f)
    (hκκ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f)
    {X R : ZFSet.{0}} (hX : X ∈ Set.range j.toSet) (hR : R ∈ Set.range j.toSet)
    (hsmall : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection X (j.toSet κ) f)
    (hStage : SpecializationStage (Set.range j.toSet) (j.toSet r) (j.toSet θ))
    (hP : stageCarrier (C := Set.range j.toSet) (j.toSet r) (j.toSet θ) ∈ Set.range j.toSet)
    (hsub : R ⊆ X.prod (stageCarrier (C := Set.range j.toSet) (j.toSet r) (j.toSet θ)))
    (hanti : ∀ x ∈ X, ∀ p q, (ZFSet.pair x p) ∈ R → (ZFSet.pair x q) ∈ R → p ≠ q →
      ¬ ∃ s ∈ stageCarrier (C := Set.range j.toSet) (j.toSet r) (j.toSet θ),
        (ZFSet.pair s p) ∈ stageOrder (C := Set.range j.toSet) (j.toSet r) (j.toSet θ) ∧
        (ZFSet.pair s q) ∈ stageOrder (C := Set.range j.toSet) (j.toSet r) (j.toSet θ)) :
    ∃ b ∈ j.toSet θ, ∀ x p, (ZFSet.pair x p) ∈ R →
      p ∈ stageCarrier (C := Set.range j.toSet) (j.toSet r) (insert b b) := by
  let C : ZFClass.{0} := Set.range j.toSet
  let hF : C.IsZFModel := (j.paperLibModel_iff.mpr hZ).isZFModel
  let ht := hF.isTransitiveClass
  let P := stageCarrier (C := C) (j.toSet r)
  let A := (P (j.toSet θ)).sep (fun p => ∃ x ∈ X, (ZFSet.pair x p) ∈ R)
  have hdA : IsDef C 1 (fun xs => ∃ x ∈ X, (ZFSet.pair x ((xs 0).val)) ∈ R) :=
    IsDef.ex_mem (P := fun x (xs : Fin 1 → C) => (ZFSet.pair x ((xs 0).val)) ∈ R)
      ht ⟨X, hX⟩ (isDef_pairMem_const hF ⟨R, hR⟩ 0 1)
  have hA : A ∈ C := hdA.sep_mem ht hF.satisfiesComprehension hP
  have hfib (x : ZFSet.{0}) (hx : x ∈ X) :
      ∃ f ∈ C, ZFSet.IsZFInjection ((P (j.toSet θ)).sep (fun p => (ZFSet.pair x p) ∈ R)) (j.toSet w) f := by
    rw [j.omega_eq hZ hw]
    have hB : ((P (j.toSet θ)).sep (fun p => (ZFSet.pair x p) ∈ R)) ∈ C :=
      ((isDef_pairMem_const hF ⟨R, hR⟩ (n := 2) 0 1).fix ⟨x, ht hX hx⟩).sep_mem ht
      hF.satisfiesComprehension hP
    exact hStage.ccc _ hB ZFSet.sep_subset (fun p hp q hq hne =>
      hanti x hx p q (ZFSet.mem_sep.mp hp).2 (ZFSet.mem_sep.mp hq).2 hne)
  have hAi : ∃ f ∈ C, ZFSet.IsZFInjection A (j.toSet κ) f :=
    j.relation_range_injects hZ (A := X) (B := P (j.toSet θ)) (R := R) (U := A)
      hX hP hR hA hsmall (fun _ => ZFSet.mem_sep) hfib hκω
  obtain ⟨b, hb, hbound⟩ := j.conditions_bounded hZ hw hθ hA hAi
    (fun p hp => hStage.supports p (ZFSet.sep_subset hp)) hκω hκκ
  refine ⟨b, hb, fun x p hp => ?_⟩
  have h := ZFSet.pair_mem_prod.mp (hsub hp)
  have hpA : p ∈ A := ZFSet.mem_sep.mpr ⟨h.2, x, h.1, hp⟩
  have hs : supportedBelow (insert b b) p := (hStage.supports p h.2).of_support
    (fun c hc => ZFSet.mem_insert_iff.mpr (hbound p hpA c hc))
  have hord := j.ordinal_iff.mpr hθ.1
  have hba : insert b b = j.toSet θ ∨ insert b b ∈ j.toSet θ := by
    rcases (ZFSet.isOrdinal_succ (hord.mem hb)).mem_trichotomous hord with hl | he | hl
    · exact .inr hl
    · exact .inl he
    · rcases ZFSet.mem_insert_iff.mp hl with he | hl
      · exact (ZFSet.mem_irrefl _ (he ▸ hb)).elim
      · exact (ZFSet.mem_irrefl _ (hord.isTransitive.mem_trans hl hb)).elim
  exact hba.elim (fun he => he.symm ▸ h.2) (fun ha =>
    restrictSupport_eq hs ▸ (hStage.initial _ ha).restrict_mem p h.2)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem SpecializationStage.restrictGeneric {C : ZFClass.{0}} (hC : C.IsZFCModel)
    (hc : C.Countable) {r a b : ZFSet.{0}} (hr : r ∈ C) (hb : b ∈ C) (hab : a ∈ b)
    (haStage : SpecializationStage C r a) (hbStage : SpecializationStage C r b)
    {G : Set ZFSet.{0}}
    (hG : C.IsGenericFilter (stageCarrier (C := C) r b) (stageOrder (C := C) r b) ∅ G) :
    let I := G ∩ (stageCarrier (C := C) r a).toSet
    C.IsGenericFilter (stageCarrier (C := C) r a) (stageOrder (C := C) r a) ∅ I ∧
      (C.genericExtension I).IsZFCModel ∧ C.genericExtension I ⊆ C.genericExtension G := by
  let hF := hC.isZFModel
  have hz := hF.isRudimentaryClosed.empty_mem
  obtain ⟨hP, hL⟩ := hbStage.mem_model hF hc hr hb
  obtain ⟨hQ, hK⟩ := haStage.mem_model hF hc hr (hF.isTransitiveClass hb hab)
  have hini := hbStage.initial a hab
  obtain ⟨hle, hproj⟩ := hini.projection haStage.supports
  have hI := isGenericFilter_restrict_of_projection hF hP hL haStage.poset hini.carrier hle hproj hG
  exact ⟨hI, isZFCModel_genericExtension_proof hC haStage.poset hQ hK hz hI,
    genericExtension_restrict_subset hC hbStage.poset hP hL hQ hz hG hI⟩

private theorem ClassNode.downward {U W : ZFClass.{0}} (hU : U.IsTransitiveClass)
    (hUW : U ⊆ W) (hω : ZFSet.omega ∈ U) {r s : ZFSet.{0}}
    (h : ClassNode W ZFSet.omega r s) : ClassNode U ZFSet.omega r s := by
  refine ⟨h.1, ?_, ?_⟩
  · rintro a ha ⟨x, hx⟩
    obtain ⟨y, hy, hmin⟩ := h.2.1 ⟨a.val, hUW a.property⟩ ha ⟨⟨x.val, hUW x.property⟩, hx⟩
    exact ⟨⟨y.val, hU a.property hy⟩, hy, fun z hz => hmin ⟨z.val, hUW z.property⟩ hz⟩
  · obtain ⟨b, hb, hbound⟩ := h.2.2
    exact ⟨⟨b.val, hU hω hb⟩, hb, fun x hx => hbound ⟨x.val, hUW x.property⟩ hx⟩

private theorem TransitiveRepresentation.iteration_localizes_subset
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ θ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ) (hθ : NextCardinal E κ θ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ f ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)
    (hκω : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet w)) (j.toSet κ) f)
    (hκκ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f) :
    let C : ZFClass.{0} := Set.range j.toSet
    let P := stageCarrier (C := C) (j.toSet r)
    let L := stageOrder (C := C) (j.toSet r)
    ∀ (G : Set ZFSet.{0}), C.IsGenericFilter (P (j.toSet θ)) (L (j.toSet θ)) ∅ G →
      ∀ X ∈ C, (∃ e ∈ C, ZFSet.IsZFInjection X (j.toSet κ) e) →
      ∀ Y ∈ C.genericExtension G, Y ⊆ X →
        ∃ a ∈ j.toSet θ, Y ∈ C.genericExtension (G ∩ (P a).toSet) := by
  intro C P L G hG X hX hsmall Y hY hYX
  have := hc
  have hcC : C.Countable := Set.countable_range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  have hr : j.toSet r ∈ C := ⟨r, rfl⟩
  have hθC : j.toSet θ ∈ C := ⟨θ, rfl⟩
  have hz := hF.isRudimentaryClosed.empty_mem
  have hord := j.ordinal_iff.mpr hθ.1
  have hs := j.specializationIteration_stage hc hZ hw hκ hlin hπ hθC hord
  obtain ⟨hP, hL⟩ := hs.mem_model hF hcC hr hθC
  obtain ⟨τ, hτ, rfl⟩ := mem_genericExtension_iff.mp hY
  obtain ⟨R, hR, hsub, hanti, hread⟩ := exists_nice_subset_relation j hZ hs.poset hP hL hz hX hτ
  obtain ⟨b, hb, hbound⟩ := j.nice_relation_support_bound hZ hw hθ hκω hκκ
    hX hR hsmall hs hP hsub hanti
  let a := insert b b
  have ha : a ∈ j.toSet θ := j.omegaTwo_succ_mem hZ hw hκ hθ hπ hb
  have haC := hF.isTransitiveClass hθC ha
  have hs' := j.specializationIteration_stage hc hZ hw hκ hlin hπ haC (hord.mem ha)
  obtain ⟨hP', _⟩ := hs'.mem_model hF hcC hr haC
  obtain ⟨hI, hU, _⟩ := hs'.restrictGeneric hC hcC hr hθC ha hs hG
  let I := G ∩ (P a).toSet
  have hsubC : C ⊆ C.genericExtension I := subset_genericExtension hF hz hI
  obtain ⟨g, hg, hgiff, _⟩ := exists_gSet_and_minimal hF hP' hz hI
  refine ⟨a, ha, nice_relation_value_mem hU.isZFModel (hsubC hX) (hsubC hR) hg hYX (fun x hx => ?_)⟩
  rw [hread G hG x hx]
  refine ⟨fun ⟨p, hp, hpr⟩ => ⟨p, (hgiff p).mpr ⟨hp, hbound x p hpr⟩, hpr⟩,
    fun ⟨p, hp, hpr⟩ => ⟨p, ((hgiff p).mp hp).1, hpr⟩⟩

private theorem TransitiveRepresentation.iteration_specializes_small
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hc : Countable M) (hZ : ModelsZFC E) {w κ θ r : M}
    (hw : IsOmega E w) (hκ : NextCardinal E w κ) (hθ : NextCardinal E κ θ)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hπ : ∃ f ∈ Set.range j.toSet,
      ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)
    (hκω : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet w)) (j.toSet κ) f)
    (hκκ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f) :
    let C : ZFClass.{0} := Set.range j.toSet
    let P := stageCarrier (C := C) (j.toSet r)
    let L := stageOrder (C := C) (j.toSet r)
    ∀ (G : Set ZFSet.{0}), C.IsGenericFilter (P (j.toSet θ)) (L (j.toSet θ)) ∅ G →
      let W := C.genericExtension G
      ∀ B ∈ W, (∀ x ∈ B, ClassNode W ZFSet.omega (j.toSet r) x) →
      (∃ e ∈ W, ZFSet.IsZFInjection B (j.toSet κ) e) →
      ∃ f ∈ W, ZFSet.IsFunc B ZFSet.omega f ∧
        ∀ x y i, ZFEndExt (j.toSet r) x y → (ZFSet.pair x i) ∈ f → (ZFSet.pair y i) ∈ f → x = y := by
  intro C P L G hG W B hB hnode hsmall
  have := hc
  have hcC : C.Countable := Set.countable_range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  let hR := hF.isRudimentaryClosed
  have hr : j.toSet r ∈ C := ⟨r, rfl⟩
  have hκC : j.toSet κ ∈ C := ⟨κ, rfl⟩
  have hθC : j.toSet θ ∈ C := ⟨θ, rfl⟩
  have hord := j.ordinal_iff.mpr hθ.1
  have hs := j.specializationIteration_stage hc hZ hw hκ hlin hπ hθC hord
  obtain ⟨hP, hL⟩ := hs.mem_model hF hcC hr hθC
  have hCW : C ⊆ W := subset_genericExtension hF hR.empty_mem hG
  have hW : W.IsZFCModel := isZFCModel_genericExtension_proof hC hs.poset hP hL hR.empty_mem hG
  obtain ⟨Y, hY, hYX, hdecode⟩ := exists_code_of_small_real_family hW (hCW hκC) hB
    (fun x hx => (hnode x hx).1) hsmall
  have hXsmall : ∃ e ∈ C, ZFSet.IsZFInjection ((j.toSet κ).prod ZFSet.omega) (j.toSet κ) e := by
    rw [← j.omega_eq hZ hw]
    exact hκω
  obtain ⟨a, ha, hYa⟩ := j.iteration_localizes_subset hc hZ hw hκ hθ hlin hπ hκω hκκ G hG
    _ (hR.prod_mem hκC hR.omega_mem) hXsmall Y hY hYX
  let b := insert a a
  have hb : b ∈ j.toSet θ := j.omegaTwo_succ_mem hZ hw hκ hθ hπ ha
  have hab : a ∈ b := ZFSet.mem_insert _ _
  have haC := hF.isTransitiveClass hθC ha
  have hbC := hF.isTransitiveClass hθC hb
  have hsa := j.specializationIteration_stage hc hZ hw hκ hlin hπ haC (hord.mem ha)
  have hsb := j.specializationIteration_stage hc hZ hw hκ hlin hπ hbC (hord.mem hb)
  obtain ⟨hPa, hLa⟩ := hsa.mem_model hF hcC hr haC
  obtain ⟨hPb, hLb⟩ := hsb.mem_model hF hcC hr hbC
  obtain ⟨hGa, hWa, haW⟩ := hsa.restrictGeneric hC hcC hr hθC ha hs hG
  obtain ⟨hGb, _, hbW⟩ := hsb.restrictGeneric hC hcC hr hθC hb hs hG
  let U := C.genericExtension (G ∩ (P a).toSet)
  have hCU : C ⊆ U := subset_genericExtension hF hR.empty_mem hGa
  obtain ⟨A, Q, K, R, S, hspec, htwo, hi⟩ :=
    j.specializationIteration_successor hc hZ hw hκ hlin hπ haC (hord.mem ha)
  have hFilters : (G ∩ (P b).toSet) ∩ (P a).toSet = G ∩ (P a).toSet := by
    ext p
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hsb.initial a hab).carrier h.2⟩, h.2⟩⟩
  obtain ⟨T, _, hT, f, hf, hfun, hsep⟩ := hspec.generic_specialization_flattened htwo hi hC hcC
    hsa.poset hPa hLa A.property Q.property K.property R.property S.property hPb hLb haC hGb
  rw [hFilters] at hT
  have hBT : B ⊆ T := by
    intro x hx
    have hxU := hdecode hWa.isZFModel (hCU hκC) hYa x hx
    exact (hT x).mpr ⟨hxU, ClassNode.downward hWa.isZFModel.isTransitiveClass haW
      hWa.isZFModel.isRudimentaryClosed.omega_mem (hnode x hx)⟩
  let hWR := hW.isZFModel.isRudimentaryClosed
  let k := (B.prod ZFSet.omega) ∩ f
  refine ⟨k, hWR.inter_mem (hWR.prod_mem hB hWR.omega_mem) (hbW hf), ⟨?_, ?_⟩, ?_⟩
  · exact fun _ h => (ZFSet.mem_inter.mp h).1
  · intro x hx
    obtain ⟨i, hi, huniq⟩ := hfun.2 x (hBT hx)
    have hiω := (ZFSet.pair_mem_prod.mp (hfun.1 hi)).2
    exact ⟨i, ZFSet.mem_inter.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hiω⟩, hi⟩,
      fun y hy => huniq y (ZFSet.mem_inter.mp hy).2⟩
  · exact fun x y i hxy hx hy => hsep x y i hxy (ZFSet.mem_inter.mp hx).2 (ZFSet.mem_inter.mp hy).2

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

set_option maxHeartbeats 1000000 in
private theorem step_main : OMA.R_mo_271154_R1_H2_R1.H2 := by
  unfold OMA.R_mo_271154_R1_H2_R1.H2
  intro S r₀ hSc hSt hseedlite
  obtain ⟨M, E, hc, hZ, j, hS₀, hSquares⟩ := exists_countable_transitive_zfc_containing S hSc hSt
  obtain ⟨w, hw⟩ := Internal.exists_omega hZ
  obtain ⟨κ, hκ⟩ := exists_nextCardinal hZ j.wellFounded w
  have hωC : ZFSet.omega ∈ Set.range j.toSet := j.omega_eq hZ hw ▸ ⟨w, rfl⟩
  have hπ := hSquares ZFSet.omega hωC le_rfl
  obtain ⟨r, hrSeed, hlin⟩ := hseedlite M E j.toSet j.injective (fun a b => j.mem_iff)
    (fun a z => j.transitive) hS₀ hZ w hw
  obtain ⟨θ, hθ⟩ := exists_nextCardinal hZ j.wellFounded κ
  let C : ZFClass.{0} := Set.range j.toSet
  have := hc
  have hcC : C.Countable := Set.countable_range _
  let hC := j.paperLibModel_iff.mpr hZ
  let hZF : C.IsZFModel := hC.isZFModel
  let hR := hZF.isRudimentaryClosed
  have hz := hR.empty_mem
  have hθC : j.toSet θ ∈ C := ⟨θ, rfl⟩
  have hκC : j.toSet κ ∈ C := ⟨κ, rfl⟩
  have hrC : j.toSet r ∈ C := ⟨r, rfl⟩
  have hωκ := j.omega_subset_of_nextCardinal hZ hw hκ
  have hκκ := hSquares _ hκC hωκ
  have hRestrict (a b : M) (hA : ∃ e ∈ C,
      ZFSet.IsZFInjection ((j.toSet a).prod (j.toSet a)) (j.toSet a) e)
      (hsub : j.toSet b ⊆ j.toSet a) :
      ∃ e ∈ C, ZFSet.IsZFInjection ((j.toSet a).prod (j.toSet b)) (j.toSet a) e := by
    obtain ⟨e, he, hEi⟩ := hA
    refine hZF.restrict_injection (hR.prod_mem ⟨a, rfl⟩ ⟨b, rfl⟩) ⟨a, rfl⟩ he ?_ hEi
    intro z hz'
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz'
    exact ZFSet.pair_mem_prod.mpr ⟨hx, hsub hy⟩
  have hκω := hRestrict κ w hκκ ((j.omega_eq hZ hw).symm ▸ hωκ)
  have hs := j.specializationIteration_stage hc hZ hw hκ hlin hπ hθC (j.ordinal_iff.mpr hθ.1)
  obtain ⟨hP, hL⟩ := hs.mem_model hZF hcC hrC hθC
  obtain ⟨G, _, hG, N, D, hNc, hDZ, k, hk, hsub, _, _⟩ :=
    exists_countable_generic_model j hc hZ hs.poset hP hL hz hs.poset.1
  obtain ⟨w', hw'⟩ := Internal.exists_omega hDZ
  have hwk : k.toSet w' = j.toSet w := (k.omega_eq hDZ hw').trans (j.omega_eq hZ hw).symm
  obtain ⟨κ', hκ'⟩ := hsub hκC
  obtain ⟨θ', hθ'⟩ := hsub hθC
  obtain ⟨π, hπC, hπinj⟩ := hπ
  have hprod (p : M) (hp : ∀ z, E z p ↔ ∃ n m, E n w ∧ E m w ∧ OrderedPairOf E z n m) :
      Injects E p w := j.injects_iff.mpr ⟨π, hπC, by
        rw [j.product_eq hZ hp, j.omega_eq hZ hw]
        exact hπinj⟩
  have nextκ : NextCardinal D w' κ' := ccc_preserves_nextCardinal j hc hZ
    hs.poset hP hL hz hs.ccc hG hw hprod hκ k hk hwk hκ'
  have hprodκ (p : M) (hp : ∀ z, E z p ↔ ∃ n m, E n κ ∧ E m w ∧ OrderedPairOf E z n m) :
      Injects E p κ := j.injects_iff.mpr (by rw [j.product_eq hZ hp]; exact hκω)
  have nextθ : NextCardinal D κ' θ' := ccc_preserves_nextCardinal j hc hZ
    hs.poset hP hL hz hs.ccc hG hw hprodκ hθ k hk hκ' hθ'
  have hspec := j.iteration_specializes_small hc hZ hw hκ hθ hlin ⟨π, hπC, hπinj⟩ hκω hκκ G hG
  refine ⟨N, D, k.toSet, hNc, k.injective, fun a b => k.mem_iff, fun a z => k.transitive, hDZ,
    fun x hx => hsub (hS₀ hx), w', κ', θ', hw', nextκ, nextθ, ⟨π, hsub hπC, hπinj⟩, ?_, ?_⟩
  · obtain ⟨e, he, hei⟩ := hκκ
    refine ⟨e, hsub he, ?_⟩
    change ZFSet.IsZFInjection ((k.toSet κ').prod (k.toSet κ')) (k.toSet κ') e
    rwa [hκ']
  · intro X hX hnode hsmall
    obtain ⟨e₁, he₁, hEi₀⟩ := hsmall
    have hEi₁ : ZFSet.IsZFInjection X (k.toSet κ') e₁ := hEi₀
    have hnode₁ (x : ZFSet.{0}) (hx : x ∈ X) :
        ClassNode (C.genericExtension G) ZFSet.omega (j.toSet r) x := by
      have hh : ClassNode (Set.range k.toSet) ZFSet.omega r₀ x := hnode x hx
      rw [← hk, hrSeed]
      exact hh
    obtain ⟨g', hg', hfun, hsep⟩ := hspec X (hk ▸ hX) hnode₁ ⟨e₁, hk ▸ he₁, hκ' ▸ hEi₁⟩
    refine ⟨g', hk.symm ▸ hg', hfun, fun x y i hxy hx hy => ?_⟩
    have hxy' : ZFEndExt r₀ x y := hxy
    exact hsep x y i (hrSeed ▸ hxy') hx hy

end OMA.Mo271154.Ground

end

namespace OMA.R_mo_271154_R1_H2_R1_H2_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271154_R1_H2_R1.H2 :=
  fun h1 h2 h3 h4 =>
  haveI := Fact.mk h1
  haveI := Fact.mk h2
  haveI := Fact.mk h3
  haveI := Fact.mk h4
  OMA.Mo271154.Ground.step_main

end OMA.R_mo_271154_R1_H2_R1_H2_R1
