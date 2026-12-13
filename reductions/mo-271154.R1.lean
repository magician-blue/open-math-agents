import OMAStatements.S_mo_271154

/-!
# Partial orders with separable linear extensions: combinatorics and forcing

The two steps separate the combinatorial theorem from the consistency proof.

* `H1` is a theorem about one model: if the continuum is at most the second uncountable
  cardinal, the rationals of the model carry a dense linear order `r` on `ω`, and every family
  of at most `ω₁` bounded well-ordered subsets of `(ω, r)` is special (a countable union of
  antichains for end extension), then the continuum is not `ω₁` and the required partial order
  on `ω₂` exists.
* `H2` says that such a model exists. It is the forcing part: a finite-support iteration that
  specializes all small families of nodes, followed by a collapse of the continuum onto `ω₂`
  that adds no sequences of length `ω₁`.

Both steps speak about a model with a transitive representation `t` in the sets of Lean.
-/

namespace OMA.R_mo_271154_R1

open OMA.S_mo_271154

/-- The combinatorial theorem inside a transitive model. -/
def H1 : Prop :=
  ∀ (M : Type) (E : M → M → Prop) (t : M → ZFSet.{0}), Function.Injective t →
    (∀ a b, t a ∈ t b ↔ E a b) → (∀ a z, z ∈ t a → ∃ b, t b = z) → ModelsZFC E →
    ∀ w w₁ w₂ reals r : M, IsOmega E w → NextCardinal E w₁ w₂ → PowerSetOf E reals w →
    Injects E reals w₂ → RelationOn E r w w →
    IsStrictTotalOrder (Members E w) (OnMembers E w r) →
    (∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y) →
    (∃ x y, Relates E r x y) →
    (∀ d, (∀ v, E v d ↔ ∃ x y, E x w ∧ E y w ∧ OrderedPairOf E v x y) → Injects E d w) →
    (∃ F, Injects E F w ∧ ∀ n c, E n w → SubsetOf E c n → E c F) →
    (∀ c, (∀ s, E s c → SubsetOf E s w ∧
        (∀ u, SubsetOf E u s → (∃ x, E x u) → ∃ x, E x u ∧ ∀ y, E y u → ¬ Relates E r y x) ∧
        ∃ b, E b w ∧ ∀ x, E x s → Relates E r x b) →
      Injects E c w₁ →
      ∃ g, FunctionFrom E g c w ∧ ∀ s u n, E s c → E u c →
        (SubsetOf E s u ∧ ∀ x y, E x s → E y u → Relates E r y x → E y s) → s ≠ u →
        Relates E g s n → Relates E g u n → False) →
    ¬ Injects E reals w₁ ∧ ∃ p, RelationOn E p w₂ w₂ ∧
      IsPartialOrder (Members E w₂) (OnMembers E w₂ p) ∧
      (∀ a, E a w₂ → HasSeparableExtension E w p a) ∧
      ¬ HasSeparableExtension E w p w₂

/-- A transitive model of ZFC in which the continuum is at most `ω₂` and every family of at
most `ω₁` nodes is special. -/
def H2 : Prop :=
  ∃ (M : Type) (E : M → M → Prop) (t : M → ZFSet.{0}), Function.Injective t ∧
    (∀ a b, t a ∈ t b ↔ E a b) ∧ (∀ a z, z ∈ t a → ∃ b, t b = z) ∧ ModelsZFC E ∧
    ∃ w w₁ w₂ reals r : M, IsOmega E w ∧ NextCardinal E w w₁ ∧ NextCardinal E w₁ w₂ ∧
    PowerSetOf E reals w ∧ Injects E reals w₂ ∧ RelationOn E r w w ∧
    IsStrictTotalOrder (Members E w) (OnMembers E w r) ∧
    (∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y) ∧
    (∃ x y, Relates E r x y) ∧
    (∀ d, (∀ v, E v d ↔ ∃ x y, E x w ∧ E y w ∧ OrderedPairOf E v x y) → Injects E d w) ∧
    (∃ F, Injects E F w ∧ ∀ n c, E n w → SubsetOf E c n → E c F) ∧
    ∀ c, (∀ s, E s c → SubsetOf E s w ∧
        (∀ u, SubsetOf E u s → (∃ x, E x u) → ∃ x, E x u ∧ ∀ y, E y u → ¬ Relates E r y x) ∧
        ∃ b, E b w ∧ ∀ x, E x s → Relates E r x b) →
      Injects E c w₁ →
      ∃ g, FunctionFrom E g c w ∧ ∀ s u n, E s c → E u c →
        (SubsetOf E s u ∧ ∀ x y, E x s → E y u → Relates E r y x → E y s) → s ≠ u →
        Relates E g s n → Relates E g u n → False

theorem main : H1 → H2 → type_of% @OMA.S_mo_271154.main := by
  rintro h1 ⟨M, E, t, ht, hmem, htr, hZ, w, w₁, w₂, reals, r, hw, hn₁, hn₂, hpow, hinj, hr,
    hlin, hdense, hpair, hprod, hfin, hspec⟩
  obtain ⟨hCH, p, hp, hpo, hinit, hall⟩ := h1 M E t ht hmem htr hZ w w₁ w₂ reals r hw hn₂ hpow
    hinj hr hlin hdense hpair hprod hfin hspec
  exact ⟨M, E, hZ, w, w₁, w₂, reals, p, hw, hn₁, hn₂, hpow, hCH, hp, hpo, hinit, hall⟩

end OMA.R_mo_271154_R1
