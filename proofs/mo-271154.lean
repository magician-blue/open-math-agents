import OMAStatements.S_mo_271154

-- Problem: Partial orders with separable linear extensions
-- Upstream: formal-conjectures statements/mo-271154.lean:0 (declaration OMA.S_mo_271154.main)
-- Credit: @magician-blue

namespace OMA.Mo271154

open OMA.S_mo_271154

namespace Internal

open FirstOrder

variable {M : Type} {E : M → M → Prop} {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-291007.lean
-- The formula combinators below adapt its variable and parameter treatment.
def value (v : V → M) : M ⊕ V → M := Sum.elim id v

def FO (E : M → M → Prop) (P : (V → M) → Prop) : Prop :=
  letI := interpretation E
  ∃ φ : setLanguage.Formula (M ⊕ V), ∀ v, φ.Realize (value v) ↔ P v

theorem FO.definable {P : (V → M) → Prop} (h : FO E P) :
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

theorem FO.congr {P Q : (V → M) → Prop} (h : FO E P) (hPQ : ∀ v, P v ↔ Q v) :
    FO E Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (hPQ v)⟩

theorem FO.and {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ∧ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊓ ψ, fun v => by simp [hφ, hψ]⟩

theorem FO.or {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ∨ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊔ ψ, fun v => by simp [hφ, hψ]⟩

theorem FO.imp {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v → Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by simp [hφ, hψ]⟩

theorem FO.iff {P Q : (V → M) → Prop} (hP : FO E P) (hQ : FO E Q) :
    FO E (fun v => P v ↔ Q v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.iff ψ, fun v => by simp [hφ, hψ]⟩

theorem FO.not {P : (V → M) → Prop} (hP : FO E P) : FO E (fun v => ¬ P v) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.not, fun v => by simp [hφ]⟩

def bindIndex (i : M ⊕ (V ⊕ Unit)) : (M ⊕ V) ⊕ Unit :=
  match i with
  | .inl m => .inl (.inl m)
  | .inr (.inl v) => .inl (.inr v)
  | .inr (.inr k) => .inr k

theorem bindIndex_value (v : V → M) (u : Unit → M) :
    Sum.elim (value v) u ∘ bindIndex = value (Sum.elim v u) := by
  funext i
  rcases i with a | (b | k) <;> rfl

theorem FO.exists₁ {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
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

theorem FO.forall₁ {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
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

theorem FO.subst {W : Type} {P : (V → M) → Prop} (hP : FO E P) (f : V → M ⊕ W) :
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

theorem FO.eval₂ {P : M → M → Prop} (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (x y : M ⊕ V) : FO E (fun v => P (value v x) (value v y)) :=
  (hP.subst (fun i => if i = 0 then x else y)).congr (fun v => by simp)

theorem fo_mem (x y : M ⊕ V) : FO E (fun v => E (value v x) (value v y)) := by
  let := interpretation E
  let r : setLanguage.Relations 2 := SetRelation.mem
  exact ⟨r.formula₂ (.var x) (.var y), fun _ => Iff.rfl⟩

theorem fo_eq (x y : M ⊕ V) : FO E (fun v => value v x = value v y) := by
  let := interpretation E
  exact ⟨(Language.Term.var x).equal (Language.Term.var y), fun v => by simp⟩

def older (x : M ⊕ V) : M ⊕ (V ⊕ Unit) := Sum.map id Sum.inl x
def fresh : M ⊕ (V ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] theorem value_older (v : V → M) (m : M) (x : M ⊕ V) :
    value (Sum.elim v (fun _ : Unit => m)) (older x) = value v x := by
  cases x <;> rfl

@[simp] theorem value_fresh (v : V → M) (m : M) :
    value (Sum.elim v (fun _ : Unit => m)) fresh = m := rfl

@[simp] theorem value_param (v : V → M) (m : M) : value v (Sum.inl m) = m := rfl
@[simp] theorem value_var (v : V → M) (i : V) : value v (Sum.inr i) = v i := rfl

theorem fo_pair (p x y : M ⊕ V) :
    FO E (fun v => PairOf E (value v p) (value v x) (value v y)) := by
  exact ((fo_mem fresh (older p)).iff
    ((fo_eq fresh (older x)).or (fo_eq fresh (older y)))).forall₁.congr
      (fun v => by simp [PairOf])

theorem fo_orderedPair (p x y : M ⊕ V) :
    FO E (fun v => OrderedPairOf E (value v p) (value v x) (value v y)) := by
  let s : M ⊕ (V ⊕ Unit) := fresh
  let t : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_pair (E := E) (older s) (older (older x)) (older (older x))).and
    ((fo_pair t (older (older x)) (older (older y))).and
      (fo_pair (older (older p)) (older s) t))
  exact h.exists₁.exists₁.congr (fun v => by simp [OrderedPairOf, s, t])

theorem fo_relates (r x y : M ⊕ V) :
    FO E (fun v => Relates E (value v r) (value v x) (value v y)) := by
  exact ((fo_mem fresh (older r)).and (fo_orderedPair fresh (older x) (older y))).exists₁.congr
    (fun v => by simp [Relates])

theorem pairOf_unique (hZ : ModelsZFC E) {p q x y : M}
    (hp : PairOf E p x y) (hq : PairOf E q x y) : p = q :=
  hZ.extensionality p q fun z => (hp z).trans (hq z).symm

theorem orderedPair_existsUnique (hZ : ModelsZFC E) (x y : M) :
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
theorem orderedPair_components {p x y x' y' : M}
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

theorem separate (hZ : ModelsZFC E) {P : M → Prop}
    (hP : FO E (fun v : Fin 1 → M => P (v 0))) (a : M) :
    ∃ s, ∀ x, E x s ↔ E x a ∧ P x :=
  hZ.separationAndReplacement.1 {x | P x} hP.definable a

theorem fo_subset (x y : M ⊕ V) :
    FO E (fun v => SubsetOf E (value v x) (value v y)) :=
  ((fo_mem fresh (older x)).imp (fo_mem fresh (older y))).forall₁.congr
    (fun v => by simp [SubsetOf])

theorem fo_transitive (x : M ⊕ V) : FO E (fun v => TransitiveSet E (value v x)) :=
  ((fo_mem fresh (older x)).imp (fo_subset fresh (older x))).forall₁.congr
    (fun v => by simp [TransitiveSet])

theorem omega_induction (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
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

theorem omega_isOrdinal (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) : IsOrdinal E w := by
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

theorem ordinal_members_trichotomy (hZ : ModelsZFC E) {w : M} (hw : IsOrdinal E w) :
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
theorem definable_relation_graph (hZ : ModelsZFC E) (a b : M) {P : M → M → Prop}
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

theorem definable_function_graph (hZ : ModelsZFC E) {a b : M} {P : M → M → Prop}
    (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (hfun : ∀ x, E x a → ∃! y, E y b ∧ P x y) :
    ∃ g, FunctionFrom E g a b ∧ ∀ x y, Relates E g x y ↔ E x a ∧ E y b ∧ P x y := by
  obtain ⟨g, hg, hgraph⟩ := definable_relation_graph hZ a b hP
  refine ⟨g, ⟨hg, ?_⟩, hgraph⟩
  intro x hx
  obtain ⟨y, ⟨hy, hxy⟩, huniq⟩ := hfun x hx
  refine ⟨y, ⟨hy, (hgraph x y).mpr ⟨hx, hy, hxy⟩⟩, fun z hz => ?_⟩
  exact huniq z ⟨hz.1, ((hgraph x z).mp hz.2).2.2⟩

theorem least_member (hZ : ModelsZFC E) {w : M}
    (hw : ∀ x y, E x w → E y w → x = y ∨ E x y ∨ E y x)
    {P : M → Prop} (hP : FO E (fun v : Fin 1 → M => P (v 0)))
    (hex : ∃ x, E x w ∧ P x) :
    ∃! x, E x w ∧ P x ∧ ∀ y, E y w → P y → ¬ E y x := by
  obtain ⟨s, hs⟩ := separate hZ hP w
  obtain ⟨x, hx, hmin⟩ := hZ.foundation s (hex.imp fun m hm => (hs m).mpr hm)
  obtain ⟨hxw, hPx⟩ := (hs x).mp hx
  have hl (y : M) (hyw : E y w) (hPy : P y) := fun hyx => hmin y hyx ((hs y).mpr ⟨hyw, hPy⟩)
  refine ⟨x, ⟨hxw, hPx, hl⟩, ?_⟩
  rintro y ⟨hyw, hPy, hly⟩
  rcases hw y x hyw hxw with he | h | h
  · exact he
  · exact (hl y hyw hPy h).elim
  · exact (hly x hxw hPx h).elim

theorem least_omega_graph (hZ : ModelsZFC E) {a w : M} (hw : IsOmega E w)
    {P : M → M → Prop} (hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)))
    (htotal : ∀ x, E x a → ∃ n, E n w ∧ P x n) :
    ∃ g, FunctionFrom E g a w ∧ ∀ x n, Relates E g x n ↔
      E x a ∧ E n w ∧ P x n ∧ ∀ j, E j w → P x j → ¬ E j n := by
  let Q (x n : M) : Prop := P x n ∧ ∀ j, E j w → P x j → ¬ E j n
  have hQ : FO E (fun v : Fin 2 → M => Q (v 0) (v 1)) := by
    let x : M ⊕ Fin 2 := Sum.inr 0
    let n : M ⊕ Fin 2 := Sum.inr 1
    let h := ((fo_mem (E := E) fresh (Sum.inl w)).imp
      ((hP.eval₂ (older x) fresh).imp (fo_mem fresh (older n)).not)).forall₁
    exact ((hP.eval₂ x n).and h).congr (fun v => by simp [Q, x, n])
  refine definable_function_graph hZ hQ fun x hx => ?_
  have hdef : FO E (fun v : Fin 1 → M => P x (v 0)) := hP.eval₂ (Sum.inl x) (Sum.inr 0)
  exact least_member hZ (ordinal_members_trichotomy hZ (omega_isOrdinal hZ hw)) hdef (htotal x hx)

def ColorHit (a r lower upper d f x n : M) : Prop :=
  ∃ l u z, E l a ∧ E u a ∧ E z d ∧ Relates E lower x l ∧ Relates E upper x u ∧
    Relates E r l z ∧ l ≠ z ∧ Relates E r z u ∧ z ≠ u ∧ Relates E f z n

theorem fo_colorHit (a r lower upper d f : M) (x n : M ⊕ V) :
    FO E (fun v => ColorHit (E := E) a r lower upper d f (value v x) (value v n)) := by
  let l : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older (older fresh)
  let u : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older fresh
  let z : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let x' := older (older (older x))
  let n' := older (older (older n))
  have h := (fo_mem (E := E) l (Sum.inl a)).and ((fo_mem u (Sum.inl a)).and
    ((fo_mem z (Sum.inl d)).and ((fo_relates (Sum.inl lower) x' l).and
      ((fo_relates (Sum.inl upper) x' u).and ((fo_relates (Sum.inl r) l z).and
        ((fo_eq l z).not.and ((fo_relates (Sum.inl r) z u).and
          ((fo_eq z u).not.and (fo_relates (Sum.inl f) z n')))))))))
  exact h.exists₁.exists₁.exists₁.congr (fun v => by simp [ColorHit, l, u, z, x', n'])

theorem functionFrom_member_values {g t a : M} (hg : FunctionFrom E g t a) :
    ∀ x : Members E t, ∃ y : Members E a, Relates E g x.val y.val := by
  intro x
  obtain ⟨y, ⟨hy, hr⟩, _⟩ := hg.2 x.val x.property
  exact ⟨⟨y, hy⟩, hr⟩

theorem inBasicOpen_some {X : Type} (r : X → X → Prop) (l u z : X) :
    InBasicOpen r (some l) (some u) z ↔ r l z ∧ l ≠ z ∧ r z u ∧ z ≠ u := by
  simp [InBasicOpen, and_assoc]

/-- A coded extension induces a coded specializing function on the nodes.
The least color whose dense point meets a block is definable using the
extension and the injection witnessing internal countability. -/
theorem internal_specializes_of_extension (hZ : ModelsZFC E)
    {w a t p q lower upper : M}
    (hw : IsOmega E w)
    (hlower : FunctionFrom E lower t a) (hupper : FunctionFrom E upper t a)
    (hblock : ∀ x, E x t → ∀ l u, E l a → E u a →
      Relates E lower x l → Relates E upper x u →
      ∃ m, E m a ∧ Relates E p l m ∧ l ≠ m ∧ Relates E p m u ∧ m ≠ u)
    (hsep : ∀ x y, E x t → E y t → Relates E q x y →
      ∀ u l, E u a → E l a → Relates E upper x u → Relates E lower y l → Relates E p u l)
    (hex : HasSeparableExtension E w p a) :
    ∃ g, FunctionFrom E g t w ∧ ∀ x y n, E x t → E y t → Relates E q x y →
      Relates E g x n → Relates E g y n → False := by
  obtain ⟨r, d, _, hlin, hExtends, ⟨f, hf, hinj⟩, hd⟩ := hex
  have hhit (x : M) (hx : E x t) :
      ∃ n, E n w ∧ ColorHit (E := E) a r lower upper d f x n := by
    obtain ⟨l, hl⟩ := functionFrom_member_values hlower ⟨x, hx⟩
    obtain ⟨u, hu⟩ := functionFrom_member_values hupper ⟨x, hx⟩
    obtain ⟨m, hm, hlm, hlm', hmu, hmu'⟩ := hblock x hx l.val u.val l.property u.property hl hu
    have hm' : InBasicOpen (OnMembers E a r) (some l) (some u) ⟨m, hm⟩ := by
      have hh : Relates E r l.val m ∧ l.val ≠ m ∧ Relates E r m u.val ∧ m ≠ u.val :=
        ⟨hExtends l ⟨m, hm⟩ hlm, hlm', hExtends ⟨m, hm⟩ u hmu, hmu'⟩
      rw [inBasicOpen_some]
      simpa [OnMembers, Subtype.ext_iff] using hh
    obtain ⟨z, hz, hz'⟩ := hd.2 (some l) (some u) ⟨⟨m, hm⟩, hm'⟩
    have hinterval : Relates E r l.val z.val ∧ l.val ≠ z.val ∧
        Relates E r z.val u.val ∧ z.val ≠ u.val := by
      simpa [OnMembers, Subtype.ext_iff] using (inBasicOpen_some _ _ _ _).mp hz'
    obtain ⟨n, ⟨hn, hzcode⟩, _⟩ := hf.2 z.val hz
    exact ⟨n, hn, l.val, u.val, z.val, l.property, u.property, hz, hl, hu,
      hinterval.1, hinterval.2.1, hinterval.2.2.1, hinterval.2.2.2, hzcode⟩
  have hdef : FO E (fun v : Fin 2 → M => ColorHit (E := E) a r lower upper d f (v 0) (v 1)) :=
    fo_colorHit a r lower upper d f (Sum.inr 0) (Sum.inr 1)
  obtain ⟨g, hg, hgraph⟩ := least_omega_graph hZ hw hdef hhit
  refine ⟨g, hg, fun x y n hx hy hxy hxn hyn => ?_⟩
  obtain ⟨lx, ux, zx, hlx, hux, hzx, _, hUx, _, _, hzxux, _, hzxcode⟩ :=
    ((hgraph _ _).mp hxn).2.2.1
  obtain ⟨ly, uy, zy, hly, _, hzy, hLy, _, hlyzy, hneq, _, _, hzycode⟩ :=
    ((hgraph _ _).mp hyn).2.2.1
  obtain rfl := hinj _ _ _ hzxcode hzycode
  let z : Members E a := ⟨zx, hd.1 zx hzx⟩
  let l : Members E a := ⟨ly, hly⟩
  let u : Members E a := ⟨ux, hux⟩
  have hul : OnMembers E a r u l := hExtends u l (hsep x y hx hy hxy ux ly hux hly hUx hLy)
  have hzl : OnMembers E a r z l := hlin.trans z u l hzxux hul
  exact hneq (congrArg Subtype.val (hlin.antisymm l z hlyzy hzl))

/-- Choosing one point from each member of a coded countable family produces
an internally countable dense set if the family refines the basic opens. -/
theorem dense_set_of_internal_countable_basis (hZ : ModelsZFC E)
    {w a r B : M} (hw : IsOmega E w) (hB : Injects E B w)
    (hmembers : ∀ b, E b B → SubsetOf E b a ∧ ∃ z, E z b)
    (hrefine : ∀ lo hi : Option (Members E a),
      (∃ x, InBasicOpen (OnMembers E a r) lo hi x) →
        ∃ b, E b B ∧ ∀ z : Members E a, E z.val b →
          InBasicOpen (OnMembers E a r) lo hi z) :
    ∃ d, Injects E d w ∧ DenseInOrder E a r d := by
  obtain ⟨u, f, _, hf, hselect⟩ := hZ.choice B (fun b hb => (hmembers b hb).2)
  let Vals (z : M) : Prop := ∃ b, E b B ∧ Relates E f b z
  have hvals : FO E (fun v : Fin 1 → M => Vals (v 0)) :=
    ((fo_mem fresh (Sum.inl B)).and
      (fo_relates (Sum.inl f) fresh (older (Sum.inr 0)))).exists₁.congr
        (fun v => by simp [Vals])
  obtain ⟨d, hd⟩ := separate hZ (P := Vals) hvals u
  have hsub : SubsetOf E d a := by
    intro z hz
    obtain ⟨_, b, hb, hfb⟩ := (hd z).mp hz
    exact (hmembers b hb).1 z (hselect b z hfb)
  refine ⟨d, ?_, hsub, ?_⟩
  · obtain ⟨g, hg, hinj⟩ := hB
    let Hit (z n : M) : Prop := ∃ b, E b B ∧ Relates E f b z ∧ Relates E g b n
    have hHit : FO E (fun v : Fin 2 → M => Hit (v 0) (v 1)) :=
      ((fo_mem fresh (Sum.inl B)).and
        ((fo_relates (Sum.inl f) fresh (older (Sum.inr 0))).and
          (fo_relates (Sum.inl g) fresh (older (Sum.inr 1))))).exists₁.congr
            (fun v => by simp [Hit])
    have htotal (z : M) (hz : E z d) : ∃ n, E n w ∧ Hit z n := by
      obtain ⟨_, b, hb, hfb⟩ := (hd z).mp hz
      obtain ⟨n, ⟨hn, hgn⟩, _⟩ := hg.2 b hb
      exact ⟨n, hn, b, hb, hfb, hgn⟩
    obtain ⟨p, hp, hgraph⟩ := least_omega_graph hZ hw hHit htotal
    refine ⟨p, hp, fun x y n hxn hyn => ?_⟩
    have hx := (hgraph x n).mp hxn
    have hy := (hgraph y n).mp hyn
    obtain ⟨b, hb, hbx, hbn⟩ := hx.2.2.1
    obtain ⟨c, _, hcy, hcn⟩ := hy.2.2.1
    obtain rfl := hinj _ _ _ hbn hcn
    exact (hf.2 b hb).unique ⟨((hd x).mp hx.1).1, hbx⟩ ⟨((hd y).mp hy.1).1, hcy⟩
  · intro lo hi hne
    obtain ⟨b, hb, href⟩ := hrefine lo hi hne
    obtain ⟨z, ⟨hzu, hfb⟩, _⟩ := hf.2 b hb
    have hz := (hd z).mpr ⟨hzu, b, hb, hfb⟩
    exact ⟨⟨z, hsub z hz⟩, hz, href _ (hselect b z hfb)⟩

def LexLess (w x y : M) : Prop :=
  ∃ n, E n w ∧ ¬ E n x ∧ E n y ∧ ∀ j, E j n → (E j x ↔ E j y)

theorem fo_lexLess (w : M) (x y : M ⊕ V) :
    FO E (fun v => LexLess (E := E) w (value v x) (value v y)) := by
  let n : M ⊕ (V ⊕ Unit) := fresh
  let h := ((fo_mem (E := E) fresh (older n)).imp
    ((fo_mem fresh (older (older x))).iff (fo_mem fresh (older (older y))))).forall₁
  exact ((fo_mem n (Sum.inl w)).and
    ((fo_mem n (older x)).not.and ((fo_mem n (older y)).and h))).exists₁.congr
      (fun v => by simp [LexLess, n])

theorem LexLess.irrefl (w x : M) : ¬ LexLess (E := E) w x x := by
  rintro ⟨_, _, hn, hx, _⟩
  exact hn hx

theorem LexLess.trans {w x y z : M} (hZ : ModelsZFC E) (hw : IsOmega E w)
    (hxy : LexLess (E := E) w x y) (hyz : LexLess (E := E) w y z) :
    LexLess (E := E) w x z := by
  obtain ⟨n, hn, hnx, hny, hp⟩ := hxy
  obtain ⟨m, hm, hmy, hmz, hq⟩ := hyz
  have ho := omega_isOrdinal hZ hw
  rcases ordinal_members_trichotomy hZ ho n m hn hm with rfl | hnm | hmn
  · exact (hmy hny).elim
  · exact ⟨n, hn, hnx, (hq n hnm).mp hny, fun j hj =>
      (hp j hj).trans (hq j (ho.2 m hm n hnm j hj))⟩
  · exact ⟨m, hm, fun h => hmy ((hp m hmn).mp h), hmz, fun j hj =>
      (hp j (ho.2 n hn m hmn j hj)).trans (hq j hj)⟩

theorem lex_trichotomy (hZ : ModelsZFC E) {w x y : M} (hw : IsOmega E w)
    (hx : SubsetOf E x w) (hy : SubsetOf E y w) :
    x = y ∨ LexLess (E := E) w x y ∨ LexLess (E := E) w y x := by
  classical
  by_cases he : x = y
  · exact Or.inl he
  have hd : ∃ n, E n w ∧ ¬ (E n x ↔ E n y) := by
    by_contra! h
    apply he (hZ.extensionality x y fun n => ?_)
    exact ⟨fun hnx => (h n (hx n hnx)).mp hnx, fun hny => (h n (hy n hny)).mpr hny⟩
  have ho := omega_isOrdinal hZ hw
  have hDef : FO E (fun v : Fin 1 → M => ¬ (E (v 0) x ↔ E (v 0) y)) :=
    ((fo_mem (Sum.inr 0) (Sum.inl x)).iff (fo_mem (Sum.inr 0) (Sum.inl y))).not
  obtain ⟨n, ⟨hn, hdiff, hleast⟩, _⟩ :=
    least_member hZ (ordinal_members_trichotomy hZ ho)
      (P := fun n => ¬ (E n x ↔ E n y)) hDef hd
  have hprefix (j : M) (hj : E j n) : E j x ↔ E j y :=
    of_not_not fun h => hleast j (ho.1 n hn j hj) h hj
  by_cases hnx : E n x
  · exact Or.inr (Or.inr ⟨n, hn, fun hny => hdiff ⟨fun _ => hny, fun _ => hnx⟩,
      hnx, fun j hj => (hprefix j hj).symm⟩)
  · exact Or.inr (Or.inl ⟨n, hn, hnx,
      by_contradiction fun hny => hdiff ⟨fun h => (hnx h).elim, fun h => (hny h).elim⟩, hprefix⟩)

def LexThrough (w reals f x y : M) : Prop :=
  ∃ u v, E u reals ∧ E v reals ∧ Relates E f x u ∧ Relates E f y v ∧
    (u = v ∨ LexLess (E := E) w u v)

theorem fo_lexThrough (w reals f : M) (x y : M ⊕ V) :
    FO E (fun v => LexThrough (E := E) w reals f (value v x) (value v y)) := by
  let u : M ⊕ ((V ⊕ Unit) ⊕ Unit) := older fresh
  let z : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_mem (E := E) u (Sum.inl reals)).and ((fo_mem z (Sum.inl reals)).and
    ((fo_relates (Sum.inl f) (older (older x)) u).and
      ((fo_relates (Sum.inl f) (older (older y)) z).and ((fo_eq u z).or (fo_lexLess w u z)))))
  exact h.exists₁.exists₁.congr (fun v => by simp [LexThrough, u, z])

theorem internal_linear_extension_of_powerset_labeling (hZ : ModelsZFC E)
    {w a reals p f : M} (hw : IsOmega E w) (hpow : PowerSetOf E reals w)
    (hf : FunctionFrom E f a reals)
    (hinj : ∀ x y u, Relates E f x u → Relates E f y u → x = y)
    (hmono : ∀ x y u v, OnMembers E a p x y →
      Relates E f x.val u → Relates E f y.val v → SubsetOf E u v) :
    ∃ r, RelationOn E r a a ∧ IsLinearOrder (Members E a) (OnMembers E a r) ∧
      (∀ x y, OnMembers E a p x y → OnMembers E a r x y) ∧
      (∀ x y : Members E a, OnMembers E a r x y ↔ LexThrough (E := E) w reals f x.val y.val) := by
  have hFO : FO E (fun v : Fin 2 → M => LexThrough (E := E) w reals f (v 0) (v 1)) :=
    fo_lexThrough w reals f (Sum.inr 0) (Sum.inr 1)
  obtain ⟨r, hr, hrel⟩ := definable_relation_graph hZ a a hFO
  have hcode (x y : Members E a) : OnMembers E a r x y ↔
      LexThrough (E := E) w reals f x.val y.val :=
    (hrel x.val y.val).trans (by simp [x.property, y.property])
  choose label hlabel using functionFrom_member_values hf
  have hchar (x y : Members E a) : OnMembers E a r x y ↔
      (label x).val = (label y).val ∨ LexLess (E := E) w (label x).val (label y).val := by
    rw [hcode]
    constructor
    · rintro ⟨u, v, hu, hv, hxu, hyv, h⟩
      have hu' := (hf.2 x.val x.property).unique ⟨hu, hxu⟩ ⟨(label x).property, hlabel x⟩
      have hv' := (hf.2 y.val y.property).unique ⟨hv, hyv⟩ ⟨(label y).property, hlabel y⟩
      simpa [hu', hv'] using h
    · intro h
      exact ⟨(label x).val, (label y).val, (label x).property, (label y).property, hlabel x, hlabel y, h⟩
  have hsub (x : Members E a) := (hpow (label x).val).mp (label x).property
  have hEq (x y : Members E a) (he : (label x).val = (label y).val) : x = y :=
    Subtype.ext (hinj _ _ _ (hlabel x) (he.symm ▸ hlabel y))
  refine ⟨r, hr, ?_, ?_, hcode⟩
  · refine { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }
    · intro x
      exact (hchar x x).mpr (Or.inl rfl)
    · intro x y z hxy hyz
      apply (hchar x z).mpr
      rcases (hchar x y).mp hxy with he | h
      · exact he.symm ▸ (hchar y z).mp hyz
      rcases (hchar y z).mp hyz with he | h'
      · exact Or.inr (he ▸ h)
      · exact Or.inr (LexLess.trans hZ hw h h')
    · intro x y hxy hyx
      rcases (hchar x y).mp hxy with he | h
      · exact hEq x y he
      rcases (hchar y x).mp hyx with he | h'
      · exact hEq x y he.symm
      · exact (LexLess.irrefl w _ (LexLess.trans hZ hw h h')).elim
    · intro x y
      rcases lex_trichotomy hZ hw (hsub x) (hsub y) with he | h | h
      · exact Or.inl ((hchar x y).mpr (Or.inl he))
      · exact Or.inl ((hchar x y).mpr (Or.inr h))
      · exact Or.inr ((hchar y x).mpr (Or.inr h))
  · intro x y hxy
    have hs := hmono x y (label x).val (label y).val hxy (hlabel x) (hlabel y)
    rcases lex_trichotomy hZ hw (hsub x) (hsub y) with he | h | ⟨n, _, hny, hnx, _⟩
    · exact (hchar x y).mpr (Or.inl he)
    · exact (hchar x y).mpr (Or.inr h)
    · exact (hny (hs n hnx)).elim

theorem mem_asymm (hZ : ModelsZFC E) {x y : M} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨p, hp⟩ := hZ.pairing x y
  have hx := (hp x).mpr (Or.inl rfl)
  have hy := (hp y).mpr (Or.inr rfl)
  obtain ⟨m, hm, hmin⟩ := hZ.foundation p ⟨x, hx⟩
  rcases (hp m).mp hm with rfl | rfl
  · exact hmin y hyx hy
  · exact hmin x hxy hx

def PrefixAgrees (n x y : M) : Prop := ∀ j, E j n → (E j x ↔ E j y)

theorem fo_prefixAgrees (n x y : M ⊕ V) :
    FO E (fun v => PrefixAgrees (E := E) (value v n) (value v x) (value v y)) :=
  ((fo_mem fresh (older n)).imp
    ((fo_mem fresh (older x)).iff (fo_mem fresh (older y)))).forall₁.congr
      (fun v => by simp [PrefixAgrees])

theorem basicOpen_contains_prefix {X : Type} (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (b : X → M) (hb : Function.Injective b) (r : X → X → Prop)
    (hchar : ∀ x y, r x y ↔ b x = b y ∨ LexLess (E := E) w (b x) (b y))
    (lo hi : Option X) (x : X) (hx : InBasicOpen r lo hi x) :
    ∃ n, E n w ∧ ∀ y, PrefixAgrees (E := E) n (b x) (b y) → InBasicOpen r lo hi y := by
  have hstrict (s t : X) : r s t ∧ s ≠ t ↔ LexLess (E := E) w (b s) (b t) := by
    constructor
    · rintro ⟨hle, hne⟩
      exact ((hchar s t).mp hle).resolve_left (fun h => hne (hb h))
    · exact fun h => ⟨(hchar s t).mpr (Or.inr h), fun he => LexLess.irrefl w _ (he ▸ h)⟩
  have hleft : ∃ n, E n w ∧ ∀ y, PrefixAgrees (E := E) n (b x) (b y) →
      ∀ l ∈ lo, r l y ∧ l ≠ y := by
    cases lo with
    | none =>
      obtain ⟨n, hn, _⟩ := hw.1.1
      exact ⟨n, hn, by simp⟩
    | some l =>
      obtain ⟨k, hk, hkl, hkx, hkprefix⟩ := (hstrict l x).mp (hx.1 l (by simp))
      obtain ⟨n, hn, hs⟩ := hw.1.2 k hk
      refine ⟨n, hn, fun y hprefix j hj => ?_⟩
      obtain rfl : l = j := by simpa using hj
      exact (hstrict l y).mpr ⟨k, hk, hkl, (hprefix k ((hs k).mpr (Or.inr rfl))).mp hkx,
        fun i hi => (hkprefix i hi).trans (hprefix i ((hs i).mpr (Or.inl hi)))⟩
  have hright : ∃ n, E n w ∧ ∀ y, PrefixAgrees (E := E) n (b x) (b y) →
      ∀ h ∈ hi, r y h ∧ y ≠ h := by
    cases hi with
    | none =>
      obtain ⟨n, hn, _⟩ := hw.1.1
      exact ⟨n, hn, by simp⟩
    | some h =>
      obtain ⟨k, hk, hkx, hkh, hkprefix⟩ := (hstrict x h).mp (hx.2 h (by simp))
      obtain ⟨n, hn, hs⟩ := hw.1.2 k hk
      refine ⟨n, hn, fun y hprefix j hj => ?_⟩
      obtain rfl : h = j := by simpa using hj
      exact (hstrict y h).mpr ⟨k, hk, fun hh => hkx ((hprefix k ((hs k).mpr (Or.inr rfl))).mpr hh),
        hkh, fun i hi => (hprefix i ((hs i).mpr (Or.inl hi))).symm.trans (hkprefix i hi)⟩
  obtain ⟨m, hm, hml⟩ := hleft
  obtain ⟨n, hn, hnr⟩ := hright
  have ho := omega_isOrdinal hZ hw
  rcases ordinal_members_trichotomy hZ ho m n hm hn with rfl | hmn | hnm
  · exact ⟨m, hm, fun y h => ⟨hml y h, hnr y h⟩⟩
  · exact ⟨n, hn, fun y h => ⟨hml y (fun j hj => h j (ho.2 n hn m hmn j hj)), hnr y h⟩⟩
  · exact ⟨m, hm, fun y h => ⟨hml y h, hnr y (fun j hj => h j (ho.2 m hm n hnm j hj))⟩⟩

def PrefixMaximum (w c n : M) : Prop :=
  E n w ∧ E n c ∧ ∀ j, E j c → ¬ E n j

def MatchesPrefix (reals f n c x : M) : Prop :=
  ∃ z, E z reals ∧ Relates E f x z ∧ PrefixAgrees (E := E) n z c

def PrefixCylinder (w a reals f c b : M) : Prop :=
  ∃ n, PrefixMaximum (E := E) w c n ∧
    ∀ x, E x b ↔ E x a ∧ MatchesPrefix (E := E) reals f n c x

theorem fo_prefixMax (w : M) (c n : M ⊕ V) :
    FO E (fun v => PrefixMaximum (E := E) w (value v c) (value v n)) := by
  have h := ((fo_mem (E := E) fresh (older c)).imp (fo_mem (older n) fresh).not).forall₁
  exact ((fo_mem n (Sum.inl w)).and ((fo_mem n c).and h)).congr
    (fun v => by simp [PrefixMaximum])

theorem fo_matchesPrefix (reals f : M) (n c x : M ⊕ V) :
    FO E (fun v => MatchesPrefix (E := E) reals f (value v n) (value v c) (value v x)) := by
  exact ((fo_mem fresh (Sum.inl reals)).and
    ((fo_relates (Sum.inl f) (older x) fresh).and
      (fo_prefixAgrees (older n) fresh (older c)))).exists₁.congr
        (fun v => by simp [MatchesPrefix])

theorem fo_prefixCylinder (w a reals f : M) (c b : M ⊕ V) :
    FO E (fun v => PrefixCylinder (E := E) w a reals f (value v c) (value v b)) := by
  let n : M ⊕ (V ⊕ Unit) := fresh
  have h := ((fo_mem (E := E) fresh (older (older b))).iff
    ((fo_mem fresh (Sum.inl a)).and (fo_matchesPrefix reals f (older n) (older (older c)) fresh))).forall₁
  exact ((fo_prefixMax w (older c) n).and h).exists₁.congr
    (fun v => by simp [PrefixCylinder, n])

theorem prefixCylinder_unique (hZ : ModelsZFC E) {w a reals f c b b' : M} (hw : IsOmega E w)
    (hb : PrefixCylinder (E := E) w a reals f c b)
    (hb' : PrefixCylinder (E := E) w a reals f c b') : b = b' := by
  obtain ⟨n, hn, hb⟩ := hb
  obtain ⟨n', hn', hb'⟩ := hb'
  rcases ordinal_members_trichotomy hZ (omega_isOrdinal hZ hw) n n' hn.1 hn'.1 with rfl | h | h
  · exact hZ.extensionality b b' fun x => (hb x).trans (hb' x).symm
  · exact (hn.2.2 n' hn'.2.1 h).elim
  · exact (hn'.2.2 n hn.2.1 h).elim

/-- A coded inclusion-monotone injection into the power set of omega gives
a coded separable extension. Finite patterns are represented by adding
the prefix length as the maximum of each pattern. -/
theorem internal_separable_extension_of_powerset_labeling (hZ : ModelsZFC E)
    {w a reals p f F : M} (hw : IsOmega E w) (hpow : PowerSetOf E reals w)
    (hf : FunctionFrom E f a reals)
    (hinj : ∀ x y u, Relates E f x u → Relates E f y u → x = y)
    (hmono : ∀ x y u v, OnMembers E a p x y →
      Relates E f x.val u → Relates E f y.val v → SubsetOf E u v)
    (hF : Injects E F w) (hFinite : ∀ n c, E n w → SubsetOf E c n → E c F) :
    HasSeparableExtension E w p a := by
  obtain ⟨r, hr, hl, hExt, hcode⟩ :=
    internal_linear_extension_of_powerset_labeling hZ hw hpow hf hinj hmono
  choose label hlabel using functionFrom_member_values hf
  let bval (x : Members E a) : M := (label x).val
  have huniq (x : Members E a) {z : M} (hz : E z reals) (hfz : Relates E f x.val z) :
      z = bval x :=
    (hf.2 x.val x.property).unique ⟨hz, hfz⟩ ⟨(label x).property, hlabel x⟩
  have hbval : Function.Injective bval := by
    intro x y he
    have hy : Relates E f y.val (bval x) := by
      rw [he]
      exact hlabel y
    exact Subtype.ext (hinj _ _ _ (hlabel x) hy)
  have hchar (x y : Members E a) : OnMembers E a r x y ↔
      bval x = bval y ∨ LexLess (E := E) w (bval x) (bval y) := by
    rw [hcode]
    constructor
    · rintro ⟨u, v, hu, hv, hxu, hyv, h⟩
      simpa [huniq x hu hxu, huniq y hv hyv] using h
    · intro h
      exact ⟨bval x, bval y, (label x).property, (label y).property, hlabel x, hlabel y, h⟩
  obtain ⟨A, hA⟩ := hZ.powerSet a
  let Q (b : M) : Prop := (∃ z, E z b) ∧ ∃ c, E c F ∧ PrefixCylinder (E := E) w a reals f c b
  have hQ : FO E (fun v : Fin 1 → M => Q (v 0)) := by
    let b : M ⊕ Fin 1 := Sum.inr 0
    exact ((fo_mem fresh (older b)).exists₁.and
      ((fo_mem fresh (Sum.inl F)).and
        (fo_prefixCylinder w a reals f fresh (older b))).exists₁).congr (fun v => by simp [Q, b])
  obtain ⟨B, hB⟩ := separate hZ (P := Q) hQ A
  have hBcount : Injects E B w := by
    obtain ⟨g, hg, hginj⟩ := hF
    let Q' (b i : M) : Prop :=
      ∃ c, E c F ∧ PrefixCylinder (E := E) w a reals f c b ∧ Relates E g c i
    have hQ' : FO E (fun v : Fin 2 → M => Q' (v 0) (v 1)) :=
      ((fo_mem fresh (Sum.inl F)).and
        ((fo_prefixCylinder w a reals f fresh (older (Sum.inr 0))).and
          (fo_relates (Sum.inl g) fresh (older (Sum.inr 1))))).exists₁.congr
            (fun v => by simp [Q'])
    have htotal (b : M) (hb : E b B) : ∃ i, E i w ∧ Q' b i := by
      obtain ⟨_, _, c, hc, hb⟩ := (hB b).mp hb
      obtain ⟨i, ⟨hi, hci⟩, _⟩ := hg.2 c hc
      exact ⟨i, hi, c, hc, hb, hci⟩
    obtain ⟨t, ht, hgraph⟩ := least_omega_graph hZ hw hQ' htotal
    refine ⟨t, ht, fun x y n hxn hyn => ?_⟩
    obtain ⟨c, _, hcx, hc⟩ := ((hgraph _ _).mp hxn).2.2.1
    obtain ⟨c', _, hcy, hc'⟩ := ((hgraph _ _).mp hyn).2.2.1
    obtain rfl := hginj _ _ _ hc hc'
    exact prefixCylinder_unique hZ hw hcx hcy
  have hrefine : ∀ lo hi : Option (Members E a),
      (∃ x, InBasicOpen (OnMembers E a r) lo hi x) →
        ∃ b, E b B ∧ ∀ z : Members E a, E z.val b →
          InBasicOpen (OnMembers E a r) lo hi z := by
    rintro lo hi ⟨x, hx⟩
    obtain ⟨n, hn, hprefix⟩ := basicOpen_contains_prefix hZ hw bval hbval _ hchar lo hi x hx
    let Pattern (j : M) : Prop := j = n ∨ E j n ∧ E j (bval x)
    have hPattern : FO E (fun v : Fin 1 → M => Pattern (v 0)) :=
      (fo_eq (Sum.inr 0) (Sum.inl n)).or
        ((fo_mem (Sum.inr 0) (Sum.inl n)).and (fo_mem (Sum.inr 0) (Sum.inl (bval x))))
    obtain ⟨c, hc⟩ := separate hZ (P := Pattern) hPattern w
    obtain ⟨m, hm, hsucc⟩ := hw.1.2 n hn
    have hcF : E c F := hFinite m c hm fun j hj =>
      (hsucc j).mpr (((hc j).mp hj).2.elim Or.inr (fun h => Or.inl h.1))
    have hcmax : PrefixMaximum (E := E) w c n := by
      refine ⟨hn, (hc n).mpr ⟨hn, Or.inl rfl⟩, fun j hj hnj => ?_⟩
      rcases ((hc j).mp hj).2 with rfl | h
      · exact mem_asymm hZ hnj hnj
      · exact mem_asymm hZ h.1 hnj
    have hxpattern : PrefixAgrees (E := E) n (bval x) c := by
      intro j hj
      refine ⟨fun h => (hc j).mpr ⟨(omega_isOrdinal hZ hw).1 n hn j hj, Or.inr ⟨hj, h⟩⟩, ?_⟩
      intro h
      rcases ((hc j).mp h).2 with rfl | h'
      · exact (mem_asymm hZ hj hj).elim
      · exact h'.2
    obtain ⟨U, hU⟩ := separate hZ (P := MatchesPrefix (E := E) reals f n c)
      (fo_matchesPrefix reals f (Sum.inl n) (Sum.inl c) (Sum.inr (0 : Fin 1))) a
    have hUx : E x.val U := (hU x.val).mpr ⟨x.property, bval x, (label x).property, hlabel x, hxpattern⟩
    refine ⟨U, (hB U).mpr ⟨(hA U).mpr (fun z hz => ((hU z).mp hz).1),
      ⟨x.val, hUx⟩, c, hcF, n, hcmax, hU⟩, ?_⟩
    intro z hz
    obtain ⟨_, v, hv, hzv, hp⟩ := (hU z.val).mp hz
    rw [huniq z hv hzv] at hp
    exact hprefix z (fun j hj => (hxpattern j hj).trans (hp j hj).symm)
  obtain ⟨d, hdc, hdd⟩ := dense_set_of_internal_countable_basis hZ hw hBcount
    (fun b hb => ⟨(hA b).mp ((hB b).mp hb).1, ((hB b).mp hb).2.1⟩) hrefine
  exact ⟨r, d, hr, hl, hExt, hdc, hdd⟩

def TagIndex (tags code n k i : M) : Prop :=
  ∃ t, E t tags ∧ OrderedPairOf E t n k ∧ Relates E code t i

def TagPresent (w reals f x k : M) : Prop :=
  k = w ∨ E k w ∧ ∃ z, E z reals ∧ Relates E f x z ∧ E k z

def LabelBit (w a reals p colors tags code f x i : M) : Prop :=
  ∃ y n k, E y a ∧ Relates E p y x ∧ Relates E colors y n ∧
    TagIndex (E := E) tags code n k i ∧ TagPresent (E := E) w reals f y k

theorem fo_tagIndex (tags code : M) (n k i : M ⊕ V) :
    FO E (fun v => TagIndex (E := E) tags code (value v n) (value v k) (value v i)) :=
  ((fo_mem fresh (Sum.inl tags)).and
    ((fo_orderedPair fresh (older n) (older k)).and
      (fo_relates (Sum.inl code) fresh (older i)))).exists₁.congr
        (fun v => by simp [TagIndex])

theorem fo_tagPresent (w reals f : M) (x k : M ⊕ V) :
    FO E (fun v => TagPresent (E := E) w reals f (value v x) (value v k)) := by
  have h := ((fo_mem (E := E) fresh (Sum.inl reals)).and
    ((fo_relates (Sum.inl f) (older x) fresh).and (fo_mem (older k) fresh))).exists₁
  exact ((fo_eq k (Sum.inl w)).or ((fo_mem k (Sum.inl w)).and h)).congr
    (fun v => by simp [TagPresent])

theorem fo_labelBit (w a reals p colors tags code f : M) (x i : M ⊕ V) :
    FO E (fun v => LabelBit (E := E) w a reals p colors tags code f (value v x) (value v i)) := by
  let y : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older (older fresh)
  let n : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older fresh
  let k : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let x' := older (older (older x))
  let i' := older (older (older i))
  have h := (fo_mem (E := E) y (Sum.inl a)).and ((fo_relates (Sum.inl p) y x').and
    ((fo_relates (Sum.inl colors) y n).and
      ((fo_tagIndex tags code n k i').and (fo_tagPresent w reals f y k))))
  exact h.exists₁.exists₁.exists₁.congr (fun v => by simp [LabelBit, y, n, k, x', i'])

theorem tagIndex_exists {w tags code : M}
    (htagTotal : ∀ n k, E n w → (E k w ∨ k = w) →
      ∃ t, E t tags ∧ OrderedPairOf E t n k)
    (hcode : FunctionFrom E code tags w) {n k : M}
    (hn : E n w) (hk : E k w ∨ k = w) :
    ∃ i, E i w ∧ TagIndex (E := E) tags code n k i := by
  obtain ⟨t, ht, hpair⟩ := htagTotal n k hn hk
  obtain ⟨i, ⟨hi, hti⟩, _⟩ := hcode.2 t ht
  exact ⟨i, hi, t, ht, hpair, hti⟩

theorem tagIndex_injective {tags code : M}
    (hcode : ∀ x y z, Relates E code x z → Relates E code y z → x = y)
    {n k n' k' i : M} (h : TagIndex (E := E) tags code n k i)
    (h' : TagIndex (E := E) tags code n' k' i) : n = n' ∧ k = k' := by
  obtain ⟨t, _, ht, hti⟩ := h
  obtain ⟨t', _, ht', hti'⟩ := h'
  obtain rfl := hcode t t' i hti hti'
  exact orderedPair_components ht ht'

theorem definable_powerset_function (hZ : ModelsZFC E) {w reals a : M}
    (hpow : PowerSetOf E reals w) {Bit : M → M → Prop}
    (hbit : ∀ {V : Type} (x i : M ⊕ V), FO E (fun v => Bit (value v x) (value v i))) :
    ∃ f, FunctionFrom E f a reals ∧ ∀ x z, Relates E f x z ↔
      E x a ∧ E z reals ∧ ∀ i, E i z ↔ E i w ∧ Bit x i := by
  have hP : FO E (fun v : Fin 2 → M => ∀ i, E i (v 1) ↔ E i w ∧ Bit (v 0) i) :=
    ((fo_mem fresh (older (Sum.inr 1))).iff ((fo_mem fresh (Sum.inl w)).and
      (hbit (older (Sum.inr 0)) fresh))).forall₁.congr (fun v => by simp)
  apply definable_function_graph hZ hP
  intro x _
  obtain ⟨z, hz⟩ := separate hZ (P := Bit x) (hbit (Sum.inl x) (Sum.inr 0)) w
  refine ⟨z, ⟨(hpow z).mpr (fun i hi => ((hz i).mp hi).1), hz⟩, ?_⟩
  exact fun z' hz' => hZ.extensionality z' z (fun i => (hz'.2 i).trans (hz i).symm)

/-- Within the model, label a node by the tags and labels of its predecessors.
Along each predecessor chain, the specializing colors identify unique nodes. -/
theorem internal_labeling_of_specialization (hZ : ModelsZFC E)
    {w a reals p colors tags : M} (hpow : PowerSetOf E reals w)
    (hp : IsPartialOrder (Members E a) (OnMembers E a p))
    (htree : ∀ x y z, OnMembers E a p x z → OnMembers E a p y z →
      OnMembers E a p x y ∨ OnMembers E a p y x)
    (hlabels : Injects E a reals) (hcolors : FunctionFrom E colors a w)
    (hspecial : ∀ (x y : Members E a) n, x ≠ y → OnMembers E a p x y →
      Relates E colors x.val n → Relates E colors y.val n → False)
    (htags : Injects E tags w)
    (htagTotal : ∀ n k, E n w → (E k w ∨ k = w) →
      ∃ t, E t tags ∧ OrderedPairOf E t n k) :
    ∃ f, FunctionFrom E f a reals ∧
      (∀ x y z, Relates E f x z → Relates E f y z → x = y) ∧
      (∀ x y u v, OnMembers E a p x y →
        Relates E f x.val u → Relates E f y.val v → SubsetOf E u v) := by
  obtain ⟨f₀, hf₀, hf₀inj⟩ := hlabels
  obtain ⟨code, hcode, hcodeInj⟩ := htags
  have pred_unique {x y z : Members E a} {n : M}
      (hx : OnMembers E a p x z) (hy : OnMembers E a p y z)
      (hn : Relates E colors x.val n) (hn' : Relates E colors y.val n) : x = y := by
    by_contra hne
    rcases htree x y z hx hy with h | h
    · exact hspecial x y n hne h hn hn'
    · exact hspecial y x n (Ne.symm hne) h hn' hn
  let Bit (x i : M) := LabelBit (E := E) w a reals p colors tags code f₀ x i
  have bit_at {x y : Members E a} {n k i : M} (hy : OnMembers E a p y x)
      (hn : Relates E colors y.val n) (hi : TagIndex (E := E) tags code n k i) :
      Bit x.val i ↔ TagPresent (E := E) w reals f₀ y.val k := by
    constructor
    · rintro ⟨z, n', k', hz, hpz, hc, hi', hpresent⟩
      obtain ⟨rfl, rfl⟩ := tagIndex_injective hcodeInj hi' hi
      have hzy : (⟨z, hz⟩ : Members E a) = y := pred_unique hpz hy hc hn
      exact congrArg Subtype.val hzy ▸ hpresent
    · intro h
      exact ⟨y.val, n, k, y.property, hy, hn, hi, h⟩
  obtain ⟨f, hf, hgraph⟩ := definable_powerset_function hZ hpow (a := a)
    (fo_labelBit w a reals p colors tags code f₀)
  have below_of_same (x y : Members E a) (z : M)
      (hx : Relates E f x.val z) (hy : Relates E f y.val z) : OnMembers E a p x y := by
    obtain ⟨n, ⟨hn, hxn⟩, _⟩ := hcolors.2 x.val x.property
    obtain ⟨i, hi, htag⟩ := tagIndex_exists htagTotal hcode hn (Or.inr rfl)
    have sameBits (j : M) (hj : E j w) : Bit x.val j ↔ Bit y.val j := by
      simpa only [hj, true_and] using
        (((hgraph _ _).mp hx).2.2 j).symm.trans (((hgraph _ _).mp hy).2.2 j)
    have hbit : Bit x.val i := (bit_at (hp.refl x) hxn htag).mpr (Or.inl rfl)
    obtain ⟨t, n', k, ht, hty, htn, htag', _⟩ := (sameBits i hi).mp hbit
    have hn' : n' = n := (tagIndex_injective hcodeInj htag' htag).1
    subst n'
    let t' : Members E a := ⟨t, ht⟩
    obtain ⟨u, ⟨hu, hxu⟩, _⟩ := hf₀.2 x.val x.property
    obtain ⟨v, ⟨hv, htv⟩, _⟩ := hf₀.2 t ht
    have hval (s : Members E a) (m l : M) (hm : E m w) (hl : E l reals)
        (hsl : Relates E f₀ s.val l) : TagPresent (E := E) w reals f₀ s.val m ↔ E m l := by
      constructor
      · rintro (rfl | ⟨_, l', hl', hsl', hm'⟩)
        · exact (mem_asymm hZ hm hm).elim
        · have he := (hf₀.2 s.val s.property).unique ⟨hl', hsl'⟩ ⟨hl, hsl⟩
          exact he ▸ hm'
      · exact fun h => Or.inr ⟨hm, l, hl, hsl, h⟩
    have huv : u = v := by
      apply hZ.extensionality
      intro m
      by_cases hm : E m w
      · obtain ⟨j, hj, htj⟩ := tagIndex_exists htagTotal hcode hn (Or.inl hm)
        exact (hval x m u hm hu hxu).symm.trans
          ((bit_at (hp.refl x) hxn htj).symm.trans ((sameBits j hj).trans
            ((bit_at (y := t') hty htn htj).trans (hval t' m v hm hv htv))))
      · exact ⟨fun h => (hm ((hpow u).mp hu m h)).elim, fun h => (hm ((hpow v).mp hv m h)).elim⟩
    have he := hf₀inj x.val t u hxu (huv.symm ▸ htv)
    have he' : x = t' := Subtype.ext he
    exact he'.symm ▸ hty
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y z hxf hyf
    let x' : Members E a := ⟨x, ((hgraph _ _).mp hxf).1⟩
    let y' : Members E a := ⟨y, ((hgraph _ _).mp hyf).1⟩
    exact congrArg Subtype.val (hp.antisymm x' y'
      (below_of_same x' y' z hxf hyf) (below_of_same y' x' z hyf hxf))
  · intro x y u v hxy hu hv i hi
    obtain ⟨hiw, t, n, k, ht, htx, htn, htag, hpresent⟩ :=
      (((hgraph _ _).mp hu).2.2 i).mp hi
    exact (((hgraph _ _).mp hv).2.2 i).mpr ⟨hiw, t, n, k, ht,
      hp.trans ⟨t, ht⟩ x y htx hxy, htn, htag, hpresent⟩

def IsSuccessor (n s : M) : Prop := ∀ j, E j s ↔ E j n ∨ j = n

theorem fo_successor (n s : M ⊕ V) :
    FO E (fun v => IsSuccessor (E := E) (value v n) (value v s)) :=
  ((fo_mem fresh (older s)).iff
    ((fo_mem fresh (older n)).or (fo_eq fresh (older n)))).forall₁.congr
      (fun v => by simp [IsSuccessor])

theorem fo_relationOn (g a b : M ⊕ V) :
    FO E (fun v => RelationOn E (value v g) (value v a) (value v b)) := by
  let p : M ⊕ (V ⊕ Unit) := fresh
  let x : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let y : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_mem (E := E) (older x) (older (older (older a)))).and
    ((fo_mem y (older (older (older b)))).and (fo_orderedPair (older (older p)) (older x) y))
  exact ((fo_mem p (older g)).imp h.exists₁.exists₁).forall₁.congr
    (fun v => by simp [RelationOn, p, x, y])

theorem fo_functionFrom (g a b : M ⊕ V) :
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

theorem relates_mem {r a b x y : M} (hr : RelationOn E r a b) (h : Relates E r x y) :
    E x a ∧ E y b := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨u, v, hu, hv, huv⟩ := hr p hp
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp' huv
  exact ⟨hu, hv⟩

theorem functionFrom_relates {f a b x y : M} (hf : FunctionFrom E f a b)
    (h : Relates E f x y) : E x a ∧ E y b :=
  relates_mem hf.1 h

theorem functionFrom_value_unique {f a b x y z : M} (hf : FunctionFrom E f a b)
    (hy : Relates E f x y) (hz : Relates E f x z) : y = z :=
  (hf.2 x (functionFrom_relates hf hy).1).unique
    ⟨(functionFrom_relates hf hy).2, hy⟩ ⟨(functionFrom_relates hf hz).2, hz⟩

theorem exists_adjoin (hZ : ModelsZFC E) (a x : M) :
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

theorem IsSuccessor.unique (hZ : ModelsZFC E) {n s t : M}
    (hs : IsSuccessor (E := E) n s) (ht : IsSuccessor (E := E) n t) : s = t :=
  hZ.extensionality s t (fun j => (hs j).trans (ht j).symm)

theorem mem_irrefl (hZ : ModelsZFC E) (x : M) : ¬ E x x :=
  fun hx => mem_asymm hZ hx hx

theorem FO.bex (a : M) {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
    FO E (fun v => ∃ x, E x a ∧ P (Sum.elim v (fun _ : Unit => x))) :=
  ((fo_mem fresh (Sum.inl a)).and hP).exists₁

theorem FO.ball (a : M) {P : ((V ⊕ Unit) → M) → Prop} (hP : FO E P) :
    FO E (fun v => ∀ x, E x a → P (Sum.elim v (fun _ : Unit => x))) :=
  ((fo_mem fresh (Sum.inl a)).imp hP).forall₁

theorem exists_product (hZ : ModelsZFC E) (a b : M) :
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
theorem definable_choice_function (hZ : ModelsZFC E) {a b : M} {P : M → M → Prop}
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

def InternalWellOrdered (r s : M) : Prop :=
  ∀ u, SubsetOf E u s → (∃ x, E x u) →
    ∃ x, E x u ∧ ∀ y, E y u → ¬ Relates E r y x

def StrictBound (q r s b : M) : Prop :=
  E b q ∧ ∀ x, E x s → Relates E r x b

def InternalNode (q r s : M) : Prop :=
  SubsetOf E s q ∧ InternalWellOrdered (E := E) r s ∧
    ∃ b, StrictBound (E := E) q r s b

def ModelEndExt (r s t : M) : Prop :=
  SubsetOf E s t ∧ ∀ x y, E x s → E y t → Relates E r y x → E y s

def BelowCeiling (q r s c : M) : Prop :=
  ∃ b, StrictBound (E := E) q r s b ∧ Relates E r b c

theorem fo_nonempty (s : M ⊕ V) : FO E (fun v => ∃ x, E x (value v s)) :=
  (fo_mem fresh (older s)).exists₁.congr (fun v => by simp)

theorem fo_internalWellOrdered (r : M) (s : M ⊕ V) :
    FO E (fun v => InternalWellOrdered (E := E) r (value v s)) := by
  let u : M ⊕ (V ⊕ Unit) := fresh
  let x : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let y : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  have hmin := ((fo_mem (E := E) y (older (older u))).imp
    (fo_relates (Sum.inl r) y (older x)).not).forall₁
  have h := (fo_subset (E := E) u (older s)).imp ((fo_nonempty u).imp
    ((fo_mem x (older u)).and hmin).exists₁)
  exact h.forall₁.congr (fun v => by simp [InternalWellOrdered, u, x, y])

theorem fo_strictBound (q r : M) (s b : M ⊕ V) :
    FO E (fun v => StrictBound (E := E) q r (value v s) (value v b)) :=
  ((fo_mem b (Sum.inl q)).and
    ((fo_mem fresh (older s)).imp (fo_relates (Sum.inl r) fresh (older b))).forall₁).congr
      (fun v => by simp [StrictBound])

theorem fo_internalNode (q r : M) (s : M ⊕ V) :
    FO E (fun v => InternalNode (E := E) q r (value v s)) :=
  ((fo_subset s (Sum.inl q)).and
    ((fo_internalWellOrdered r s).and (fo_strictBound q r (older s) fresh).exists₁)).congr
      (fun v => by simp [InternalNode])

theorem fo_modelEndExt (r : M) (s t : M ⊕ V) :
    FO E (fun v => ModelEndExt (E := E) r (value v s) (value v t)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let y : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let s' := older (older s)
  let t' := older (older t)
  have h := (fo_mem (E := E) (older x) s').imp ((fo_mem y t').imp
    ((fo_relates (Sum.inl r) y (older x)).imp (fo_mem y s')))
  exact ((fo_subset s t).and h.forall₁.forall₁).congr
    (fun v => by simp [ModelEndExt, x, y, s', t'])

theorem fo_belowCeiling (q r : M) (s c : M ⊕ V) :
    FO E (fun v => BelowCeiling (E := E) q r (value v s) (value v c)) :=
  ((fo_strictBound q r (older s) fresh).and
    (fo_relates (Sum.inl r) fresh (older c))).exists₁.congr
      (fun v => by simp [BelowCeiling])

theorem ModelEndExt.refl (r s : M) : ModelEndExt (E := E) r s s :=
  ⟨fun _ h => h, fun _ _ _ h _ => h⟩

theorem ModelEndExt.trans {r s t u : M}
    (h : ModelEndExt (E := E) r s t) (h' : ModelEndExt (E := E) r t u) :
    ModelEndExt (E := E) r s u :=
  ⟨fun x hx => h'.1 x (h.1 x hx), fun x y hx hy hyx =>
    h.2 x y hx (h'.2 x y (h.1 x hx) hy hyx) hyx⟩

theorem exists_internalNodes (hZ : ModelsZFC E) (q r : M) :
    ∃ t, ∀ s, E s t ↔ InternalNode (E := E) q r s := by
  obtain ⟨p, hp⟩ := hZ.powerSet q
  obtain ⟨t, ht⟩ := separate hZ (P := InternalNode (E := E) q r)
    (fo_internalNode q r (Sum.inr (0 : Fin 1))) p
  exact ⟨t, fun s => ⟨fun hs => ((ht s).mp hs).2,
    fun hs => (ht s).mpr ⟨(hp s).mpr hs.1, hs⟩⟩⟩

theorem coded_strict_irrefl {q r x : M} (hr : RelationOn E r q q)
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r)) :
    ¬ Relates E r x x := fun h => hlin.irrefl ⟨x, (relates_mem hr h).1⟩ h

theorem coded_strict_trans {q r x y z : M} (hr : RelationOn E r q q)
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hxy : Relates E r x y) (hyz : Relates E r y z) : Relates E r x z :=
  hlin.trans ⟨x, (relates_mem hr hxy).1⟩ ⟨y, (relates_mem hr hxy).2⟩
    ⟨z, (relates_mem hr hyz).2⟩ hxy hyz

theorem internalNode_append (hZ : ModelsZFC E) {q r s c : M}
    (hr : RelationOn E r q q) (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hdense : ∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y)
    (hs : InternalNode (E := E) q r s) (hc : BelowCeiling (E := E) q r s c) :
    ∃ t d, InternalNode (E := E) q r t ∧ ModelEndExt (E := E) r s t ∧ s ≠ t ∧
      BelowCeiling (E := E) q r t d ∧ Relates E r d c := by
  obtain ⟨b, hb, hbc⟩ := hc
  obtain ⟨v, hbv, hvc⟩ := hdense b c hbc
  obtain ⟨b', hvb', hb'c⟩ := hdense v c hvc
  obtain ⟨d, hb'd, hdc⟩ := hdense b' c hb'c
  obtain ⟨t, ht⟩ := exists_adjoin hZ s v
  have hvq := (relates_mem hr hvb').1
  have hvnot : ¬ E v s := fun h =>
    coded_strict_irrefl hr hlin (coded_strict_trans hr hlin (hb.2 v h) hbv)
  have hvtx (x : M) (hx : E x s) : Relates E r x v := coded_strict_trans hr hlin (hb.2 x hx) hbv
  have htbound : StrictBound (E := E) q r t b' := by
    refine ⟨(relates_mem hr hvb').2, fun x hx => ?_⟩
    rcases (ht x).mp hx with h | rfl
    · exact coded_strict_trans hr hlin (hvtx x h) hvb'
    · exact hvb'
  refine ⟨t, d, ⟨?_, ?_, b', htbound⟩, ⟨?_, ?_⟩,
    fun he => hvnot (he.symm ▸ (ht v).mpr (Or.inr rfl)), ⟨b', htbound, hb'd⟩, hdc⟩
  · intro x hx
    exact ((ht x).mp hx).elim (hs.1 x) (fun he => he.symm ▸ hvq)
  · intro u hu hne
    obtain ⟨u', hu'⟩ := separate hZ (P := fun x => E x s)
      (fo_mem (Sum.inr (0 : Fin 1)) (Sum.inl s)) u
    by_cases hn : ∃ x, E x u'
    · obtain ⟨x, hx, hmin⟩ := hs.2.1 u' (fun j hj => ((hu' j).mp hj).2) hn
      obtain ⟨hxu, hxs⟩ := (hu' x).mp hx
      refine ⟨x, hxu, fun y hy hyx => ?_⟩
      rcases (ht y).mp (hu y hy) with hys | rfl
      · exact hmin y ((hu' y).mpr ⟨hy, hys⟩) hyx
      · exact coded_strict_irrefl hr hlin (coded_strict_trans hr hlin hyx (hvtx x hxs))
    · have hvonly (x : M) (hx : E x u) : x = v := by
        exact ((ht x).mp (hu x hx)).resolve_left (fun h => hn ⟨x, (hu' x).mpr ⟨hx, h⟩⟩)
      obtain ⟨x, hx⟩ := hne
      refine ⟨v, hvonly x hx ▸ hx, fun y hy hyv => ?_⟩
      exact coded_strict_irrefl hr hlin (hvonly y hy ▸ hyv)
  · exact fun x hx => (ht x).mpr (Or.inl hx)
  · intro x y hx hy hyx
    rcases (ht y).mp hy with hys | rfl
    · exact hys
    · exact (coded_strict_irrefl hr hlin (coded_strict_trans hr hlin hyx (hvtx x hx))).elim

def DiagonalStep (q r t f n s c u d : M) : Prop :=
  ModelEndExt (E := E) r s u ∧ s ≠ u ∧ Relates E r d c ∧
    ((∃ v, E v t ∧ ModelEndExt (E := E) r s v ∧ ModelEndExt (E := E) r v u ∧ v ≠ u ∧
       Relates E f v n) ∨
     ∀ v, E v t → ModelEndExt (E := E) r s v → BelowCeiling (E := E) q r v c →
       ¬ Relates E f v n)

theorem fo_diagonalStep (q r t f : M) (n s c u d : M ⊕ V) :
    FO E (fun v => DiagonalStep (E := E) q r t f
      (value v n) (value v s) (value v c) (value v u) (value v d)) := by
  have hvis := (fo_modelEndExt (E := E) r (older s) fresh).and
    ((fo_modelEndExt r fresh (older u)).and ((fo_eq fresh (older u)).not.and
      (fo_relates (Sum.inl f) fresh (older n))))
  have hmiss := (fo_modelEndExt (E := E) r (older s) fresh).imp
    ((fo_belowCeiling q r fresh (older c)).imp (fo_relates (Sum.inl f) fresh (older n)).not)
  exact ((fo_modelEndExt r s u).and ((fo_eq s u).not.and
    ((fo_relates (Sum.inl r) d c).and ((hvis.bex t).or (hmiss.ball t))))).congr
      (fun v => by simp [DiagonalStep])

theorem exists_diagonalStep (hZ : ModelsZFC E) {q r t f n s c : M}
    (hr : RelationOn E r q q) (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hdense : ∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y)
    (ht : ∀ v, E v t ↔ InternalNode (E := E) q r v)
    (hs : E s t) (hc : BelowCeiling (E := E) q r s c) :
    ∃ u d, E u t ∧ BelowCeiling (E := E) q r u d ∧ DiagonalStep (E := E) q r t f n s c u d := by
  classical
  by_cases h : ∃ v, E v t ∧ ModelEndExt (E := E) r s v ∧
    BelowCeiling (E := E) q r v c ∧ Relates E f v n
  · obtain ⟨v, hv, hsv, hvc, hfn⟩ := h
    obtain ⟨u, d, hu, hvu, hne, hbelow, hdc⟩ :=
      internalNode_append hZ hr hlin hdense ((ht v).mp hv) hvc
    refine ⟨u, d, (ht u).mpr hu, hbelow, hsv.trans hvu, ?_, hdc,
      Or.inl ⟨v, hv, hsv, hvu, hne, hfn⟩⟩
    intro he
    exact hne (hZ.extensionality v u fun j => ⟨hvu.1 j, fun hj => hsv.1 j (he.symm ▸ hj)⟩)
  · obtain ⟨u, d, hu, hsu, hne, hbelow, hdc⟩ :=
      internalNode_append hZ hr hlin hdense ((ht s).mp hs) hc
    exact ⟨u, d, (ht u).mpr hu, hbelow, hsu, hne, hdc,
      Or.inr fun v hv hsv hvc hfn => h ⟨v, hv, hsv, hvc, hfn⟩⟩

def BoundedState (q r t p : M) : Prop :=
  ∃ s c, E s t ∧ E c q ∧ OrderedPairOf E p s c ∧ BelowCeiling (E := E) q r s c

theorem fo_boundedState (q r t : M) (p : M ⊕ V) :
    FO E (fun v => BoundedState (E := E) q r t (value v p)) := by
  let s : M ⊕ (V ⊕ Unit) := fresh
  let c : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  have h := (fo_orderedPair (E := E) (older (older p)) (older s) c).and
    (fo_belowCeiling q r (older s) c)
  exact ((h.bex q).bex t).congr (fun v => by simp [BoundedState, s, c])

def StateStep (q r t f n p p' : M) : Prop :=
  ∃ s c u d, OrderedPairOf E p s c ∧ OrderedPairOf E p' u d ∧
    DiagonalStep (E := E) q r t f n s c u d

def StateOrder (r p p' : M) : Prop :=
  ∃ s c u d, OrderedPairOf E p s c ∧ OrderedPairOf E p' u d ∧
    ModelEndExt (E := E) r s u ∧ Relates E r d c

theorem fo_statePredicate (P : M → M → M → M → Prop)
    (hP : ∀ {W : Type} (s c u d : M ⊕ W),
      FO E (fun v => P (value v s) (value v c) (value v u) (value v d)))
    (p p' : M ⊕ V) :
    FO E (fun v => ∃ s c u d, OrderedPairOf E (value v p) s c ∧
      OrderedPairOf E (value v p') u d ∧ P s c u d) := by
  let s : M ⊕ (V ⊕ Unit) := fresh
  let c : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let u : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let d : M ⊕ ((((V ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let s' := older (older (older s))
  let c' := older (older c)
  let u' := older u
  let p₁ := older (older (older (older p)))
  let p₂ := older (older (older (older p')))
  exact ((fo_orderedPair p₁ s' c').and ((fo_orderedPair p₂ u' d).and
    (hP s' c' u' d))).exists₁.exists₁.exists₁.exists₁.congr
      (fun v => by simp [s, c, u, d, s', c', u', p₁, p₂])

theorem fo_stateStep (q r t f : M) :
    FO E (fun v : Fin 3 → M => StateStep (E := E) q r t f (v 0) (v 1) (v 2)) := by
  let s : M ⊕ (Fin 3 ⊕ Unit) := fresh
  let c : M ⊕ ((Fin 3 ⊕ Unit) ⊕ Unit) := fresh
  let u : M ⊕ (((Fin 3 ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let d : M ⊕ ((((Fin 3 ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let s' := older (older (older s))
  let c' := older (older c)
  let u' := older u
  let lift (i : Fin 3) := older (older (older (older (Sum.inr i : M ⊕ Fin 3))))
  exact ((fo_orderedPair (lift 1) s' c').and ((fo_orderedPair (lift 2) u' d).and
    (fo_diagonalStep q r t f (lift 0) s' c' u' d))).exists₁.exists₁.exists₁.exists₁.congr
      (fun v => by simp [StateStep, s, c, u, d, s', c', u', lift])

theorem StateOrder.trans {q r p p' p'' : M}
    (hr : RelationOn E r q q) (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (h : StateOrder (E := E) r p p') (h' : StateOrder (E := E) r p' p'') :
    StateOrder (E := E) r p p'' := by
  obtain ⟨s, c, u, d, hp, hp', hsu, hdc⟩ := h
  obtain ⟨u', d', z, e, hp'₀, hp'', huz, hed⟩ := h'
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp' hp'₀
  exact ⟨s, c, z, e, hp, hp'', hsu.trans huz, coded_strict_trans hr hlin hed hdc⟩

def StateHit (g n s c : M) : Prop :=
  ∃ p, Relates E g n p ∧ OrderedPairOf E p s c

def InStateUnion (g x : M) : Prop :=
  ∃ n s c, StateHit (E := E) g n s c ∧ E x s

theorem fo_stateHit (g : M) (n s c : M ⊕ V) :
    FO E (fun v => StateHit (E := E) g (value v n) (value v s) (value v c)) :=
  ((fo_relates (Sum.inl g) (older n) fresh).and
    (fo_orderedPair fresh (older s) (older c))).exists₁.congr (fun v => by simp [StateHit])

theorem fo_inStateUnion (g : M) (x : M ⊕ V) :
    FO E (fun v => InStateUnion (E := E) g (value v x)) := by
  let n : M ⊕ (V ⊕ Unit) := fresh
  let s : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let c : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  exact ((fo_stateHit g (older (older n)) (older s) c).and
    (fo_mem (older (older (older x))) (older s))).exists₁.exists₁.exists₁.congr
      (fun v => by simp [InStateUnion, n, s, c])

theorem successor_inj (hZ : ModelsZFC E) {w n m s : M} (hw : IsOrdinal E w)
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

theorem injects_of_subset (hZ : ModelsZFC E) {a b c : M}
    (hab : SubsetOf E a b) (hbc : Injects E b c) : Injects E a c := by
  obtain ⟨g, hg, hinj⟩ := hbc
  have hdef : FO E (fun v : Fin 2 → M => Relates E g (v 0) (v 1)) :=
    fo_relates (Sum.inl g) (Sum.inr 0) (Sum.inr 1)
  obtain ⟨f, hf, hf'⟩ := definable_function_graph hZ hdef
    (fun x hx => hg.2 x (hab x hx))
  exact ⟨f, hf, fun x y z hx hy => hinj x y z ((hf' _ _).mp hx).2.2 ((hf' _ _).mp hy).2.2⟩

theorem injects_trans (hZ : ModelsZFC E) {a b c : M}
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

theorem injects_adjoin_omega (hZ : ModelsZFC E) {w a z b : M} (hw : IsOmega E w)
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

theorem coded_strict_trichotomy {q r x y : M}
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hx : E x q) (hy : E y q) : x = y ∨ Relates E r x y ∨ Relates E r y x := by
  classical
  by_cases hxy : Relates E r x y
  · exact Or.inr (Or.inl hxy)
  by_cases hyx : Relates E r y x
  · exact Or.inr (Or.inr hyx)
  exact Or.inl (congrArg Subtype.val
    (hlin.trichotomous (⟨x, hx⟩ : Members E q) ⟨y, hy⟩ hxy hyx))

theorem ModelEndExt.total_below {q r s t u : M}
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hu : SubsetOf E u q) (hs : ModelEndExt (E := E) r s u) (ht : ModelEndExt (E := E) r t u) :
    ModelEndExt (E := E) r s t ∨ ModelEndExt (E := E) r t s := by
  classical
  have of_subset {a b : M} (hab : SubsetOf E a b) (ha : ModelEndExt (E := E) r a u)
      (hb : ModelEndExt (E := E) r b u) : ModelEndExt (E := E) r a b :=
    ⟨hab, fun x y hx hy hyx => ha.2 x y hx (hb.1 y hy) hyx⟩
  by_cases h : SubsetOf E s t
  · exact Or.inl (of_subset h hs ht)
  · right
    obtain ⟨x, hxs, hxt⟩ : ∃ x, E x s ∧ ¬ E x t := by
      by_contra! h'
      exact h h'
    apply of_subset _ ht hs
    intro y hyt
    rcases coded_strict_trichotomy hlin (hu x (hs.1 x hxs)) (hu y (ht.1 y hyt))
        with he | hxy | hyx
    · exact (hxt (he.symm ▸ hyt)).elim
    · exact (hxt (ht.2 y x hyt (hs.1 x hxs) hxy)).elim
    · exact hs.2 x y hxs (ht.1 y hyt) hyx

theorem endExt_union (hZ : ModelsZFC E) {q r C U : M}
    (hC : ∀ s t, E s C → E t C → ModelEndExt (E := E) r s t ∨ ModelEndExt (E := E) r t s)
    (hsub : ∀ s, E s C → SubsetOf E s q)
    (hwell : ∀ s, E s C → InternalWellOrdered (E := E) r s)
    (hU : UnionOf E U C) :
    SubsetOf E U q ∧ InternalWellOrdered (E := E) r U ∧
      ∀ s, E s C → ModelEndExt (E := E) r s U := by
  have hext (s : M) (hs : E s C) : ModelEndExt (E := E) r s U := by
    refine ⟨fun x hx => (hU x).mpr ⟨s, hs, hx⟩, ?_⟩
    intro x y hx hy hyx
    obtain ⟨t, ht, hyt⟩ := (hU y).mp hy
    rcases hC s t hs ht with h | h
    · exact h.2 x y hx hyt hyx
    · exact h.1 y hyt
  refine ⟨fun x hx => ?_, ?_, hext⟩
  · obtain ⟨s, hs, hxs⟩ := (hU x).mp hx
    exact hsub s hs x hxs
  · intro v hv ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := (hU x).mp (hv x hx)
    obtain ⟨v', hv'⟩ := separate hZ (P := fun y => E y s)
      (fo_mem (Sum.inr (0 : Fin 1)) (Sum.inl s)) v
    obtain ⟨y, hy, hmin⟩ := hwell s hs v'
      (fun z hz => ((hv' z).mp hz).2) ⟨x, (hv' x).mpr ⟨hx, hxs⟩⟩
    obtain ⟨hyv, hys⟩ := (hv' y).mp hy
    exact ⟨y, hyv, fun z hz hzy =>
      hmin z ((hv' z).mpr ⟨hz, (hext s hs).2 y z hys (hv z hz) hzy⟩) hzy⟩

def FirstOmitted (r U s x : M) : Prop :=
  E x U ∧ ¬ E x s ∧ ∀ y, E y U → ¬ E y s → ¬ Relates E r y x

theorem fo_firstOmitted (r U : M) (s x : M ⊕ V) :
    FO E (fun v => FirstOmitted (E := E) r U (value v s) (value v x)) :=
  ((fo_mem x (Sum.inl U)).and ((fo_mem x s).not.and
    (((fo_mem fresh (older s)).not.imp (fo_relates (Sum.inl r) fresh (older x)).not).ball U))).congr
      (fun v => by simp [FirstOmitted])

theorem firstOmitted_cut {q r U s x : M}
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hU : SubsetOf E U q) (hs : ModelEndExt (E := E) r s U)
    (hx : FirstOmitted (E := E) r U s x) (y : M) :
    E y s ↔ E y U ∧ Relates E r y x := by
  constructor
  · intro hy
    have hyU := hs.1 y hy
    refine ⟨hyU, ?_⟩
    rcases coded_strict_trichotomy hlin (hU y hyU) (hU x hx.1) with he | h | h
    · exact (hx.2.1 (he ▸ hy)).elim
    · exact h
    · exact (hx.2.1 (hs.2 y x hy hx.1 h)).elim
  · rintro ⟨hyU, hyx⟩
    by_contra hy
    exact hx.2.2 y hyU hy hyx

theorem internal_chains_countable (hZ : ModelsZFC E) {w q r C : M}
    (hw : IsOmega E w) (hcount : Injects E q w)
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hC : ∀ s t, E s C → E t C → ModelEndExt (E := E) r s t ∨ ModelEndExt (E := E) r t s)
    (hnodes : ∀ s, E s C → InternalNode (E := E) q r s) :
    Injects E C w := by
  classical
  obtain ⟨U, hU⟩ := hZ.unionSet C
  obtain ⟨hsub, hwell, hEnd⟩ := endExt_union hZ hC
    (fun s hs => (hnodes s hs).1) (fun s hs => (hnodes s hs).2.1) hU
  obtain ⟨b, hb⟩ := exists_adjoin hZ q q
  let P (s x : M) : Prop := (s = U ∧ x = q) ∨ FirstOmitted (E := E) r U s x
  have hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)) :=
    (((fo_eq (Sum.inr 0) (Sum.inl U)).and (fo_eq (Sum.inr 1) (Sum.inl q))).or
      (fo_firstOmitted r U (Sum.inr 0) (Sum.inr 1))).congr (fun v => by simp [P])
  have hunique {s x y : M} (hx : FirstOmitted (E := E) r U s x)
      (hy : FirstOmitted (E := E) r U s y) : x = y := by
    rcases coded_strict_trichotomy hlin (hsub x hx.1) (hsub y hy.1) with h | h | h
    · exact h
    · exact (hy.2.2 x hx.1 hx.2.1 h).elim
    · exact (hx.2.2 y hy.1 hy.2.1 h).elim
  have hfun (s : M) (hs : E s C) : ∃! x, E x b ∧ P s x := by
    by_cases he : s = U
    · refine ⟨q, ⟨(hb q).mpr (Or.inr rfl), Or.inl ⟨he, rfl⟩⟩, ?_⟩
      rintro x ⟨_, ⟨_, h⟩ | h⟩
      · exact h
      · exact (h.2.1 (he.symm ▸ h.1)).elim
    · obtain ⟨v, hv⟩ := separate hZ (P := fun x => ¬ E x s)
        (fo_mem (Sum.inr (0 : Fin 1)) (Sum.inl s)).not U
      have hne : ∃ x, E x v := by
        by_contra! h
        exact he (hZ.extensionality s U fun x => ⟨(hEnd s hs).1 x, fun hx => by
          by_contra hxs
          exact h x ((hv x).mpr ⟨hx, hxs⟩)⟩)
      obtain ⟨x, hx, hmin⟩ := hwell v (fun y hy => ((hv y).mp hy).1) hne
      obtain ⟨hxU, hxs⟩ := (hv x).mp hx
      have hfirst : FirstOmitted (E := E) r U s x :=
        ⟨hxU, hxs, fun y hy hy' => hmin y ((hv y).mpr ⟨hy, hy'⟩)⟩
      refine ⟨x, ⟨(hb x).mpr (Or.inl (hsub x hxU)), Or.inr hfirst⟩, ?_⟩
      rintro y ⟨_, ⟨he', _⟩ | hy⟩
      · exact (he he').elim
      · exact hunique hy hfirst
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hP hfun
  have hinj : Injects E C b := by
    refine ⟨f, hf, fun s t x hs ht => ?_⟩
    obtain ⟨hsC, _, hs'⟩ := (hgraph _ _).mp hs
    obtain ⟨htC, _, ht'⟩ := (hgraph _ _).mp ht
    rcases hs' with ⟨hsU, hq⟩ | hs' <;> rcases ht' with ⟨htU, hq'⟩ | ht'
    · exact hsU.trans htU.symm
    · exact (mem_irrefl hZ q (hq ▸ hsub x ht'.1)).elim
    · exact (mem_irrefl hZ q (hq' ▸ hsub x hs'.1)).elim
    · exact hZ.extensionality s t fun y =>
        (firstOmitted_cut hlin hsub (hEnd s hsC) hs' y).trans
          (firstOmitted_cut hlin hsub (hEnd t htC) ht' y).symm
  exact injects_trans hZ hinj (injects_adjoin_omega hZ hw hcount hb)

/-- A coded bijection has a functional graph, is one-to-one, and is onto. -/
def CodedBijection (f a b : M) : Prop :=
  FunctionFrom E f a b ∧ (∀ x y z, Relates E f x z → Relates E f y z → x = y) ∧
  ∀ y, E y b → ∃ x, Relates E f x y

def BlockRel (r i : M) (x y : M) : Prop :=
  ∃ s k u l, OrderedPairOf E x s k ∧ OrderedPairOf E y u l ∧
    ModelEndExt (E := E) r s u ∧ (s ≠ u ∨ k = l ∨ Relates E i k l)

theorem fo_blockRel (r i : M) (x y : M ⊕ V) :
    FO E (fun v => BlockRel (E := E) r i (value v x) (value v y)) :=
  fo_statePredicate (E := E)
    (fun s k u l => ModelEndExt (E := E) r s u ∧ (s ≠ u ∨ k = l ∨ Relates E i k l))
    (fun s k u l => (fo_modelEndExt r s u).and
      ((fo_eq s u).not.or ((fo_eq k l).or (fo_relates (Sum.inl i) k l)))) x y

def PullbackRel (f r i x y : M) : Prop :=
  ∃ u v, Relates E f x u ∧ Relates E f y v ∧ BlockRel (E := E) r i u v

theorem fo_pullbackRel (f r i : M) (x y : M ⊕ V) :
    FO E (fun v => PullbackRel (E := E) f r i (value v x) (value v y)) := by
  let u : M ⊕ (V ⊕ Unit) := fresh
  let v : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  exact ((fo_relates (E := E) (Sum.inl f) (older (older x)) (older u)).and
    ((fo_relates (Sum.inl f) (older (older y)) v).and
      (fo_blockRel r i (older u) v))).exists₁.exists₁.congr
      (fun z => by simp [PullbackRel, u, v])

def BlockValue (f x s k : M) : Prop :=
  ∃ u, Relates E f x u ∧ OrderedPairOf E u s k

theorem fo_blockValue (f : M) (x s k : M ⊕ V) :
    FO E (fun v => BlockValue (E := E) f (value v x) (value v s) (value v k)) :=
  ((fo_relates (Sum.inl f) (older x) fresh).and
    (fo_orderedPair fresh (older s) (older k))).exists₁.congr (fun v => by simp [BlockValue])

theorem blockValue_total {f a b t j : M} (hf : FunctionFrom E f a b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k)
    {x : M} (hx : E x a) : ∃ s k, E s t ∧ E k j ∧ BlockValue (E := E) f x s k := by
  obtain ⟨v, ⟨hv, hxv⟩, _⟩ := hf.2 x hx
  obtain ⟨s, k, hs, hk, hpair⟩ := (hb v).mp hv
  exact ⟨s, k, hs, hk, v, hxv, hpair⟩

theorem blockValue_unique {f a b x s k u l : M} (hf : FunctionFrom E f a b)
    (h : BlockValue (E := E) f x s k) (h' : BlockValue (E := E) f x u l) :
    s = u ∧ k = l := by
  obtain ⟨v, hv, hp⟩ := h
  obtain ⟨v', hv', hp'⟩ := h'
  obtain rfl := functionFrom_value_unique hf hv hv'
  exact orderedPair_components hp hp'

theorem blockValue_mem {f a b t j x s k : M} (hf : FunctionFrom E f a b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k)
    (h : BlockValue (E := E) f x s k) : E x a ∧ E s t ∧ E k j := by
  obtain ⟨v, hv, hp⟩ := h
  obtain ⟨hx, hvm⟩ := functionFrom_relates hf hv
  obtain ⟨s', k', hs, hk, hp'⟩ := (hb v).mp hvm
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp hp'
  exact ⟨hx, hs, hk⟩

theorem blockValue_inj (hZ : ModelsZFC E) {f a b x y s k : M}
    (hf : CodedBijection (E := E) f a b)
    (hx : BlockValue (E := E) f x s k) (hy : BlockValue (E := E) f y s k) : x = y := by
  obtain ⟨u, hxu, hu⟩ := hx
  obtain ⟨v, hyv, hv⟩ := hy
  have he := (orderedPair_existsUnique hZ s k).unique hv hu
  exact hf.2.1 x y u hxu (he ▸ hyv)

theorem blockValue_surj (hZ : ModelsZFC E) {f a b t j s k : M}
    (hf : CodedBijection (E := E) f a b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k)
    (hs : E s t) (hk : E k j) :
    ∃ x, E x a ∧ BlockValue (E := E) f x s k := by
  obtain ⟨v, hv, _⟩ := orderedPair_existsUnique hZ s k
  obtain ⟨x, hx⟩ := hf.2.2 v ((hb v).mpr ⟨s, k, hs, hk, hv⟩)
  exact ⟨x, (functionFrom_relates hf.1 hx).1, v, hx, hv⟩

theorem blockRel_iff {f a b r i x y s k u l : M} (hf : FunctionFrom E f a b)
    (hx : BlockValue (E := E) f x s k) (hy : BlockValue (E := E) f y u l) :
    PullbackRel (E := E) f r i x y ↔
      ModelEndExt (E := E) r s u ∧ (s ≠ u ∨ k = l ∨ Relates E i k l) := by
  constructor
  · rintro ⟨v, z, hx', hy', s', k', u', l', hv, hz, hsu⟩
    obtain ⟨rfl, rfl⟩ := blockValue_unique hf hx (show BlockValue (E := E) f x s' k' from ⟨v, hx', hv⟩)
    obtain ⟨rfl, rfl⟩ := blockValue_unique hf hy (show BlockValue (E := E) f y u' l' from ⟨z, hy', hz⟩)
    exact hsu
  · rintro ⟨hsu, hkl⟩
    obtain ⟨v, hxv, hv⟩ := hx
    obtain ⟨z, hyz, hz⟩ := hy
    exact ⟨v, z, hxv, hyz, s, k, u, l, hv, hz, hsu, hkl⟩

theorem exists_block_order (hZ : ModelsZFC E) {w₂ q r t b j i f : M}
    (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hidx : IsStrictTotalOrder (Members E j) (OnMembers E j i))
    (ht : ∀ s, E s t → SubsetOf E s q)
    (hf : CodedBijection (E := E) f w₂ b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k) :
    ∃ p, RelationOn E p w₂ w₂ ∧ IsPartialOrder (Members E w₂) (OnMembers E w₂ p) ∧
      (∀ x y z, OnMembers E w₂ p x z → OnMembers E w₂ p y z →
        OnMembers E w₂ p x y ∨ OnMembers E w₂ p y x) ∧
      ∀ x y, Relates E p x y ↔ E x w₂ ∧ E y w₂ ∧ PullbackRel (E := E) f r i x y := by
  classical
  obtain ⟨p, hp, hgraph⟩ := definable_relation_graph hZ w₂ w₂
    (fo_pullbackRel f r i (Sum.inr (0 : Fin 2)) (Sum.inr 1))
  have hRel {x y s k u l : M} (hx : BlockValue (E := E) f x s k)
      (hy : BlockValue (E := E) f y u l) :
      Relates E p x y ↔
        ModelEndExt (E := E) r s u ∧ (s ≠ u ∨ k = l ∨ Relates E i k l) := by
    rw [hgraph, blockRel_iff hf.1 hx hy]
    simp [(blockValue_mem hf.1 hb hx).1, (blockValue_mem hf.1 hb hy).1]
  have heq {s u : M} (h : ModelEndExt (E := E) r s u) (h' : ModelEndExt (E := E) r u s) : s = u :=
    hZ.extensionality s u fun x => ⟨h.1 x, h'.1 x⟩
  refine ⟨p, hp, ?_, ?_, hgraph⟩
  · refine { refl := ?_, trans := ?_, antisymm := ?_ }
    · intro x
      obtain ⟨s, k, _, _, hx⟩ := blockValue_total hf.1 hb x.property
      exact (hRel hx hx).mpr ⟨ModelEndExt.refl r s, Or.inr (Or.inl rfl)⟩
    · intro x y z hxy hyz
      obtain ⟨s, k, _, hk, hx⟩ := blockValue_total hf.1 hb x.property
      obtain ⟨u, l, _, hl, hy⟩ := blockValue_total hf.1 hb y.property
      obtain ⟨v, m, _, hm, hz⟩ := blockValue_total hf.1 hb z.property
      obtain ⟨hsu, hkl⟩ := (hRel hx hy).mp hxy
      obtain ⟨huv, hlm⟩ := (hRel hy hz).mp hyz
      refine (hRel hx hz).mpr ⟨hsu.trans huv, ?_⟩
      by_cases h : s = v
      · subst v
        have he := heq hsu huv
        subst u
        right
        rcases hkl.resolve_left (fun h => h rfl) with rfl | hkl
        · exact hlm.resolve_left (fun h => h rfl)
        · rcases hlm.resolve_left (fun h => h rfl) with rfl | hlm
          · exact Or.inr hkl
          · exact Or.inr (hidx.trans ⟨k, hk⟩ ⟨l, hl⟩ ⟨m, hm⟩ hkl hlm)
      · exact Or.inl h
    · intro x y hxy hyx
      obtain ⟨s, k, _, hk, hx⟩ := blockValue_total hf.1 hb x.property
      obtain ⟨u, l, _, hl, hy⟩ := blockValue_total hf.1 hb y.property
      obtain ⟨hsu, hkl⟩ := (hRel hx hy).mp hxy
      obtain ⟨hus, hlk⟩ := (hRel hy hx).mp hyx
      obtain rfl := heq hsu hus
      have h : k = l := by
        rcases hkl.resolve_left (fun h => h rfl) with h | h
        · exact h
        · rcases hlk.resolve_left (fun h => h rfl) with h' | h'
          · exact h'.symm
          · exact (hidx.irrefl ⟨k, hk⟩ (hidx.trans ⟨k, hk⟩ ⟨l, hl⟩ ⟨k, hk⟩ h h')).elim
      subst l
      exact Subtype.ext (blockValue_inj hZ hf hx hy)
  · intro x y z hxz hyz
    obtain ⟨s, k, _, hk, hx⟩ := blockValue_total hf.1 hb x.property
    obtain ⟨u, l, _, hl, hy⟩ := blockValue_total hf.1 hb y.property
    obtain ⟨v, m, hv, _, hz⟩ := blockValue_total hf.1 hb z.property
    have h1 := ((hRel hx hz).mp hxz).1
    have h2 := ((hRel hy hz).mp hyz).1
    by_cases he : s = u
    · subst u
      rcases coded_strict_trichotomy hidx hk hl with h | h | h
      · exact Or.inl ((hRel hx hy).mpr ⟨ModelEndExt.refl r s, Or.inr (Or.inl h)⟩)
      · exact Or.inl ((hRel hx hy).mpr ⟨ModelEndExt.refl r s, Or.inr (Or.inr h)⟩)
      · exact Or.inr ((hRel hy hx).mpr ⟨ModelEndExt.refl r s, Or.inr (Or.inr h)⟩)
    · rcases ModelEndExt.total_below hlin (ht v hv) h1 h2 with h | h
      · exact Or.inl ((hRel hx hy).mpr ⟨h, Or.inl he⟩)
      · exact Or.inr ((hRel hy hx).mpr ⟨h, Or.inl (Ne.symm he)⟩)

theorem internal_block_order_no_extension (hZ : ModelsZFC E)
    {w w₂ r t b j i f p k₀ k₁ k₂ : M} (hw : IsOmega E w)
    (hns : ¬ ∃ f, FunctionFrom E f t w ∧
      ∀ s u n, E s t → E u t → ModelEndExt (E := E) r s u → s ≠ u →
        Relates E f s n → Relates E f u n → False)
    (hf : CodedBijection (E := E) f w₂ b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k)
    (h₀ : E k₀ j) (h₁ : E k₁ j) (h₂ : E k₂ j)
    (h₀₁ : Relates E i k₀ k₁) (h₁₂ : Relates E i k₁ k₂)
    (hne₀₁ : k₀ ≠ k₁) (hne₁₂ : k₁ ≠ k₂)
    (hp : ∀ x y, Relates E p x y ↔ E x w₂ ∧ E y w₂ ∧ PullbackRel (E := E) f r i x y) :
    ¬ HasSeparableExtension E w p w₂ := by
  intro hex
  have endpoint (k : M) (hk : E k j) :
      ∃ g, FunctionFrom E g t w₂ ∧
        ∀ s x, Relates E g s x ↔ E s t ∧ E x w₂ ∧ BlockValue (E := E) f x s k := by
    refine definable_function_graph hZ (fo_blockValue f (Sum.inr 1) (Sum.inr 0) (Sum.inl k))
      (fun s hs => ?_)
    obtain ⟨x, hx, hx'⟩ := blockValue_surj hZ hf hb hs hk
    exact ⟨x, ⟨hx, hx'⟩, fun y hy => blockValue_inj hZ hf hy.2 hx'⟩
  obtain ⟨lower, hlower, hlow⟩ := endpoint k₀ h₀
  obtain ⟨upper, hupper, hupp⟩ := endpoint k₂ h₂
  let StrictEnd (s u : M) := ModelEndExt (E := E) r s u ∧ s ≠ u
  have hStrictEnd : FO E (fun v : Fin 2 → M => StrictEnd (v 0) (v 1)) :=
    (fo_modelEndExt r (Sum.inr 0) (Sum.inr 1)).and (fo_eq (Sum.inr 0) (Sum.inr 1)).not
  obtain ⟨sRel, _, hsRel⟩ := definable_relation_graph hZ t t hStrictEnd
  have hlohi (x y s u k l : M)
      (hx : BlockValue (E := E) f x s k) (hy : BlockValue (E := E) f y u l)
      (hsu : ModelEndExt (E := E) r s u) (h : s ≠ u ∨ k = l ∨ Relates E i k l) :
      Relates E p x y :=
    (hp x y).mpr ⟨(blockValue_mem hf.1 hb hx).1, (blockValue_mem hf.1 hb hy).1,
      (blockRel_iff hf.1 hx hy).mpr ⟨hsu, h⟩⟩
  obtain ⟨c, hc, hspecial⟩ := internal_specializes_of_extension hZ hw hlower hupper
    (q := sRel) (p := p) (fun s hs l u _ _ hsl hsu => by
      obtain ⟨m, hm, hmid⟩ := blockValue_surj hZ hf hb hs h₁
      have hl := ((hlow s l).mp hsl).2.2
      have hu := ((hupp s u).mp hsu).2.2
      refine ⟨m, hm, hlohi l m s s k₀ k₁ hl hmid (ModelEndExt.refl r s) (Or.inr (Or.inr h₀₁)),
        ?_, hlohi m u s s k₁ k₂ hmid hu (ModelEndExt.refl r s) (Or.inr (Or.inr h₁₂)), ?_⟩
      · intro he
        exact hne₀₁ (blockValue_unique hf.1 (he ▸ hl) hmid).2
      · intro he
        exact hne₁₂ (blockValue_unique hf.1 (he ▸ hmid) hu).2)
    (fun s u _ _ hsu x y _ _ hsx huy => by
      obtain ⟨_, _, hEnd, hne⟩ := (hsRel s u).mp hsu
      exact hlohi x y s u k₂ k₀ (((hupp s x).mp hsx).2.2) (((hlow u y).mp huy).2.2)
        hEnd (Or.inl hne)) hex
  exact hns
    ⟨c, hc, fun s u n hs hu hsu hne => hspecial s u n hs hu ((hsRel s u).mpr ⟨hs, hu, hsu, hne⟩)⟩

def ProjectsTo (f j x s : M) : Prop :=
  ∃ k, E k j ∧ BlockValue (E := E) f x s k

theorem fo_projectsTo (f j : M) (x s : M ⊕ V) :
    FO E (fun v => ProjectsTo (E := E) f j (value v x) (value v s)) :=
  ((fo_blockValue f (older x) (older s) fresh).bex j).congr (fun v => by simp [ProjectsTo])

theorem internal_block_order_small_special (hZ : ModelsZFC E)
    {w w₁ w₂ r t b j i f p a : M}
    (hf : CodedBijection (E := E) f w₂ b)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k)
    (ha : SubsetOf E a w₂) (hsmall : Injects E a w₁)
    (hj : SubsetOf E j w) {tags : M} (htags : Injects E tags w)
    (htagTotal : ∀ n k, E n w → (E k w ∨ k = w) →
      ∃ t, E t tags ∧ OrderedPairOf E t n k)
    (hspecial : ∀ c, SubsetOf E c t → Injects E c w₁ →
      ∃ g, FunctionFrom E g c w ∧ ∀ s u n, E s c → E u c →
        ModelEndExt (E := E) r s u → s ≠ u → Relates E g s n → Relates E g u n → False)
    (hp : ∀ x y, Relates E p x y ↔ E x w₂ ∧ E y w₂ ∧ PullbackRel (E := E) f r i x y) :
    ∃ colors, FunctionFrom E colors a w ∧
      ∀ (x y : Members E a) n, x ≠ y → OnMembers E a p x y →
        Relates E colors x.val n → Relates E colors y.val n → False := by
  let Image (s : M) := ∃ x, E x a ∧ ProjectsTo (E := E) f j x s
  have hImage : FO E (fun v : Fin 1 → M => Image (v 0)) :=
    ((fo_projectsTo f j fresh (older (Sum.inr 0))).bex a).congr (fun v => by simp [Image])
  obtain ⟨c, hc⟩ := separate hZ hImage t
  have hproject {x s k : M} (hx : E x a) (hv : BlockValue (E := E) f x s k) : E s c := by
    obtain ⟨_, hs, hk⟩ := blockValue_mem hf.1 hb hv
    exact (hc s).mpr ⟨hs, x, hx, k, hk, hv⟩
  have hchoose : ∀ s, E s c → ∃ x, E x a ∧ ProjectsTo (E := E) f j x s :=
    fun s hs => ((hc s).mp hs).2
  obtain ⟨g, hg, hg'⟩ := definable_choice_function hZ (fo_projectsTo f j (Sum.inr 1) (Sum.inr 0)) hchoose
  have hcg : Injects E c a := by
    refine ⟨g, hg, fun s u x hs hu => ?_⟩
    obtain ⟨k, _, h₁⟩ := hg' s x hs
    obtain ⟨l, _, h₂⟩ := hg' u x hu
    exact (blockValue_unique hf.1 h₁ h₂).1
  obtain ⟨color, hcolor, hspec⟩ := hspecial c (fun s hs => ((hc s).mp hs).1)
    (injects_trans hZ hcg hsmall)
  obtain ⟨code, hcode, hcodeInj⟩ := htags
  let Refined (x n : M) := ∃ s k u, BlockValue (E := E) f x s k ∧ Relates E color s u ∧
    TagIndex (E := E) tags code u k n
  have hdef : FO E (fun v : Fin 2 → M => Refined (v 0) (v 1)) := by
    let s : M ⊕ (((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) := older (older fresh)
    let k : M ⊕ (((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) := older fresh
    let u : M ⊕ (((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
    let lift (i : Fin 2) := older (older (older (Sum.inr i : M ⊕ Fin 2)))
    exact ((fo_blockValue f (lift 0) s k).and ((fo_relates (Sum.inl color) s u).and
      (fo_tagIndex tags code u k (lift 1)))).exists₁.exists₁.exists₁.congr
        (fun v => by simp [Refined, lift, s, k, u])
  obtain ⟨colors, hcolors, hgraph⟩ := definable_choice_function hZ hdef (fun x hx => by
    obtain ⟨s, k, _, hk, hx'⟩ := blockValue_total hf.1 hb (ha x hx)
    obtain ⟨u, ⟨hu, hsu⟩, _⟩ := hcolor.2 s (hproject hx hx')
    obtain ⟨n, hn, hTag⟩ := tagIndex_exists htagTotal hcode hu (Or.inl (hj _ hk))
    exact ⟨n, hn, s, k, u, hx', hsu, hTag⟩)
  refine ⟨colors, hcolors, fun x y n hne hxy hx hy => ?_⟩
  obtain ⟨s, k, u, hxs, hsu, hTag⟩ := hgraph _ _ hx
  obtain ⟨s', k', u', hys, hyu, hTag'⟩ := hgraph _ _ hy
  obtain ⟨rfl, rfl⟩ := tagIndex_injective hcodeInj hTag hTag'
  have hend := ((blockRel_iff hf.1 hxs hys).mp ((hp _ _).mp hxy).2.2).1
  have hne' : s ≠ s' := by
    intro he
    subst s'
    exact hne (Subtype.ext (blockValue_inj hZ hf hxs hys))
  exact hspec s s' u (hproject x.property hxs) (hproject y.property hys) hend hne' hsu hyu

theorem injects_refl (hZ : ModelsZFC E) (w : M) : Injects E w w := by
  have hR : FO E (fun v : Fin 2 → M => v 0 = v 1) := fo_eq (Sum.inr 0) (Sum.inr 1)
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hR (fun x hx =>
    ⟨x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩)
  exact ⟨f, hf, fun x y z hx hy => (((hgraph x z).mp hx).2.2).trans (((hgraph y z).mp hy).2.2).symm⟩

theorem internal_tags (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hprod : ∀ d, (∀ v, E v d ↔ ∃ x y, E x w ∧ E y w ∧ OrderedPairOf E v x y) → Injects E d w) :
    ∃ tags, Injects E tags w ∧
      ∀ n k, E n w → (E k w ∨ k = w) → ∃ t, E t tags ∧ OrderedPairOf E t n k := by
  obtain ⟨w', hw'⟩ := exists_adjoin hZ w w
  obtain ⟨tags, htags⟩ := exists_product hZ w w'
  obtain ⟨f, hf, hf'⟩ := injects_adjoin_omega hZ hw (injects_refl hZ w) hw'
  have htotal (n k : M) (hn : E n w) (hk : E k w ∨ k = w) :
      ∃ t, E t tags ∧ OrderedPairOf E t n k := by
    obtain ⟨t, ht, _⟩ := orderedPair_existsUnique hZ n k
    exact ⟨t, (htags t).mpr ⟨n, k, hn, (hw' k).mpr hk, ht⟩, ht⟩
  refine ⟨tags, ?_, htotal⟩
  obtain ⟨D, hD⟩ := exists_product hZ w w
  let R (p v : M) := ∃ n k m, OrderedPairOf E p n k ∧ Relates E f k m ∧ OrderedPairOf E v n m
  have hR : FO E (fun v : Fin 2 → M => R (v 0) (v 1)) := by
    let n : M ⊕ (Fin 2 ⊕ Unit) := fresh
    let k : M ⊕ ((Fin 2 ⊕ Unit) ⊕ Unit) := fresh
    let m : M ⊕ (((Fin 2 ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
    let lift (i : Fin 2) := older (older (older (Sum.inr i : M ⊕ Fin 2)))
    exact ((fo_orderedPair (lift 0) (older (older n)) (older k)).and
      ((fo_relates (Sum.inl f) (older k) m).and
        (fo_orderedPair (lift 1) (older (older n)) m))).exists₁.exists₁.exists₁.congr
          (fun v => by simp [R, n, k, m, lift])
  obtain ⟨g, hg, hgraph⟩ := definable_function_graph hZ hR (fun p hp => by
    obtain ⟨n, k, hn, hk, hpair⟩ := (htags p).mp hp
    obtain ⟨m, ⟨hm, hkm⟩, _⟩ := hf.2 k hk
    obtain ⟨v, hv, _⟩ := orderedPair_existsUnique hZ n m
    refine ⟨v, ⟨(hD v).mpr ⟨n, m, hn, hm, hv⟩, n, k, m, hpair, hkm, hv⟩, ?_⟩
    rintro v' ⟨_, n', k', m', hpair', hkm', hv'⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_components hpair hpair'
    obtain rfl := functionFrom_value_unique hf hkm hkm'
    exact (orderedPair_existsUnique hZ _ _).unique hv' hv)
  refine injects_trans hZ ⟨g, hg, fun p p' v hp hp' => ?_⟩ (hprod D hD)
  obtain ⟨n, k, m, hh, hkm, hv⟩ := ((hgraph _ _).mp hp).2.2
  obtain ⟨n', k', m', hh', hkm', hv'⟩ := ((hgraph _ _).mp hp').2.2
  obtain ⟨rfl, rfl⟩ := orderedPair_components hv hv'
  obtain rfl := hf' k k' m hkm hkm'
  exact (orderedPair_existsUnique hZ _ _).unique hh hh'

theorem internal_three (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) :
    ∃ j i k₀ k₁ k₂, SubsetOf E j w ∧ RelationOn E i j j ∧
      IsStrictTotalOrder (Members E j) (OnMembers E j i) ∧ E k₀ j ∧ E k₁ j ∧ E k₂ j ∧
      Relates E i k₀ k₁ ∧ Relates E i k₁ k₂ ∧ k₀ ≠ k₁ ∧ k₁ ≠ k₂ := by
  obtain ⟨k₀, h₀, _⟩ := hw.1.1
  obtain ⟨k₁, h₁, hs₁⟩ := hw.1.2 k₀ h₀
  obtain ⟨k₂, h₂, hs₂⟩ := hw.1.2 k₁ h₁
  obtain ⟨j, hj, hs₃⟩ := hw.1.2 k₂ h₂
  have h01 : E k₀ k₁ := (hs₁ k₀).mpr (Or.inr rfl)
  have h12 : E k₁ k₂ := (hs₂ k₁).mpr (Or.inr rfl)
  have h0j : E k₀ j := (hs₃ k₀).mpr (Or.inl ((hs₂ k₀).mpr (Or.inl h01)))
  have h1j : E k₁ j := (hs₃ k₁).mpr (Or.inl h12)
  have h2j : E k₂ j := (hs₃ k₂).mpr (Or.inr rfl)
  have hw' := omega_isOrdinal hZ hw
  have hj' : IsOrdinal E j :=
    ⟨hw'.2 j hj, fun k hk => hw'.2 k (hw'.1 j hj k hk)⟩
  have hdef : FO E (fun v : Fin 2 → M => E (v 0) (v 1)) := fo_mem (Sum.inr 0) (Sum.inr 1)
  obtain ⟨i, hi, hgraph⟩ := definable_relation_graph hZ j j hdef
  refine ⟨j, i, k₀, k₁, k₂, hw'.1 j hj, hi, ?_, h0j, h1j, h2j,
    (hgraph _ _).mpr ⟨h0j, h1j, h01⟩, (hgraph _ _).mpr ⟨h1j, h2j, h12⟩,
    fun he => mem_irrefl hZ _ (he ▸ h01), fun he => mem_irrefl hZ _ (he ▸ h12)⟩
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro x y hxy hyx
    rcases ordinal_members_trichotomy hZ hj' x.val y.val x.property y.property with h | h | h
    · exact Subtype.ext h
    · exact (hxy ((hgraph _ _).mpr ⟨x.property, y.property, h⟩)).elim
    · exact (hyx ((hgraph _ _).mpr ⟨y.property, x.property, h⟩)).elim

  · intro x hx
    exact mem_irrefl hZ x.val ((hgraph _ _).mp hx).2.2
  · intro x y z hxy hyz
    exact (hgraph _ _).mpr ⟨x.property, z.property,
      hj'.2 z.val z.property y.val ((hgraph _ _).mp hyz).2.2 x.val ((hgraph _ _).mp hxy).2.2⟩

theorem internal_fixed_point (hZ : ModelsZFC E) {a : M} {R : M → M → Prop}
    (hR : FO E (fun v : Fin 2 → M => R (v 0) (v 1)))
    (hmono : ∀ s t, SubsetOf E s t → ∀ x, R s x → R t x) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ R c x := by
  let Closed (s : M) := ∀ x, E x a → R s x → E x s
  have hClosed {W : Type} (s : M ⊕ W) : FO E (fun v => Closed (value v s)) :=
    (((hR.eval₂ (older s) fresh).imp (fo_mem fresh (older s))).ball a).congr
      (fun v => by simp [Closed])
  let P (x : M) := ∀ s, SubsetOf E s a → Closed s → E x s
  have hP : FO E (fun v : Fin 1 → M => P (v 0)) :=
    ((fo_subset fresh (Sum.inl a)).imp ((hClosed fresh).imp
      (fo_mem (older (Sum.inr 0)) fresh))).forall₁.congr (fun v => by simp [P])
  obtain ⟨c, hc⟩ := separate hZ hP a
  have hpre : Closed c := by
    intro x hxa hx
    refine (hc x).mpr ⟨hxa, fun s hs hsc => hsc x hxa ?_⟩
    exact hmono c s (fun y hy => ((hc y).mp hy).2 s hs hsc) x hx
  obtain ⟨d, hd⟩ := separate hZ (P := R c) (hR.eval₂ (Sum.inl c) (Sum.inr 0)) a
  have hdc : SubsetOf E d c := fun x hx => hpre x ((hd x).mp hx).1 ((hd x).mp hx).2
  have hdClosed : Closed d :=
    fun x hx hRx => (hd x).mpr ⟨hx, hmono d c hdc x hRx⟩
  have hcd : SubsetOf E c d :=
    fun x hx => ((hc x).mp hx).2 d (fun y hy => ((hd y).mp hy).1) hdClosed
  exact ⟨c, fun x => ⟨fun hx => (hd x).mp (hcd x hx), fun hx => hpre x hx.1 hx.2⟩⟩

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean
theorem coded_cantor_bernstein (hZ : ModelsZFC E) {a b : M}
    (hab : Injects E a b) (hba : Injects E b a) :
    ∃ f, CodedBijection (E := E) f a b := by
  classical
  obtain ⟨f, hf, hf'⟩ := hab
  obtain ⟨g, hg, hg'⟩ := hba
  let Hit (s y : M) := ∃ x, E x s ∧ Relates E f x y
  have hHit {W : Type} (s y : M ⊕ W) : FO E (fun v => Hit (value v s) (value v y)) :=
    ((fo_mem fresh (older s)).and (fo_relates (Sum.inl f) fresh (older y))).exists₁.congr
      (fun v => by simp [Hit])
  let R (s x : M) := ¬ ∃ y, Relates E g y x ∧ ¬ Hit s y
  have hR : FO E (fun v : Fin 2 → M => R (v 0) (v 1)) :=
    (((fo_relates (Sum.inl g) fresh (older (Sum.inr 1))).and
      (hHit (older (Sum.inr 0)) fresh).not).exists₁.not).congr (fun v => by simp [R])
  obtain ⟨c, hc⟩ := internal_fixed_point hZ (a := a) hR (fun s t hst x hx ⟨y, hy, hn⟩ =>
    hx ⟨y, hy, fun ⟨z, hz, hzy⟩ => hn ⟨z, hst z hz, hzy⟩⟩)
  have hc' (x : M) (hx : E x a) :
      ¬ E x c ↔ ∃ y, Relates E g y x ∧ ¬ Hit c y := by
    rw [hc x, and_iff_right hx]
    exact not_not
  let P (x y : M) := (E x c ∧ Relates E f x y) ∨ (¬ E x c ∧ Relates E g y x)
  have hP : FO E (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    let x : M ⊕ Fin 2 := Sum.inr 0
    let y : M ⊕ Fin 2 := Sum.inr 1
    exact (((fo_mem x (Sum.inl c)).and (fo_relates (Sum.inl f) x y)).or
      ((fo_mem x (Sum.inl c)).not.and (fo_relates (Sum.inl g) y x))).congr (fun v => by simp [P, x, y])
  have hfun (x : M) (hx : E x a) : ∃! y, E y b ∧ P x y := by
    by_cases h : E x c
    · obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hf.2 x hx
      refine ⟨y, ⟨hy, Or.inl ⟨h, hxy⟩⟩, ?_⟩
      rintro y' ⟨_, ⟨_, hxy'⟩ | ⟨hn, _⟩⟩
      · exact functionFrom_value_unique hf hxy' hxy
      · exact (hn h).elim
    · obtain ⟨y, hy, _⟩ := (hc' x hx).mp h
      refine ⟨y, ⟨(functionFrom_relates hg hy).1, Or.inr ⟨h, hy⟩⟩, ?_⟩
      rintro y' ⟨_, ⟨he, _⟩ | ⟨_, hy'⟩⟩
      · exact (h he).elim
      · exact hg' y' y x hy' hy
  obtain ⟨k, hk, hgraph⟩ := definable_function_graph hZ hP hfun
  refine ⟨k, hk, ?_, ?_⟩
  · intro x x' y hxy hxy'
    obtain ⟨hxa, _, hx⟩ := (hgraph _ _).mp hxy
    obtain ⟨hxa', _, hx'⟩ := (hgraph _ _).mp hxy'
    have hmiss {x y : M} (hxa : E x a) (hn : ¬ E x c) (hgy : Relates E g y x) : ¬ Hit c y := by
      obtain ⟨y', hy', hfmiss⟩ := (hc' x hxa).mp hn
      exact hg' y' y x hy' hgy ▸ hfmiss
    rcases hx with ⟨hx, hxy⟩ | ⟨hx, hxy⟩ <;> rcases hx' with ⟨hx', hxy'⟩ | ⟨hx', hxy'⟩
    · exact hf' x x' y hxy hxy'
    · exact (hmiss hxa' hx' hxy' ⟨x, hx, hxy⟩).elim
    · exact (hmiss hxa hx hxy ⟨x', hx', hxy'⟩).elim
    · exact functionFrom_value_unique hg hxy hxy'
  · intro y hy
    by_cases h : Hit c y
    · obtain ⟨x, hx, hxy⟩ := h
      exact ⟨x, (hgraph x y).mpr ⟨((hc x).mp hx).1, hy, Or.inl ⟨hx, hxy⟩⟩⟩
    · obtain ⟨x, ⟨hx, hyx⟩, _⟩ := hg.2 y hy
      exact ⟨x, (hgraph x y).mpr ⟨hx, hy, Or.inr ⟨(hc' x hx).mpr ⟨y, hyx, h⟩, hyx⟩⟩⟩

theorem product_injects_into_reals (hZ : ModelsZFC E) {w reals t j b tags : M}
    (hpow : PowerSetOf E reals w) (hj : SubsetOf E j w)
    (ht : ∀ s, E s t → SubsetOf E s w)
    (htags : Injects E tags w)
    (htagTotal : ∀ n k, E n w → (E k w ∨ k = w) →
      ∃ p, E p tags ∧ OrderedPairOf E p n k)
    (hb : ∀ v, E v b ↔ ∃ s k, E s t ∧ E k j ∧ OrderedPairOf E v s k) :
    Injects E b reals := by
  obtain ⟨code, hcode, hcodeInj⟩ := htags
  let B (p i : M) := ∃ s k n, OrderedPairOf E p s k ∧
    TagIndex (E := E) tags code k n i ∧ (n = w ∨ E n s)
  have hB {V : Type} (p i : M ⊕ V) : FO E (fun v => B (value v p) (value v i)) := by
    let s : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older (older fresh)
    let k : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := older fresh
    let n : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
    let lift (x : M ⊕ V) := older (older (older x))
    exact ((fo_orderedPair (lift p) s k).and ((fo_tagIndex tags code k n (lift i)).and
      ((fo_eq n (Sum.inl w)).or (fo_mem n s)))).exists₁.exists₁.exists₁.congr
        (fun v => by simp [B, s, k, n, lift])
  obtain ⟨f, hf, hread⟩ := definable_powerset_function hZ hpow (a := b) hB
  have bit_at {p s k n i : M} (hp : OrderedPairOf E p s k)
      (hi : TagIndex (E := E) tags code k n i) : B p i ↔ n = w ∨ E n s := by
    refine ⟨?_, fun h => ⟨s, k, n, hp, hi, h⟩⟩
    rintro ⟨s', k', n', hp', hi', h⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_components hp hp'
    exact (tagIndex_injective hcodeInj hi hi').2.symm ▸ h
  refine ⟨f, hf, ?_⟩
  intro p p' z hp hp'
  obtain ⟨s, k, hs, hk, hpair⟩ := (hb p).mp ((hread _ _).mp hp).1
  obtain ⟨s', k', hs', hk', hpair'⟩ := (hb p').mp ((hread _ _).mp hp').1
  have same (i : M) (hi : E i w) : B p i ↔ B p' i := by
    simpa only [hi, true_and] using (((hread _ _).mp hp).2.2 i).symm.trans
      (((hread _ _).mp hp').2.2 i)
  obtain ⟨i, hi, hki⟩ := tagIndex_exists htagTotal hcode (hj _ hk) (Or.inr rfl)
  obtain ⟨u, l, n, hu, hli, _⟩ := (same i hi).mp ((bit_at hpair hki).mpr (Or.inl rfl))
  obtain ⟨rfl, rfl⟩ := orderedPair_components hpair' hu
  obtain rfl := (tagIndex_injective hcodeInj hki hli).1
  have he : s = s' := hZ.extensionality s s' fun x => by
    by_cases hx : E x w
    · obtain ⟨i, hi, hxi⟩ := tagIndex_exists htagTotal hcode (hj _ hk) (Or.inl hx)
      have hne : x ≠ w := fun e => mem_irrefl hZ w (e ▸ hx)
      simpa only [hne, false_or] using
        (bit_at hpair hxi).symm.trans ((same i hi).trans (bit_at hpair' hxi))
    · exact ⟨fun h => (hx (ht s hs x h)).elim, fun h => (hx (ht s' hs' x h)).elim⟩
  exact (orderedPair_existsUnique hZ s k).unique hpair (he.symm ▸ hpair')

theorem nodes_inject_into_product (hZ : ModelsZFC E) {t j b k : M} (hk : E k j)
    (hb : ∀ v, E v b ↔ ∃ s i, E s t ∧ E i j ∧ OrderedPairOf E v s i) :
    Injects E t b := by
  have hP : FO E (fun v : Fin 2 → M => OrderedPairOf E (v 1) (v 0) k) :=
    fo_orderedPair (Sum.inr 1) (Sum.inr 0) (Sum.inl k)
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hP (fun s hs => by
    obtain ⟨p, hp, hu⟩ := orderedPair_existsUnique hZ s k
    exact ⟨p, ⟨(hb p).mpr ⟨s, k, hs, hk, hp⟩, hp⟩, fun p' h => hu p' h.2⟩)
  exact ⟨f, hf, fun x y p hx hy =>
    (orderedPair_components ((hgraph _ _).mp hx).2.2 ((hgraph _ _).mp hy).2.2).1⟩

theorem fo_empty (x : M ⊕ V) :
    FO E (fun v => ∀ y, ¬ E y (value v x)) :=
  ((fo_mem fresh (older x)).not).forall₁.congr (fun v => by simp)

theorem fo_inductiveSet (a : M ⊕ V) :
    FO E (fun v => InductiveSet E (value v a)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let hzero := ((fo_mem (E := E) x (older a)).and (fo_empty x)).exists₁
  let hsucc := ((fo_mem (E := E) fresh (older (older a))).and
    (fo_successor (older x) fresh)).exists₁
  exact (hzero.and ((fo_mem x (older a)).imp hsucc).forall₁).congr
    (fun v => by simp [InductiveSet, IsSuccessor, x])

theorem exists_omega (hZ : ModelsZFC E) : ∃ w, IsOmega E w := by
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

abbrev membershipStructure {A : Type u} (D : A → A → Prop) : setLanguage.Structure A where
  funMap f _ := Empty.elim f
  RelMap r v := match r with
    | .mem => D (v 0) (v 1)

section Formula

variable {V : Type} {A : Type u} {D : A → A → Prop}

def memF (i j : V) : setLanguage.Formula V :=
  (show setLanguage.Relations 2 from SetRelation.mem).formula₂ (.var i) (.var j)

def eqF (i j : V) : setLanguage.Formula V :=
  (Language.Term.var i).equal (Language.Term.var j)

@[simp] theorem realize_memF (v : V → A) (i j : V) :
    let := membershipStructure D
    (memF i j).Realize v ↔ D (v i) (v j) := by
  exact Iff.rfl

@[simp] theorem realize_eqF [setLanguage.Structure A] (v : V → A) (i j : V) :
    (eqF i j).Realize v ↔ v i = v j := by
  simp [eqF]

variable [DecidableEq V]

def bindVar (i j : V) : V ⊕ Unit := if j = i then Sum.inr () else Sum.inl j

noncomputable def allF (i : V) (φ : setLanguage.Formula V) : setLanguage.Formula V :=
  (φ.relabel (bindVar i)).iAlls Unit

noncomputable def exF (i : V) (φ : setLanguage.Formula V) : setLanguage.Formula V :=
  (φ.relabel (bindVar i)).iExs Unit

noncomputable def uniqueF (i : V) (φ : setLanguage.Formula V) : setLanguage.Formula V :=
  (φ.relabel (bindVar i)).iExsUnique Unit

theorem bindVar_update (v : V → A) (i : V) (g : Unit → A) :
    Sum.elim v g ∘ bindVar i = Function.update v i (g ()) := by
  funext j
  by_cases h : j = i <;> simp [bindVar, h]

@[simp] theorem realize_allF [setLanguage.Structure A] (v : V → A) (i : V) (φ : setLanguage.Formula V) :
    (allF i φ).Realize v ↔ ∀ x, φ.Realize (Function.update v i x) := by
  simp only [allF, Language.Formula.realize_iAlls, Language.Formula.realize_relabel, bindVar_update]
  exact (Equiv.funUnique Unit A).forall_congr_left

@[simp] theorem realize_exF [setLanguage.Structure A] (v : V → A) (i : V) (φ : setLanguage.Formula V) :
    (exF i φ).Realize v ↔ ∃ x, φ.Realize (Function.update v i x) := by
  simp only [exF, Language.Formula.realize_iExs, Language.Formula.realize_relabel, bindVar_update]
  exact (Equiv.funUnique Unit A).exists_congr_left

@[simp] theorem realize_uniqueF [setLanguage.Structure A] (v : V → A) (i : V) (φ : setLanguage.Formula V) :
    (uniqueF i φ).Realize v ↔ ∃! x, φ.Realize (Function.update v i x) := by
  simp only [uniqueF, Language.Formula.realize_iExsUnique, Language.Formula.realize_relabel,
    bindVar_update]
  exact (Equiv.funUnique Unit A).existsUnique_congr (fun _ => Iff.rfl)

end Formula

section ZFSetModel

variable {M : Type} {E : M → M → Prop}

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

@[simp] theorem realize_zf_memF {V : Type} (v : V → ZFSet.{0}) (i j : V) :
    (memF i j).Realize v ↔ v i ∈ v j := Iff.rfl

abbrev GroundEmbedding (E : M → M → Prop) :=
  letI := membershipStructure E
  M ↪ₑ[setLanguage] ZFSet.{0}

private theorem pair_eq_of_membership {s x y : ZFSet.{0}}
    (h : ∀ t, t ∈ s ↔ t = x ∨ t = y) : s = {x, y} :=
  ZFSet.ext fun t => (h t).trans ZFSet.mem_pair.symm

private theorem orderedPair_eq_of_membership {p x y : ZFSet.{0}}
    (h : ∃ s t : ZFSet.{0},
      (∀ a, a ∈ s ↔ a = x ∨ a = x) ∧ (∀ a, a ∈ t ↔ a = x ∨ a = y) ∧
        ∀ a, a ∈ p ↔ a = s ∨ a = t) : p = ZFSet.pair x y := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  rw [pair_eq_of_membership hp, pair_eq_of_membership hs, pair_eq_of_membership ht,
    ZFSet.pair_eq_singleton, ZFSet.pair]

private theorem orderedPair_membership (x y : ZFSet.{0}) :
    ∃ s t : ZFSet.{0},
      (∀ a, a ∈ s ↔ a = x ∨ a = x) ∧ (∀ a, a ∈ t ↔ a = x ∨ a = y) ∧
        ∀ a, a ∈ ZFSet.pair x y ↔ a = s ∨ a = t :=
  ⟨{x}, {x, y}, (fun a => by simp), (fun _ => ZFSet.mem_pair),
    fun _ => ZFSet.mem_pair⟩

set_option maxHeartbeats 900000 in
private theorem ambient_choice (a : ZFSet.{0}) (ha : ∀ x ∈ a, ∃ y, y ∈ x) :
    ∃ (u f : ZFSet.{0}), (∀ z, z ∈ u ↔ ∃ x, x ∈ a ∧ z ∈ x) ∧
      (∀ p ∈ f, ∃ x ∈ a, ∃ y ∈ u, p = ZFSet.pair x y) ∧
      (∀ x ∈ a, ∃! y, y ∈ u ∧ ZFSet.pair x y ∈ f) ∧
      ∀ x y, ZFSet.pair x y ∈ f → y ∈ x := by
  classical
  let g (x : {x : ZFSet.{0} // x ∈ a}) := (ha x.val x.property).choose
  have hg (x : {x : ZFSet.{0} // x ∈ a}) : g x ∈ x.val :=
    (ha x.val x.property).choose_spec
  let f := ZFSet.range (fun x : {x : ZFSet.{0} // x ∈ a} => ZFSet.pair x.val (g x))
  have hF (p : ZFSet.{0}) : p ∈ f ↔
      ∃ x : {x : ZFSet.{0} // x ∈ a}, ZFSet.pair x.val (g x) = p := ZFSet.mem_range
  refine ⟨ZFSet.sUnion a, f, (fun _ => ZFSet.mem_sUnion), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, rfl⟩ := (hF _).mp hp
    exact ⟨x.val, x.property, g x, ZFSet.mem_sUnion_of_mem (hg x) x.property, rfl⟩
  · intro x hx
    refine ⟨g ⟨x, hx⟩, ⟨ZFSet.mem_sUnion_of_mem (hg ⟨x, hx⟩) hx,
      (hF _).mpr ⟨⟨x, hx⟩, rfl⟩⟩, ?_⟩
    rintro y ⟨_, hy⟩
    obtain ⟨z, hz⟩ := (hF _).mp hy
    obtain ⟨hzx, hzy⟩ := ZFSet.pair_inj.mp hz
    have he : z = ⟨x, hx⟩ := Subtype.ext hzx
    exact hzy.symm.trans (congrArg g he)
  · intro x y hp
    obtain ⟨z, hz⟩ := (hF _).mp hp
    obtain ⟨hzx, hzy⟩ := ZFSet.pair_inj.mp hz
    simpa only [hzx, hzy] using hg z

private noncomputable def pairF (p x y : ℕ) : setLanguage.Formula ℕ :=
  allF 8 ((memF 8 p).iff (eqF 8 x ⊔ eqF 8 y))

private noncomputable def orderedPairF : setLanguage.Formula ℕ :=
  exF 6 (exF 7 (pairF 6 4 4 ⊓ pairF 7 4 5 ⊓ pairF 3 6 7))

private noncomputable def relatesF : setLanguage.Formula ℕ :=
  exF 3 (memF 3 2 ⊓ orderedPairF)

private noncomputable def unionF (u : ℕ) : setLanguage.Formula ℕ :=
  allF 3 ((memF 3 u).iff (exF 4 (memF 4 0 ⊓ memF 3 4)))

set_option maxHeartbeats 1200000 in
private theorem reflects_choice (f : GroundEmbedding E) (a : M) :
    (∀ x, E x a → ∃ y, E y x) →
    ∃ u g, UnionOf E u a ∧ FunctionFrom E g a u ∧
      ∀ x y, Relates E g x y → E y x := by
  let := membershipStructure E
  let pre : setLanguage.Formula ℕ := allF 4 ((memF 4 0).imp (exF 5 (memF 5 4)))
  let post : setLanguage.Formula ℕ := exF 1 (exF 2
    (unionF 1 ⊓
      allF 3 ((memF 3 2).imp (exF 4 (memF 4 0 ⊓ exF 5 (memF 5 1 ⊓ orderedPairF)))) ⊓
      allF 4 ((memF 4 0).imp (uniqueF 5 (memF 5 1 ⊓ relatesF))) ⊓
      allF 4 (allF 5 (relatesF.imp (memF 5 4)))))
  let v : ℕ → M := fun _ => a
  intro ha
  have hp : pre.Realize (f ∘ v) := (f.map_formula pre v).mpr (by
    simpa [pre, v, Function.update_apply, Sum.inr.injEq] using ha)
  have hu : ∀ x ∈ f a, ∃ y, y ∈ x := by
    simpa [pre, v, Function.update_apply, Sum.inr.injEq, Function.comp_def] using hp
  obtain ⟨u, g, hu, hg, hfun, hc⟩ := ambient_choice (f a) hu
  let isPair (p x y : ZFSet.{0}) :=
    ∃ s t : ZFSet.{0},
      (∀ a, a ∈ s ↔ a = x ∨ a = x) ∧ (∀ a, a ∈ t ↔ a = x ∨ a = y) ∧
        ∀ a, a ∈ p ↔ a = s ∨ a = t
  have hex : ∃ (u g : ZFSet.{0}), (∀ z, z ∈ u ↔ ∃ x ∈ f a, z ∈ x) ∧
      (∀ p ∈ g, ∃ x ∈ f a, ∃ y ∈ u, isPair p x y) ∧
      (∀ x ∈ f a, ∃! y, y ∈ u ∧ ∃ p ∈ g, isPair p x y) ∧
      ∀ x y, (∃ p ∈ g, isPair p x y) → y ∈ x := by
    refine ⟨u, g, hu, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hg p hp
      exact ⟨x, hx, y, hy, orderedPair_membership x y⟩
    · intro x hx
      refine (existsUnique_congr (fun y => and_congr_right (fun _ => ?_))).mp (hfun x hx)
      constructor
      · intro h
        exact ⟨_, h, orderedPair_membership x y⟩
      · rintro ⟨p, hp, hxy⟩
        exact (orderedPair_eq_of_membership hxy) ▸ hp
    · rintro x y ⟨p, hp, hxy⟩
      exact hc x y ((orderedPair_eq_of_membership hxy) ▸ hp)
  have hpost : post.Realize (f ∘ v) := by
    simpa [post, unionF, relatesF, orderedPairF, pairF, v, Function.comp_def, and_assoc,
      isPair, -Language.ElementaryEmbedding.map_formula] using hex
  have hmodel := (f.map_formula post v).mp hpost
  simpa [post, unionF, relatesF, orderedPairF, pairF, v, Function.update_apply, Sum.inr.injEq, UnionOf,
    FunctionFrom, RelationOn, Relates, OrderedPairOf, PairOf, and_assoc] using hmodel

set_option maxHeartbeats 1200000 in
private theorem reflects_schemes (f : GroundEmbedding E) : Schemes E := by
  classical
  let := membershipStructure E
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have h30 : (3 : ℕ) ≠ 0 := by decide
  have h31 : (3 : ℕ) ≠ 1 := by decide
  have h32 : (3 : ℕ) ≠ 2 := by decide
  constructor
  · intro s hs a
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
    let x : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 0
    let b : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 1
    let d : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 2
    let φ' : setLanguage.Formula ((Set.univ : Set M) ⊕ ℕ) := φ.relabel (Sum.map id (fun _ => 0))
    let v : ((Set.univ : Set M) ⊕ ℕ) → M := Sum.elim Subtype.val (fun _ => a)
    let post := exF b (allF x ((memF x b).iff (memF x d ⊓ φ')))
    have hφ' (k : M) (l : M) :
        φ'.Realize (Function.update (Function.update v b l) x k) ↔ k ∈ s := by
      simp only [φ', Language.Formula.realize_relabel]
      have hval : Function.update (Function.update v b l) x k ∘ Sum.map id (fun _ : Fin 1 => 0) =
          Sum.elim Subtype.val (fun _ => k) := by
        funext i
        cases i <;> simp only [v, x, b, Function.comp_apply, Sum.map_inl, Sum.map_inr,
          Sum.elim_inl, Sum.elim_inr, id_eq, Function.update_apply, Sum.inl_ne_inr, Sum.inr.injEq, if_false, if_true]
      rw [hval]
      change _ ↔ (fun _ : Fin 1 => k) ∈ {z | z 0 ∈ s}
      rw [hφ]
      rfl
    have hu : post.Realize (f ∘ v) := by
      simp only [post, realize_exF, realize_allF, Language.Formula.realize_iff,
        Language.Formula.realize_inf, realize_zf_memF]
      refine ⟨ZFSet.sep (fun k => φ'.Realize (Function.update (f ∘ v) x k)) (f a), fun k => ?_⟩
      have hupdate (l : ZFSet.{0}) :
          φ'.Realize (Function.update (Function.update (f ∘ v) b l) x k) ↔
            φ'.Realize (Function.update (f ∘ v) x k) := by
        simp only [φ', Language.Formula.realize_relabel]
        refine Iff.of_eq (congrArg (fun w => φ.Realize w) ?_)
        funext i
        cases i <;> simp [x, b]
      rw [hupdate]
      simp [x, b, d, Sum.inr.injEq, v, Function.comp_def]
    have hm := (f.map_formula post v).mp hu
    simp only [post, realize_exF, realize_allF, Language.Formula.realize_iff,
      Language.Formula.realize_inf, realize_memF, hφ'] at hm
    simpa only [x, b, d, Function.update_apply, Sum.inr.injEq, h10, h20, h21, if_false,
      if_true, v, Sum.elim_inr] using hm

  · intro r hr a hfun
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hr
    let x : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 0
    let y : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 1
    let b : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 2
    let d : ((Set.univ : Set M) ⊕ ℕ) := Sum.inr 3
    let ρ := φ.relabel (Sum.map id (fun i => if i = 0 then 0 else 1))
    let v : ((Set.univ : Set M) ⊕ ℕ) → M := Sum.elim Subtype.val (fun _ => a)
    let pre := allF x ((memF x d).imp (uniqueF y ρ))
    let post := exF b (allF y ((memF y b).iff (exF x (memF x d ⊓ ρ))))
    have hrel' (w : ((Set.univ : Set M) ⊕ ℕ) → ZFSet.{0}) :
        ρ.Realize w ↔ φ.Realize (Sum.elim (w ∘ Sum.inl) ![w x, w y]) := by
      simp only [ρ, Language.Formula.realize_relabel]
      refine Iff.of_eq (congrArg (fun w => φ.Realize w) ?_)
      funext i
      rcases i with c | i
      · rfl
      · fin_cases i <;> rfl
    have hrel (k l : M) :
        φ.Realize (Sum.elim Subtype.val ![k, l]) ↔ (k, l) ∈ r := by
      change _ ↔ (![k, l] : Fin 2 → M) ∈ {z | (z 0, z 1) ∈ r}
      rw [hφ]
      rfl
    have hrelM (w : ((Set.univ : Set M) ⊕ ℕ) → M) :
        ρ.Realize w ↔ φ.Realize (Sum.elim (w ∘ Sum.inl) ![w x, w y]) := by
      simp only [ρ, Language.Formula.realize_relabel]
      refine Iff.of_eq (congrArg (fun w => φ.Realize w) ?_)
      funext i
      rcases i with c | i
      · rfl
      · fin_cases i <;> rfl
    have hp : pre.Realize (f ∘ v) := (f.map_formula pre v).mpr (by
      simpa only [pre, realize_allF, Language.Formula.realize_imp, realize_memF, realize_uniqueF,
        hrelM, hrel, x, y, d, Function.update_apply, Sum.inr.injEq, h01, h30, if_false,
        if_true, v, Function.comp_def, Sum.inl_ne_inr, Sum.elim_inl, Sum.elim_inr] using hfun)
    let R (k l : ZFSet.{0}) :=
      φ.Realize (Sum.elim (fun c => f c.val) ![k, l])
    have hR : ∀ k ∈ f a, ∃! l, R k l := by
      simpa [pre, hrel', R, x, y, d, Function.update_apply, Sum.inr.injEq, v, Function.comp_def] using hp
    let g (k : {k : ZFSet.{0} // k ∈ f a}) : ZFSet.{0} := (hR k.val k.property).exists.choose
    have hg (k : {k : ZFSet.{0} // k ∈ f a}) : R k.val (g k) :=
      (hR k.val k.property).exists.choose_spec
    have hb (l : ZFSet.{0}) : l ∈ ZFSet.range g ↔ ∃ k ∈ f a, R k l := by
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k.val, k.property, hg k⟩
      · rintro ⟨k, hk, hkl⟩
        exact ⟨⟨k, hk⟩, (hR k hk).unique (hg ⟨k, hk⟩) hkl⟩
    have hpost : post.Realize (f ∘ v) := by
      simpa [post, hrel', R, x, y, b, d, Function.update_apply, Sum.inr.injEq, v, Function.comp_def] using
        (show ∃ s : ZFSet.{0}, ∀ l, l ∈ s ↔ ∃ k ∈ f a, R k l from ⟨ZFSet.range g, hb⟩)
    simpa only [post, realize_exF, realize_allF, Language.Formula.realize_iff,
      Language.Formula.realize_inf, realize_memF, hrelM, hrel, x, y, b, d, Function.update_apply,
      Sum.inr.injEq, h10, h21, h30, h31, h32, if_false, if_true, Sum.inl_ne_inr, v, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr] using
      (f.map_formula post v).mp hpost

set_option maxHeartbeats 1500000 in
theorem modelsZFC_of_elementary [Nonempty M] (f : GroundEmbedding E) : ModelsZFC E := by
  let := membershipStructure E
  let x₀ := Classical.choice (inferInstance : Nonempty M)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, reflects_schemes f, reflects_choice f⟩
  · intro a b hab
    let φ := allF (2 : ℕ) ((memF 2 0).iff (memF 2 1))
    let v : ℕ → M := fun i => if i = 0 then a else b
    have h : φ.Realize (f ∘ v) :=
      (f.map_formula φ v).mpr (by simpa [φ, v, Function.update_apply, Sum.inr.injEq] using hab)
    apply f.injective
    exact ZFSet.ext (by simpa [φ, v, Function.update_apply, Sum.inr.injEq, Function.comp_def] using h)
  · let φ := exF (0 : ℕ) (allF 1 (memF 1 0).not)
    let v : ℕ → M := fun _ => x₀
    have h : φ.Realize (f ∘ v) := by
      simpa [φ, -Language.ElementaryEmbedding.map_formula] using
        (show ∃ a : ZFSet.{0}, ∀ x, x ∉ a from ⟨∅, ZFSet.notMem_empty⟩)
    simpa [φ, Function.update_apply, Sum.inr.injEq] using (f.map_formula φ v).mp h
  · intro a b
    let φ := exF 2 (pairF 2 0 1)
    let v : ℕ → M := fun i => if i = 0 then a else b
    have h : φ.Realize (f ∘ v) := by
      simpa [φ, pairF, v, Function.comp_def, Function.update_apply, Sum.inr.injEq] using
        (show ∃ p : ZFSet.{0}, ∀ z, z ∈ p ↔ z = f a ∨ z = f b from
          ⟨{f a, f b}, fun _ => ZFSet.mem_pair⟩)
    simpa [φ, pairF, v, Function.update_apply, Sum.inr.injEq, PairOf] using (f.map_formula φ v).mp h
  · intro a
    let φ := exF 1 (unionF 1)
    let v : ℕ → M := fun _ => a
    have h : φ.Realize (f ∘ v) := by
      simpa [φ, unionF, v, Function.comp_def, Function.update_apply, Sum.inr.injEq] using
        (show ∃ u : ZFSet.{0}, ∀ z, z ∈ u ↔ ∃ x ∈ f a, z ∈ x from
          ⟨ZFSet.sUnion (f a), fun _ => ZFSet.mem_sUnion⟩)
    simpa [φ, unionF, v, Function.update_apply, Sum.inr.injEq, UnionOf] using (f.map_formula φ v).mp h
  · intro a
    let φ := exF (1 : ℕ) (allF 2 ((memF 2 1).iff (allF 3 ((memF 3 2).imp (memF 3 0)))))
    let v : ℕ → M := fun _ => a
    have h : φ.Realize (f ∘ v) := by
      simpa [φ, v, Function.comp_def, Function.update_apply, Sum.inr.injEq] using
        (show ∃ p : ZFSet.{0}, ∀ z, z ∈ p ↔ ∀ x ∈ z, x ∈ f a from
          ⟨ZFSet.powerset (f a), fun _ => ZFSet.mem_powerset⟩)
    simpa [φ, v, Function.update_apply, Sum.inr.injEq, PowerSetOf, SubsetOf] using (f.map_formula φ v).mp h
  · let φ := exF (0 : ℕ)
      (exF 1 (memF 1 0 ⊓ allF 2 (memF 2 1).not) ⊓
        allF 1 ((memF 1 0).imp (exF 2 (memF 2 0 ⊓
          allF 3 ((memF 3 2).iff (memF 3 1 ⊔ eqF 3 1))))))
    let v : ℕ → M := fun _ => x₀
    have h : φ.Realize (f ∘ v) := by
      simp [φ, -Language.ElementaryEmbedding.map_formula]
      exact ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩,
        fun n hn => ⟨insert n n, ZFSet.omega_succ hn, fun z => by
          simp only [ZFSet.mem_insert_iff, or_comm]⟩⟩
    simpa [φ, Function.update_apply, Sum.inr.injEq, InductiveSet] using (f.map_formula φ v).mp h
  · intro a ha
    let v : ℕ → M := fun _ => a
    let pre := exF (1 : ℕ) (memF 1 0)
    let post := exF (1 : ℕ) (memF 1 0 ⊓
      allF 2 ((memF 2 1).imp (memF 2 0).not))
    have hpre : pre.Realize (f ∘ v) := (f.map_formula pre v).mpr (by
      simpa [pre, v, Function.update_apply, Sum.inr.injEq] using ha)
    have hne : ∃ x, x ∈ f a := by
      simpa [pre, v, Function.update_apply, Sum.inr.injEq, Function.comp_def] using hpre
    obtain ⟨y, hy, hy'⟩ := ZFSet.regularity (f a) (by
      rintro h
      obtain ⟨x, hx⟩ := hne
      exact ZFSet.notMem_empty x (h ▸ hx))
    have hp : post.Realize (f ∘ v) := by
      simp [post, v, Function.comp_def]
      refine ⟨y, hy, fun z hz hza => ZFSet.notMem_empty z ?_⟩
      rw [← hy']
      exact ZFSet.mem_inter.mpr ⟨hza, hz⟩
    simpa [post, v, Function.update_apply, Sum.inr.injEq] using (f.map_formula post v).mp hp

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/SetTheory/PartitionConsistency/Logic/GroundModels.lean#L317
noncomputable def collapse (hw : WellFounded E) : M → ZFSet.{0} :=
  hw.fix (fun a prev => ZFSet.range (fun b : {b // E b a} => prev b.val b.property))

theorem mem_collapse (hw : WellFounded E) (a : M) (z : ZFSet.{0}) :
    z ∈ collapse hw a ↔ ∃ b, E b a ∧ collapse hw b = z := by
  have heq : collapse hw a = ZFSet.range (fun b : {b // E b a} => collapse hw b.val) :=
    hw.fix_eq _ a
  rw [heq, ZFSet.mem_range]
  exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.property, hb⟩, fun ⟨b, hb, hz⟩ => ⟨⟨b, hb⟩, hz⟩⟩

theorem collapse_injective (hw : WellFounded E) (hZ : ModelsZFC E) :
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
structure TransitiveRepresentation {M : Type} (E : M → M → Prop) where
  toSet : M → ZFSet.{0}
  injective : Function.Injective toSet
  mem_iff : ∀ {a b}, toSet a ∈ toSet b ↔ E a b
  transitive : ∀ {a z}, z ∈ toSet a → ∃ b, toSet b = z

namespace TransitiveRepresentation

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

theorem subset_iff {a b : M} : j.toSet a ⊆ j.toSet b ↔ SubsetOf E a b := by
  constructor
  · intro h x hx
    exact j.mem_iff.mp (h (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.mem_iff.mpr (h x (j.mem_iff.mp hz))

theorem transitiveSet_iff {a : M} : (j.toSet a).IsTransitive ↔ TransitiveSet E a := by
  constructor
  · intro h x hx
    exact j.subset_iff.mp (h _ (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.subset_iff.mpr (h x (j.mem_iff.mp hz))

theorem ordinal_iff {a : M} : (j.toSet a).IsOrdinal ↔ IsOrdinal E a := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  refine and_congr j.transitiveSet_iff ⟨?_, ?_⟩
  · intro h x hx
    exact j.transitiveSet_iff.mp (h _ (j.mem_iff.mpr hx))
  · intro h z hz
    obtain ⟨x, rfl⟩ := j.transitive hz
    exact j.transitiveSet_iff.mpr (h x (j.mem_iff.mp hz))

theorem pairOf_iff {p x y : M} : PairOf E p x y ↔ j.toSet p = {j.toSet x, j.toSet y} := by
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

theorem orderedPairOf_iff {p x y : M} :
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

theorem relates_iff {r x y : M} :
    Relates E r x y ↔ ZFSet.pair (j.toSet x) (j.toSet y) ∈ j.toSet r := by
  constructor
  · rintro ⟨p, hp, hop⟩
    rw [← j.orderedPairOf_iff.mp hop]
    exact j.mem_iff.mpr hp
  · intro h
    obtain ⟨p, hp⟩ := j.transitive h
    exact ⟨p, j.mem_iff.mp (hp.symm ▸ h), j.orderedPairOf_iff.mpr hp⟩

theorem relationOn_iff {r a b : M} :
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

theorem product_eq (hZ : ModelsZFC E) {a b p : M}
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

theorem sep_eq {a b : M} {P : ZFSet.{0} → Prop}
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

theorem functionFrom_iff {f a b : M} :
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

theorem powerSetOf_iff {p a : M} :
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

theorem injects_iff {a b : M} :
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

theorem empty_iff {a : M} : j.toSet a = ∅ ↔ ∀ x, ¬ E x a := by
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

theorem adjoin_eq {a x b : M} (h : ∀ z, E z b ↔ E z a ∨ z = x) :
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

theorem unionOf_iff {u a : M} : UnionOf E u a ↔ j.toSet u = ZFSet.sUnion (j.toSet a) := by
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
theorem omega_eq (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w) : j.toSet w = ZFSet.omega := by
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

theorem wellFounded (j : TransitiveRepresentation E) : WellFounded E :=
  Subrelation.wf (fun {_ _} h => j.mem_iff.mpr h) (InvImage.wf j.toSet ZFSet.mem_wf)

theorem internalWellOrdered_iff {r s : M} :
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

theorem internalNode_iff {q r s : M} :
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

theorem modelEndExt_iff {r s t : M} :
    Internal.ModelEndExt (E := E) r s t ↔ j.toSet s ⊆ j.toSet t ∧
      ∀ x ∈ j.toSet s, ∀ y ∈ j.toSet t, ZFSet.pair y x ∈ j.toSet r → y ∈ j.toSet s := by
  refine and_congr j.subset_iff.symm ⟨?_, ?_⟩
  · intro h x hx y hy hyx
    obtain ⟨x', rfl⟩ := j.transitive hx
    obtain ⟨y', rfl⟩ := j.transitive hy
    exact j.mem_iff.mpr (h x' y' (j.mem_iff.mp hx) (j.mem_iff.mp hy) (j.relates_iff.mpr hyx))
  · intro h x y hx hy hyx
    exact j.mem_iff.mp (h _ (j.mem_iff.mpr hx) _ (j.mem_iff.mpr hy) (j.relates_iff.mp hyx))

end TransitiveRepresentation

private theorem countable_setLanguage : setLanguage.card ≤ Cardinal.aleph0 := by
  apply Cardinal.mk_le_aleph0_iff.mpr
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, SetRelation n))
  have (n : ℕ) : Subsingleton (SetRelation n) :=
    ⟨fun a b => by cases a; cases b; rfl⟩
  infer_instance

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
  OMA.Mo271154.Ground.membershipStructure (fun a b : M => a.val ∈ b.val)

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
def SatisfiesChoice (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, (∅ : ZFSet.{u}) ∉ x →
    ∃ c ∈ M, ZFSet.IsFunc x (ZFSet.sUnion x) c ∧ ∀ a ∈ x, ∀ y, ZFSet.pair a y ∈ c → y ∈ a

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L620
def IsZFCModel (M : ZFClass.{u}) : Prop := M.IsZFModel ∧ M.SatisfiesChoice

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

theorem TransitiveRepresentation.paperLibModel_iff (j : TransitiveRepresentation E) :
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

theorem modelsZFC_of_paperLibModel {C : ZFClass.{0}} (hC : ZFClass.IsZFCModel C) (e : M ≃ C) :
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
theorem countable_genericExtension_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    (G : Set ZFSet.{u}) : (M.genericExtension G).Countable := by
  have hEq : M.genericExtension G = ZFSet.nameVal G '' M := by
    ext y
    rw [mem_genericExtension_iff, Set.mem_image]
  rw [hEq]
  exact hMcnt.image _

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

theorem omega_eq_toZFSet_omega0 :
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
theorem isOrdinal_omega : ZFSet.omega.{u}.IsOrdinal :=
  omega_eq_toZFSet_omega0 ▸ isOrdinal_toZFSet Ordinal.omega0

@[simp]
theorem isTransitive_omega : ZFSet.omega.{u}.IsTransitive :=
  isOrdinal_omega.isTransitive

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

theorem SatisfiesComprehension.sep_mem (hM : M.SatisfiesComprehension) {x : ZFSet.{u}}
    (hx : x ∈ M) (φ : Language.set.Formula (M ⊕ Fin 1)) :
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M := hM x hx φ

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

theorem IsRudimentaryClosed.succ_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : insert x x ∈ M := hM.insert_mem hx hx

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/InnerModelCardinals/Basic.lean#L627
theorem IsZFCModel.isZFModel {M : ZFClass.{u}} (hM : M.IsZFCModel) : M.IsZFModel := hM.1

theorem IsZFCModel.satisfiesChoice {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.SatisfiesChoice := hM.2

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

theorem ZFDef.not (hP : ZFDef n P) : ZFDef n (fun M hM xs ↦ ¬ P M hM xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ.not, fun M hM xs ↦ by simp [hφ M hM xs]⟩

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

theorem IsZFModel.sep_mem_param (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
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

theorem IsZFModel.isDef_eq_sep (hM : M.IsZFModel) {A : ZFSet.{u}} (hAM : A ∈ M)
    {P : (Fin n → M) → ZFSet.{u} → Prop}
    (hP : IsDef M (n + 1) fun xs ↦ P (xs ∘ Fin.succ) (xs 0).1) :
    IsDef M (n + 1) fun xs ↦ (xs 0).1 = A.sep (P (xs ∘ Fin.succ)) :=
  hM.isTransitiveClass.isDef_eq_of_mem_iff (Q := fun ps z ↦ z ∈ A ∧ P ps z)
    (hM.sep_mem_param hAM hP) ((IsDef.of_mem_const 0 ⟨A, hAM⟩).and hP) (fun _ _ ↦ ZFSet.mem_sep)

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

theorem zfDef_isFunc : ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.IsFunc (xs 0).1 (xs 1).1 (xs 2).1) :=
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

theorem IsZFModel.nameVal_mem_and_def {N : ZFClass.{u}} (hN : N.IsZFModel)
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

theorem IsZFModel.nameVal_mem {N : ZFClass.{u}} (hN : N.IsZFModel)
    {G : Set ZFSet.{u}} {gSet : ZFSet.{u}} (hgSet : gSet ∈ N)
    (hcode : ∀ p, p ∈ gSet ↔ p ∈ G) {τ : ZFSet.{u}} (hτ : τ ∈ N) :
    ZFSet.nameVal G τ ∈ N :=
  (hN.nameVal_mem_and_def hgSet hcode).1 τ hτ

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

theorem ForcesMem.mem_pSet {pSet leSet p τ₁ τ₂ : ZFSet.{u}} (h : ForcesMem pSet leSet p τ₁ τ₂) :
    p ∈ pSet := h.1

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

theorem Forces.mem_pSet {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (h : Forces M pSet leSet one p φ τ) : p ∈ pSet := by
  cases φ with
  | falsum => exact h.elim
  | equal => exact ZFSet.ForcesEq.mem_pSet h
  | rel R ts => cases R; exact ZFSet.ForcesMem.mem_pSet h
  | imp => exact h.1
  | all => exact h.1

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

def bdMem0 {n : ℕ} (i j : Fin n) : Language.set.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j))

@[simp]
theorem forces_bdMem0 {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (i j : Fin n) (τ : Fin n → M) :
    Forces M pSet leSet one p (bdMem0 i j) τ = ZFSet.ForcesMem pSet leSet p (τ i).1 (τ j).1 := rfl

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

theorem exists_gSet_and_minimal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∃ gSet ∈ M.genericExtension G,
      (∀ p, p ∈ gSet ↔ p ∈ G) ∧
      ∀ N : ZFClass.{u}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N := by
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
  let gSet : ZFSet.{u} := ZFSet.nameVal G Gdot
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
def IsZFInjection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂

@[simp] theorem isZFInjection_iff {x y f : ZFSet.{u}} : IsZFInjection x y f ↔
    IsFunc x y f ∧ ∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂ := Iff.rfl

theorem isZFInjection_empty (y : ZFSet.{u}) : IsZFInjection (∅ : ZFSet.{u}) y ∅ :=
  ⟨⟨empty_subset _, fun _ hz ↦ (notMem_empty _ hz).elim⟩, fun _ hz ↦ (notMem_empty _ hz).elim⟩

def IsZFBijection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
  ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

@[simp] theorem isZFBijection_iff {x y f : ZFSet.{u}} : IsZFBijection x y f ↔
    IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
    ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := Iff.rfl

theorem IsZFBijection.isZFInjection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
    IsZFInjection x y f := ⟨hf.1, hf.2.1⟩

theorem card_eq_of_isZFBijection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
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

def IsZFOrdRelIso (f ξ B R : ZFSet.{u}) : Prop :=
  ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
  ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
    pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R)

@[simp] theorem isZFOrdRelIso_iff {f ξ B R : ZFSet.{u}} : IsZFOrdRelIso f ξ B R ↔
    ξ.IsOrdinal ∧ IsFunc ξ B f ∧ (∀ v ∈ B, ∃ u ∈ ξ, pair u v ∈ f) ∧
    ∀ u₁ ∈ ξ, ∀ u₂ ∈ ξ, ∀ v₁ ∈ B, ∀ v₂ ∈ B,
      pair u₁ v₁ ∈ f → pair u₂ v₂ ∈ f → (u₁ ∈ u₂ ↔ pair v₁ v₂ ∈ R) := Iff.rfl

theorem IsZFOrdRelIso.unique {f₁ f₂ ξ₁ ξ₂ B R : ZFSet.{u}}
    (h₁ : IsZFOrdRelIso f₁ ξ₁ B R) (h₂ : IsZFOrdRelIso f₂ ξ₂ B R) : ξ₁ = ξ₂ ∧ f₁ = f₂ := by
  have key : ∀ α : Ordinal.{u}, ∀ u₁ ∈ ξ₁, u₁.rank = α → ∀ u₂ ∈ ξ₂, ∀ v ∈ B,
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

theorem zfDef_isZFInjection :
    ZFDef.{u} 3 (fun _ _ xs ↦ ZFSet.IsZFInjection (xs 0).1 (xs 1).1 (xs 2).1) :=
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

theorem zfDef_isZFOrdRelIso :
    ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.IsZFOrdRelIso (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) :=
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

theorem IsZFModel.toZFSet_mem_of_le {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M) (hβα : β ≤ α) : β.toZFSet ∈ M := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hα
  · exact hM.isTransitiveClass.mem_of_mem hα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

theorem IsZFModel.add_one_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (α + 1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact hM.isRudimentaryClosed.insert_mem hα hα

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L135
end BasicModelHelpers

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L258
section WellOrdering

theorem IsZFModel.exists_hartogs_ord {M : ZFClass.{u}} (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ η : Ordinal.{u}, η.toZFSet ∈ M ∧ ¬ ∃ f ∈ M, ZFSet.IsZFInjection η.toZFSet S f := by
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
  let η : Ordinal.{u} := U.rank + 1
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

theorem IsZFCModel.exists_ord_bijection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet S f := by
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
  let rem : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦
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
  let step : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun u g ↦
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
  let f : Ordinal.{u} → ZFSet.{u} := fun β ↦ wfRecStep step β.toZFSet
  have hrem_f : ∀ β : Ordinal.{u}, ∀ s : ZFSet.{u},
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
  let Hit : Set Ordinal.{u} := {β : Ordinal.{u} | β < η ∧ f β = S}
  have hexHit : Hit.Nonempty := by
    by_contra hne
    exact hno ⟨(η.toZFSet.prod S).sep (· ∈ F),
      (IsDef.of_mem_const 0 ⟨F, hFM⟩).sep_mem htr hcomp (hrud.prod_mem hηM hSM),
      hInjOn η le_rfl fun β hβη hEq ↦ hne ⟨β, hβη, hEq⟩⟩
  let α : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) Hit hexHit
  obtain ⟨hαη, hfα⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) Hit hexHit
  have hαM := hZF.toZFSet_mem_of_le hηM hαη.le
  have heInj := hInjOn α hαη.le fun β hβα hEq ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Hit ⟨hβα.trans hαη, hEq⟩ hβα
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

theorem IsZFModel.exists_isFunc_of_ord_surj {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B F : ZFSet.{u}} {α : Ordinal.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hFM : F ∈ M)
    (hαM : α.toZFSet ∈ M)
    (hFuniq : ∀ β y₁ y₂, ZFSet.pair β y₁ ∈ F → ZFSet.pair β y₂ ∈ F → y₁ = y₂)
    (hFsurj : ∀ y ∈ B, ∃ β < α, ZFSet.pair β.toZFSet y ∈ F)
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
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
  · let Sa : Set Ordinal.{u} := {β | β < α ∧ ∃ b ∈ B, R a b ∧ ZFSet.pair β.toZFSet b ∈ F}
    have hSne : Sa.Nonempty := let ⟨b, hbB, hab⟩ := htot a ha; let ⟨β, hβα, hβb⟩ := hFsurj b hbB
      ⟨β, hβα, b, hbB, hab, hβb⟩
    let β := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) Sa hSne
    obtain ⟨hβα, b, hbB, hab, hβb⟩ :=
      WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) Sa hSne
    have hβm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα
    have hmin : ∀ γ : M, γ.1 ∈ β.toZFSet → ∀ b' : M, b'.1 ∈ B → ZFSet.pair γ.1 b'.1 ∈ F →
        ¬ R a b'.1 := fun γ hγ b' hb'B hγb' hab' ↦
      let ⟨δ, hδβ, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Sa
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

theorem satisfiesChoice_genericExtension {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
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

theorem isZFCModel_genericExtension_proof {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFCModel :=
  ⟨isZFModel_genericExtension hM.isZFModel hP hpM hleM honeM hG,
   satisfiesChoice_genericExtension hM hP hpM hleM honeM hG⟩

end GenericChoice

end ZFClass

end

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

theorem exists_countable_representation {C : ZFClass.{0}} (hc : C.Countable)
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

theorem exists_countable_generic_model {M : Type} {E : M → M → Prop}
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

variable {M : ZFClass.{u}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/InnerModel/Basic.lean#L443
theorem IsRudimentaryClosed.natCast_toZFSet_mem (hrud : M.IsRudimentaryClosed) :
    ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ M
  | 0 => by simpa using hrud.empty_mem
  | n + 1 => by
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hrud.succ_mem (hrud.natCast_toZFSet_mem n)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelCombinatorics.lean#L90
def IsModelFinite (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f

@[simp]
theorem isModelFinite_iff {x : ZFSet.{u}} :
    M.IsModelFinite x ↔
      x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f := Iff.rfl

theorem IsRudimentaryClosed.finite_subset_mem (hC : M.IsRudimentaryClosed)
    {X : ZFSet.{u}} (hfin : (X : Set ZFSet.{u}).Finite) (hsub : (X : Set ZFSet.{u}) ⊆ M) :
    X ∈ M := by
  classical
  have build (s : Finset ZFSet.{u}) : (↑s : Set ZFSet.{u}) ⊆ M →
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

theorem IsZFModel.exists_bij_nat_of_card_eq (hC : M.IsZFModel)
    (n : ℕ) {X : ZFSet.{u}} (hX : X ∈ M) (hcard : X.card = (n : Cardinal.{u})) :
    ∃ f ∈ M, ZFSet.IsZFBijection X (n : Ordinal.{u}).toZFSet f := by
  classical
  let N := (n : Ordinal.{u}).toZFSet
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
  have hF {a b : ZFSet.{u}} : ZFSet.pair a b ∈ f ↔ ∃ x : X, x.val = a ∧ (e x).val = b := by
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

theorem IsZFModel.isModelFinite_iff_card_lt_aleph0 (hZF : M.IsZFModel) {x : ZFSet.{u}} :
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
    exact ⟨hxM, (n : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), f, hfM, hf⟩

end ZFClass

end FiniteConditions

namespace ZFClass

universe v

open scoped Cardinal Ordinal

theorem zfDef_isEmpty : ZFDef.{v} 1 (fun _ _ xs => (xs 0).val = ∅) := by
  refine ((ZFDef.of_mem 0 1).not.all).congr fun _ hC xs => ?_
  symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h => ZFSet.ext fun z => iff_of_false
      (fun hz => h ⟨z, hC.isTransitiveClass (xs 0).property hz⟩ hz) (ZFSet.notMem_empty z),
    fun h z => h ▸ ZFSet.notMem_empty z.val⟩

theorem zfDef_isSucc : ZFDef.{v} 2 (fun _ _ xs => (xs 1).val = insert (xs 0).val (xs 0).val) := by
  refine ((ZFDef.of_mem 0 2).iff ((ZFDef.of_eq 0 1).or (ZFDef.of_mem 0 1))).all.congr fun _ hC xs => ?_
  symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun h => ZFSet.ext fun z => ?_, fun h z => h ▸ ZFSet.mem_insert_iff⟩
  rw [ZFSet.mem_insert_iff]
  exact ⟨fun hz => (h ⟨z, hC.isTransitiveClass (xs 1).property hz⟩).mp hz,
    fun hz => (h ⟨z, hz.elim (fun he => he.symm ▸ (xs 0).property)
      (fun h => hC.isTransitiveClass (xs 0).property h)⟩).mpr hz⟩

private def InductiveSet (x : ZFSet.{v}) : Prop :=
  (∅ : ZFSet.{v}) ∈ x ∧ ∀ a ∈ x, insert a a ∈ x

private theorem zfDef_inductiveSet : ZFDef.{v} 1 (fun _ _ xs => InductiveSet (xs 0).val) := by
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

theorem zfDef_isOmega : ZFDef.{v} 1 (fun _ _ xs => (xs 0).val = ZFSet.omega) := by
  have hω : InductiveSet ZFSet.omega.{v} := ⟨ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩
  have hle {a : ZFSet.{v}} (ha : InductiveSet a) : ZFSet.omega ⊆ a := by
    intro x hx
    rw [ZFSet.omega_eq_toZFSet_omega0] at hx
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ
    clear hξ hx
    induction n with
    | zero => simpa using ha.1
    | succ n =>
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
      exact ha.2 _ ‹(n : Ordinal.{v}).toZFSet ∈ a›
  refine (zfDef_inductiveSet.and (ZFDef.all
    ((zfDef_inductiveSet.relabel ![0]).imp (zfDef_sub.relabel ![1, 0])))).congr fun _ hC xs => ?_
  symm
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨h, hmin⟩ => le_antisymm (hmin ⟨_, hC.isRudimentaryClosed.omega_mem⟩ hω) (hle h),
    fun h => ⟨h.symm ▸ hω, fun a ha => h.symm ▸ hle ha⟩⟩

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L673
theorem zfDef_isZFBijection :
    ZFDef.{v} 3 (fun _ _ xs => ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) := by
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

theorem zfDef_card_lt_aleph0 : ZFDef.{v} 1 (fun _ _ xs => (xs 0).val.card < ℵ₀) := by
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

theorem exists_finite_subset_name {G : Set ZFSet.{v}} {one B T : ZFSet.{v}}
    (hone : one ∈ G) (hT : T.card < ℵ₀)
    (hcover : ∀ y ∈ T, ∃ σ ∈ B, ZFSet.nameVal G σ = y) :
    ∃ τ, τ ⊆ B.prod {one} ∧ τ.card < ℵ₀ ∧ ZFSet.nameVal G τ = T := by
  classical
  have hfin : Finite T := Cardinal.mk_lt_aleph0_iff.mp (by
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{v + 1, v}, Cardinal.lift_lt])
  choose a haB haVal using fun y : T => hcover y.val y.property
  let f (y : T) := (ZFSet.pair (a y) one)
  let τ := ZFSet.range f
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨haB y, ZFSet.mem_singleton.mpr rfl⟩
  · have hd : (τ : Set ZFSet.{v}).Finite := by
      simpa only [τ, ZFSet.coe_range] using Set.finite_range f
    have h : Cardinal.mk τ < ℵ₀ := Cardinal.mk_lt_aleph0_iff.mpr hd.to_subtype
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{v + 1, v}, Cardinal.lift_lt] at h
  · ext z
    rw [ZFSet.mem_nameVal_iff]
    refine ⟨?_, fun hz => ⟨a ⟨z, hz⟩, one, hone, ZFSet.mem_range.mpr ⟨⟨z, hz⟩, rfl⟩,
      haVal ⟨z, hz⟩⟩⟩
    rintro ⟨σ, p, _, hσp, rfl⟩
    obtain ⟨y, he⟩ := ZFSet.mem_range.mp hσp
    have hσ := (ZFSet.pair_injective he).1
    rw [← hσ, haVal y]
    exact y.property

theorem IsZFModel.exists_finite_subset_names {C : ZFClass.{v}} (hC : C.IsZFModel)
    {one B : ZFSet.{v}} (hone : one ∈ C) (hB : B ∈ C) :
    ∃ A ∈ C, (∀ τ, τ ∈ A ↔ τ ⊆ B.prod {one} ∧ τ.card < ℵ₀) ∧
      ∀ {G : Set ZFSet.{v}}, one ∈ G → ∀ T : ZFSet.{v}, T.card < ℵ₀ →
        (∀ y ∈ T, ∃ σ ∈ B, ZFSet.nameVal G σ = y) →
          ∃ τ ∈ A, ZFSet.nameVal G τ = T := by
  let P := B.prod {one}
  let Pow := P.powerset.sep (· ∈ C)
  let A := Pow.sep (fun z => z.card < ℵ₀)
  let hr := hC.isRudimentaryClosed
  have hP : P ∈ C := hr.prod_mem hB (hr.singleton_mem hone)
  have hA : A ∈ C := (zfDef_card_lt_aleph0.toIsDef hC).sep_mem hC.isTransitiveClass
    hC.satisfiesComprehension (hC.satisfiesPowerset P hP)
  have ha (τ : ZFSet.{v}) : τ ∈ A ↔ τ ⊆ P ∧ τ.card < ℵ₀ := by
    simp only [A, Pow, ZFSet.mem_sep, ZFSet.mem_powerset]
    refine ⟨fun ⟨⟨hp, _⟩, hf⟩ => ⟨hp, hf⟩, fun ⟨hp, hf⟩ => ⟨⟨hp, ?_⟩, hf⟩⟩
    have hfin : Finite τ := Cardinal.mk_lt_aleph0_iff.mp (by
      rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{v + 1, v}, Cardinal.lift_lt])
    exact hr.finite_subset_mem (Set.toFinite _) (fun _ hz => hC.isTransitiveClass hP (hp hz))
  refine ⟨A, hA, ha, fun hG T hT hcover => ?_⟩
  obtain ⟨τ, hsub, hf, he⟩ := exists_finite_subset_name hG hT hcover
  exact ⟨τ, (ha τ).mpr ⟨hsub, hf⟩, he⟩

end ZFClass

namespace OMA.Mo271154.Ground

open scoped Cardinal Ordinal

def ZFEndExt (r s t : ZFSet.{0}) : Prop :=
  s ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, ZFSet.pair y x ∈ r → y ∈ s

def SpecializationCondition (t r p : ZFSet.{0}) : Prop :=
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

theorem generic_specialization_union {C : ZFClass.{0}} {t r P L g : ZFSet.{0}}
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

variable {C : ZFClass.{v}}

theorem IsZFModel.isDef_isZFBijection (hC : C.IsZFModel) :
    IsDef C 3 (fun xs => ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) :=
  zfDef_isZFBijection.toIsDef hC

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

open ZFClass OMA.S_mo_271154
open scoped Cardinal

theorem zfDef_endExt :
    ZFDef.{0} 3 (fun _ _ xs => ZFEndExt (xs 0).val (xs 1).val (xs 2).val) := by
  refine ((zfDef_sub.relabel ![1, 2]).and
    (ZFDef.all (ZFDef.all ((ZFDef.of_mem 1 3).imp ((ZFDef.of_mem 0 4).imp
      ((zfDef_pairMem.relabel ![0, 1, 2]).imp (ZFDef.of_mem 0 3))))))).congr fun _ hC xs => ?_
  simp only [ZFEndExt, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let ht := hC.isTransitiveClass
  exact and_congr_right fun _ => ⟨fun h x y hx hy => h x.val hx y.val hy,
    fun h x hx y hy => h ⟨x, ht (xs 1).property hx⟩ ⟨y, ht (xs 2).property hy⟩ hx hy⟩

theorem zfDef_specializationCondition :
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
def ClassNode (C : ZFClass.{0}) (w r s : ZFSet.{0}) : Prop :=
  s ⊆ w ∧
    (∀ a : C, a.val ⊆ s → (∃ x : C, x.val ∈ a.val) →
      ∃ x : C, x.val ∈ a.val ∧ ∀ y : C, y.val ∈ a.val → (ZFSet.pair y.val x.val) ∉ r) ∧
    ∃ b : C, b.val ∈ w ∧ ∀ x : C, x.val ∈ s → (ZFSet.pair x.val b.val) ∈ r

theorem zfDef_classNode : ZFDef.{0} 3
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

theorem TransitiveRepresentation.classNode_iff {M : Type} {E : M → M → Prop}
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

theorem IsDef.exists_sep_prod {C : ZFClass.{v}} (hC : C.IsZFModel) {A B : ZFSet.{v}}
    (hA : A ∈ C) (hB : B ∈ C) {R : ZFSet.{v} → ZFSet.{v} → Prop}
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

private theorem IsZFModel.exists_reverse_subset_order {C : ZFClass.{v}}
    (hC : C.IsZFModel) {P : ZFSet.{v}} (hP : P ∈ C) (hEmpty : (∅ : ZFSet.{v}) ∈ P) :
    ∃ L ∈ C, ZFSet.IsZFForcingPoset P L ∅ ∧
      ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p := by
  obtain ⟨L, hL, hsub, hLmem⟩ := IsDef.exists_sep_prod hC hP hP (R := fun p q => q ⊆ p)
    ((zfDef_sub.toIsDef hC).relabel ![1, 0])
  have hOrder (p : ZFSet.{v}) (hp : p ∈ P) (q : ZFSet.{v}) (hq : q ∈ P) :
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

theorem isDef_endExt {r : ZFSet.{0}} (hr : r ∈ C) :
    IsDef C 2 (fun xs => ZFEndExt r (xs 0).val (xs 1).val) :=
  (zfDef_endExt.toIsDef hC).fix ⟨r, hr⟩

private theorem isDef_functional :
    IsDef C 1 (fun xs => ∀ x i j, ZFSet.pair x i ∈ (xs 0).val →
      ZFSet.pair x j ∈ (xs 0).val → i = j) := by
  let hmem := (zfDef_pairMem.toIsDef hC : IsDef C 3 _)
  exact IsDef.congr (fun xs => by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine ⟨fun h (x : C) (i : C) (j : C) => h x.val i.val j.val, fun h x i j hi hj => ?_⟩
    have ht := hC.isTransitiveClass
    have h₁ := ht (xs 0).property hi
    have h₂ := ht (xs 0).property hj
    exact h ⟨x, pair_left_mem_of_isTransitive ht h₁⟩ ⟨i, pair_right_mem_of_isTransitive ht h₁⟩
      ⟨j, pair_right_mem_of_isTransitive ht h₂⟩ hi hj) <|
    IsDef.all (IsDef.all (IsDef.all ((hmem.relabel ![2, 1, 3]).imp
      ((hmem.relabel ![2, 0, 3]).imp (IsDef.of_eq 1 0)))))

theorem exists_specialization_forcing {t r : ZFSet.{0}} (ht : t ∈ C) (hr : r ∈ C) :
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

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} {V : Type}

def OneToOne (f : M) : Prop :=
  ∀ x y z, Relates E f x z → Relates E f y z → x = y

theorem fo_oneToOne (f : M ⊕ V) :
    FO E (fun v => OneToOne (E := E) (value v f)) := by
  let x : M ⊕ (V ⊕ Unit) := fresh
  let y : M ⊕ ((V ⊕ Unit) ⊕ Unit) := fresh
  let z : M ⊕ (((V ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let f' := older (older (older f))
  exact ((fo_relates (E := E) f' (older (older x)) z).imp
    ((fo_relates f' (older y) z).imp (fo_eq (older (older x)) (older y)))).forall₁.forall₁.forall₁.congr
      (fun v => by simp [OneToOne, x, y, z, f'])

theorem injects_union_of_countable (hZ : ModelsZFC E) {A U K w : M}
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

variable {C : ZFClass.{v}}

def HasCodedCCC (C : ZFClass.{v}) (P L : ZFSet.{v}) : Prop :=
  ∀ U ∈ C, U ⊆ P →
    (∀ p ∈ U, ∀ q ∈ U, p ≠ q →
      ¬ ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L) →
    ∃ g ∈ C, ZFSet.IsZFInjection U ZFSet.omega g

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelWellOrder.lean#L743
theorem IsZFCModel.exists_isFunc_of_isDef_rel (hC : C.IsZFCModel)
    {A B : ZFSet.{v}} (hA : A ∈ C) (hB : B ∈ C)
    {R : ZFSet.{v} → ZFSet.{v} → Prop}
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
theorem isDef_forcesMem_checkName (hC : C.IsZFModel)
    {P L one τ : ZFSet.{v}} (hPC : P ∈ C) (hLC : L ∈ C)
    (hone : one ∈ C) (hτ : τ ∈ C) :
    IsDef C 2 (fun xs => ZFSet.ForcesMem P L (xs 1).val
      (ZFSet.checkName one (xs 0).val) τ) := by
  have hdFM : IsDef C 2 (fun xs => ZFSet.ForcesMem P L (xs 0).val (xs 1).val τ) :=
    ((((((zfDef_forcesMem.toIsDef hC).fix ⟨P, hPC⟩).fix ⟨L, hLC⟩).relabel
      ![1, 2, 0]).fix ⟨τ, hτ⟩).congr fun _ => by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  exact (IsDef.ex (((hC.checkName_mem_and_def hone).2.relabel ![1, 0]).and
      (hdFM.relabel ![2, 0]))).congr (fun xs => by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h => ⟨⟨_, hC.checkName_mem hone (xs 0).property⟩, rfl, h⟩,
      fun ⟨c, hc, h⟩ => hc ▸ h⟩)

private theorem isDef_forcesMem_checkName_pair (hC : C.IsZFModel)
    {P L one τ : ZFSet.{v}} (hPC : P ∈ C) (hLC : L ∈ C)
    (hone : one ∈ C) (hτ : τ ∈ C) :
    IsDef C 3 (fun xs => ZFSet.ForcesMem P L (xs 2).val
      (ZFSet.checkName one (ZFSet.pair (xs 0).val (xs 1).val)) τ) :=
  (IsDef.ex (((zfDef_isPair.toIsDef hC).relabel ![1, 2, 0]).and
    ((isDef_forcesMem_checkName hC hPC hLC hone hτ).relabel ![0, 3]))).congr (fun xs => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h =>
        ⟨⟨_, hC.isRudimentaryClosed.pair_mem (xs 0).property (xs 1).property⟩, rfl, h⟩,
        fun ⟨p, hp, h⟩ => hp ▸ h⟩)

private theorem exists_cond_for_function (hC : C.IsZFModel)
    {P L one A B τ : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hB : B ∈ C) (hτ : τ ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G τ)) :
    ∃ p ∈ G, ∀ H : Set ZFSet.{v}, C.IsGenericFilter P L one H → p ∈ H →
      ZFSet.IsFunc A B (ZFSet.nameVal H τ) := by
  obtain ⟨φ, hφ⟩ := zfDef_isFunc.{v}
  let σ : Fin 3 → C :=
    ![⟨ZFSet.checkName one A, hC.checkName_mem hone hA⟩,
      ⟨ZFSet.checkName one B, hC.checkName_mem hone hB⟩, ⟨τ, hτ⟩]
  have hiff (H : Set ZFSet.{v}) (hH : C.IsGenericFilter P L one H) :
      ZFSet.IsFunc A B (ZFSet.nameVal H τ) ↔ ∃ p ∈ H, Forces C P L one p φ σ := by
    have hmodel := isZFModel_genericExtension hC hP hPC hLC hone hH
    rw [← forces_iff_realize_genericExtension hC hP hPC hLC hone hH φ σ]
    rw [← hφ _ hmodel]
    simp [σ, ZFSet.nameVal_checkName hH.2.1]
  obtain ⟨p, hp, hforce⟩ := (hiff G hG).mp hf
  exact ⟨p, hp, fun H hH hpH => (hiff H hH).mpr ⟨p, hpH, hforce⟩⟩

theorem IsZFModel.exists_function_composition {C : ZFClass.{v}} (hC : C.IsZFModel)
    {A B D f g : ZFSet.{v}}
    (hA : A ∈ C) (hB : B ∈ C) (hD : D ∈ C) (hfC : f ∈ C) (hgC : g ∈ C)
    (hf : ZFSet.IsFunc A B f) (hg : ZFSet.IsFunc B D g) :
    ∃ k ∈ C, ZFSet.IsFunc A D k ∧ ∀ a d, ZFSet.pair a d ∈ k ↔ ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b d ∈ g := by
  let R (a d : ZFSet.{v}) := ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b d ∈ g
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) :=
    IsDef.ex_mem (P := fun b xs => ZFSet.pair (xs 0).val b ∈ f ∧ ZFSet.pair b (xs 1).val ∈ g)
      hC.isTransitiveClass ⟨B, hB⟩ ((isDef_pairMem_const hC ⟨f, hfC⟩ 1 0).and
        (isDef_pairMem_const hC ⟨g, hgC⟩ 0 2))
  obtain ⟨k, hkC, hksub, hk⟩ := IsDef.exists_sep_prod hC hA hD hd
  have hgraph (a d : ZFSet.{v}) : ZFSet.pair a d ∈ k ↔ R a d := by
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

theorem compose_injections (hC : C.IsZFModel) {A B D f g : ZFSet.{v}}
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
theorem exists_countable_fiber_cover (hC : C.IsZFCModel) (hc : C.Countable)
    {P L one A B τ : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hcc : C.HasCodedCCC P L)
    (hA : A ∈ C) (hB : B ∈ C) (hτ : τ ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G τ)) :
    ∃ F ∈ C, ZFSet.nameVal G τ ⊆ F ∧ F ⊆ A.prod B ∧
      ∀ a ∈ A, ∃ g ∈ C, ZFSet.IsZFInjection
        (B.sep (fun b => ZFSet.pair a b ∈ F)) ZFSet.omega g := by
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let hr := hZ.isRudimentaryClosed
  obtain ⟨p, hpG, hp⟩ := exists_cond_for_function hZ hP hPC hLC hone hA hB hτ hG hf
  have hpP := hG.1 p hpG
  have hpC := ht hPC hpP
  let R (a b q : ZFSet.{v}) : Prop :=
    ZFSet.pair q p ∈ L ∧ ZFSet.ForcesMem P L q (ZFSet.checkName one (ZFSet.pair a b)) τ
  have hdR : IsDef C 3 (fun xs => R (xs 0).val (xs 1).val (xs 2).val) :=
    ((isDef_pairMem_fixedRight hZ ⟨L, hLC⟩ ⟨p, hpC⟩).relabel ![2]).and
      (isDef_forcesMem_checkName_pair hZ hPC hLC hone hτ)
  have hdF : IsDef C 2 (fun xs => ∃ q ∈ P, R (xs 0).val (xs 1).val q) :=
    (IsDef.ex_mem ht ⟨P, hPC⟩ (hdR.relabel ![1, 2, 0])).congr (fun _ => Iff.rfl)
  obtain ⟨F, hFC, hFsub, hF⟩ := IsDef.exists_sep_prod hZ hA hB
    (R := fun a b => ∃ q ∈ P, R a b q) hdF
  refine ⟨F, hFC, ?_, hFsub, fun a ha => ?_⟩
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    have hs := hZ.checkName_mem hone (hr.pair_mem (ht hA ha) (ht hB hb))
    obtain ⟨q, hqG, hq⟩ := (truth_forcesMem hZ hP hPC hLC hG hs hτ).mp
      (by rwa [ZFSet.nameVal_checkName hG.2.1])
    obtain ⟨r, hrG, hrq, hrp⟩ := hG.2.2.2.1 q hqG p hpG
    exact (hF a b).mpr ⟨ha, hb, r, hG.1 r hrG, hrp, hq.mono hP (hG.1 r hrG) hrq⟩
  · let Bₐ := B.sep (fun b => ZFSet.pair a b ∈ F)
    have haC := ht hA ha
    have hBₐ : Bₐ ∈ C := ((isDef_pairMem_const hZ ⟨F, hFC⟩ 0 1).fix ⟨a, haC⟩).sep_mem
      ht hZ.satisfiesComprehension hB
    obtain ⟨g, hgC, hg, hgR⟩ := hC.exists_isFunc_of_isDef_rel hBₐ hPC (R := R a)
      (hdR.fix ⟨a, haC⟩) (fun b hb => ((hF a b).mp (ZFSet.mem_sep.mp hb).2).2.2)
    have hcompatible {b₁ b₂ q₁ q₂ : ZFSet.{v}}
        (hb₁ : ZFSet.pair b₁ q₁ ∈ g) (hb₂ : ZFSet.pair b₂ q₂ ∈ g)
        (hcommon : ∃ r ∈ P, ZFSet.pair r q₁ ∈ L ∧ ZFSet.pair r q₂ ∈ L) : b₁ = b₂ := by
      obtain ⟨r, hrP, hrq₁, hrq₂⟩ := hcommon
      have hb₁B := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hg.1 hb₁)).1).1
      have hb₂B := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hg.1 hb₂)).1).1
      have hq₁P := (ZFSet.pair_mem_prod.mp (hg.1 hb₁)).2
      obtain ⟨H, hrH, hH⟩ := exists_isGenericFilter_of_countable hc hP hrP
      have hpH := hH.2.2.1 r hrH p hpP (hP.2.2.2.1 r hrP q₁ hq₁P p hpP hrq₁
        (hgR _ _ hb₁).1)
      have hval {b q : ZFSet.{v}} (hb : b ∈ B) (hqb : ZFSet.pair b q ∈ g)
          (hrq : ZFSet.pair r q ∈ L) : ZFSet.pair a b ∈ ZFSet.nameVal H τ := by
        have hs := hZ.checkName_mem hone (hr.pair_mem haC (ht hB hb))
        simpa only [ZFSet.nameVal_checkName hH.2.1] using
          (truth_forcesMem hZ hP hPC hLC hH hs hτ).mpr
            ⟨r, hrH, (hgR _ _ hqb).2.mono hP hrP hrq⟩
      exact ((hp H hH hpH).2 a ha).unique (hval hb₁B hb₁ hrq₁) (hval hb₂B hb₂ hrq₂)
    let U := P.sep (fun q => ∃ b ∈ Bₐ, ZFSet.pair b q ∈ g)
    have hUC : U ∈ C := (IsDef.ex_mem ht ⟨Bₐ, hBₐ⟩
      (isDef_pairMem_const hZ ⟨g, hgC⟩ 0 1)).sep_mem ht hZ.satisfiesComprehension hPC
    have hanti : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁ ≠ q₂ →
        ¬ ∃ r ∈ P, ZFSet.pair r q₁ ∈ L ∧ ZFSet.pair r q₂ ∈ L := by
      intro q₁ hq₁ q₂ hq₂ hne hcommon
      obtain ⟨_, b₁, hb₁, hb₁q₁⟩ := ZFSet.mem_sep.mp hq₁
      obtain ⟨_, b₂, _, hb₂q₂⟩ := ZFSet.mem_sep.mp hq₂
      have he := hcompatible hb₁q₁ hb₂q₂ hcommon
      exact hne ((hg.2 b₁ hb₁).unique hb₁q₁ (he.symm ▸ hb₂q₂))
    obtain ⟨k, hkC, hk⟩ := hcc U hUC ZFSet.sep_subset hanti
    have hg' : ZFSet.IsZFInjection Bₐ U g := by
      refine ⟨⟨?_, hg.2⟩, fun b₁ _ b₂ _ q h₁ h₂ => ?_⟩
      · intro z hz
        obtain ⟨b, hb, q, hq, rfl⟩ := ZFSet.mem_prod.mp (hg.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨hb, ZFSet.mem_sep.mpr ⟨hq, b, hb, hz⟩⟩
      · have hq := (ZFSet.pair_mem_prod.mp (hg.1 h₁)).2
        exact hcompatible h₁ h₂ ⟨q, hq, hP.2.2.1 q hq, hP.2.2.1 q hq⟩
    exact compose_injections hZ hBₐ hUC hr.omega_mem hgC hkC hg' hk

end Covering

end ZFClass

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

theorem injects_range_of_countable_fibers (hZ : ModelsZFC E) {A B F U K w : M}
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

theorem exists_cover_of_range (j : TransitiveRepresentation E)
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
  obtain ⟨F, hF, hcover, _, hfib⟩ := ZFClass.exists_countable_fiber_cover hC hCc hP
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

theorem IsZFCModel.exists_reverse_surjection {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {A B f a₀ : ZFSet.{v}} (hA : A ∈ C) (hB : B ∈ C) (hfC : f ∈ C)
    (ha₀ : a₀ ∈ A) (hf : ZFSet.IsZFInjection A B f) :
    ∃ g ∈ C, ZFSet.IsFunc B A g ∧ ∀ a ∈ A, ∃ b ∈ B, ZFSet.pair b a ∈ g := by
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let R (b a : ZFSet.{v}) : Prop :=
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

theorem exists_cover_of_subset {B : M} {Y : ZFSet.{0}}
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

theorem ccc_preserves_nextCardinal {H : M} (h₁ : NextCardinal E K H)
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

theorem exists_nextCardinal (hZ : ModelsZFC E) (hwf : WellFounded E) (a : M) :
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

private theorem isDef_common_extension {C : ZFClass.{v}} (hC : C.IsZFModel)
    {P L : ZFSet.{v}} (hPC : P ∈ C) (hLC : L ∈ C) :
    IsDef C 2 (fun xs => ∃ r ∈ P,
      ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L) :=
  IsDef.ex_mem (P := fun r (xs : Fin 2 → C) =>
    ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L)
    hC.isTransitiveClass ⟨P, hPC⟩ ((isDef_pairMem_const hC ⟨L, hLC⟩ 0 1).and
      (isDef_pairMem_const hC ⟨L, hLC⟩ 0 2))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDeltaSystem.lean#L602
theorem IsZFCModel.exists_maximal_antichain {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {P L one S : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C)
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
  let bit : ZFSet.{v} := {∅}
  have hbC : bit ∈ C := hr.singleton_mem hr.empty_mem
  have h0bit : (∅ : ZFSet.{v}) ∈ bit := ZFSet.mem_singleton.mpr rfl
  have hbne : bit ≠ ∅ := fun h => ZFSet.notMem_empty ∅ (h ▸ h0bit)
  let Compat (p q : ZFSet.{v}) : Prop :=
    ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L
  have hdCompat : IsDef C 2 (fun xs => Compat (xs 0).val (xs 1).val) :=
    isDef_common_extension hZ hPC hLC
  have hcompSymm {p q : ZFSet.{v}} : Compat p q → Compat q p := fun ⟨r, hrP, h₁, h₂⟩ =>
    ⟨r, hrP, h₂, h₁⟩
  let Pick (a g : ZFSet.{v}) : Prop :=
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
  let step (a g : ZFSet.{v}) := if Pick a g then bit else ∅
  have hdStep : IsDef C 3 (fun xs => (xs 2).val = step (xs 0).val (xs 1).val) := by
    have h := hdPick.relabel (![0, 1] : Fin 2 → Fin 3)
    refine ((h.and (IsDef.of_const_eq 2 ⟨bit, hbC⟩)).or
      (h.not.and (IsDef.of_const_eq 2 ⟨∅, hr.empty_mem⟩))).congr (fun xs => ?_)
    by_cases hp : Pick (xs 0).val (xs 1).val <;> simp [step, hp]
  obtain ⟨_, hdRec⟩ := hZ.wfRecStep_mem_and_def
    (step := step) (fun a _ g _ => by
      by_cases h : Pick a g <;> simp [step, h, hbC, hr.empty_mem]) hdStep
  let Chosen (a : ZFSet.{v}) : Prop := bit = wfRecStep step a
  have hdChosen : IsDef C 1 (fun xs => Chosen (xs 0).val) :=
    (hdRec.relabel ![1, 0]).fix ⟨bit, hbC⟩
  let A := S.sep (fun p => ∃ a : C, a.val ∈ θ.toZFSet ∧ ZFSet.pair a.val p ∈ f ∧ Chosen a.val)
  have hAC : A ∈ C :=
    (IsDef.ex ((IsDef.of_mem_const 0 ⟨_, hθ⟩).and
      ((isDef_pairMem_const hZ ⟨f, hfC⟩ 0 1).and (hdChosen.relabel ![0])))).sep_mem
      ht hZ.satisfiesComprehension hSC
  let hist (a : ZFSet.{v}) :=
    ZFSet.iUnion (fun b : a.transitiveClosure => {ZFSet.pair b.val (wfRecStep step b.val)})
  have hhist {a b : ZFSet.{v}} (ha : a.IsOrdinal) :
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
  have hpick (a : ZFSet.{v}) : Chosen a ↔ Pick a (hist a) := by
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

variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ForcingTruth.lean#L53
private theorem exists_mem_generic_of_dense_below (hC : C.IsZFModel)
    {P L one p : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) {G : Set ZFSet.{v}}
    (hG : C.IsGenericFilter P L one G) (hpG : p ∈ G)
    {R : ZFSet.{v} → Prop} (hd : IsDef C 1 (fun xs => R (xs 0).val))
    (hdense : ∀ q ∈ P, ZFSet.pair q p ∈ L →
      ∃ r ∈ P, ZFSet.pair r q ∈ L ∧ R r) : ∃ d ∈ G, R d := by
  let ht := hC.isTransitiveClass
  have hpP := hG.1 p hpG
  let pC : C := ⟨p, ht hPC hpP⟩
  let Compat (q : ZFSet.{v}) : Prop :=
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
theorem exists_nice_subset_relation (hC : C.IsZFCModel) {P L one X τ : ZFSet.{v}}
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hX : X ∈ C) (hτ : τ ∈ C) :
    ∃ R ∈ C, R ⊆ X.prod P ∧
      (∀ x ∈ X, ∀ p q, ZFSet.pair x p ∈ R → ZFSet.pair x q ∈ R → p ≠ q →
        ¬ ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L) ∧
      ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G → ∀ x ∈ X,
        x ∈ ZFSet.nameVal G τ ↔ ∃ p ∈ G, ZFSet.pair x p ∈ R := by
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let B := P.powerset.sep (· ∈ C)
  have hB : B ∈ C := hZ.satisfiesPowerset P hPC
  let Force (x p : ZFSet.{v}) := ZFSet.ForcesMem P L p (ZFSet.checkName one x) τ
  have hdForce : IsDef C 2 (fun xs => Force (xs 0).val (xs 1).val) :=
    isDef_forcesMem_checkName hZ hPC hLC hone hτ
  let Compat (p q : ZFSet.{v}) := ∃ r ∈ P, ZFSet.pair r p ∈ L ∧ ZFSet.pair r q ∈ L
  have hdCompat : IsDef C 2 (fun xs => Compat (xs 0).val (xs 1).val) :=
    isDef_common_extension hZ hPC hLC
  let Good (x A : ZFSet.{v}) : Prop :=
    (∀ p : C, p.val ∈ A → Force x p.val) ∧
    (∀ p q : C, p.val ∈ A → q.val ∈ A → p.val ≠ q.val → ¬ Compat p.val q.val) ∧
    ∀ p : C, p.val ∈ P → Force x p.val → ∃ q : C, q.val ∈ A ∧ Compat p.val q.val
  have hdGood : IsDef C 2 (fun xs => Good (xs 0).val (xs 1).val) := by
    exact IsDef.congr (fun _ => by simp [Good]) <|
      (IsDef.all ((IsDef.of_mem 0 2).imp (hdForce.relabel ![1, 0]))).and
        ((IsDef.all (IsDef.all ((IsDef.of_mem 1 3).imp ((IsDef.of_mem 0 3).imp
          ((IsDef.of_eq 1 0).not.imp (hdCompat.relabel ![1, 0]).not))))).and
          (IsDef.all ((IsDef.of_mem_const 0 ⟨P, hPC⟩).imp ((hdForce.relabel ![1, 0]).imp
            (IsDef.ex ((IsDef.of_mem 0 3).and (hdCompat.relabel ![1, 0])))))))
  obtain ⟨f, hfC, hf, hfGood⟩ := hC.exists_isFunc_of_isDef_rel hX hB (R := Good) hdGood (by
    intro x hx
    let S := P.sep (Force x)
    have hS : S ∈ C := (hdForce.fix ⟨x, ht hX hx⟩).sep_mem ht hZ.satisfiesComprehension hPC
    obtain ⟨A, hAC, hAS, hanti, hmax⟩ := hC.exists_maximal_antichain hP hPC hLC hS ZFSet.sep_subset
    refine ⟨A, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (hAS.trans ZFSet.sep_subset), hAC⟩,
      fun p hp => (ZFSet.mem_sep.mp (hAS hp)).2, fun p q hp hq hne => hanti _ hp _ hq hne,
      fun p hp hforc => ?_⟩
    obtain ⟨q, hq, hcom⟩ := hmax p (ZFSet.mem_sep.mpr ⟨hp, hforc⟩)
    exact ⟨⟨q, ht hAC hq⟩, hq, hcom⟩)
  let Names (x p : ZFSet.{v}) : Prop := ∃ A ∈ B, ZFSet.pair x A ∈ f ∧ p ∈ A
  have hdNames : IsDef C 2 (fun xs => Names (xs 0).val (xs 1).val) :=
    IsDef.ex_mem (P := fun A xs => ZFSet.pair (xs 0).val A ∈ f ∧ (xs 1).val ∈ A)
      ht ⟨B, hB⟩ ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).and (IsDef.of_mem 2 0))
  obtain ⟨R, hRC, hsub, hR⟩ := IsDef.exists_sep_prod hZ hX hPC (R := Names) hdNames
  have hR' (x : ZFSet.{v}) (hx : x ∈ X) (A : ZFSet.{v}) (hA : ZFSet.pair x A ∈ f)
      (p : ZFSet.{v}) : ZFSet.pair x p ∈ R ↔ p ∈ A := by
    have hAB := (ZFSet.pair_mem_prod.mp (hf.1 hA)).2
    have hAP := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hAB).1
    rw [hR]
    refine ⟨?_, fun hp => ⟨hx, hAP hp, A, hAB, hA, hp⟩⟩
    rintro ⟨_, _, A', _, hA', hp⟩
    exact (hf.2 x hx).unique hA' hA ▸ hp
  refine ⟨R, hRC, hsub, ?_, ?_⟩
  · intro x hx p q hp hq hne
    obtain ⟨A, hA, _⟩ := hf.2 x hx
    have hpA := (hR' x hx A hA p).mp hp
    have hqA := (hR' x hx A hA q).mp hq
    have hAC := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hf.1 hA)).2).2
    exact (hfGood x A hA).2.1 ⟨p, ht hAC hpA⟩ ⟨q, ht hAC hqA⟩ hpA hqA hne
  · intro G hG x hx
    obtain ⟨A, hA, _⟩ := hf.2 x hx
    have hAB := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hf.1 hA)).2)
    have hAP := ZFSet.mem_powerset.mp hAB.1
    let hm := truth_forcesMem hZ hP hPC hLC hG (hZ.checkName_mem hone (ht hX hx)) hτ
    have htruth : x ∈ ZFSet.nameVal G τ ↔ ∃ p ∈ G, Force x p := by
      simpa only [ZFSet.nameVal_checkName hG.2.1, Force] using hm
    rw [htruth]
    constructor
    · rintro ⟨p, hpG, hfp⟩
      have hd : IsDef C 1 (fun xs => ∃ q ∈ A, ZFSet.pair (xs 0).val q ∈ L) :=
        IsDef.ex_mem (P := fun q xs => ZFSet.pair (xs 0).val q ∈ L) ht ⟨A, hAB.2⟩
          (isDef_pairMem_const hZ ⟨L, hLC⟩ 1 0)
      obtain ⟨d, hdG, q, hq, hdq⟩ := exists_mem_generic_of_dense_below hZ hP hPC hLC hG hpG
        (R := fun d => ∃ q ∈ A, ZFSet.pair d q ∈ L) hd
        (fun r hrP hfr => by
          obtain ⟨q, hq, s, hs, hsr, hsq⟩ := (hfGood x A hA).2.2 ⟨r, ht hPC hrP⟩ hrP
            (hfp.mono hP hrP hfr)
          exact ⟨s, hs, hsr, q.val, hq, hsq⟩)
      exact ⟨q, hG.2.2.1 d hdG q (hAP hq) hdq, (hR' x hx A hA q).mpr hq⟩
    · rintro ⟨q, hqG, hqR⟩
      have hqA := (hR' x hx A hA q).mp hqR
      exact ⟨q, hqG, (hfGood x A hA).1 ⟨q, ht hAB.2 hqA⟩ hqA⟩

theorem nice_relation_value_mem (hC : C.IsZFModel) {X R g Y : ZFSet.{v}}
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

namespace OMA.Mo271154.Ground

theorem SpecializationCondition.compatible_iff {t r p q : ZFSet.{0}}
    (hp : SpecializationCondition t r p) (hq : SpecializationCondition t r q) :
    (∃ s, SpecializationCondition t r s ∧ p ⊆ s ∧ q ⊆ s) ↔
      (∀ x i j, ZFSet.pair x i ∈ p → ZFSet.pair x j ∈ q → i = j) ∧
      ∀ x y i, (ZFEndExt r x y ∨ ZFEndExt r y x) →
        ZFSet.pair x i ∈ p → ZFSet.pair y i ∈ q → x = y := by
  constructor
  · rintro ⟨s, hs, hps, hqs⟩
    refine ⟨fun x i j hxi hxj => hs.2.2.1 x i j (hps hxi) (hqs hxj), ?_⟩
    intro x y i hxy hx hy
    rcases hxy with hxy | hyx
    · exact hs.2.2.2 x y i hxy (hps hx) (hqs hy)
    · exact (hs.2.2.2 y x i hyx (hqs hy) (hps hx)).symm
  · rintro ⟨hfun, hspec⟩
    refine ⟨p ∪ q, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      exact (ZFSet.mem_union.mp hz).elim (fun h => hp.1 h) (fun h => hq.1 h)
    · exact ZFSet.card_union_le.trans_lt (Cardinal.add_lt_aleph0 hp.2.1 hq.2.1)
    · intro x i j hi hj
      rcases ZFSet.mem_union.mp hi with hi | hi <;> rcases ZFSet.mem_union.mp hj with hj | hj
      · exact hp.2.2.1 x i j hi hj
      · exact hfun x i j hi hj
      · exact (hfun x j i hj hi).symm
      · exact hq.2.2.1 x i j hi hj
    · intro x y i hxy hx hy
      rcases ZFSet.mem_union.mp hx with hx | hx <;> rcases ZFSet.mem_union.mp hy with hy | hy
      · exact hp.2.2.2 x y i hxy hx hy
      · exact hspec x y i (.inl hxy) hx hy
      · exact (hspec y x i (.inr hxy) hy hx).symm
      · exact hq.2.2.2 x y i hxy hx hy
    · exact fun _ h => ZFSet.mem_union.mpr (.inl h)
    · exact fun _ h => ZFSet.mem_union.mpr (.inr h)

end OMA.Mo271154.Ground

namespace ZFClass

universe v

theorem exists_code_of_small_real_family {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {A B : ZFSet.{v}} (hA : A ∈ C) (hB : B ∈ C)
    (hreal : ∀ x ∈ B, x ⊆ ZFSet.omega)
    (hcount : ∃ f ∈ C, ZFSet.IsZFInjection B A f) :
    ∃ Y ∈ C, Y ⊆ A.prod ZFSet.omega ∧
      ∀ {W : ZFClass.{v}}, W.IsZFModel → A ∈ W → Y ∈ W → ∀ x ∈ B, x ∈ W := by
  let hZ := hC.isZFModel
  by_cases hempty : B = ∅
  · exact ⟨∅, hZ.isRudimentaryClosed.empty_mem, ZFSet.empty_subset _,
      fun _ _ _ x hx => (ZFSet.notMem_empty x (hempty ▸ hx)).elim⟩
  obtain ⟨b, hb, _⟩ := ZFSet.regularity B hempty
  obtain ⟨f, hf, hinj⟩ := hcount
  obtain ⟨g, hg, hfun, hsurj⟩ := hC.exists_reverse_surjection hB hA hf hb hinj
  let Reads (i n : ZFSet.{v}) := ∃ x ∈ B, ZFSet.pair i x ∈ g ∧ n ∈ x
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
variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L200
def IsModelCountable (C : ZFClass.{v}) (A : ZFSet.{v}) : Prop :=
  A ∈ C ∧ ∃ f ∈ C, ZFSet.IsZFInjection A ZFSet.omega f

theorem IsZFModel.isDef_modelCountable (hC : C.IsZFModel) :
    IsDef C 1 (fun xs => C.IsModelCountable (xs 0).val) :=
  (IsDef.ex (((zfDef_isZFInjection.toIsDef hC).relabel ![2, 0, 1]).fix
    ⟨_, hC.isRudimentaryClosed.omega_mem⟩)).congr (fun xs => by
      simp only [IsModelCountable, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, (xs 0).property, true_and]
      exact ⟨fun ⟨f, hf, hi⟩ => ⟨⟨f, hf⟩, hi⟩, fun ⟨f, hf⟩ => ⟨f, f.property, hf⟩⟩)

theorem IsZFModel.isModelCountable_of_inj (hC : C.IsZFModel) {A B f : ZFSet.{v}}
    (hA : A ∈ C) (hfC : f ∈ C) (hf : ZFSet.IsZFInjection A B f)
    (hB : C.IsModelCountable B) : C.IsModelCountable A := by
  obtain ⟨hBC, g, hgC, hg⟩ := hB
  exact ⟨hA, compose_injections hC hA hBC hC.isRudimentaryClosed.omega_mem hfC hgC hf hg⟩

theorem IsZFModel.isModelCountable_mono (hC : C.IsZFModel) {A B : ZFSet.{v}}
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

theorem IsZFModel.isModelCountable_of_finite (hC : C.IsZFModel) {A : ZFSet.{v}}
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

theorem TransitiveRepresentation.modelCountable_iff (hZ : ModelsZFC E) {w a : M}
    (hw : IsOmega E w) :
    ZFClass.IsModelCountable (Set.range j.toSet) (j.toSet a) ↔ Injects E a w := by
  rw [j.injects_iff, j.omega_eq hZ hw, ZFClass.IsModelCountable]
  exact ⟨And.right, fun h => ⟨⟨a, rfl⟩, h⟩⟩

variable (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ
theorem TransitiveRepresentation.modelCountable_sUnion {A : ZFSet.{0}}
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

theorem TransitiveRepresentation.modelCountable_union {A B : ZFSet.{0}}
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

theorem TransitiveRepresentation.modelCountable_sep_exists {A B : ZFSet.{0}}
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

variable {C : ZFClass.{v}} {B : ZFSet.{v}} {R : ZFSet.{v} → ZFSet.{v} → Prop}

theorem IsZFModel.sep_fiber_mem (hC : C.IsZFModel) (hB : B ∈ C)
    (hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val)) {a : ZFSet.{v}} (ha : a ∈ C) :
    B.sep (R a) ∈ C :=
  ((hd.fix ⟨a, ha⟩).congr (fun _ => Iff.rfl)).sep_mem
    hC.isTransitiveClass hC.satisfiesComprehension hB

theorem IsZFModel.isDef_modelCountable_sep_fiber (hC : C.IsZFModel) (hB : B ∈ C)
    (hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val)) :
    IsDef C 1 (fun xs => C.IsModelCountable (B.sep (R (xs 0).val))) := by
  have he : IsDef C 2 (fun xs => (xs 0).val = B.sep (R (xs 1).val)) :=
    (hC.isDef_eq_sep (n := 1) hB (P := fun as b => R (as 0).val b)
      (hd.relabel ![1, 0])).congr (fun _ => Iff.rfl)
  apply (IsDef.ex (he.and (hC.isDef_modelCountable.relabel ![0]))).congr
  intro xs
  change _ ↔ ∃ z : C, z.val = B.sep (R (xs 0).val) ∧ C.IsModelCountable z.val
  exact ⟨fun h => ⟨⟨_, h.1⟩, rfl, h⟩, fun ⟨_, he, h⟩ => he ▸ h⟩

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ

theorem TransitiveRepresentation.exists_modelCountable_sup_finset {ι : Type*}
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

/-- Removing a coded countable set leaves a coded uncountable set. -/
theorem TransitiveRepresentation.not_modelCountable_sdiff {A B : ZFSet.{0}}
    (hA : A ∈ Set.range j.toSet) (hlarge : ¬ IsModelCountable (Set.range j.toSet) A)
    (hB : IsModelCountable (Set.range j.toSet) B) :
    ¬ IsModelCountable (Set.range j.toSet) (A \ B) := by
  classical
  intro hsmall
  have hh := j.modelCountable_union hZ hw hπ hsmall hB
  apply hlarge ((j.paperLibModel_iff.mpr hZ).isZFModel.isModelCountable_mono hA _ hh)
  intro x hx
  by_cases hb : x ∈ B
  · exact ZFSet.mem_union.mpr (.inr hb)
  · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sdiff.mpr ⟨hx, hb⟩))

section Tree

variable {T : ZFSet.{0}} (hT : T ∈ Set.range j.toSet) {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hdR : IsDef (Set.range j.toSet) 2 (fun xs => R (xs 0).val (xs 1).val))
    (hRefl : ∀ x ∈ T, R x x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (hBelow : ∀ {x y z}, x ∈ T → y ∈ T → z ∈ T → R x z → R y z → R x y ∨ R y x)
    (hChains : ∀ S ∈ Set.range j.toSet, S ⊆ T →
      (∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) → IsModelCountable (Set.range j.toSet) S)

include hdR hRefl hTrans hBelow hChains

/-- A largest finite antichain in a tree covers the set by its predecessor sets
and by the chains above its members. -/
theorem TransitiveRepresentation.modelCountable_of_bounded_tree_width {S : ZFSet.{0}}
    (hSC : S ∈ Set.range j.toSet) (hST : S ⊆ T) {n : ℕ}
    (hWidth : ∀ A : Finset ZFSet.{0}, (∀ x ∈ A, x ∈ S) →
      IsAntichain R (↑A : Set ZFSet.{0}) → A.card ≤ n) :
    IsModelCountable (Set.range j.toSet) S := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let P (k : ℕ) := ∃ A : Finset ZFSet.{0}, (∀ x ∈ A, x ∈ S) ∧
    IsAntichain R (↑A : Set ZFSet.{0}) ∧ A.card = k
  obtain ⟨A, hAS, hA, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n)
    ⟨∅, by simp, by simp, by simp⟩
  have hMax (B : Finset ZFSet.{0}) (hBS : ∀ x ∈ B, x ∈ S)
      (hB : IsAntichain R (↑B : Set ZFSet.{0})) : B.card ≤ A.card :=
    hcard ▸ Nat.le_findGreatest (hWidth B hBS hB) ⟨B, hBS, hB, rfl⟩
  let down (a : ZFSet.{0}) := S.sep (fun x => R x a)
  let up (a : ZFSet.{0}) := S.sep (R a)
  have hcDown (a : ZFSet.{0}) (ha : a ∈ S) : C.IsModelCountable (down a) := by
    refine hChains _ (hC.sep_fiber_mem hSC (R := fun a x => R x a) (hdR.relabel ![1, 0])
      (hC.isTransitiveClass hSC ha)) (ZFSet.sep_subset.trans hST) ?_
    intro x hx y hy
    obtain ⟨hxS, hxa⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨hyS, hya⟩ := ZFSet.mem_sep.mp hy
    exact hBelow (hST hxS) (hST hyS) (hST ha) hxa hya
  have hcUp (a : ZFSet.{0}) (ha : a ∈ A) : C.IsModelCountable (up a) := by
    refine hChains _ (hC.sep_fiber_mem hSC hdR (hC.isTransitiveClass hSC (hAS a ha)))
      (ZFSet.sep_subset.trans hST) ?_
    intro x hx y hy
    obtain ⟨hxS, hax⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨hyS, hay⟩ := ZFSet.mem_sep.mp hy
    by_contra hIncomp
    have hxy : x ≠ y := fun he => hIncomp (.inl (he ▸ hRefl x (hST hxS)))
    have havoid (b : ZFSet.{0}) (hb : b ∈ A.erase a) {z : ZFSet.{0}}
        (hz : z ∈ S) (haz : R a z) : ¬R z b ∧ ¬R b z := by
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
      exact ⟨fun hzb => hne (hA.eq' hb ha (hTrans haz hzb)),
        fun hbz => (hBelow (hST (hAS a ha)) (hST (hAS b hb)) (hST hz) haz hbz).elim
          (fun hab => hne (hA.eq' hb ha hab)) (fun hba => hne (hA.eq hb ha hba))⟩
    have hnmem {z : ZFSet.{0}} (hz : z ∈ S) (haz : R a z) : z ∉ A.erase a := fun hzA =>
      (havoid z hzA hz haz).1 (hRefl z (hST hz))
    let B := insert x (insert y (A.erase a))
    have hBS : ∀ z ∈ B, z ∈ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hxS
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hyS
        · exact hAS z (Finset.mem_of_mem_erase hz)
    have hB : IsAntichain R (↑B : Set ZFSet.{0}) := by
      simp only [B, Finset.coe_insert, isAntichain_insert]
      refine ⟨⟨hA.subset (fun _ h => Finset.mem_of_mem_erase h), ?_⟩, ?_⟩
      · exact fun b hb _ => havoid b hb hyS hay
      · intro b hb _
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact ⟨fun h => hIncomp (.inl h), fun h => hIncomp (.inr h)⟩
        · exact havoid b hb hxS hax
    have hle := hMax B hBS hB
    have hxB : x ∉ insert y (A.erase a) := by
      simpa using And.intro hxy (hnmem hxS hax)
    rw [show B = insert x (insert y (A.erase a)) from rfl, Finset.card_insert_of_notMem hxB,
      Finset.card_insert_of_notMem (hnmem hyS hay), Finset.card_erase_of_mem ha] at hle
    omega
  obtain ⟨B, hB, hcover⟩ := j.exists_modelCountable_sup_finset hZ hw hπ A (fun a => down a ∪ up a)
    (fun a ha => j.modelCountable_union hZ hw hπ (hcDown a (hAS a ha)) (hcUp a ha))
  apply hC.isModelCountable_mono hSC _ hB
  intro x hx
  suffices ∃ a ∈ A, R x a ∨ R a x by
    obtain ⟨a, ha, hxa | hax⟩ := this
    · exact hcover a ha (ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hx, hxa⟩)))
    · exact hcover a ha (ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨hx, hax⟩)))
  by_contra h
  have hxA : x ∉ A := fun hxA => h ⟨x, hxA, .inl (hRefl x (hST hx))⟩
  have hAi : IsAntichain R (↑(insert x A) : Set ZFSet.{0}) := by
    rw [Finset.coe_insert, isAntichain_insert]
    exact ⟨hA, fun a ha _ => ⟨fun hxa => h ⟨a, ha, .inl hxa⟩, fun hax => h ⟨a, ha, .inr hax⟩⟩⟩
  have hle := hMax (insert x A) (by simpa using And.intro hx hAS) hAi
  rw [Finset.card_insert_of_notMem hxA] at hle
  omega

include hT

/-- Thin to one of finitely many coded reservoirs. Nodes outside a single
coded countable exception set meet only countably many conditions there. -/
theorem TransitiveRepresentation.finite_reservoirs {V : ZFSet.{0}}
    (hV : V ∈ Set.range j.toSet) (hVlarge : ¬ IsModelCountable (Set.range j.toSet) V)
    {D : ZFSet.{0} → ZFSet.{0} → Prop}
    (hd : IsDef (Set.range j.toSet) 2 (fun xs => D (xs 0).val (xs 1).val))
    (hSame : ∀ x ∈ T, ∀ y ∈ T, ∀ p ∈ V, D x p → D y p → R x y ∨ R y x) (n : ℕ) :
    ∃ B, IsModelCountable (Set.range j.toSet) B ∧
      ∃ Ws : Finset ZFSet.{0},
        (∀ W ∈ Ws, W ∈ Set.range j.toSet ∧ W ⊆ V ∧ ¬ IsModelCountable (Set.range j.toSet) W) ∧
        ∀ s : Finset ZFSet.{0}, s.card ≤ n → (∀ x ∈ s, x ∈ T ∧ x ∉ B) →
          ∃ W ∈ Ws, ∀ x ∈ s, IsModelCountable (Set.range j.toSet) (W.sep (D x)) := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let S := T.sep (fun x => ¬ C.IsModelCountable (V.sep (D x)))
  have hSC : S ∈ C := (hC.isDef_modelCountable_sep_fiber hV hd).not.sep_mem
    hC.isTransitiveClass hC.satisfiesComprehension hT
  by_cases hWide : ∃ A : Finset ZFSet.{0}, (∀ a ∈ A, a ∈ S) ∧
      IsAntichain R (↑A : Set ZFSet.{0}) ∧ A.card = n + 1
  · obtain ⟨A, hAS, hA, hcard⟩ := hWide
    have hAT {a : ZFSet.{0}} (ha : a ∈ A) : a ∈ T := (ZFSet.mem_sep.mp (hAS a ha)).1
    let down (a : ZFSet.{0}) := T.sep (fun x => R x a)
    have hDown (a : ZFSet.{0}) (ha : a ∈ A) : C.IsModelCountable (down a) := by
      refine hChains _ (hC.sep_fiber_mem hT (R := fun a x => R x a)
        (hdR.relabel ![1, 0]) (hC.isTransitiveClass hT (hAT ha))) ZFSet.sep_subset ?_
      intro x hx y hy
      obtain ⟨hxT, hxa⟩ := ZFSet.mem_sep.mp hx
      obtain ⟨hyT, hya⟩ := ZFSet.mem_sep.mp hy
      exact hBelow hxT hyT (hAT ha) hxa hya
    obtain ⟨B, hB, hcover⟩ := j.exists_modelCountable_sup_finset hZ hw hπ A down hDown
    let W (a : ZFSet.{0}) := V.sep (D a)
    refine ⟨B, hB, A.image W, ?_, ?_⟩
    · intro U hU
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨hC.sep_fiber_mem hV hd (hC.isTransitiveClass hT (hAT ha)),
        ZFSet.sep_subset, (ZFSet.mem_sep.mp (hAS a ha)).2⟩
    · intro s hs hsAvoid
      have hex : ∃ a ∈ A, ∀ x ∈ s, ¬ R a x := by
        by_contra! h
        have h' (a : (↑A : Set ZFSet.{0})) : ∃ x : (↑s : Set ZFSet.{0}), R a.val x.val := by
          obtain ⟨x, hx, hr⟩ := h a a.property
          exact ⟨⟨x, hx⟩, hr⟩
        choose f hf using h'
        have hi : Function.Injective f := by
          intro a b hab
          apply Subtype.ext
          exact (hBelow (hAT a.property) (hAT b.property) (hsAvoid _ (f b).property).1
            (hab ▸ hf a) (hf b)).elim (hA.eq a.property b.property) (hA.eq' a.property b.property)
        have hle : A.card ≤ s.card := by simpa using Fintype.card_le_of_injective f hi
        omega
      obtain ⟨a, ha, havoid⟩ := hex
      refine ⟨W a, Finset.mem_image_of_mem W ha, fun x hx => ?_⟩
      have hWC := hC.sep_fiber_mem hV hd (hC.isTransitiveClass hT (hAT ha))
      have hc := hC.sep_fiber_mem hWC hd (hC.isTransitiveClass hT (hsAvoid x hx).1)
      refine hC.isModelCountable_mono hc (B := ∅) (fun p hp => ?_)
        ⟨hC.isRudimentaryClosed.empty_mem, ∅, hC.isRudimentaryClosed.empty_mem,
          ZFSet.isZFInjection_empty _⟩
      obtain ⟨hpW, hxp⟩ := ZFSet.mem_sep.mp hp
      obtain ⟨hpV, hap⟩ := ZFSet.mem_sep.mp hpW
      exact ((hSame x (hsAvoid x hx).1 a (hAT ha) p hpV hxp hap).elim
        (fun hxa => (hsAvoid x hx).2 (hcover a ha (ZFSet.mem_sep.mpr ⟨(hsAvoid x hx).1, hxa⟩)))
        (havoid x hx)).elim
  · have hSsmall := j.modelCountable_of_bounded_tree_width hZ hw hπ hdR hRefl hTrans hBelow
      hChains hSC ZFSet.sep_subset (n := n) (by
        intro A hAS hA
        by_contra! hn
        obtain ⟨A', hsub, hc⟩ := A.exists_subset_card_eq hn
        exact hWide ⟨A', fun a ha => hAS a (hsub ha), hA.subset hsub, hc⟩)
    refine ⟨S, hSsmall, {V}, ?_, ?_⟩
    · intro W hW
      rw [Finset.mem_singleton.mp hW]
      exact ⟨hV, fun _ h => h, hVlarge⟩
    · exact fun s _ hs => ⟨V, Finset.mem_singleton_self _, fun x hx => by
        by_contra h
        exact (hs x hx).2 (ZFSet.mem_sep.mpr ⟨(hs x hx).1, h⟩)⟩

theorem TransitiveRepresentation.finite_avoid_above (n : ℕ)
    (ds : List (ZFSet.{0} → ZFSet.{0} → Prop))
    (hds : ∀ F ∈ ds, IsDef (Set.range j.toSet) 2 (fun xs => F (xs 0).val (xs 1).val))
    {V : ZFSet.{0}} (hV : V ∈ Set.range j.toSet)
    (hVlarge : ¬ IsModelCountable (Set.range j.toSet) V)
    (hSame : ∀ F ∈ ds, ∀ x ∈ T, ∀ y ∈ T, ∀ p ∈ V, F x p → F y p → R x y ∨ R y x) :
    ∃ B, IsModelCountable (Set.range j.toSet) B ∧
      ∀ s : Finset ZFSet.{0}, s.card ≤ n → (∀ x ∈ s, x ∈ T ∧ x ∉ B) →
        ∃ W ∈ Set.range j.toSet, W ⊆ V ∧ ¬ IsModelCountable (Set.range j.toSet) W ∧
          ∀ F ∈ ds, ∀ x ∈ s, ∀ p ∈ W, ¬ F x p := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  induction ds generalizing V with
  | nil =>
    exact ⟨∅, ⟨hC.isRudimentaryClosed.empty_mem, ∅, hC.isRudimentaryClosed.empty_mem,
      ZFSet.isZFInjection_empty _⟩, fun _ _ _ => ⟨V, hV, fun _ h => h, hVlarge, by simp⟩⟩
  | cons D ds ih =>
    obtain ⟨B, hB, Ws, hWs, hthin⟩ := j.finite_reservoirs hZ hw hπ hT hdR hRefl hTrans hBelow
      hChains hV hVlarge (hds D List.mem_cons_self) (hSame D List.mem_cons_self) n
    have hex (U : (↑Ws : Set ZFSet.{0})) := ih
      (fun F hF => hds F (List.mem_cons_of_mem _ hF))
      (hWs U U.property).1 (hWs U U.property).2.2
      (fun F hF x hx y hy p hp => hSame F (List.mem_cons_of_mem _ hF) x hx y hy p
        ((hWs U U.property).2.1 hp))
    choose B' hB' hthin' using hex
    obtain ⟨B'', hB'', hcover⟩ := j.exists_modelCountable_sup_finset hZ hw hπ
      (Finset.univ : Finset (↑Ws : Set ZFSet.{0})) B' (fun U _ => hB' U)
    refine ⟨B ∪ B'', j.modelCountable_union hZ hw hπ hB hB'', fun s hs hskip => ?_⟩
    obtain ⟨U, hU, hsmall⟩ := hthin s hs (fun x hx =>
      ⟨(hskip x hx).1, fun h => (hskip x hx).2 (ZFSet.mem_union.mpr (.inl h))⟩)
    let u : (↑Ws : Set ZFSet.{0}) := ⟨U, hU⟩
    obtain ⟨W, hW, hWU, hWlarge, hWD⟩ := hthin' u s hs (fun x hx => ⟨(hskip x hx).1,
      fun h => (hskip x hx).2 (ZFSet.mem_union.mpr (.inr (hcover u (Finset.mem_univ _) h)))⟩)
    obtain ⟨K, hK, hKs⟩ := j.exists_modelCountable_sup_finset hZ hw hπ s
      (fun x => U.sep (D x)) hsmall
    refine ⟨W \ K, hC.isRudimentaryClosed.sdiff_mem hW hK.1,
      fun p hp => (hWs U hU).2.1 (hWU (ZFSet.mem_sdiff.mp hp).1),
      j.not_modelCountable_sdiff hZ hw hπ hW hWlarge hK, ?_⟩
    intro F hF x hx p hp
    obtain ⟨hpW, hpK⟩ := ZFSet.mem_sdiff.mp hp
    rcases List.mem_cons.mp hF with rfl | hF
    · exact fun hr => hpK (hKs x hx (ZFSet.mem_sep.mpr ⟨hWU hpW, hr⟩))
    · exact hWD F hF x hx p hpW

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

theorem TransitiveRepresentation.modelCountable_omega :
    IsModelCountable (Set.range j.toSet) ZFSet.omega := by
  rw [← j.omega_eq hZ hw, j.modelCountable_iff hZ hw]
  exact Internal.injects_refl hZ w

include hπ

/-- A coded uncountable family of finite sets has a coded uncountable
subfamily of one finite size. -/
theorem TransitiveRepresentation.exists_modelUncountable_const_card {A : ZFSet.{0}}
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
theorem TransitiveRepresentation.exists_modelUncountable_root {U : ZFSet.{0}}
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

theorem exists_condition_enumerations :
    ∃ B ∈ C, ∃ F ∈ C, ZFSet.IsFunc A B F ∧
      ∀ p b, ZFSet.pair p b ∈ F → ZFSet.IsZFBijection p (n : Ordinal.{0}).toZFSet b := by
  let hZF := hC.isZFModel
  let hR := hZF.isRudimentaryClosed
  let N := (n : Ordinal.{0}).toZFSet
  have hN := hR.natCast_toZFSet_mem n
  let W := (T.prod ZFSet.omega).prod N
  let B := W.powerset.sep (· ∈ C)
  have hB := hZF.satisfiesPowerset W (hR.prod_mem (hR.prod_mem hT hR.omega_mem) hN)
  let d (p b : ZFSet.{0}) := ZFSet.IsZFBijection p N b
  have hd : IsDef C 2 (fun xs => d (xs 0).val (xs 1).val) :=
    ((hZF.isDef_isZFBijection.relabel ![1, 0, 2]).fix ⟨N, hN⟩).congr (fun _ => Iff.rfl)
  obtain ⟨F, hF, hfunc, hgood⟩ := hC.exists_isFunc_of_isDef_rel hA hB (R := d) hd (by
    intro p hp
    obtain ⟨b, hb, hbij⟩ := hZF.exists_bij_nat_of_card_eq n
      (hZF.isTransitiveClass hA hp) (hcard p hp)
    refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ?_, hb⟩, hbij⟩
    intro z hz
    obtain ⟨a, ha, i, hi, rfl⟩ := ZFSet.mem_prod.mp (hbij.1.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hsub p hp ha, hi⟩)
  exact ⟨B, hB, F, hF, hfunc, hgood⟩

end Coordinates

def ExtraNode (root p x : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ZFSet.pair x i ∈ p ∧ ZFSet.pair x i ∉ root

theorem isDef_extraPair {C : ZFClass.{0}} (hC : C.IsZFModel)
    {root : ZFSet.{0}} (hr : root ∈ C) {x : ZFSet.{0}} (hx : x ∈ C) :
    IsDef C 2 (fun xs => ZFSet.pair x (xs 0).val ∈ (xs 1).val ∧
      ZFSet.pair x (xs 0).val ∉ root) :=
  (((zfDef_pairMem.toIsDef hC).and (isDef_pairMem_const hC ⟨root, hr⟩ 0 1).not).fix
    ⟨x, hx⟩).congr (fun _ => Iff.rfl)

theorem isDef_extraNode {C : ZFClass.{0}} (hC : C.IsZFModel)
    {root : ZFSet.{0}} (hr : root ∈ C) :
    IsDef C 2 (fun xs => ExtraNode root (xs 1).val (xs 0).val) :=
  (IsDef.ex_mem (P := fun i xs => ZFSet.pair (xs 0).val i ∈ (xs 1).val ∧
      ZFSet.pair (xs 0).val i ∉ root)
    hC.isTransitiveClass ⟨ZFSet.omega, hC.isRudimentaryClosed.omega_mem⟩
    (((zfDef_pairMem.toIsDef hC).relabel ![1, 0, 2]).and
      (isDef_pairMem_const hC ⟨root, hr⟩ 1 0).not)).congr (fun _ => Iff.rfl)

theorem exists_finset_extraNodes {p t root : ZFSet.{0}} {n : ℕ}
    (hsub : p ⊆ t.prod ZFSet.omega) (hcard : p.card = (n : Cardinal.{0})) :
    ∃ S : Finset ZFSet.{0}, S.card ≤ n ∧ ∀ x, x ∈ S ↔ ExtraNode root p x := by
  classical
  have hfin : Finite p := by
    apply Cardinal.mk_lt_aleph0_iff.mp
    rw [ZFSet.cardinalMk_coe_sort, hcard, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  let : Fintype p := Fintype.ofFinite p
  let node (a : p) := (ZFSet.mem_prod.mp (hsub a.property)).choose
  let A := (Finset.univ : Finset p).filter (fun a => a.val ∉ root)
  have hn : Fintype.card p = n := by
    have hc := ZFSet.cardinalMk_coe_sort (x := p)
    rw [Cardinal.mk_fintype, hcard, Cardinal.lift_natCast] at hc
    exact_mod_cast hc
  refine ⟨A.image node, Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans
    (by simpa using hn.le)), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, i, hi, he⟩ := (ZFSet.mem_prod.mp (hsub a.property)).choose_spec
    exact ⟨i, hi, he ▸ a.property, he ▸ (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨i, _, hi, hir⟩
    let a : p := ⟨ZFSet.pair x i, hi⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, ?_⟩
    obtain ⟨_, j, _, he⟩ := (ZFSet.mem_prod.mp (hsub a.property)).choose_spec
    exact (ZFSet.pair_injective he).1.symm

def CoordinateAbove (T root r F i x p : ZFSet.{0}) : Prop :=
  ∃ (y c b : ZFSet.{0}), y ∈ T ∧ c ∈ ZFSet.omega ∧ ZFSet.pair y c ∈ p ∧
    ZFSet.pair y c ∉ root ∧ ZFSet.pair p b ∈ F ∧ ZFSet.pair (ZFSet.pair y c) i ∈ b ∧
    ZFEndExt r x y

theorem isDef_coordinateAbove {C : ZFClass.{0}} (hC : C.IsZFModel)
    {T root r F i : ZFSet.{0}} (hT : T ∈ C) (hroot : root ∈ C)
    (hr : r ∈ C) (hF : F ∈ C) (hi : i ∈ C) :
    IsDef C 2 (fun xs => CoordinateAbove T root r F i (xs 0).val (xs 1).val) := by
  have hd : IsDef C 2 (fun xs => ∃ (y c b z : C),
      y.val ∈ T ∧ c.val ∈ ZFSet.omega ∧ z.val = ZFSet.pair y.val c.val ∧
      z.val ∈ (xs 1).val ∧ z.val ∉ root ∧ ZFSet.pair (xs 1).val b.val ∈ F ∧
      ZFSet.pair z.val i ∈ b.val ∧ ZFEndExt r (xs 0).val y.val) :=
    (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex
      ((IsDef.of_mem_const 3 ⟨T, hT⟩).and ((IsDef.of_mem_const 2 ⟨ZFSet.omega,
        hC.isRudimentaryClosed.omega_mem⟩).and (((zfDef_isPair.toIsDef hC).relabel ![3, 2, 0]).and
        ((IsDef.of_mem 0 5).and ((IsDef.of_mem_const 0 ⟨root, hroot⟩).not.and
        ((isDef_pairMem_const hC ⟨F, hF⟩ 5 1).and
        (((((zfDef_pairMem.toIsDef hC).relabel ![1, 0, 2]).fix ⟨i, hi⟩).relabel ![0, 1]).and
          ((isDef_endExt hC hr).relabel ![4, 3])))))))))))).congr (fun _ => Iff.rfl)
  apply hd.congr
  intro xs
  constructor
  · rintro ⟨y, c, b, hy, hc, hp, hn, hb, hi', hr'⟩
    let ht := hC.isTransitiveClass
    exact ⟨⟨y, ht hT hy⟩, ⟨c, ht hC.isRudimentaryClosed.omega_mem hc⟩,
      ⟨b, pair_right_mem_of_isTransitive ht (ht hF hb)⟩, ⟨_, ht (xs 1).property hp⟩,
      hy, hc, rfl, hp, hn, hb, hi', hr'⟩
  · rintro ⟨y, c, b, z, hy, hc, he, hp, hn, hb, hi', hr'⟩
    exact ⟨y, c, b, hy, hc, he ▸ hp, he ▸ hn, hb, he ▸ hi', hr'⟩

theorem TransitiveRepresentation.specialization_hasCodedCCC {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {w r t : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)
    (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hnodes : ∀ y, E y t → Internal.InternalNode (E := E) w r y)
    {P L : ZFSet.{0}} (hP : ∀ p, p ∈ P ↔ SpecializationCondition (j.toSet t) (j.toSet r) p)
    (hL : ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) :
    HasCodedCCC (Set.range j.toSet) P L := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC : C.IsZFCModel := j.paperLibModel_iff.mpr hZ
  let hZF := hC.isZFModel
  let T := j.toSet t
  let r' := j.toSet r
  let R := ZFEndExt r'
  have hTC : T ∈ C := ⟨t, rfl⟩
  have hrC : r' ∈ C := ⟨r, rfl⟩
  have hdR := isDef_endExt hZF hrC
  have hRefl (x : ZFSet.{0}) (_ : x ∈ T) : R x x := ⟨le_rfl, fun _ _ _ h _ => h⟩
  have hTrans {x y z : ZFSet.{0}} (hxy : R x y) (hyz : R y z) : R x z :=
    ⟨hxy.1.trans hyz.1, fun a ha b hb h => hxy.2 a ha b (hyz.2 a (hxy.1 ha) b hb h) h⟩
  have hBelow {x y z : ZFSet.{0}} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
      (hxz : R x z) (hyz : R y z) : R x y ∨ R y x := by
    obtain ⟨a, rfl⟩ := j.transitive hx
    obtain ⟨b, rfl⟩ := j.transitive hy
    obtain ⟨c, rfl⟩ := j.transitive hz
    exact (Internal.ModelEndExt.total_below hlin (hnodes c (j.mem_iff.mp hz)).1
      (j.modelEndExt_iff.mpr hxz) (j.modelEndExt_iff.mpr hyz)).imp
      j.modelEndExt_iff.mp j.modelEndExt_iff.mp
  have hChains (S : ZFSet.{0}) (hSC : S ∈ C) (hST : S ⊆ T)
      (hc : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) : C.IsModelCountable S := by
    obtain ⟨s, rfl⟩ := hSC
    apply (j.modelCountable_iff hZ hw).mpr
    exact Internal.internal_chains_countable hZ hw (Internal.injects_refl hZ w) hlin
      (fun x y hx hy => (hc _ (j.mem_iff.mpr hx) _ (j.mem_iff.mpr hy)).imp
        j.modelEndExt_iff.mpr j.modelEndExt_iff.mpr)
      (fun x hx => hnodes x (j.mem_iff.mp (hST (j.mem_iff.mpr hx))))
  intro A hA hAP hanti
  by_contra hAc
  have hAL : ¬ C.IsModelCountable A := fun h => hAc h.2
  have hcond (p : ZFSet.{0}) (hp : p ∈ A) := (hP p).mp (hAP hp)
  obtain ⟨n, U, hU, hUA, hUL, hcardU⟩ := j.exists_modelUncountable_const_card hZ hw hπ hA hAL
    (fun p hp => (hcond p hp).2.1)
  obtain ⟨root, hroot, V, hV, hVU, hVL, hrootSub, hExtra⟩ :=
    j.exists_modelUncountable_root hZ hU hUL (fun p hp => (hcardU p hp).le)
  have hVA := hVU.trans hUA
  have hcard (p : ZFSet.{0}) (hp : p ∈ V) := hcardU p (hVU hp)
  have hpot (p : ZFSet.{0}) (hp : p ∈ V) := (hcond p (hVA hp)).1
  obtain ⟨_, _, F, hF, hf, hfb⟩ := exists_condition_enumerations hC hV hTC hpot hcard
  let fn (i : Fin n) := ((i.val : ℕ) : Ordinal.{0}).toZFSet
  let ds := List.ofFn (fun i => CoordinateAbove T root r' F (fn i))
  have hds (d : ZFSet.{0} → ZFSet.{0} → Prop) (hd : d ∈ ds) :
      IsDef C 2 (fun xs => d (xs 0).val (xs 1).val) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact isDef_coordinateAbove hZF hTC hroot hrC hF
      (hZF.isRudimentaryClosed.natCast_toZFSet_mem i.val)
  have hSame (d : ZFSet.{0} → ZFSet.{0} → Prop) (hd : d ∈ ds)
      (x : ZFSet.{0}) (hx : x ∈ T) (y : ZFSet.{0}) (hy : y ∈ T) (p : ZFSet.{0}) (hp : p ∈ V)
      (hxd : d x p) (hyd : d y p) : R x y ∨ R y x := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    obtain ⟨z, k, b, hz, _, hzk, _, hpb, hzki, hxz⟩ := hxd
    obtain ⟨z', k', b', _, _, hzk', _, hpb', hzki', hyz⟩ := hyd
    have he := (hf.2 p hp).unique hpb hpb'
    have hh := (hfb p b hpb).2.1 _ hzk _ hzk' _ hzki (he.symm ▸ hzki')
    have hz' := (ZFSet.pair_injective hh).1
    exact hBelow hx hy hz hxz (hz'.symm ▸ hyz)
  obtain ⟨B, hB, hthin⟩ := j.finite_avoid_above hZ hw hπ hTC hdR hRefl
    hTrans hBelow hChains n ds hds hV hVL hSame
  have hSmall (x : ZFSet.{0}) (hx : x ∈ C) :
      C.IsModelCountable (V.sep (fun p => ExtraNode root p x)) :=
    j.modelCountable_sep_exists hZ hw hπ (j.modelCountable_omega hZ hw) hV
      (isDef_extraPair hZF hroot hx) (fun i _ => hExtra (ZFSet.pair x i))
  let bad := V.sep (fun p => ∃ x ∈ B, ExtraNode root p x)
  have hbad : C.IsModelCountable bad :=
    j.modelCountable_sep_exists hZ hw hπ hB hV (isDef_extraNode hZF hroot)
      (fun x hx => hSmall x (hZF.isTransitiveClass hB.1 hx))
  have outside {W K : ZFSet.{0}} (hW : W ∈ C) (hWL : ¬ C.IsModelCountable W)
      (hK : C.IsModelCountable K) : ∃ p ∈ W, p ∉ K := by
    by_contra! h
    exact hWL (hZF.isModelCountable_mono hW (fun p hp => h p hp) hK)
  obtain ⟨p, hp, hpNot⟩ := outside hV hVL hbad
  obtain ⟨S, hSc, hS⟩ := exists_finset_extraNodes (hpot p hp) (hcard p hp) (root := root)
  have hST (x : ZFSet.{0}) (hx : x ∈ S) : x ∈ T := by
    obtain ⟨i, _, hi, _⟩ := (hS x).mp hx
    exact (ZFSet.pair_mem_prod.mp (hpot p hp hi)).1
  obtain ⟨W, hW, hWV, hWL, hstop⟩ := hthin S hSc (fun x hx => ⟨hST x hx, fun h =>
    hpNot (ZFSet.mem_sep.mpr ⟨hp, x, h, (hS x).mp hx⟩)⟩)
  let down (x : ZFSet.{0}) := T.sep (fun y => R y x)
  let low (x : ZFSet.{0}) := V.sep (fun q => ∃ y ∈ down x, ExtraNode root q y)
  have hlow (x : ZFSet.{0}) (hx : x ∈ S) : C.IsModelCountable (low x) := by
    have hdown := hChains (down x) (hZF.sep_fiber_mem hTC (R := fun x y => R y x)
      (hdR.relabel ![1, 0]) (hZF.isTransitiveClass hTC (hST x hx))) ZFSet.sep_subset (by
        intro a ha b hb
        obtain ⟨haT, haR⟩ := ZFSet.mem_sep.mp ha
        obtain ⟨hbT, hbR⟩ := ZFSet.mem_sep.mp hb
        exact hBelow haT hbT (hST x hx) haR hbR)
    exact j.modelCountable_sep_exists hZ hw hπ hdown hV (isDef_extraNode hZF hroot)
      (fun y hy => hSmall y (hZF.isTransitiveClass hdown.1 hy))
  obtain ⟨K, hK, hcover⟩ := j.exists_modelCountable_sup_finset hZ hw hπ S low hlow
  have hsingle : C.IsModelCountable ({p} : ZFSet.{0}) :=
    hZF.isModelCountable_of_finite (hZF.isRudimentaryClosed.singleton_mem (hZF.isTransitiveClass hV hp))
      (by rw [ZFSet.card_singleton]; exact Cardinal.one_lt_aleph0)
  obtain ⟨q, hqW, hqNot⟩ := outside hW hWL (j.modelCountable_union hZ hw hπ hK hsingle)
  have hq := hWV hqW
  have hpc := hcond p (hVA hp)
  have hqc := hcond q (hVA hq)
  have hne : p ≠ q := fun he => hqNot (ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mpr he.symm)))
  have havoid {x y i k : ZFSet.{0}} (hx : ZFSet.pair x i ∈ p) (hy : ZFSet.pair y k ∈ q)
      (hxy : R x y ∨ R y x) : ZFSet.pair x i ∈ root ∨ ZFSet.pair y k ∈ root := by
    by_contra! h
    obtain ⟨hxT, hi⟩ := ZFSet.pair_mem_prod.mp (hpc.1 hx)
    obtain ⟨hyT, hk⟩ := ZFSet.pair_mem_prod.mp (hqc.1 hy)
    have hs := (hS x).mpr ⟨i, hi, hx, h.1⟩
    rcases hxy with hxy | hyx
    · obtain ⟨b, hb, _⟩ := hf.2 q hq
      have hbij := hfb q b hb
      obtain ⟨l, hl, _⟩ := hbij.1.2 _ hy
      have hln := (ZFSet.pair_mem_prod.mp (hbij.1.1 hl)).2
      obtain ⟨α, hαn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hln
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hαn.trans (Ordinal.natCast_lt_omega0 n))
      let z : Fin n := ⟨m, by exact_mod_cast hαn⟩
      exact hstop _ (List.mem_ofFn.mpr ⟨z, rfl⟩) x hs q hqW
        ⟨y, k, b, hyT, hk, hy, h.2, hb, hl, hxy⟩
    · exact hqNot (ZFSet.mem_union.mpr (.inl (hcover x hs (ZFSet.mem_sep.mpr
        ⟨hq, y, ZFSet.mem_sep.mpr ⟨hyT, hyx⟩, k, hk, hy, h.2⟩))))
  have hfun (x i k : ZFSet.{0}) (hx : ZFSet.pair x i ∈ p) (hy : ZFSet.pair x k ∈ q) : i = k := by
    rcases havoid hx hy (.inl (hRefl x (ZFSet.pair_mem_prod.mp (hpc.1 hx)).1)) with h | h
    · exact hqc.2.2.1 x i k (hrootSub q hq h) hy
    · exact hpc.2.2.1 x i k hx (hrootSub p hp h)
  have hspec (x y i : ZFSet.{0}) (hxy : R x y ∨ R y x)
      (hx : ZFSet.pair x i ∈ p) (hy : ZFSet.pair y i ∈ q) : x = y := by
    rcases havoid hx hy hxy with h | h
    · exact ((SpecializationCondition.compatible_iff hqc hqc).mp ⟨q, hqc, le_rfl, le_rfl⟩).2
        x y i hxy (hrootSub q hq h) hy
    · exact ((SpecializationCondition.compatible_iff hpc hpc).mp ⟨p, hpc, le_rfl, le_rfl⟩).2
        x y i hxy hx (hrootSub p hp h)
  obtain ⟨s, hs, hps, hqs⟩ := (SpecializationCondition.compatible_iff hpc hqc).mpr ⟨hfun, hspec⟩
  have hsp := (hP s).mpr hs
  exact hanti p (hVA hp) q (hVA hq) hne
    ⟨s, hsp, (hL s hsp p (hAP (hVA hp))).mpr hps, (hL s hsp q (hAP (hVA hq))).mpr hqs⟩

end OMA.Mo271154.Ground

namespace ZFClass

universe v

theorem IsZFModel.exists_image_of_isDef {C : ZFClass.{v}} (hC : C.IsZFModel)
    {X : ZFSet.{v}} (hX : X ∈ C) {f : ZFSet.{v} → ZFSet.{v}}
    (hmem : ∀ x ∈ X, f x ∈ C) (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) :
    ∃ Y ∈ C, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = f x := by
  obtain ⟨Y, hY, hiff⟩ := hd.replacement (P := fun x y => y.val = f x.val) hC.satisfiesReplacement hX
    (fun x hx => ⟨⟨f x.val, hmem x.val hx⟩, rfl, fun z hz => Subtype.ext hz⟩)
  refine ⟨Y, hY, fun y => (hiff y).trans ?_⟩
  exact ⟨fun ⟨_, x, hx, hy⟩ => ⟨x.val, hx, hy⟩, fun ⟨x, hx, hy⟩ =>
    ⟨hy.symm ▸ hmem x hx, ⟨x, hC.isTransitiveClass hX hx⟩, hx, hy⟩⟩

/-- A definable relation gives a definable function by using the empty set
when the relation does not have a unique value. -/
private noncomputable def uniqueOrEmpty {C : ZFClass.{v}}
    (R : C → C → C → Prop) (a g : C) : ZFSet.{v} := by
  classical
  exact if h : ∃! s : C, R a g s then (Classical.choose h).val else ∅

private theorem isDef_uniqueOrEmpty {C : ZFClass.{v}} (hC : C.IsZFModel)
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

private noncomputable def modelRecStep {C : ZFClass.{v}} (R : C → C → C → Prop)
    (a g : ZFSet.{v}) : ZFSet.{v} := by
  classical
  exact if ha : a ∈ C then
    if hg : g ∈ C then uniqueOrEmpty R ⟨a, ha⟩ ⟨g, hg⟩ else ∅
  else ∅

private theorem IsZFModel.modelRecStep_mem_and_def {C : ZFClass.{v}} (hC : C.IsZFModel)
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

private theorem modelRecStep_eq {C : ZFClass.{v}} {R : C → C → C → Prop} {a g s : C}
    (hs : R a g s) (hu : ∀ t : C, R a g t → t = s) :
    modelRecStep R a.val g.val = s.val := by
  classical
  let h : ∃! t : C, R a g t := ⟨s, hs, hu⟩
  simp only [modelRecStep, dif_pos a.property, dif_pos g.property, uniqueOrEmpty, dif_pos h]
  exact congrArg Subtype.val (hu _ (Classical.choose_spec h).1)

end ZFClass

namespace ZFClass

universe v

private noncomputable def recHistory (f : ZFSet.{v} → ZFSet.{v}) (a : ZFSet.{v}) : ZFSet.{v} :=
  ZFSet.iUnion fun b : a.transitiveClosure => {ZFSet.pair b.val (f b.val)}

private theorem recHistory_mem {C : ZFClass.{v}} (hC : C.IsZFModel)
    {f : ZFSet.{v} → ZFSet.{v}} (hf : ∀ a ∈ C, f a ∈ C)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) {a : ZFSet.{v}} (ha : a ∈ C) :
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

private theorem pair_mem_recHistory_iff {f : ZFSet.{v} → ZFSet.{v}} {a b s : ZFSet.{v}}
    (ha : a.IsOrdinal) : ZFSet.pair b s ∈ recHistory f a ↔ b ∈ a ∧ s = f b := by
  have htc : a.transitiveClosure = a :=
    le_antisymm ((ZFSet.transitiveClosure_subset_iff ha.isTransitive).mpr le_rfl) (ZFSet.subset_transitiveClosure a)
  rw [recHistory, ZFSet.mem_iUnion]
  refine ⟨?_, fun ⟨hb, he⟩ => ⟨⟨b, htc.symm ▸ hb⟩, ZFSet.mem_singleton.mpr (congrArg (ZFSet.pair b) he)⟩⟩
  rintro ⟨b', hs⟩
  obtain ⟨e, he⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hs)
  have hb := (ZFSet.transitiveClosure_subset_iff ha.isTransitive).mpr le_rfl b'.property
  exact ⟨e.symm ▸ hb, by simpa only [e] using he⟩

private theorem insert_self_injective : Function.Injective (fun x : ZFSet.{v} => insert x x) := by
  intro x y h
  change insert x x = insert y y at h
  by_contra hne
  have hx : x ∈ insert y y := h ▸ ZFSet.mem_insert x x
  have hy : y ∈ insert x x := h.symm ▸ ZFSet.mem_insert y y
  exact (ZFSet.rank_lt_of_mem ((ZFSet.mem_insert_iff.mp hx).resolve_left hne)).not_gt
    (ZFSet.rank_lt_of_mem ((ZFSet.mem_insert_iff.mp hy).resolve_left (Ne.symm hne)))

private theorem recHistory_isFunc {f : ZFSet.{v} → ZFSet.{v}} {a P : ZFSet.{v}}
    (ha : a.IsOrdinal) (hP : ∀ b ∈ a, f b ∈ P) : ZFSet.IsFunc a P (recHistory f a) := by
  refine ⟨?_, fun b hb => ⟨f b, (pair_mem_recHistory_iff ha).mpr ⟨hb, rfl⟩,
    fun p hp => ((pair_mem_recHistory_iff ha).mp hp).2⟩⟩
  intro z hz
  obtain ⟨b, hb⟩ := ZFSet.mem_iUnion.mp hz
  have hba := (ZFSet.transitiveClosure_subset_iff ha.isTransitive).mpr le_rfl b.property
  exact (ZFSet.mem_singleton.mp hb).symm ▸ ZFSet.pair_mem_prod.mpr ⟨hba, hP _ hba⟩

private theorem IsZFCModel.exists_coded_ordinal_rec {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {A P p₀ : ZFSet.{v}} (hA : A ∈ C) (hAo : A.IsOrdinal) (hP : P ∈ C) (hp₀ : p₀ ∈ P)
    {R : ZFSet.{v} → ZFSet.{v} → ZFSet.{v} → Prop}
    (hd : IsDef C 3 (fun xs => R (xs 0).val (xs 1).val (xs 2).val))
    (hstep : ∀ (f : ZFSet.{v} → ZFSet.{v}) a, a ∈ A → recHistory f a ∈ C →
      (∀ b ∈ a, f b ∈ P ∧ R b (recHistory f b) (f b)) →
      ∃ p ∈ P, R a (recHistory f a) p) :
    ∃ f : ZFSet.{v} → ZFSet.{v}, (∀ a ∈ C, f a ∈ C) ∧
      IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val) ∧
      ∀ a ∈ A, f a ∈ P ∧ R a (recHistory f a) (f a) := by
  classical
  let hZ := hC.isZFModel
  let hr := hZ.isRudimentaryClosed
  let ht := hZ.isTransitiveClass
  let T := (A.prod P).powerset.sep (· ∈ C)
  have hT : T ∈ C := hZ.satisfiesPowerset _ (hr.prod_mem hA hP)
  let Pick (x p : ZFSet.{v}) := ∃ a g : C, x = ZFSet.pair a.val g.val ∧
    (R a.val g.val p ∨ ¬ ∃ s : C, s.val ∈ P ∧ R a.val g.val s.val)
  have hdPick : IsDef C 2 (fun xs => Pick (xs 0).val (xs 1).val) := by
    let hHas := IsDef.ex ((IsDef.of_mem_const 0 ⟨P, hP⟩).and (hd.relabel (n := 3) ![2, 1, 0]))
    exact (IsDef.ex (IsDef.ex (((zfDef_isPair.toIsDef hZ).relabel ![1, 0, 2]).and
      ((hd.relabel ![1, 0, 3]).or (hHas.relabel ![0, 1]).not)))).congr fun _ => by
        simp [Pick, Function.comp_apply]
  obtain ⟨J, hJ, hJf, hJr⟩ := hC.exists_isFunc_of_isDef_rel (hr.prod_mem hA hT) hP hdPick (by
    intro x hx
    obtain ⟨a, ha, g, hg, rfl⟩ := ZFSet.mem_prod.mp hx
    let a' : C := ⟨a, ht hA ha⟩
    let g' : C := ⟨g, ht hT hg⟩
    by_cases h : ∃ s : C, s.val ∈ P ∧ R a g s.val
    · obtain ⟨s, hs, hs'⟩ := h
      exact ⟨s.val, hs, a', g', rfl, .inl hs'⟩
    · exact ⟨p₀, hp₀, a', g', rfl, .inr h⟩)
  let Step (a g p : C) := ∃ x : C, x.val = ZFSet.pair a.val g.val ∧ ZFSet.pair x.val p.val ∈ J
  have hdStep : IsDef C 3 (fun xs => Step (xs 0) (xs 1) (xs 2)) :=
    (IsDef.ex (((zfDef_isPair.toIsDef hZ).relabel ![1, 2, 0]).and
      (isDef_pairMem_const hZ ⟨J, hJ⟩ 0 3))).congr fun _ => by simp [Step, Function.comp_apply]
  let f := wfRecStep (modelRecStep Step)
  have hf := hZ.modelRecStep_mem_and_def hdStep
  have hrec (a : ZFSet.{v}) (ha : a ∈ A) : f a ∈ P ∧ R a (recHistory f a) (f a) := by
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      let horde := hAo.mem ha
      let g := recHistory f a
      have haC := ht hA ha
      have hgC := recHistory_mem hZ hf.1 hf.2 haC
      have hbA (b : ZFSet.{v}) (hb : b ∈ a) : b ∈ A := hAo.isTransitive.mem_trans hb ha
      have hgf : ZFSet.IsFunc a P g := recHistory_isFunc horde (fun b hb => (ih b hb (hbA b hb)).1)
      obtain ⟨q, hq, hgood⟩ := hstep f a ha hgC (fun b hb => ih b hb (hbA b hb))
      have hgT : g ∈ T := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (hgf.1.trans
        (fun z hz => by
          obtain ⟨b, hb, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
          exact ZFSet.pair_mem_prod.mpr ⟨hbA b hb, hp⟩)), hgC⟩
      obtain ⟨p, hpair, huniq⟩ := hJf.2 _ (ZFSet.pair_mem_prod.mpr ⟨ha, hgT⟩)
      have hp := (ZFSet.pair_mem_prod.mp (hJf.1 hpair)).2
      have hex : f a = p := by
        unfold f
        rw [wfRecStep_eq]
        refine modelRecStep_eq (a := ⟨a, haC⟩) (g := ⟨g, hgC⟩) (s := ⟨p, ht hP hp⟩)
          ⟨⟨_, hr.pair_mem haC hgC⟩, rfl, hpair⟩ ?_
        rintro s ⟨x, hx, hs⟩
        exact Subtype.ext (huniq s.val (hx ▸ hs))
      obtain ⟨a', g', hcode, hp'⟩ := hJr _ _ hpair
      obtain ⟨ea, eg⟩ := ZFSet.pair_injective hcode
      rw [← ea, ← eg] at hp'
      exact ⟨hex.symm ▸ hp, hex.symm ▸ hp'.resolve_right (fun h => h ⟨⟨q, ht hP hq⟩, hq, hgood⟩)⟩
  exact ⟨f, hf.1, hf.2, hrec⟩

/-- A definable total step on a model set gives a coded sequence of choices. -/
private theorem IsZFCModel.exists_coded_omega_rec {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {P start : ZFSet.{v}} (hP : P ∈ C) (hs : start ∈ P)
    {R : ZFSet.{v} → ZFSet.{v} → ZFSet.{v} → Prop}
    (hd : IsDef C 3 (fun xs => R (xs 0).val (xs 1).val (xs 2).val))
    (hstep : ∀ n ∈ ZFSet.omega, ∀ p ∈ P, ∃ q ∈ P, R n p q) :
    ∃ F ∈ C, ZFSet.IsFunc ZFSet.omega P F ∧ ZFSet.pair ∅ start ∈ F ∧
      ∀ n p q, ZFSet.pair n p ∈ F → ZFSet.pair (insert n n) q ∈ F → R n p q := by
  let hZ := hC.isZFModel
  let hr := hZ.isRudimentaryClosed
  let ht := hZ.isTransitiveClass
  let Step (a g s : ZFSet.{v}) := (a = ∅ ∧ s = start) ∨
    ∃ n p : C, a = insert n.val n.val ∧ n.val ∈ ZFSet.omega ∧ ZFSet.pair n.val p.val ∈ g ∧ R n.val p.val s
  have hdStep : IsDef C 3 (fun xs => Step (xs 0).val (xs 1).val (xs 2).val) := by
    let hbase := ((zfDef_isEmpty.toIsDef hZ).relabel (n := 3) ![0]).and
      (IsDef.of_const_eq 2 ⟨start, ht hP hs⟩)
    let hsucc := ((zfDef_isSucc.toIsDef hZ).relabel (n := 5) ![1, 2]).and
      ((IsDef.of_mem_const 1 ⟨_, hr.omega_mem⟩).and
        (((zfDef_pairMem.toIsDef hZ).relabel ![1, 0, 3]).and (hd.relabel ![1, 0, 4])))
    exact (hbase.or hsucc.ex.ex).congr fun _ => Iff.rfl
  obtain ⟨f, hf, hdf, hrec⟩ := hC.exists_coded_ordinal_rec hr.omega_mem ZFSet.isOrdinal_omega hP hs hdStep (by
    intro f a ha _ ih
    rw [ZFSet.omega_eq_toZFSet_omega0] at ha
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hα
    cases m with
    | zero => exact ⟨start, hs, .inl ⟨by simp, rfl⟩⟩
    | succ m =>
      let n := (m : Ordinal.{v}).toZFSet
      have hn : n ∈ ZFSet.omega := ZFSet.omega_eq_toZFSet_omega0.symm ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
      have ha : ((m + 1 : ℕ) : Ordinal.{v}).toZFSet = insert n n := by
        simp only [Nat.cast_add_one, Ordinal.toZFSet_add_one, n]
      have hna : n ∈ ((m + 1 : ℕ) : Ordinal.{v}).toZFSet := ha.symm ▸ ZFSet.mem_insert n n
      have hfp := (ih n hna).1
      obtain ⟨s, hs, hR⟩ := hstep n hn (f n) hfp
      exact ⟨s, hs, .inr ⟨⟨n, ht hr.omega_mem hn⟩, ⟨f n, ht hP hfp⟩, ha, hn,
        (pair_mem_recHistory_iff (ZFSet.isOrdinal_toZFSet _)).mpr ⟨hna, rfl⟩, hR⟩⟩)
  have hzero : f ∅ = start := by
    rcases (hrec ∅ ZFSet.omega_zero).2 with ⟨_, he⟩ | ⟨n, _, he, _, _, _⟩
    · exact he
    · exact (ZFSet.notMem_empty n.val (he.symm ▸ ZFSet.mem_insert n.val n.val)).elim
  have hω := ZFSet.isOrdinal_omega
  refine ⟨recHistory f ZFSet.omega, recHistory_mem hZ hf hdf hr.omega_mem,
    recHistory_isFunc hω (fun n hn => (hrec n hn).1),
    (pair_mem_recHistory_iff hω).mpr ⟨ZFSet.omega_zero, hzero.symm⟩, ?_⟩
  intro n p q hp hq
  obtain ⟨_, rfl⟩ := (pair_mem_recHistory_iff hω).mp hp
  obtain ⟨hs, rfl⟩ := (pair_mem_recHistory_iff hω).mp hq
  rcases (hrec (insert n n) hs).2 with ⟨he, _⟩ | ⟨m, p, he, _, hmp, hR⟩
  · exact (ZFSet.notMem_empty n (he ▸ ZFSet.mem_insert n n)).elim
  · have hnm : n = m.val := insert_self_injective he
    have hp := ((pair_mem_recHistory_iff (hω.mem hs)).mp hmp).2
    simpa only [← hnm, hp] using hR

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass FirstOrder FirstOrder.Language Internal

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

private theorem TransitiveRepresentation.isDef_of_fo {n : ℕ} {P : (Fin n → M) → Prop}
    (hP : Internal.FO E P) : IsDef (Set.range j.toSet) n (fun xs => P (j.classEquiv.symm ∘ xs)) := by
  let := interpretation E
  obtain ⟨φ, hφ⟩ := hP
  let f : M ⊕ Fin n → Set.range j.toSet ⊕ Fin n := Sum.map j.classEquiv id
  refine ⟨BoundedFormula.relabel f φ, fun xs => ?_⟩
  rw [BoundedFormula.realize_relabel]
  let v := j.classEquiv.symm ∘ xs
  refine (hφ v).symm.trans ((j.realize_class φ (Internal.value v)).trans ?_)
  have he : j.classEquiv ∘ Internal.value v = Sum.elim id (xs ∘ Fin.castAdd 0) ∘ f := by
    funext x
    cases x <;> simp [f, v, Internal.value, Fin.castAdd_zero]
  change BoundedFormula.Realize φ (j.classEquiv ∘ Internal.value v) default ↔ _
  rw [he, show (default : Fin 0 → Set.range j.toSet) = xs ∘ Fin.natAdd n from Subsingleton.elim _ _]

include j in
private theorem TransitiveRepresentation.exists_omega_rec_of_total (hZ : ModelsZFC E)
    {w a zero start : M} (hw : IsOmega E w) (hz : ∀ m, ¬ E m zero) (hstart : E start a)
    {R : M → M → M → Prop} (hR : FO E (fun v : Fin 3 → M => R (v 0) (v 1) (v 2)))
    (hstep : ∀ n x, E n w → E x a → ∃ y, E y a ∧ R n x y) :
    ∃ f, FunctionFrom E f w a ∧ Relates E f zero start ∧
      ∀ n s x y, E n w → IsSuccessor (E := E) n s →
        Relates E f n x → Relates E f s y → R n x y := by
  let C := Set.range j.toSet
  let R' (n x y : ZFSet.{0}) := ∃ i p q, j.toSet i = n ∧ j.toSet p = x ∧ j.toSet q = y ∧ R i p q
  have hd : IsDef C 3 (fun xs => R' (xs 0).val (xs 1).val (xs 2).val) := by
    refine (j.isDef_of_fo hR).congr fun xs => ?_
    have eq (z : C) : j.toSet (j.classEquiv.symm z) = z.val :=
      congrArg Subtype.val (j.classEquiv.apply_symm_apply z)
    refine ⟨?_, fun h => ⟨_, _, _, eq _, eq _, eq _, h⟩⟩
    rintro ⟨i, p, q, hi, hp, hq, h⟩
    have hi' := j.injective ((eq (xs 0)).trans hi.symm)
    have hp' := j.injective ((eq (xs 1)).trans hp.symm)
    have hq' := j.injective ((eq (xs 2)).trans hq.symm)
    simpa only [Function.comp_apply, hi', hp', hq'] using h
  have hω := j.omega_eq hZ hw
  obtain ⟨_, ⟨f, rfl⟩, hf, hf₀, hfr⟩ := (j.paperLibModel_iff.mpr hZ).exists_coded_omega_rec
    ⟨a, rfl⟩ (j.mem_iff.mpr hstart) hd (by
      intro n hn x hx
      obtain ⟨i, rfl⟩ := j.transitive (hω.symm ▸ hn)
      obtain ⟨p, rfl⟩ := j.transitive hx
      obtain ⟨q, hqa, hr⟩ := hstep i p (j.mem_iff.mp (hω.symm ▸ hn)) (j.mem_iff.mp hx)
      exact ⟨_, j.mem_iff.mpr hqa, i, p, q, rfl, rfl, rfl, hr⟩)
  refine ⟨f, j.functionFrom_iff.mpr (hω.symm ▸ hf), j.relates_iff.mpr (j.empty_iff.mpr hz ▸ hf₀), ?_⟩
  intro n s x y _ hsucc hx hy
  obtain ⟨i, p, q, hi, hp, hq, hr⟩ := hfr _ _ _ (j.relates_iff.mp hx)
    (j.adjoin_eq hsucc ▸ j.relates_iff.mp hy)
  simpa only [j.injective hi, j.injective hp, j.injective hq] using hr

include j in
private theorem TransitiveRepresentation.omega_rec_monotone (hZ : ModelsZFC E) {w a f : M}
    (hw : IsOmega E w) (hf : FunctionFrom E f w a) {R : M → M → Prop}
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (hstep : ∀ n s x y, IsSuccessor (E := E) n s → Relates E f n x → Relates E f s y → R x y) :
    ∀ n s x y, E n s → Relates E f n x → Relates E f s y → R x y := by
  suffices ∀ s n x y, E n s → Relates E f n x → Relates E f s y → R x y from fun n s => this s n
  intro s
  induction s using j.wellFounded.induction with
  | h s ih =>
    intro n x y hn hx hy
    rcases TransitiveRepresentation.omega_cases hZ hw s (functionFrom_relates hf hy).1 with h | ⟨k, hk, hs⟩
    · exact (h n hn).elim
    rcases (hs n).mp hn with hnk | rfl
    · obtain ⟨z, ⟨_, hz⟩, _⟩ := hf.2 k hk
      exact htrans (ih k ((hs k).mpr (Or.inr rfl)) n x z hnk hx hz) (hstep k s z y hs hz hy)
    · exact hstep n s x y hs hx hy

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

/-- The internally coded tree of bounded well-ordered subsets of a dense
linear order admits no internally coded specialization. -/
theorem internalNode_not_special (ρ : Ground.TransitiveRepresentation E) (hZ : ModelsZFC E)
    {w q r t : M} (hw : IsOmega E w)
    (hr : RelationOn E r q q) (hlin : IsStrictTotalOrder (Members E q) (OnMembers E q r))
    (hdense : ∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y)
    (hpair : ∃ b c, Relates E r b c)
    (ht : ∀ v, E v t ↔ InternalNode (E := E) q r v) :
    ¬ ∃ f, FunctionFrom E f t w ∧
      ∀ s u n, E s t → E u t → ModelEndExt (E := E) r s u → s ≠ u →
        Relates E f s n → Relates E f u n → False := by
  intro ⟨f, hf, hspecial⟩
  obtain ⟨a₀, ha₀⟩ := exists_product hZ t q
  obtain ⟨a, ha⟩ := separate hZ (P := BoundedState (E := E) q r t)
    (fo_boundedState q r t (Sum.inr (0 : Fin 1))) a₀
  have ha' (p : M) : E p a ↔ BoundedState (E := E) q r t p := by
    refine ⟨fun hp => ((ha p).mp hp).2, ?_⟩
    rintro ⟨s, c, hs, hc, hp, hb⟩
    exact (ha p).mpr ⟨(ha₀ p).mpr ⟨s, c, hs, hc, hp⟩, s, c, hs, hc, hp, hb⟩
  obtain ⟨zero, hzerow, hzero⟩ := hw.1.1
  obtain ⟨b, c, hbc⟩ := hpair
  have hbound : StrictBound (E := E) q r zero b :=
    ⟨(relates_mem hr hbc).1, fun x hx => (hzero x hx).elim⟩
  have hnode : E zero t := (ht zero).mpr
    ⟨fun x hx => (hzero x hx).elim, fun _ hs ⟨x, hx⟩ => (hzero x (hs x hx)).elim, b, hbound⟩
  obtain ⟨start, hstart, _⟩ := orderedPair_existsUnique hZ zero c
  have hsta : E start a := (ha' start).mpr
    ⟨zero, c, hnode, (relates_mem hr hbc).2, hstart, b, hbound, hbc⟩
  obtain ⟨g, hg, _, hstep⟩ := ρ.exists_omega_rec_of_total hZ hw hzero hsta
    (fo_stateStep (E := E) q r t f) (fun n p _ hp => by
      obtain ⟨s, c, hs, _, hpair, hbelow⟩ := (ha' p).mp hp
      obtain ⟨u, d, hu, hbelow', hdiag⟩ := exists_diagonalStep hZ hr hlin hdense ht hs hbelow
      obtain ⟨p', hp', _⟩ := orderedPair_existsUnique hZ u d
      have hdq := (relates_mem hr hdiag.2.2.1).1
      exact ⟨p', (ha' p').mpr ⟨u, d, hu, hdq, hp', hbelow'⟩, s, c, u, d, hpair, hp', hdiag⟩)
  have hmono := ρ.omega_rec_monotone hZ hw hg (R := StateOrder (E := E) r)
    (fun _ _ _ h h' => StateOrder.trans hr hlin h h') (fun n j p p' hj hp hp' => by
      obtain ⟨s, c, u, d, hsc, hud, hdiag⟩ :=
        hstep n j p p' (functionFrom_relates hg hp).1 hj hp hp'
      exact ⟨s, c, u, d, hsc, hud, hdiag.1, hdiag.2.2.1⟩)
  have hhit (n : M) (hn : E n w) : ∃ s c, StateHit (E := E) g n s c := by
    obtain ⟨p, ⟨hp, hnp⟩, _⟩ := hg.2 n hn
    obtain ⟨s, c, _, _, hpair, _⟩ := (ha' p).mp hp
    exact ⟨s, c, p, hnp, hpair⟩
  have hdata {n s c : M} (h : StateHit (E := E) g n s c) :
      E n w ∧ E s t ∧ E c q ∧ BelowCeiling (E := E) q r s c := by
    obtain ⟨p, hp, hpair⟩ := h
    obtain ⟨hn, ha⟩ := functionFrom_relates hg hp
    obtain ⟨s', c', hs, hc, hp', hb⟩ := (ha' p).mp ha
    obtain ⟨rfl, rfl⟩ := orderedPair_components hpair hp'
    exact ⟨hn, hs, hc, hb⟩
  have hcompare {n j s c u d : M} (h : StateHit (E := E) g n s c)
      (h' : StateHit (E := E) g j u d) (hnj : E n j) :
      ModelEndExt (E := E) r s u ∧ Relates E r d c := by
    obtain ⟨p, hp, hp₀⟩ := h
    obtain ⟨p', hp', hp'₀⟩ := h'
    obtain ⟨s', c', u', d', hp₁, hp'₁, hsu, hdc⟩ := hmono n j p p' hnj hp hp'
    obtain ⟨rfl, rfl⟩ := orderedPair_components hp₀ hp₁
    obtain ⟨rfl, rfl⟩ := orderedPair_components hp'₀ hp'₁
    exact ⟨hsu, hdc⟩
  have hsame {n s c u d : M} (h : StateHit (E := E) g n s c)
      (h' : StateHit (E := E) g n u d) : s = u ∧ c = d := by
    obtain ⟨p, hp, hp₀⟩ := h
    obtain ⟨p', hp', hp'₀⟩ := h'
    obtain rfl := functionFrom_value_unique hg hp hp'
    exact orderedPair_components hp₀ hp'₀
  obtain ⟨U, hU⟩ := separate hZ (P := InStateUnion (E := E) g)
    (fo_inStateUnion g (Sum.inr (0 : Fin 1))) q
  have H (x : M) : E x U ↔ InStateUnion (E := E) g x := by
    refine ⟨fun hx => ((hU x).mp hx).2, ?_⟩
    rintro ⟨n, s, c, h, hx⟩
    exact (hU x).mpr ⟨((ht s).mp (hdata h).2.1).1 x hx, n, s, c, h, hx⟩
  have hwo := omega_isOrdinal hZ hw
  have hEnd {n s c : M} (h : StateHit (E := E) g n s c) : ModelEndExt (E := E) r s U := by
    refine ⟨fun x hx => (H x).mpr ⟨n, s, c, h, hx⟩, ?_⟩
    intro x y hx hy hyx
    obtain ⟨j, u, d, hj, huy⟩ := (H y).mp hy
    rcases ordinal_members_trichotomy hZ hwo n j (hdata h).1 (hdata hj).1 with he | hnj | hjn
    · subst j
      exact (hsame h hj).1.symm ▸ huy
    · exact (hcompare h hj hnj).1.2 x y hx huy hyx
    · exact (hcompare hj h hjn).1.1 y huy
  have hBound {n s c : M} (h : StateHit (E := E) g n s c) : StrictBound (E := E) q r U c := by
    refine ⟨(hdata h).2.2.1, fun x hx => ?_⟩
    obtain ⟨j, u, d, hj, hxu⟩ := (H x).mp hx
    obtain ⟨b, hb, hbd⟩ := (hdata hj).2.2.2
    have hxd := coded_strict_trans hr hlin (hb.2 x hxu) hbd
    rcases ordinal_members_trichotomy hZ hwo n j (hdata h).1 (hdata hj).1 with he | hnj | hjn
    · subst j
      exact (hsame h hj).2.symm ▸ hxd
    · exact coded_strict_trans hr hlin hxd (hcompare h hj hnj).2
    · obtain ⟨b, hb, hbc⟩ := (hdata h).2.2.2
      exact coded_strict_trans hr hlin (hb.2 x ((hcompare hj h hjn).1.1 x hxu)) hbc
  have hWell : InternalWellOrdered (E := E) r U := by
    intro v hv ⟨x, hx⟩
    obtain ⟨n, s, c, hn, hxs⟩ := (H x).mp (hv x hx)
    obtain ⟨v', hv'⟩ := separate hZ (P := fun y => E y s)
      (fo_mem (Sum.inr (0 : Fin 1)) (Sum.inl s)) v
    obtain ⟨y, hy, hmin⟩ := ((ht s).mp (hdata hn).2.1).2.1 v'
      (fun z hz => ((hv' z).mp hz).2) ⟨x, (hv' x).mpr ⟨hx, hxs⟩⟩
    obtain ⟨hyv, hys⟩ := (hv' y).mp hy
    exact ⟨y, hyv, fun z hz hzy =>
      hmin z ((hv' z).mpr ⟨hz, (hEnd hn).2 y z hys (hv z hz) hzy⟩) hzy⟩
  obtain ⟨s₀, c₀, h₀⟩ := hhit zero hzerow
  have hUt : E U t := (ht U).mpr
    ⟨fun x hx => ((hU x).mp hx).1, hWell, c₀, hBound h₀⟩
  obtain ⟨n, ⟨hn, hcolor⟩, _⟩ := hf.2 U hUt
  obtain ⟨j, hj, hsucc⟩ := hw.1.2 n hn
  obtain ⟨s, c, h⟩ := hhit n hn
  obtain ⟨u, d, h'⟩ := hhit j hj
  obtain ⟨p, hp, hp₀⟩ := h
  obtain ⟨p', hp', hp'₀⟩ := h'
  obtain ⟨s', c', u', d', hp₁, hp'₁, hdiag⟩ := hstep n j p p' hn hsucc hp hp'
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp₀ hp₁
  obtain ⟨rfl, rfl⟩ := orderedPair_components hp'₀ hp'₁
  rcases hdiag.2.2.2 with ⟨v, hv, _, hvu, hne, hvc⟩ | hmiss
  · have huU := hEnd (show StateHit (E := E) g j u d from ⟨p', hp', hp'₀⟩)
    have hvU : v ≠ U := by
      intro he
      exact hne (hZ.extensionality v u fun x =>
        ⟨hvu.1 x, fun hx => he.symm ▸ huU.1 x hx⟩)
    exact hspecial v U n hv hUt (hvu.trans huU) hvU hvc hcolor
  · exact hmiss U hUt (hEnd ⟨p, hp, hp₀⟩) ⟨d, hBound ⟨p', hp', hp'₀⟩, hdiag.2.2.1⟩ hcolor

end OMA.Mo271154.Internal

namespace ZFClass

universe v

private def DescendingGraph (L g : ZFSet.{v}) : Prop :=
  ∀ a b p q, a ∈ b → ZFSet.pair a p ∈ g → ZFSet.pair b q ∈ g → ZFSet.pair q p ∈ L

private def BoundsGraph (L g p : ZFSet.{v}) : Prop :=
  ∀ a q, ZFSet.pair a q ∈ g → ZFSet.pair p q ∈ L

private def HasCodedClosure (C : ZFClass.{v}) (K P L : ZFSet.{v}) : Prop :=
  ∀ a ∈ C, a.IsOrdinal → a ⊆ K → ∀ g ∈ C, ZFSet.IsFunc a P g → DescendingGraph L g →
    ∀ p ∈ P, (∀ i q, ZFSet.pair i q ∈ g → ZFSet.pair q p ∈ L) →
      ∃ q ∈ P, ZFSet.pair q p ∈ L ∧ BoundsGraph L g q

private theorem isDef_boundsGraph {C : ZFClass.{v}} (hC : C.IsZFModel) {L : ZFSet.{v}} (hL : L ∈ C) :
    IsDef C 2 (fun xs => BoundsGraph L (xs 0).val (xs 1).val) := by
  refine (IsDef.all (IsDef.all (((zfDef_pairMem.toIsDef hC).relabel ![1, 0, 2]).imp
    (isDef_pairMem_const hC ⟨L, hL⟩ 3 0)))).congr fun xs => ?_
  simp only [BoundsGraph, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · exact fun h (a q : C) => h a.val q.val
  · intro h a q haq
    have ht := hC.isTransitiveClass
    exact h ⟨a, pair_left_mem_of_isTransitive ht (ht (xs 0).property haq)⟩
      ⟨q, pair_right_mem_of_isTransitive ht (ht (xs 0).property haq)⟩ haq

private theorem IsZFCModel.exists_coded_descending_rec {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {A P L p₀ : ZFSet.{v}} (hA : A ∈ C) (hAo : A.IsOrdinal) (hP : P ∈ C) (hL : L ∈ C) (hp₀ : p₀ ∈ P)
    {D : ZFSet.{v} → ZFSet.{v} → Prop} (hd : IsDef C 2 (fun xs => D (xs 0).val (xs 1).val))
    (hstep : ∀ a ∈ A, ∀ g ∈ C, ZFSet.IsFunc a P g → DescendingGraph L g →
      ∃ p ∈ P, D a p ∧ BoundsGraph L g p) :
    ∃ g ∈ C, ZFSet.IsFunc A P g ∧ DescendingGraph L g ∧
      ∀ a p, ZFSet.pair a p ∈ g → D a p := by
  let R (a g p : ZFSet.{v}) := D a p ∧ BoundsGraph L g p
  have hdR : IsDef C 3 (fun xs => R (xs 0).val (xs 1).val (xs 2).val) :=
    (hd.relabel ![0, 2]).and ((isDef_boundsGraph hC.isZFModel hL).relabel ![1, 2])
  obtain ⟨f, hf, hdF, hrec⟩ := hC.exists_coded_ordinal_rec hA hAo hP hp₀ hdR (by
    intro f a ha hg ih
    have horde := hAo.mem ha
    have hgf : ZFSet.IsFunc a P (recHistory f a) := recHistory_isFunc horde (fun b hb => (ih b hb).1)
    have hdesc : DescendingGraph L (recHistory f a) := by
      intro b c p q hbc hp hq
      obtain ⟨_, rfl⟩ := (pair_mem_recHistory_iff horde).mp hp
      obtain ⟨hc, rfl⟩ := (pair_mem_recHistory_iff horde).mp hq
      exact (ih c hc).2.2 b (f b) ((pair_mem_recHistory_iff (horde.mem hc)).mpr ⟨hbc, rfl⟩)
    exact hstep a ha _ hg hgf hdesc)
  refine ⟨recHistory f A, recHistory_mem hC.isZFModel hf hdF hA,
    recHistory_isFunc hAo (fun a ha => (hrec a ha).1), ?_, ?_⟩
  · intro a b p q hab hp hq
    obtain ⟨_, rfl⟩ := (pair_mem_recHistory_iff hAo).mp hp
    obtain ⟨hb, rfl⟩ := (pair_mem_recHistory_iff hAo).mp hq
    exact (hrec b hb).2.2 a (f a) ((pair_mem_recHistory_iff (hAo.mem hb)).mpr ⟨hab, rfl⟩)
  · intro a p hp
    obtain ⟨ha, rfl⟩ := (pair_mem_recHistory_iff hAo).mp hp
    exact (hrec a ha).2.1

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

private theorem TransitiveRepresentation.nameVal_function_mem_of_closed
    (hZ : ModelsZFC E) (hc : Countable M)
    {P L one K A B τ : ZFSet.{0}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ Set.range j.toSet) (hLC : L ∈ Set.range j.toSet)
    (hone : one ∈ Set.range j.toSet) (hB : B ∈ Set.range j.toSet) (hτ : τ ∈ Set.range j.toSet)
    (hA : A ∈ Set.range j.toSet) (hAo : A.IsOrdinal) (hAK : A ⊆ K)
    (hclosed : HasCodedClosure (Set.range j.toSet) K P L)
    {G : Set ZFSet.{0}} (hG : IsGenericFilter (Set.range j.toSet) P L one G)
    (hfun : ZFSet.IsFunc A B (ZFSet.nameVal G τ)) :
    ZFSet.nameVal G τ ∈ Set.range j.toSet := by
  let C : ZFClass.{0} := Set.range j.toSet
  have hc' : C.Countable := Set.countable_range _
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let ht := hC.isTransitiveClass
  let hr := hC.isRudimentaryClosed
  obtain ⟨p₀, hpG, hpf⟩ := exists_cond_for_function hC hP hPC hLC hone hA hB hτ hG hfun
  have hp₀ := hG.1 p₀ hpG
  let force (n b q : ZFSet.{0}) :=
    ZFSet.ForcesMem P L q (ZFSet.checkName one (ZFSet.pair n b)) τ
  let decides (n q : ZFSet.{0}) := ∃ b ∈ B, force n b q
  have hfd : IsDef C 3 (fun xs => force (xs 0).val (xs 1).val (xs 2).val) :=
    isDef_forcesMem_checkName_pair hC hPC hLC hone hτ
  have hd : IsDef C 2 (fun xs => decides (xs 0).val (xs 1).val) :=
    IsDef.ex_mem (P := fun b xs => force (xs 0).val b (xs 1).val)
      ht ⟨B, hB⟩ (hfd.relabel ![1, 0, 2])
  have hdense (n : ZFSet.{0}) (hn : n ∈ A)
      (p : ZFSet.{0}) (hp : p ∈ P) (hpp : ZFSet.pair p p₀ ∈ L) :
      ∃ q ∈ P, ZFSet.pair q p ∈ L ∧ decides n q := by
    obtain ⟨H, hpH, hH⟩ := exists_isGenericFilter_of_countable hc' hP hp
    have hh := hpf H hH (hH.2.2.1 p hpH p₀ hp₀ hpp)
    obtain ⟨b, hb, _⟩ := hh.2 n hn
    have hbB := (ZFSet.pair_mem_prod.mp (hh.1 hb)).2
    have hname := hC.checkName_mem hone (hr.pair_mem (ht hA hn) (ht hB hbB))
    obtain ⟨r, hrH, hforce⟩ := (truth_forcesMem hC hP hPC hLC hH hname hτ).mp (by
      rwa [ZFSet.nameVal_checkName hH.2.1])
    obtain ⟨q, hqH, hqp, hqr⟩ := hH.2.2.2.1 p hpH r hrH
    exact ⟨q, hH.1 q hqH, hqp, b, hbB, hforce.mono hP (hH.1 q hqH) hqr⟩
  let Good (q : ZFSet.{0}) := ∀ n ∈ A, decides n q
  have hGood : IsDef C 1 (fun xs => Good (xs 0).val) :=
    IsDef.all_mem (P := fun n xs => decides n (xs 0).val) ht ⟨_, hA⟩ hd
  have hGoodDense (p : ZFSet.{0}) (hp : p ∈ P) (hpp : ZFSet.pair p p₀ ∈ L) :
      ∃ q ∈ P, ZFSet.pair q p ∈ L ∧ Good q := by
    let hC' := j.paperLibModel_iff.mpr hZ
    let D (n q : ZFSet.{0}) := decides n q ∧ ZFSet.pair q p ∈ L
    have hdD : IsDef C 2 (fun xs => D (xs 0).val (xs 1).val) :=
      hd.and (((isDef_pairMem_fixedRight hC ⟨L, hLC⟩ ⟨p, ht hPC hp⟩).relabel ![1]).congr
        (fun _ => Iff.rfl))
    let belowP := P.sep (fun q => ZFSet.pair q p ∈ L)
    have hbelowP : belowP ∈ C :=
      (isDef_pairMem_fixedRight hC ⟨L, hLC⟩ ⟨p, ht hPC hp⟩).sep_mem ht hC.satisfiesComprehension hPC
    have hup {a F : ZFSet.{0}} (hf : ZFSet.IsFunc a belowP F) : ZFSet.IsFunc a P F :=
      ⟨fun z hz => by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.sep_subset hb⟩, hf.2⟩
    have hle {a F i r : ZFSet.{0}} (hf : ZFSet.IsFunc a belowP F)
        (hir : ZFSet.pair i r ∈ F) : ZFSet.pair r p ∈ L :=
      (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hf.1 hir)).2).2
    have hbase : p ∈ belowP := ZFSet.mem_sep.mpr ⟨hp, hP.2.2.1 p hp⟩
    obtain ⟨F, hFC, hF, hdesc, hdF⟩ := hC'.exists_coded_descending_rec
      hA hAo hbelowP hLC hbase hdD (by
        intro a ha g hg hgf hgd
        have hao := hAo.mem ha
        obtain ⟨r, hrP, hrp, hrG⟩ := hclosed a (ht hA ha) hao
          (fun _ h => hAK (hAo.isTransitive.mem_trans h ha)) g hg (hup hgf) hgd p hp
          (fun _ _ h => hle hgf h)
        obtain ⟨s, hs, hsr, hsD⟩ := hdense a ha r hrP (hP.2.2.2.1 r hrP p hp p₀ hp₀ hrp hpp)
        have hsp := hP.2.2.2.1 s hs r hrP p hp hsr hrp
        refine ⟨s, ZFSet.mem_sep.mpr ⟨hs, hsp⟩, ⟨hsD, hsp⟩, fun i t hit => ?_⟩
        exact hP.2.2.2.1 s hs r hrP t (ZFSet.pair_mem_prod.mp ((hup hgf).1 hit)).2 hsr (hrG i t hit))
    obtain ⟨q, hq, hqp, hqF⟩ := hclosed A hA hAo hAK F hFC (hup hF) hdesc p hp (fun _ _ h => hle hF h)
    refine ⟨q, hq, hqp, fun n hn => ?_⟩
    obtain ⟨s, hs, _⟩ := hF.2 n hn
    obtain ⟨b, hb, hfor⟩ := (hdF n s hs).1
    exact ⟨b, hb, hfor.mono hP hq (hqF n s hs)⟩
  obtain ⟨q, hqG, hqgood⟩ := exists_mem_generic_of_dense_below hC hP hPC hLC hG hpG hGood hGoodDense
  let q' : C := ⟨q, ht hPC (hG.1 q hqG)⟩
  obtain ⟨F, hFC, hF, hiff⟩ := IsDef.exists_sep_prod hC hA hB
    (R := fun n b => force n b q) ((hfd.relabel ![1, 2, 0]).fix q')
  have hval {n b : ZFSet.{0}} (hn : n ∈ A) (hb : b ∈ B)
      (hfor : force n b q) : ZFSet.pair n b ∈ ZFSet.nameVal G τ := by
    have hnC := ht hA hn
    have hname := hC.checkName_mem hone (hr.pair_mem hnC (ht hB hb))
    simpa only [ZFSet.nameVal_checkName hG.2.1] using
      (truth_forcesMem hC hP hPC hLC hG hname hτ).mpr ⟨q, hqG, hfor⟩
  have he : ZFSet.nameVal G τ = F := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfun.1 hz)
      obtain ⟨b', hb', hf'⟩ := hqgood n hn
      have hh := (hfun.2 n hn).unique hz (hval hn hb' hf')
      exact (hiff n b).mpr ⟨hn, hb, hh.symm ▸ hf'⟩
    · intro hz
      obtain ⟨n, _, b, _, rfl⟩ := ZFSet.mem_prod.mp (hF hz)
      obtain ⟨hn, hb, hf'⟩ := (hiff n b).mp hz
      exact hval hn hb hf'
  exact he.symm ▸ hFC

end OMA.Mo271154.Ground

open scoped Cardinal

namespace ZFClass

universe v

theorem IsZFCModel.exists_injection_of_surjection {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {A B f : ZFSet.{v}} (hA : A ∈ C) (hB : B ∈ C) (hf : f ∈ C) (hfun : ZFSet.IsFunc A B f)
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

section Numerical

private noncomputable def hereditarilyFinite : ZFSet.{0} := ZFSet.vonNeumann Ordinal.omega0

private theorem countable_hereditarilyFinite : Countable hereditarilyFinite := by
  apply Cardinal.mk_le_aleph0_iff.mp
  rw [hereditarilyFinite, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann, Cardinal.preBeth_omega,
    Cardinal.lift_aleph0]

private theorem omega_subset_hf : ZFSet.omega.{0} ⊆ hereditarilyFinite := by
  rw [ZFSet.omega_eq_toZFSet_omega0]
  exact Ordinal.toZFSet_subset_vonNeumann _

private theorem pair_mem_hf {a b : ZFSet.{0}} (ha : a ∈ hereditarilyFinite)
    (hb : b ∈ hereditarilyFinite) : ZFSet.pair a b ∈ hereditarilyFinite := by
  simp only [hereditarilyFinite, ZFSet.mem_vonNeumann, ZFSet.pair, ZFSet.rank_pair,
    ZFSet.rank_singleton] at ha hb ⊢
  have h := Ordinal.isSuccLimit_omega0.isSuccPrelimit
  exact max_lt (h.succ_lt (h.succ_lt ha)) (h.succ_lt (max_lt (h.succ_lt ha) (h.succ_lt hb)))

private theorem product_subset_hf {a b : ZFSet.{0}} (ha : a ⊆ hereditarilyFinite)
    (hb : b ⊆ hereditarilyFinite) : a.prod b ⊆ hereditarilyFinite := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
  exact pair_mem_hf (ha hx) (hb hy)

private def AmbientInjection (a b g : ZFSet.{0}) : Prop :=
  ZFSet.IsFunc a b g ∧ ∀ x ∈ a, ∀ y ∈ a, ∀ z, ZFSet.pair x z ∈ g → ZFSet.pair y z ∈ g → x = y

private theorem ambient_injection (a b : ZFSet.{0}) (f : a ↪ b) :
    ∃ g, AmbientInjection a b g := by
  let G := fun x : a => ZFSet.pair x.val (f x).val
  let g := ZFSet.range G
  have hg (z : ZFSet.{0}) : z ∈ g ↔ ∃ x : a, G x = z := ZFSet.mem_range
  have hpair (x : a) (y : ZFSet.{0}) : ZFSet.pair x.val y ∈ g ↔ y = (f x).val := by
    constructor
    · intro hy
      obtain ⟨z, he⟩ := (hg _).mp hy
      obtain ⟨hz, hfz⟩ := ZFSet.pair_inj.mp he
      obtain rfl : z = x := Subtype.ext hz
      exact hfz.symm
    · rintro rfl
      exact (hg _).mpr ⟨x, rfl⟩
  refine ⟨g, ⟨fun z hz => ?_, fun x hx => ?_⟩, fun x hx y hy z h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := (hg _).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨x.property, (f x).property⟩
  · exact ⟨(f ⟨x, hx⟩).val, (hpair ⟨x, hx⟩ _).mpr rfl, fun _ hy => (hpair ⟨x, hx⟩ _).mp hy⟩
  · have he := ((hpair ⟨x, hx⟩ z).mp h1).symm.trans ((hpair ⟨y, hy⟩ z).mp h2)
    exact congrArg Subtype.val (f.injective (Subtype.ext he))

private theorem exists_numeric_sets :
    ∃ r F f : ZFSet.{0},
      r ⊆ ZFSet.omega.prod ZFSet.omega ∧
      (∃ h : ZFSet.omega ≃ ℚ,
        ∀ x y : ZFSet.omega, ZFSet.pair x.val y.val ∈ r ↔ h x < h y) ∧
      (∀ x, x ∈ F ↔ ∃ n ∈ ZFSet.omega, x ⊆ n) ∧
      AmbientInjection F ZFSet.omega f := by
  let W := ZFSet.omega.{0}
  have : Countable hereditarilyFinite := countable_hereditarilyFinite
  have hW : Countable W :=
    Function.Injective.countable
      (f := fun x : W => (⟨x.val, omega_subset_hf x.property⟩ : hereditarilyFinite))
      (fun _ _ h => Subtype.ext (congrArg (fun z : hereditarilyFinite => z.val) h))
  have hi : Infinite W := by
    let a (n : ℕ) : W := ⟨ZFSet.mk (PSet.ofNat n), by
      induction n with
      | zero => exact ZFSet.omega_zero
      | succ _ ih => exact ZFSet.omega_succ ih⟩
    refine Infinite.of_injective a (fun x y h => ?_)
    have he := congrArg (fun z : W => z.val.rank) h
    change (ZFSet.mk (PSet.ofNat x)).rank = (ZFSet.mk (PSet.ofNat y)).rank at he
    apply Nat.cast_injective (R := Ordinal.{0})
    simpa only [ZFSet.mk_ofNat_eq_toZFSet, Ordinal.rank_toZFSet] using he
  let : Denumerable W := Classical.choice (nonempty_denumerable W)
  let h : W ≃ ℚ := (Denumerable.eqv W).trans (Denumerable.eqv ℚ).symm
  let R (x y : ZFSet.{0}) := ∃ (hx : x ∈ W) (hy : y ∈ W), h ⟨x, hx⟩ < h ⟨y, hy⟩
  let r := ZFSet.pairSep R W W
  have hr : r ⊆ W.prod W := fun z hz => by
    obtain ⟨x, hx, y, hy, he, _⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.mem_prod.mpr ⟨x, hx, y, hy, he⟩
  have hRel (x y : W) : ZFSet.pair x.val y.val ∈ r ↔ h x < h y := by
    constructor
    · intro hz
      obtain ⟨u, _, v, _, he, hu, hv, hlt⟩ := ZFSet.mem_pairSep.mp hz
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact hlt
    · intro hlt
      exact ZFSet.mem_pairSep.mpr ⟨x.val, x.property, y.val, y.property, rfl, x.property, y.property, hlt⟩
  let F := W.powerset.sep (fun x => ∃ n ∈ W, x ⊆ n)
  have hF (x : ZFSet.{0}) : x ∈ F ↔ ∃ n ∈ W, x ⊆ n := by
    rw [ZFSet.mem_sep, ZFSet.mem_powerset]
    refine ⟨And.right, fun ⟨n, hn, hxn⟩ => ⟨?_, n, hn, hxn⟩⟩
    exact hxn.trans (ZFSet.isTransitive_omega n hn)
  have hFHF : F ⊆ hereditarilyFinite := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hF x).mp hx
    exact ZFSet.mem_vonNeumann_of_subset hxn (omega_subset_hf hn)
  have hFcount : Countable F :=
    Function.Injective.countable (f := fun x : F => (⟨x.val, hFHF x.property⟩ : hereditarilyFinite))
      (fun _ _ h => Subtype.ext (congrArg (fun z : hereditarilyFinite => z.val) h))
  obtain ⟨k⟩ := countable_iff_nonempty_embedding.mp hFcount
  obtain ⟨f, hf⟩ := ambient_injection F W (k.trans (Denumerable.eqv W).symm.toEmbedding)
  exact ⟨r, F, f, hr, ⟨h, hRel⟩, hF, hf⟩

/-- A fixed transitive collection of parameters supplies the dense order and
the countable family of finite prefixes in any transitive model that contains it. -/
theorem exists_countable_numerical_seed :
    ∃ (S : Set ZFSet.{0}) (r : ZFSet.{0}), S.Countable ∧ (∀ x ∈ S, ∀ y ∈ x, y ∈ S) ∧
      ∀ {N : Type} {D : N → N → Prop}, ∀ j : TransitiveRepresentation D,
        S ⊆ Set.range j.toSet → ∀ {w}, ModelsZFC D → IsOmega D w →
        (∃ r', j.toSet r' = r ∧ RelationOn D r' w w ∧
          IsStrictTotalOrder (Members D w) (OnMembers D w r') ∧
          (∀ x y, Relates D r' x y → ∃ z, Relates D r' x z ∧ Relates D r' z y) ∧
          ∃ x y, Relates D r' x y) ∧
        (∃ F, Injects D F w ∧ ∀ n c, D n w → SubsetOf D c n → D c F) := by
  classical
  obtain ⟨r, F, f, hr, ⟨e, he⟩, hF, hf⟩ := exists_numeric_sets
  let S : Set ZFSet.{0} := insert r (insert F (insert f hereditarilyFinite.toSet))
  have hFHF : F ⊆ hereditarilyFinite := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hF x).mp hx
    exact ZFSet.mem_vonNeumann_of_subset hxn (omega_subset_hf hn)
  have hfHF := hf.1.1.trans (product_subset_hf hFHF omega_subset_hf)
  have hrHF := hr.trans (product_subset_hf omega_subset_hf omega_subset_hf)
  have hHF (x : ZFSet.{0}) (hx : x ∈ hereditarilyFinite) : x ∈ S := by
    exact Or.inr (Or.inr (Or.inr hx))
  have hrc : r ∈ S := by simp [S]
  have hFc : F ∈ S := by simp [S]
  have hfc : f ∈ S := by simp [S]
  refine ⟨S, r, ?_, ?_, ?_⟩
  · have h : Set.Countable hereditarilyFinite.toSet :=
      Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.mk_le_aleph0_iff.mpr countable_hereditarilyFinite)
    exact ((h.insert f).insert F).insert r
  · intro x hx y hy
    simp only [S, Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hHF y (hrHF hy)
    · exact hHF y (hFHF hy)
    · exact hHF y (hfHF hy)
    · exact hHF y (ZFSet.isTransitive_vonNeumann _ x hx hy)
  · intro N D j hinclude w hZ hw
    have hw' := j.omega_eq hZ hw
    obtain ⟨r', hr'⟩ := hinclude hrc
    obtain ⟨F', hF'⟩ := hinclude hFc
    let i : Members D w ≃ ZFSet.omega :=
      Equiv.ofBijective (fun x => ⟨j.toSet x.val, hw' ▸ j.mem_iff.mpr x.property⟩) (by
        constructor
        · intro x y heq
          have hxy : j.toSet x.val = j.toSet y.val :=
            congrArg (fun z : ↥ZFSet.omega.{0} => z.val) heq
          exact Subtype.ext (j.injective hxy)
        · intro y
          have hy : y.val ∈ j.toSet w := by rw [hw']; exact y.property
          obtain ⟨x, hx⟩ := j.transitive hy
          have hxw : D x w := j.mem_iff.mp (by rw [hx]; exact hy)
          exact ⟨⟨x, hxw⟩, Subtype.ext hx⟩)
    let e' := i.trans e
    have hrel (x y : Members D w) : OnMembers D w r' x y ↔ e' x < e' y := by
      change Relates D r' x.val y.val ↔ e' x < e' y
      rw [j.relates_iff, hr']
      exact he (i x) (i y)
    have hron : RelationOn D r' w w := j.relationOn_iff.mpr (by rw [hr', hw']; exact hr)
    refine ⟨⟨r', hr', hron, ?_, ?_, ?_⟩, ⟨F', ?_, ?_⟩⟩
    · refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
      · intro x y hxy hyx
        rcases lt_trichotomy (e' x) (e' y) with h | h | h
        · exact (hxy ((hrel x y).mpr h)).elim
        · exact e'.injective h
        · exact (hyx ((hrel y x).mpr h)).elim
      · exact fun x hx => lt_irrefl _ ((hrel x x).mp hx)
      · exact fun x y z hxy hyz => (hrel x z).mpr (lt_trans ((hrel x y).mp hxy) ((hrel y z).mp hyz))
    · intro x y hxy
      obtain ⟨hx, hy⟩ := Internal.relates_mem hron hxy
      obtain ⟨z, hxz, hzy⟩ := exists_between ((hrel ⟨x, hx⟩ ⟨y, hy⟩).mp hxy)
      exact ⟨(e'.symm z).val, (hrel ⟨x, hx⟩ (e'.symm z)).mpr (by simpa using hxz),
        (hrel (e'.symm z) ⟨y, hy⟩).mpr (by simpa using hzy)⟩
    · exact ⟨(e'.symm 0).val, (e'.symm 1).val,
        (hrel (e'.symm 0) (e'.symm 1)).mpr (by simp)⟩
    · exact j.injects_iff.mpr ⟨f, hinclude hfc, by rw [hF', hw']; exact hf⟩
    · intro n c hn hc
      apply j.mem_iff.mp
      rw [hF']
      exact (hF (j.toSet c)).mpr ⟨j.toSet n, hw' ▸ j.mem_iff.mpr hn, j.subset_iff.mpr hc⟩

end Numerical

private theorem ambientClassZF : ZFClass.IsZFModel (Set.univ : ZFClass.{0}) := by
  refine ⟨?_, ?_, fun _ _ => trivial, fun _ _ _ => trivial, ?_⟩
  · intro x hx y hy
    trivial
  · refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> intros <;> trivial
  intro x _ ψ h
  let V : ZFClass.{0} := Set.univ
  let asV (z : ZFSet.{0}) : V := ⟨z, trivial⟩
  let f (z : x) : V := (h (asV z.val) z.property).exists.choose
  refine ⟨ZFSet.range (fun z : x => (f z).val), trivial, fun z => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨trivial, asV a.val, a.property, (h (asV a.val) a.property).exists.choose_spec⟩
  · rintro ⟨hz, a, ha, hp⟩
    have e : f ⟨a.val, ha⟩ = (⟨z, hz⟩ : V) :=
      (h a ha).unique (h a ha).exists.choose_spec hp
    exact ⟨⟨a.val, ha⟩, congrArg (fun z : V => z.val) e⟩

private theorem zfDef_square :
    ZFDef.{0} 2 (fun _ _ xs => (xs 1).val = (xs 0).val.prod (xs 0).val) := by
  refine (ZFDef.all ((ZFDef.of_mem 0 2).iff
    (ZFDef.ex (ZFDef.ex ((ZFDef.of_mem 1 3).and
      ((ZFDef.of_mem 0 3).and (zfDef_isPair.relabel ![1, 0, 2]))))))).congr fun C hC xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun e p => ?_, fun h => ?_⟩
  · rw [e, ZFSet.mem_prod]
    exact ⟨fun ⟨a, ha, b, hb, he⟩ => ⟨⟨a, hC.isTransitiveClass (xs 0).property ha⟩,
      ⟨b, hC.isTransitiveClass (xs 0).property hb⟩, ha, hb, he⟩,
      fun ⟨a, b, ha, hb, he⟩ => ⟨a.val, ha, b.val, hb, he⟩⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨a, b, ha, hb, e⟩ := (h ⟨p, hC.isTransitiveClass (xs 1).property hp⟩).mp hp
      exact ZFSet.mem_prod.mpr ⟨a.val, ha, b.val, hb, e⟩
    · intro hp
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
      let a' : C := ⟨a, hC.isTransitiveClass (xs 0).property ha⟩
      let b' : C := ⟨b, hC.isTransitiveClass (xs 0).property hb⟩
      exact (h ⟨_, hC.isRudimentaryClosed.pair_mem a'.property b'.property⟩).mpr
        ⟨a', b', ha, hb, rfl⟩

private theorem zfDef_infinite_square :
    ZFDef.{0} 1 (fun C _ xs => ZFSet.omega ⊆ (xs 0).val →
      ∃ g ∈ C, ZFSet.IsZFInjection ((xs 0).val.prod (xs 0).val) (xs 0).val g) := by
  have pre := ZFDef.ex ((zfDef_isOmega.relabel ![0]).and zfDef_sub)
  have post := ZFDef.ex (n := 1) (ZFDef.ex ((zfDef_square.relabel ![2, 1]).and
    (zfDef_isZFInjection.relabel ![1, 2, 0])))
  refine (pre.imp post).congr fun C hC xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine imp_congr ⟨fun h => ⟨⟨_, hC.isRudimentaryClosed.omega_mem⟩, rfl, h⟩,
    fun ⟨a, e, h⟩ => e ▸ h⟩ ?_
  exact ⟨fun ⟨g, hg, hi⟩ => ⟨⟨_, hC.isRudimentaryClosed.prod_mem (xs 0).property
    (xs 0).property⟩, ⟨g, hg⟩, rfl, hi⟩, fun ⟨a, g, e, hi⟩ => ⟨g.val, g.property, e ▸ hi⟩⟩

private theorem ambient_square (a : ZFSet.{0}) (ha : ZFSet.omega ⊆ a) :
    ∃ g, ZFSet.IsZFInjection (a.prod a) a g := by
  classical
  let w (n : ℕ) : ZFSet.omega.{0} :=
    ⟨(n : Ordinal.{0}).toZFSet, by
      rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 n⟩
  have : Infinite ↥ZFSet.omega.{0} := Infinite.of_injective w (fun _ _ e =>
    Nat.cast_injective (Ordinal.toZFSet_injective
      (congrArg (fun z : ZFSet.omega.{0} => z.val) e)))
  let f : ZFSet.omega ↪ a := ⟨fun n => ⟨n.val, ha n.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun z : a => z.val) e)⟩
  have : Infinite a := Infinite.of_injective f f.injective
  obtain ⟨g⟩ := (Cardinal.le_def (a × a) a).mp (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk a)])
  have h (p : a.prod a) : ∃ q : a × a, p.val = ZFSet.pair q.1.val q.2.val := by
    obtain ⟨x, hx, y, hy, e⟩ := ZFSet.mem_prod.mp p.property
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), e⟩
  let i : (a.prod a) ↪ a × a := ⟨fun p => (h p).choose, fun p q e => by
    change (h p).choose = (h q).choose at e
    exact Subtype.ext (((h p).choose_spec.trans (congrArg (fun t : a × a =>
      ZFSet.pair t.1.val t.2.val) e)).trans (h q).choose_spec.symm)⟩
  exact ambient_injection (a.prod a) a (i.trans g)

private theorem TransitiveRepresentation.reflects_infinite_squares
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (f : GroundEmbedding E) (hZ : ModelsZFC E) :
    ∀ a ∈ Set.range j.toSet, ZFSet.omega ⊆ a →
      ∃ g ∈ Set.range j.toSet, ZFSet.IsZFInjection (a.prod a) a g := by
  let := interpretation E
  let V : ZFClass.{0} := Set.univ
  let := membershipStructure (fun a b : V => a.val ∈ b.val)
  let i : V ≃[setLanguage] ZFSet.{0} :=
    { toEquiv := Equiv.Set.univ _
      map_fun' := fun {_} g _ => nomatch g
      map_rel' := fun {_} r _ => by cases r; rfl }
  obtain ⟨φ, hφ⟩ := zfDef_infinite_square
  let α := φ.toFormula
  rintro _ ⟨a, rfl⟩ ha
  let v : Empty ⊕ Fin 1 → M := Sum.elim Empty.elim (fun _ => a)
  let u : Empty ⊕ Fin 1 → V := Sum.elim Empty.elim (fun _ => ⟨f a, trivial⟩)
  have huv : i ∘ u = f ∘ v := by
    funext x
    rcases x with x | _
    · exact x.elim
    · rfl
  have hV : φ.Realize Empty.elim (fun _ => (⟨f a, trivial⟩ : V)) := by
    apply (hφ V ambientClassZF _).mp
    intro ha
    obtain ⟨g, hg⟩ := ambient_square (f a) ha
    exact ⟨g, trivial, hg⟩
  have hu : α.Realize u := by
    change φ.toFormula.Realize u
    rw [Language.BoundedFormula.realize_toFormula]
    convert hV using 1
    all_goals first | exact funext Empty.elim | exact funext (fun _ => rfl)
  have hv := (f.map_formula α v).mp
    (huv ▸ (Language.StrongHomClass.realize_formula i α).mpr hu)
  have hC := j.paperLibModel_iff.mpr hZ
  refine (hφ (Set.range j.toSet) hC.isZFModel (fun _ => j.classEquiv a)).mpr ?_ ha
  have hr := (j.realize_class φ.toFormula v).mp hv
  rw [Language.BoundedFormula.realize_toFormula] at hr
  convert hr using 1
  all_goals first | exact funext Empty.elim | exact funext (fun _ => rfl)

/-- Every countable transitive collection of sets is contained in the transitive
representation of a countable model of the target's ZFC axioms. -/
theorem exists_countable_transitive_zfc_containing (s : Set ZFSet.{0}) (hs : s.Countable)
    (htr : ∀ x ∈ s, ∀ y ∈ x, y ∈ s) :
    ∃ (M : Type) (E : M → M → Prop), Countable M ∧ ModelsZFC E ∧
      ∃ j : TransitiveRepresentation E, s ⊆ Set.range j.toSet ∧
        ∀ b ∈ Set.range j.toSet, ZFSet.omega ⊆ b →
          ∃ g ∈ Set.range j.toSet, ZFSet.IsZFInjection (b.prod b) b g := by
  classical
  have hInf : Infinite ZFSet.{0} :=
    Infinite.of_injective (fun n : ℕ => Ordinal.toZFSet (n : Ordinal.{0}))
      (Ordinal.toZFSet_injective.comp Nat.cast_injective)
  obtain ⟨S, hsub, hcard⟩ := setLanguage.exists_elementarySubstructure_card_eq
    (insert ∅ s) (Cardinal.aleph0 : Cardinal.{1}) le_rfl
    (by simpa using Cardinal.le_aleph0_iff_set_countable.mpr (hs.insert ∅))
    (by simpa using countable_setLanguage)
    (by simp)
  have hS : Countable S := Cardinal.mk_le_aleph0_iff.mp (by simpa using hcard.le)
  let M := Shrink.{0} S
  let e : M ≃ S := (equivShrink.{0, 1} S).symm
  have hM : Nonempty M := ⟨e.symm ⟨∅, hsub (Set.mem_insert _ _)⟩⟩
  let E (a b : M) := (e a).val ∈ (e b).val
  let := membershipStructure E
  let i : M ≃[setLanguage] S := {
    toEquiv := e
    map_fun' := fun {_} g => nomatch g
    map_rel' := fun {_} r _ => by cases r; rfl }
  let f : GroundEmbedding E :=
    S.subtype.comp ⟨i, fun _ φ _ => Language.StrongHomClass.realize_formula i φ⟩
  have hZ := modelsZFC_of_elementary f
  have hw : WellFounded E := InvImage.wf (fun a : M => (e a).val) ZFSet.mem_wf
  let c := collapse hw
  have hc : Function.Injective c := collapse_injective hw hZ
  let j : TransitiveRepresentation E := {
    toSet := c
    injective := hc
    mem_iff := fun {x y} => (mem_collapse hw y (c x)).trans
      ⟨fun ⟨b, hb, he⟩ => hc he ▸ hb, fun h => ⟨x, h, rfl⟩⟩
    transitive := fun {a z} hz => by
      obtain ⟨b, _, hb⟩ := (mem_collapse hw a z).mp hz
      exact ⟨b, hb⟩ }
  let toM (z : s) : M := e.symm ⟨z.val, hsub (Set.mem_insert_of_mem _ z.property)⟩
  have hFix (x : ZFSet.{0}) : ∀ hx : x ∈ s, c (toM ⟨x, hx⟩) = x := by
    refine ZFSet.inductionOn x (fun y ih hy => ?_)
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨b, hb, hb'⟩ := (mem_collapse hw (toM ⟨y, hy⟩) z).mp hz
      have hyb : (e b).val ∈ y := by simpa [E, toM] using hb
      have hbs : (e b).val ∈ s := htr y hy _ hyb
      have he : toM ⟨(e b).val, hbs⟩ = b := by
        change e.symm ⟨(e b).val, _⟩ = b
        simp
      have hbFix := ih _ hyb hbs
      rw [he] at hbFix
      exact (hbFix.symm.trans hb') ▸ hyb
    · intro hz
      have hzs := htr y hy z hz
      have he : E (toM ⟨z, hzs⟩) (toM ⟨y, hy⟩) := by simpa [E, toM] using hz
      exact (mem_collapse hw (toM ⟨y, hy⟩) z).mpr ⟨toM ⟨z, hzs⟩, he, ih z hz hzs⟩
  exact ⟨M, E, e.injective.countable, hZ, j, fun z hz => ⟨toM ⟨z, hz⟩, hFix z hz⟩, j.reflects_infinite_squares f hZ⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

theorem TransitiveRepresentation.omega_subset_of_nextCardinal {M : Type} {E : M → M → Prop}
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

theorem isGenericFilter_restrict_of_projection {C : ZFClass.{v}} (hC : C.IsZFModel)
    {P L Q K one : ZFSet.{v}} (hPC : P ∈ C) (hLC : L ∈ C)
    (hQ : ZFSet.IsZFForcingPoset Q K one) (hQP : Q ⊆ P)
    (hK : ∀ a ∈ Q, ∀ b ∈ Q, ZFSet.pair a b ∈ K ↔ ZFSet.pair a b ∈ L)
    (proj : ∀ p ∈ P, ∃ r ∈ Q, ZFSet.pair p r ∈ L ∧
      (∀ a ∈ Q, ZFSet.pair p a ∈ L → ZFSet.pair r a ∈ K) ∧
      ∀ a ∈ Q, ZFSet.pair a r ∈ K → ∃ q ∈ P, ZFSet.pair q p ∈ L ∧ ZFSet.pair q a ∈ L)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G) :
    C.IsGenericFilter Q K one (G ∩ Q.toSet) := by
  refine ⟨fun _ h => h.2, ⟨hG.2.1, hQ.1⟩, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact ⟨hG.2.2.1 a ha.1 b (hQP hb) ((hK a ha.2 b hb).mp hab), hb⟩
  · intro a ha b hb
    obtain ⟨p, hp, hpa, hpb⟩ := hG.2.2.2.1 a ha.1 b hb.1
    obtain ⟨r, hr, hpr, hbelow, _⟩ := proj p (hG.1 p hp)
    exact ⟨r, ⟨hG.2.2.1 p hp r (hQP hr) hpr, hr⟩, hbelow a ha.2 hpa, hbelow b hb.2 hpb⟩
  · intro D hDC hDQ hDense
    let R (p : ZFSet.{v}) := ∃ a ∈ D, ZFSet.pair p a ∈ L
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

theorem genericExtension_restrict_subset {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {P L Q K one : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hQC : Q ∈ C) (hone : one ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G)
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

theorem exists_forcesInModel_of_value (hF : ZFDef.{v} n (fun W _ xs => F W (Subtype.val ∘ xs)))
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G) (τ : Fin n → C)
    (h : F (C.genericExtension G) (ZFSet.nameVal G ∘ Subtype.val ∘ τ)) :
    ∃ p ∈ G, C.ForcesInModel P L one p F (Subtype.val ∘ τ) := by
  obtain ⟨φ, hφ⟩ := hF
  have hr := (hφ _ (isZFModel_genericExtension hC hP hPC hLC hone hG)
    (fun i => ⟨_, ⟨(τ i).val, (τ i).property, rfl⟩⟩ : Fin n → C.genericExtension G)).mp h
  obtain ⟨p, hpG, hp⟩ := (forces_iff_realize_genericExtension hC hP hPC hLC hone hG φ τ).mp hr
  exact ⟨p, hpG, (forcesInModel_spec hC hc hP hPC hLC hone hφ (hG.1 p hpG) τ).mpr hp⟩

theorem isDef_forcesInModel (hF : ZFDef.{v} n (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 1) (fun xs => (xs 0).val ∈ P ∧
      C.ForcesInModel P L one (xs 0).val F (fun i => (xs i.succ).val)) := by
  obtain ⟨φ, hφ⟩ := hF
  let f : Fin (n + 4) → Fin (3 + (n + 1)) :=
    Fin.cases (Fin.natAdd 3 0) (Fin.cases (Fin.castAdd (n + 1) 0)
      (Fin.cases (Fin.castAdd (n + 1) 1) (Fin.cases (Fin.castAdd (n + 1) 2)
        (fun i => Fin.natAdd 3 i.succ))))
  let cs : Fin 3 → C := ![⟨P, hPC⟩, ⟨L, hLC⟩, ⟨one, hone⟩]
  have hd := (((zfDef_forces n φ).toIsDef hC).relabel f).fixLeft cs
  refine IsDef.congr (fun xs => ?_) ((IsDef.of_mem_const 0 ⟨P, hPC⟩).and hd)
  have hf₀ : Fin.addCases cs xs (f 0) = xs 0 := by simp [f]
  have hf₁ : Fin.addCases cs xs (f 1) = (⟨P, hPC⟩ : C) := by
    rw [show f 1 = Fin.castAdd (n + 1) (0 : Fin 3) from rfl, Fin.addCases_left]; rfl
  have hf₂ : Fin.addCases cs xs (f 2) = (⟨L, hLC⟩ : C) := by
    rw [show f 2 = Fin.castAdd (n + 1) (1 : Fin 3) from rfl, Fin.addCases_left]; rfl
  have hf₃ : Fin.addCases cs xs (f 3) = (⟨one, hone⟩ : C) := by
    rw [show f 3 = Fin.castAdd (n + 1) (2 : Fin 3) from rfl, Fin.addCases_left]; rfl
  have htail : (fun i : Fin n => Fin.addCases cs xs (f i.succ.succ.succ.succ)) =
      fun i => xs i.succ := by
    funext i
    rw [show f i.succ.succ.succ.succ = Fin.natAdd 3 i.succ from rfl, Fin.addCases_right]
  simp only [Function.comp_apply, hf₀, hf₁, hf₂, hf₃, htail]
  exact and_congr_right fun hp => forcesInModel_spec hC hc hP hPC hLC hone hφ hp (fun i => xs i.succ)

end ForcesInModel

/-- Semantic forcing for a predicate of finitely many name values. -/
def ForcesIn (C : ZFClass.{v}) (P L one p : ZFSet.{v}) {n : ℕ}
    (F : (Fin n → ZFSet.{v}) → Prop) (τ : Fin n → ZFSet.{v}) : Prop :=
  ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G → p ∈ G → F (ZFSet.nameVal G ∘ τ)

section ForcesIn

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : (Fin n → ZFSet.{v}) → Prop}

include hC hc hP hPC hLC hone

theorem exists_forcesIn_of_value (hF : ZFDef.{v} n (fun _ _ xs => F (Subtype.val ∘ xs)))
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G) (τ : Fin n → C)
    (h : F (ZFSet.nameVal G ∘ Subtype.val ∘ τ)) :
    ∃ p ∈ G, C.ForcesIn P L one p F (Subtype.val ∘ τ) :=
  exists_forcesInModel_of_value hC hc hP hPC hLC hone hF hG τ h

theorem isDef_forcesIn (hF : ZFDef.{v} n (fun _ _ xs => F (Subtype.val ∘ xs))) :
    IsDef C (n + 1) (fun xs => (xs 0).val ∈ P ∧
      C.ForcesIn P L one (xs 0).val F (fun i => (xs i.succ).val)) :=
  isDef_forcesInModel hC hc hP hPC hLC hone (F := fun _ => F) hF

end ForcesIn

end ZFClass

namespace ZFClass

universe v

private def valueMem (xs : Fin 2 → ZFSet.{v}) : Prop := xs 0 ∈ xs 1
private def valueLe (xs : Fin 3 → ZFSet.{v}) : Prop := (ZFSet.pair (xs 0) (xs 1)) ∈ xs 2

/-- A two-step forcing whose second coordinates range over a set of names. -/
structure TwoStepPresentation (C : ZFClass.{v}) (P L one A Q K R S : ZFSet.{v}) : Prop where
  carrier_subset : R ⊆ P.prod A
  order_subset : S ⊆ R.prod R
  mem_iff (p σ : ZFSet.{v}) :
    (ZFSet.pair p σ) ∈ R ↔ p ∈ P ∧ σ ∈ A ∧ C.ForcesIn P L one p valueMem ![σ, Q]
  le_iff (p σ q τ : ZFSet.{v}) :
    (ZFSet.pair (ZFSet.pair p σ) (ZFSet.pair q τ)) ∈ S ↔
      (ZFSet.pair p σ) ∈ R ∧ (ZFSet.pair q τ) ∈ R ∧ (ZFSet.pair p q) ∈ L ∧
        C.ForcesIn P L one p valueLe ![σ, τ, K]

variable {C : ZFClass.{v}} {P L one A Q K R S : ZFSet.{v}}

private theorem isDef_forcesIn_mem (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hQ : Q ∈ C) :
    IsDef C 2 (fun xs => (xs 0).val ∈ P ∧ C.ForcesIn P L one (xs 0).val valueMem ![(xs 1).val, Q]) :=
  (((isDef_forcesIn hC hc hP hPC hLC hone (F := valueMem) (ZFDef.of_mem 0 1)).relabel
    ![1, 2, 0]).fix ⟨Q, hQ⟩).congr fun xs => by
    have he : (![(xs 1).val, Q] : Fin 2 → ZFSet.{v}) =
        (fun i => (Matrix.vecCons ⟨Q, hQ⟩ xs (![1, 2, 0] i.succ)).val) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    rfl

theorem exists_twoStepPresentation (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) :
    ∃ R ∈ C, ∃ S ∈ C, TwoStepPresentation C P L one A Q K R S := by
  let Admit (p σ : ZFSet.{v}) := p ∈ P ∧ C.ForcesIn P L one p valueMem ![σ, Q]
  have hdA : IsDef C 2 (fun xs => Admit (xs 0).val (xs 1).val) :=
    isDef_forcesIn_mem hC hc hP hPC hLC hone hQ
  obtain ⟨R, hRC, hsub, hR⟩ := IsDef.exists_sep_prod hC hPC hA hdA
  let Below (p σ τ : ZFSet.{v}) :=
    p ∈ P ∧ C.ForcesIn P L one p valueLe ![σ, τ, K]
  have hdB : IsDef C 3 (fun xs => Below (xs 0).val (xs 1).val (xs 2).val) :=
    (((isDef_forcesIn hC hc hP hPC hLC hone (F := valueLe) zfDef_pairMem).relabel
      ![1, 2, 3, 0]).fix ⟨K, hK⟩).congr fun xs => by
      have he : (![(xs 1).val, (xs 2).val, K] : Fin 3 → ZFSet.{v}) =
          (fun i => (Matrix.vecCons ⟨K, hK⟩ xs (![1, 2, 3, 0] i.succ)).val) := by
        funext i
        fin_cases i <;> rfl
      dsimp only [Below]
      rw [he]
      rfl
  let Rel (c d : ZFSet.{v}) := ∃ p σ q τ : C,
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
  (hP : ZFSet.IsZFForcingPoset P L one) {top : ZFSet.{v}}
  (htop : top ∈ A)
  (hQ : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G top))

include h htop hQ in
theorem mem_top {p : ZFSet.{v}} (hp : p ∈ P) : (ZFSet.pair p top) ∈ R :=
  (h.mem_iff p top).mpr ⟨hp, htop, fun G hG _ => (hQ G hG).1⟩

include h hQ in
theorem strengthen {p q σ : ZFSet.{v}} (hp : p ∈ P)
    (hpq : (ZFSet.pair p q) ∈ L) (hs : (ZFSet.pair q σ) ∈ R) :
    (ZFSet.pair p σ) ∈ R ∧ (ZFSet.pair (ZFSet.pair p σ) (ZFSet.pair q σ)) ∈ S := by
  obtain ⟨hq, hσ, hmem⟩ := (h.mem_iff q σ).mp hs
  have hmem' : C.ForcesIn P L one p valueMem ![σ, Q] :=
    fun G hG hpG => hmem G hG (hG.2.2.1 p hpG q hq hpq)
  have hpσ := (h.mem_iff p σ).mpr ⟨hp, hσ, hmem'⟩
  exact ⟨hpσ, (h.le_iff p σ q σ).mpr
    ⟨hpσ, hs, hpq, fun G hG hpG => (hQ G hG).2.2.1 _ (hmem' G hG hpG)⟩⟩

include h hP htop hQ in
theorem isZFForcingPoset : ZFSet.IsZFForcingPoset R S (ZFSet.pair one top) := by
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
def firstFilter (J : Set ZFSet.{v}) : Set ZFSet.{v} := {p | ∃ σ, (ZFSet.pair p σ) ∈ J}

include h htop hQ in
theorem firstFilter_generic (hC : C.IsZFModel) (hA : A ∈ C) (hR : R ∈ C)
    {J : Set ZFSet.{v}} (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) :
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
theorem pairTop_mem_generic {J : Set ZFSet.{v}}
    (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) {p : ZFSet.{v}} (hp : p ∈ firstFilter J) :
    (ZFSet.pair p top) ∈ J := by
  obtain ⟨σ, hpσ⟩ := hp
  have hpR := hJ.1 _ hpσ
  obtain ⟨hpP, _, hpMem⟩ := (h.mem_iff p σ).mp hpR
  have hptop := h.mem_top htop hQ hpP
  exact hJ.2.2.1 _ hpσ _ hptop <| (h.le_iff p σ p top).mpr ⟨hpR, hptop, hP.2.2.1 p hpP,
    fun G hG hpG => (hQ G hG).2.2.2.2 _ (hpMem G hG hpG)⟩

/-- The upward closure of the evaluated second coordinates. -/
def secondFilter (Q K : ZFSet.{v}) (J : Set ZFSet.{v}) : Set ZFSet.{v} :=
  {x | x ∈ ZFSet.nameVal (firstFilter J) Q ∧
    ∃ p σ, (ZFSet.pair p σ) ∈ J ∧ (ZFSet.pair (ZFSet.nameVal (firstFilter J) σ) x) ∈ ZFSet.nameVal (firstFilter J) K}

private def valueDense (xs : Fin 3 → ZFSet.{v}) : Prop :=
  xs 0 ⊆ xs 1 ∧ ∀ q ∈ xs 1, ∃ d ∈ xs 0, (ZFSet.pair d q) ∈ xs 2

private theorem zfDef_valueDense :
    ZFDef.{v} 3 (fun _ _ xs => valueDense (Subtype.val ∘ xs)) := by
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

private def valueWitness (xs : Fin 5 → ZFSet.{v}) : Prop :=
  xs 0 ∈ xs 1 ∧ xs 0 ∈ xs 2 ∧ (ZFSet.pair (xs 0) (xs 3)) ∈ xs 4

private theorem zfDef_valueWitness :
    ZFDef.{v} 5 (fun _ _ xs => valueWitness (Subtype.val ∘ xs)) :=
  ((ZFDef.of_mem 0 1).and ((ZFDef.of_mem 0 2).and (zfDef_pairMem.relabel ![0, 3, 4]))).congr
    fun _ _ _ => by simp [valueWitness]

include h hP htop hQ in
theorem secondFilter_generic (hC : C.IsZFModel) (hc : C.Countable)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQC : Q ∈ C) (hKC : K ∈ C) (hR : R ∈ C) (hS : S ∈ C)
    (hcover : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
      ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    {J : Set ZFSet.{v}} (hJ : C.IsGenericFilter R S (ZFSet.pair one top) J) :
    (C.genericExtension (firstFilter J)).IsGenericFilter
      (ZFSet.nameVal (firstFilter J) Q) (ZFSet.nameVal (firstFilter J) K)
      (ZFSet.nameVal (firstFilter J) top) (secondFilter Q K J) := by
  let G := firstFilter J
  let val := ZFSet.nameVal G
  have hG := h.firstFilter_generic htop hQ hC hA hR hJ
  have hposet := hQ G hG
  have hmem {p σ : ZFSet.{v}} (hp : (ZFSet.pair p σ) ∈ J) : val σ ∈ val Q :=
    ((h.mem_iff p σ).mp (hJ.1 _ hp)).2.2 G hG ⟨σ, hp⟩
  have hle {p σ q τ : ZFSet.{v}} (hp : (ZFSet.pair p σ) ∈ J)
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
    let Hit (c : ZFSet.{v}) := ∃ q τ : C, c = (ZFSet.pair q.val τ.val) ∧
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

theorem genericExtensions_subset_of_code {W : ZFClass.{v}} (hC : C.IsZFModel)
    (hW : W.IsZFCModel) (hCW : C ⊆ W) (hP : P ∈ C) (hone : one ∈ C)
    (hQ : Q ∈ C) (hK : K ∈ C) {j : ZFSet.{v}} (hj : j ∈ W)
    {J : Set ZFSet.{v}} (hcode : ∀ c, c ∈ j ↔ c ∈ J)
    (hG : C.IsGenericFilter P L one (firstFilter J)) :
    C.genericExtension (firstFilter J) ⊆ W ∧
      (C.genericExtension (firstFilter J)).genericExtension (secondFilter Q K J) ⊆ W := by
  let hZ := hW.isZFModel
  let ht := hZ.isTransitiveClass
  let G := firstFilter J
  let g := P.sep (fun p => ∃ σ : W, (ZFSet.pair p σ.val) ∈ j)
  have hg : g ∈ W := (IsDef.congr (fun _ => by simp) <|
    IsDef.ex (isDef_pairMem_const hZ ⟨j, hj⟩ 1 0)).sep_mem ht hZ.satisfiesComprehension (hCW hP)
  have hgcode (p : ZFSet.{v}) : p ∈ g ↔ p ∈ G := by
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
  let Reads (x : ZFSet.{v}) := ∃ y σ p : W, (ZFSet.pair p.val σ.val) ∈ j ∧
    y.val = ZFSet.nameVal G σ.val ∧ (ZFSet.pair y.val x) ∈ Kval
  let k := Qval.sep Reads
  have hdReads : IsDef W 1 (fun xs => Reads (xs 0).val) := by
    exact IsDef.congr (fun _ => by simp [Reads]) <|
      IsDef.ex (IsDef.ex (IsDef.ex ((isDef_pairMem_const hZ ⟨j, hj⟩ 0 1).and
        ((hdVal.relabel ![1, 2]).and (isDef_pairMem_const hZ ⟨Kval, hKV⟩ 2 3)))))
  have hk : k ∈ W := hdReads.sep_mem ht hZ.satisfiesComprehension hQV
  have hkcode (x : ZFSet.{v}) : x ∈ k ↔ x ∈ secondFilter Q K J := by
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

private def selectedName {n : ℕ} (C : ZFClass.{v}) (P L one A : ZFSet.{v})
    (cs : Fin n → ZFSet.{v}) (F : ZFClass.{v} → (Fin (n + 1) → ZFSet.{v}) → Prop) :
    ZFSet.{v} :=
  (A.prod P).sep fun z => ∃ σ p, z = ZFSet.pair σ p ∧
    ZFSet.IsZFForcingPoset P L one ∧ C.ForcesInModel P L one p F (Matrix.vecCons σ cs)

/-- Form a name for the values in a set of candidate names that satisfy a formula. -/
theorem exists_name_of_definable_values_in_model {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {P L one A : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C)
    {n : ℕ} (cs : Fin n → C) {F : ZFClass.{v} → (Fin (n + 1) → ZFSet.{v}) → Prop}
    (hF : ZFDef.{v} (n + 1) (fun W _ xs => F W (Subtype.val ∘ xs))) :
    ∃ τ ∈ C, τ = selectedName C P L one A (Subtype.val ∘ cs) F ∧
      ∀ {G : Set ZFSet.{v}}, C.IsGenericFilter P L one G → ∀ x,
        x ∈ ZFSet.nameVal G τ ↔ ∃ σ ∈ A, ZFSet.nameVal G σ = x ∧
          F (C.genericExtension G) (Matrix.vecCons x (ZFSet.nameVal G ∘ Subtype.val ∘ cs)) := by
  let Args (σ : ZFSet.{v}) := Matrix.vecCons σ (Subtype.val ∘ cs)
  let Pred (σ p : ZFSet.{v}) := p ∈ P ∧ C.ForcesInModel P L one p F (Args σ)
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
  have heval (σ : ZFSet.{v}) : ZFSet.nameVal G ∘ Args σ =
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
theorem exists_name_of_definable_values {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {P L one A : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C)
    {n : ℕ} (cs : Fin n → C) {F : (Fin (n + 1) → ZFSet.{v}) → Prop}
    (hF : ZFDef.{v} (n + 1) (fun _ _ xs => F (Subtype.val ∘ xs))) :
    ∃ τ ∈ C, τ = selectedName C P L one A (Subtype.val ∘ cs) (fun _ => F) ∧
      ∀ {G : Set ZFSet.{v}}, C.IsGenericFilter P L one G → ∀ x,
        x ∈ ZFSet.nameVal G τ ↔ ∃ σ ∈ A, ZFSet.nameVal G σ = x ∧
          F (Matrix.vecCons x (ZFSet.nameVal G ∘ Subtype.val ∘ cs)) :=
  exists_name_of_definable_values_in_model hC hc hP hPC hLC hone hA cs (F := fun _ => F) hF

end ZFClass

namespace ZFClass

universe v

theorem IsZFModel.restrict_injection {C : ZFClass.{v}} (hC : C.IsZFModel)
    {A B X f : ZFSet.{v}} (hX : X ∈ C) (hB : B ∈ C) (hf : f ∈ C)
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

theorem bounded_subset_of_nextCardinal (hZ : ModelsZFC E) {B K H : M}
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

private def valueCommon (xs : Fin 5 → ZFSet.{v}) : Prop :=
  xs 0 ∈ xs 1 ∧ (ZFSet.pair (xs 0) (xs 2)) ∈ xs 4 ∧ (ZFSet.pair (xs 0) (xs 3)) ∈ xs 4

private theorem zfDef_valueCommon :
    ZFDef.{v} 5 (fun _ _ xs => valueCommon (Subtype.val ∘ xs)) :=
  ((ZFDef.of_mem 0 1).and ((zfDef_pairMem.relabel ![0, 2, 4]).and
    (zfDef_pairMem.relabel ![0, 3, 4]))).congr fun _ _ _ => by simp [valueCommon]

variable {C : ZFClass.{v}} {P L one A Q K R S : ZFSet.{v}}
  (h : TwoStepPresentation C P L one A Q K R S)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/TwoStep/ChainCondition.lean#L95
include h in
theorem compatible_of_value_compatible (hC : C.IsZFModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G)
    (hcover : ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    {p q σ τ : ZFSet.{v}} (hp : (ZFSet.pair p σ) ∈ R) (hq : (ZFSet.pair q τ) ∈ R)
    (hpG : p ∈ G) (hqG : q ∈ G)
    {x : ZFSet.{v}} (hx : x ∈ ZFSet.nameVal G Q)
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
  have hcomp (a : ZFSet.{v}) (ha : a ∈ G) (hra : (ZFSet.pair r a) ∈ L) : (ZFSet.pair b a) ∈ L :=
    hP.2.2.2.1 b hbP r (hG.1 r hr) a (hG.1 a ha) hbr hra
  exact ⟨(ZFSet.pair b υ), hbR, (h.le_iff b υ p σ).mpr
    ⟨hbR, hp, hcomp p hpG hrp, fun I hI hbI => (hbV I hI hbI).2.1⟩,
    (h.le_iff b υ q τ).mpr ⟨hbR, hq, hcomp q hqG hrq, fun I hI hbI => (hbV I hI hbI).2.2⟩⟩

include h in
theorem exists_countable_active_antichain (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C) (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter P L one G) {top U : ZFSet.{v}}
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
  let Active (c : ZFSet.{v}) := ∃ σ p : W, p.val ∈ g ∧ c = (ZFSet.pair p.val σ.val)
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
  let Reads (c x : ZFSet.{v}) := ∃ σ p : W, c = (ZFSet.pair p.val σ.val) ∧ x = val σ.val
  have hdReads : IsDef W 2 (fun xs => Reads (xs 0).val (xs 1).val) :=
    IsDef.congr (fun _ => by simp [Reads, val]) <| IsDef.ex (IsDef.ex
      (((zfDef_isPair.toIsDef hZ).relabel ![0, 1, 2]).and (hdVal.relabel ![1, 3])))
  let V := (val Q).sep (fun x => ∃ c ∈ T, Reads c x)
  have hdV : IsDef W 1 (fun xs => ∃ c ∈ T, Reads c (xs 0).val) :=
    IsDef.ex_mem ht ⟨T, hT⟩ hdReads
  have hV : V ∈ W := hdV.sep_mem ht hZ.satisfiesComprehension hQV
  have hreadUnique {c x y : ZFSet.{v}} (hx : Reads c x) (hy : Reads c y) : x = y := by
    obtain ⟨σ, p, e, hσ⟩ := hx
    obtain ⟨τ, q, e', hτ⟩ := hy
    exact hσ.trans ((congrArg val (ZFSet.pair_injective (e.symm.trans e')).2).trans hτ.symm)
  have hreadCompat {c d x y z : ZFSet.{v}} (hcT : c ∈ T) (hdT' : d ∈ T)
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

theorem TransitiveRepresentation.bijection_of_nextCardinal_bounds {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {K H B : M}
    (hH : NextCardinal E K H) (hmin : ¬ Injects E B K) (hmax : Injects E B H) :
    ∃ f, Internal.CodedBijection (E := E) f H B := by
  let hC := j.paperLibModel_iff.mpr hZ
  obtain ⟨θ, hθ, e, he, heBij⟩ := hC.exists_ord_bijection (S := j.toSet B) ⟨B, rfl⟩
  have hord := ZFSet.isOrdinal_toZFSet θ
  have hsub : j.toSet H ⊆ θ.toZFSet := by
    rcases (j.ordinal_iff.mpr hH.1).mem_trichotomous hord with hl | heq | hl
    · exact fun _ hx => hord.isTransitive.mem_trans hx hl
    · exact heq ▸ le_rfl
    · obtain ⟨a, ha⟩ := j.transitive hl
      have haH : E a H := j.mem_iff.mp (ha.symm ▸ hl)
      obtain ⟨i, hi, hii⟩ := hC.exists_injection_of_surjection hθ ⟨B, rfl⟩ he heBij.1 heBij.2.2
      have hii' : ZFSet.IsZFInjection (j.toSet B) (j.toSet a) i := ha.symm ▸ hii
      exact (hmin (Internal.injects_trans hZ (j.injects_iff.mpr ⟨i, hi, hii'⟩) (hH.2.2 a haH))).elim
  obtain ⟨u, hu, huu⟩ := hC.isZFModel.restrict_injection ⟨H, rfl⟩ ⟨B, rfl⟩ he hsub heBij.isZFInjection
  exact Internal.coded_cantor_bernstein hZ (j.injects_iff.mpr ⟨u, hu, huu⟩) hmax

open Internal in
private theorem TransitiveRepresentation.internal_omegaTwo_example
    {M : Type} {E : M → M → Prop} (ρ : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w w₁ w₂ reals r : M} (hw : IsOmega E w)
    (hw₂ : NextCardinal E w₁ w₂) (hpow : PowerSetOf E reals w)
    (hReals : Injects E reals w₂)
    (hr : RelationOn E r w w) (hlin : IsStrictTotalOrder (Members E w) (OnMembers E w r))
    (hdense : ∀ x y, Relates E r x y → ∃ z, Relates E r x z ∧ Relates E r z y)
    (hpair : ∃ x y, Relates E r x y)
    (hprod : ∀ d, (∀ v, E v d ↔ ∃ x y, E x w ∧ E y w ∧ OrderedPairOf E v x y) → Injects E d w)
    (hfinite : ∃ F, Injects E F w ∧ ∀ n c, E n w → SubsetOf E c n → E c F)
    (hspecial : ∀ c, (∀ s, E s c → InternalNode (E := E) w r s) → Injects E c w₁ →
      ∃ g, FunctionFrom E g c w ∧ ∀ s u n, E s c → E u c →
        ModelEndExt (E := E) r s u → s ≠ u → Relates E g s n → Relates E g u n → False) :
    ¬ Injects E reals w₁ ∧ ∃ p, RelationOn E p w₂ w₂ ∧
      IsPartialOrder (Members E w₂) (OnMembers E w₂ p) ∧
      (∀ a, E a w₂ → HasSeparableExtension E w p a) ∧
      ¬ HasSeparableExtension E w p w₂ := by
  obtain ⟨t, ht⟩ := exists_internalNodes hZ w r
  obtain ⟨j, i, k₀, k₁, k₂, hj, _, hi, hk₀, hk₁, hk₂, h₀₁, h₁₂, hn₀₁, hn₁₂⟩ := internal_three hZ hw
  obtain ⟨b, hb⟩ := exists_product hZ t j
  obtain ⟨tags, htags, htagTotal⟩ := internal_tags hZ hw hprod
  have hCode : Injects E b reals := product_injects_into_reals hZ hpow hj
    (fun s hs => ((ht s).mp hs).1) htags htagTotal hb
  have hns := internalNode_not_special ρ hZ hw hr hlin hdense hpair ht
  have hLarge : ¬ Injects E b w₁ := by
    intro hSmall
    have htSmall := injects_trans hZ (nodes_inject_into_product hZ hk₀ hb) hSmall
    exact hns (hspecial t (fun s => (ht s).mp) htSmall)
  obtain ⟨f, hf⟩ := ρ.bijection_of_nextCardinal_bounds hZ hw₂ hLarge
    (injects_trans hZ hCode hReals)
  have hlabels : Injects E w₂ reals := injects_trans hZ ⟨f, hf.1, hf.2.1⟩ hCode
  obtain ⟨p, hp, hpartial, htree, hgraph⟩ :=
    exists_block_order hZ hlin hi (fun s hs => ((ht s).mp hs).1) hf hb
  refine ⟨fun h => hLarge (injects_trans hZ hCode h), p, hp, hpartial, ?_,
    internal_block_order_no_extension hZ hw hns hf hb
      hk₀ hk₁ hk₂ h₀₁ h₁₂ hn₀₁ hn₁₂ hgraph⟩
  obtain ⟨F, hF, hFinite⟩ := hfinite
  intro a ha
  have hsub := hw₂.1.1 a ha
  have horder : IsPartialOrder (Members E a) (OnMembers E a p) := by
    let up (x : Members E a) : Members E w₂ := ⟨x.val, hsub x.val x.property⟩
    exact { refl := fun x => hpartial.refl (up x)
            trans := fun x y z hxy hyz => hpartial.trans (up x) (up y) (up z) hxy hyz
            antisymm := fun x y hxy hyx => Subtype.ext (congrArg (fun z : Members E w₂ => z.val)
              (hpartial.antisymm (up x) (up y) hxy hyx)) }
  have htree' (x y z : Members E a) (hx : OnMembers E a p x z) (hy : OnMembers E a p y z) :
      OnMembers E a p x y ∨ OnMembers E a p y x :=
    htree ⟨x.val, hsub x.val x.property⟩ ⟨y.val, hsub y.val y.property⟩
      ⟨z.val, hsub z.val z.property⟩ hx hy
  obtain ⟨colors, hcolor, hspecial'⟩ := internal_block_order_small_special hZ hf hb hsub
    (hw₂.2.2 a ha) hj htags htagTotal
    (fun c hc => hspecial c (fun s hs => (ht s).mp (hc s hs))) hgraph
  obtain ⟨g, hg, hginj, hgmono⟩ := internal_labeling_of_specialization hZ hpow horder htree'
    (injects_of_subset hZ hsub hlabels) hcolor hspecial' htags htagTotal
  exact internal_separable_extension_of_powerset_labeling hZ hw hpow hg hginj hgmono hF hFinite

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

theorem TransitiveRepresentation.omegaOne_regular {M : Type} {E : M → M → Prop}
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
theorem exists_generic_unbounded_hits {C : ZFClass.{v}} (hC : C.IsZFCModel) (hc : C.Countable)
    {P L one K f : ZFSet.{v}} (hP : ZFSet.IsZFForcingPoset P L one)
    (hPC : P ∈ C) (hLC : L ∈ C) (hccc : C.HasCodedCCC P L)
    (hKC : K ∈ C) (hK : K.IsOrdinal)
    (hnext : ∀ a ∈ K, ∃ b ∈ K, a ∈ b)
    (hregular : ∀ B, C.IsModelCountable B → B ⊆ K → ∃ a ∈ K, ∀ b ∈ B, b = a ∨ b ∈ a)
    (hfC : f ∈ C) (hf : ZFSet.IsFunc K P f) :
    ∃ G : Set ZFSet.{v}, C.IsGenericFilter P L one G ∧
      ∀ a ∈ K, ∃ b ∈ K, a ∈ b ∧ ∃ q ∈ G, (ZFSet.pair b q) ∈ f := by
  classical
  by_contra! hnone
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  let Compat (p q : ZFSet.{v}) := ∃ r ∈ P, (ZFSet.pair r p) ∈ L ∧ (ZFSet.pair r q) ∈ L
  let Block (p a : ZFSet.{v}) := ∀ b q : C, b.val ∈ K → a ∈ b.val → (ZFSet.pair b.val q.val) ∈ f → ¬ Compat p q.val
  have hdCompat : IsDef C 2 (fun xs => Compat (xs 0).val (xs 1).val) := isDef_common_extension hZ hPC hLC
  have hdBlock : IsDef C 2 (fun xs => Block (xs 0).val (xs 1).val) := by
    exact IsDef.congr (fun _ => by simp [Block]) <| IsDef.all (IsDef.all
      ((IsDef.of_mem_const 1 ⟨K, hKC⟩).imp ((IsDef.of_mem 3 1).imp
        ((isDef_pairMem_const hZ ⟨f, hfC⟩ 1 0).imp (hdCompat.relabel ![2, 0]).not))))
  have hblock_of_le {p r a : ZFSet.{v}} (hp : p ∈ P) (hr : r ∈ P) (hrp : (ZFSet.pair r p) ∈ L)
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
    let Skip (s : ZFSet.{v}) := ∃ b q : C, b.val ∈ K ∧ a ∈ b.val ∧ (ZFSet.pair b.val q.val) ∈ f ∧ (ZFSet.pair s q.val) ∈ L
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

private def CountableSubsetsBounded (C : ZFClass.{v}) (κ : ZFSet.{v}) : Prop :=
  ∀ B, C.IsModelCountable B → B ⊆ κ → ∃ a ∈ κ, ∀ b ∈ B, b = a ∨ b ∈ a

theorem hasCodedCCC {C : ZFClass.{v}} {P L one A Q K R S : ZFSet.{v}}
    (h : TwoStepPresentation C P L one A Q K R S)
    (hC : C.IsZFCModel) (hc : C.Countable)
    (hP : ZFSet.IsZFForcingPoset P L one) (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
    (hA : A ∈ C) (hQ : Q ∈ C) (hK : K ∈ C) (hccc : C.HasCodedCCC P L)
    {κ top : ZFSet.{v}} (hκC : κ ∈ C) (hκ : κ.IsOrdinal)
    (hnext : ∀ a ∈ κ, ∃ b ∈ κ, a ∈ b)
    (hsmall : ∀ a ∈ κ, C.IsModelCountable a)
    (hreg : CountableSubsetsBounded C κ)
    (hposet : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
      ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G top))
    (hcover : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
      ∀ x ∈ ZFSet.nameVal G Q, ∃ σ ∈ A, ZFSet.nameVal G σ = x)
    (hcccG : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
      (C.genericExtension G).HasCodedCCC (ZFSet.nameVal G Q) (ZFSet.nameVal G K))
    (hregG : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L one G →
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
  let Proj (a p : ZFSet.{v}) := ∃ σ c : C, (ZFSet.pair a c.val) ∈ j ∧ c.val = (ZFSet.pair p σ.val)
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
  let Read (b : ZFSet.{v}) := ∃ c ∈ T, (ZFSet.pair b c) ∈ j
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

theorem TransitiveRepresentation.omegaOne_countable_subsets_bounded_in_genericExtension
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

theorem TransitiveRepresentation.twoStep_hasCodedCCC {M : Type} {E : M → M → Prop}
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

theorem IsZFCModel.countable_image_of_isDef {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {X Y : ZFSet.{v}} (hX : C.IsModelCountable X) (hY : Y ∈ C)
    {f : ZFSet.{v} → ZFSet.{v}}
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

theorem IsZFModel.exists_checkName_image {C : ZFClass.{v}} (hC : C.IsZFModel)
    {X one : ZFSet.{v}} (hX : X ∈ C) (hone : one ∈ C) :
    ∃ Y ∈ C, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = ZFSet.checkName one x :=
  hC.exists_image_of_isDef hX (fun _ hx => hC.checkName_mem hone (hC.isTransitiveClass hX hx))
    (hC.checkName_mem_and_def hone).2

theorem IsZFModel.exists_pairName_image {C : ZFClass.{v}} (hC : C.IsZFModel)
    {X Y one : ZFSet.{v}} (hX : X ∈ C) (hY : Y ∈ C) (hone : one ∈ C) :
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
theorem IsZFModel.exists_name_of_relation {C : ZFClass.{v}} (hC : C.IsZFModel)
    {one R : ZFSet.{v}} (hone : one ∈ C) (hR : R ∈ C)
    (hpair : ∀ z ∈ R, ∃ x p, z = (ZFSet.pair x p)) :
    ∃ τ ∈ C, (∀ z, z ∈ τ ↔ ∃ x p, (ZFSet.pair x p) ∈ R ∧ z = (ZFSet.pair (ZFSet.checkName one x) p)) ∧
      (C.IsModelCountable R → C.IsZFCModel → C.IsModelCountable τ) := by
  let F (z t : ZFSet.{v}) := ∃ x p : C, z = (ZFSet.pair x.val p.val) ∧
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
  have huniq (z : ZFSet.{v}) (hz : z ∈ R) : ∃! t, F z t := by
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
  have hval (t : ZFSet.{v}) :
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

theorem TransitiveRepresentation.modelCountable_of_antichain_fibers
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
theorem TransitiveRepresentation.exists_countable_subset_names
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
  obtain ⟨R, hR, hsub, hanti, hread⟩ := exists_nice_subset_relation hC hP hPC hLC hone hX.1 hσ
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

@[simp] theorem nameVal_empty (G : Set ZFSet.{v}) : nameVal G ∅ = ∅ := by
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
structure TreeSpecializationNames (C : ZFClass.{0}) (P L one r A Q K : ZFSet.{0}) : Prop where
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

theorem TransitiveRepresentation.exists_treeSpecializationNames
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

noncomputable def TransitiveRepresentation.onMembersRelIso
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (a r : M) :
    OnMembers E a r ≃r (fun x y : j.toSet a => (ZFSet.pair x.val y.val) ∈ j.toSet r) := by
  let f (x : Members E a) : j.toSet a := ⟨j.toSet x.val, j.mem_iff.mpr x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (j.injective (congrArg Subtype.val he)), ?_⟩
    intro x
    obtain ⟨y, hy⟩ := j.transitive x.property
    exact ⟨⟨y, j.mem_iff.mp (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩
  exact ⟨Equiv.ofBijective f hf, j.relates_iff.symm⟩

theorem TreeSpecializationNames.poset {C : ZFClass.{0}} {P L one r A Q K : ZFSet.{0}}
    (h : TreeSpecializationNames C P L one r A Q K)
    (G : Set ZFSet.{0}) (hG : C.IsGenericFilter P L one G) :
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅) := by
  obtain ⟨_, _, _, _, _, _, hposet⟩ := h.eval G hG
  exact hposet

theorem TreeSpecializationNames.hasCodedCCC {C : ZFClass.{0}} {P L one r A Q K : ZFSet.{0}}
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
theorem TransitiveRepresentation.exists_treeSpecialization_twoStep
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

theorem TreeSpecializationNames.generic_specialization {C : ZFClass.{0}} {P L one r A Q K R S : ZFSet.{0}}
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

structure ForcingImage (P L Q K : ZFSet.{v}) (f : ZFSet.{v} → ZFSet.{v}) : Prop where
  mem_iff (y : ZFSet.{v}) : y ∈ Q ↔ ∃ p ∈ P, y = f p
  injective (p : ZFSet.{v}) : p ∈ P → ∀ q ∈ P, f p = f q → p = q
  order_subset : K ⊆ Q.prod Q
  le_iff (p : ZFSet.{v}) : p ∈ P → ∀ q ∈ P, (ZFSet.pair (f p) (f q)) ∈ K ↔ (ZFSet.pair p q) ∈ L

variable {C : ZFClass.{v}} {P L Q K one : ZFSet.{v}} {f : ZFSet.{v} → ZFSet.{v}}

theorem exists_forcingImage (hC : C.IsZFModel) (hP : P ∈ C) (hL : L ∈ C)
    (hmem : ∀ x ∈ P, f x ∈ C)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hinj : ∀ p ∈ P, ∀ q ∈ P, f p = f q → p = q) :
    ∃ Q ∈ C, ∃ K ∈ C, ForcingImage P L Q K f := by
  obtain ⟨Q, hQ, hQiff⟩ := hC.exists_image_of_isDef hP hmem hd
  let R (x y : ZFSet.{v}) := ∃ p q : C, p.val ∈ P ∧ q.val ∈ P ∧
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

theorem ForcingImage.map_mem (h : ForcingImage P L Q K f) {p : ZFSet.{v}} (hp : p ∈ P) :
    f p ∈ Q := (h.mem_iff _).mpr ⟨p, hp, rfl⟩

theorem ForcingImage.isZFForcingPoset (h : ForcingImage P L Q K f)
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

theorem IsZFModel.sep_preimage_mem (hC : C.IsZFModel) {U : ZFSet.{v}}
    (hP : P ∈ C) (hU : U ∈ C) (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val)) :
    (P.sep (fun p => f p ∈ U)) ∈ C := by
  have hd' : IsDef C 1 (fun xs => f (xs 0).val ∈ U) := by
    exact (IsDef.ex ((IsDef.of_mem_const 0 ⟨U, hU⟩).and (hd.relabel ![1, 0]))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ha => ⟨⟨_, hC.isTransitiveClass hU ha⟩, ha, rfl⟩,
        fun ⟨a, ha, he⟩ => he ▸ ha⟩
  exact hd'.sep_mem hC.isTransitiveClass hC.satisfiesComprehension hP

theorem ForcingImage.hasCodedCCC (h : ForcingImage P L Q K f) (hC : C.IsZFCModel) (hP : P ∈ C)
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

theorem ForcingImage.generic_preimage (h : ForcingImage P L Q K f) (hC : C.IsZFModel)
    (hP : ZFSet.IsZFForcingPoset P L one)
    (hd : IsDef C 2 (fun xs => (xs 1).val = f (xs 0).val))
    (hmem : ∀ p ∈ P, f p ∈ C)
    {G : Set ZFSet.{v}} (hG : C.IsGenericFilter Q K (f one) G) :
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

theorem zfDef_isInsert : ZFDef.{v} 3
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
noncomputable def appendCoordinate (a p σ : ZFSet.{v}) : ZFSet.{v} := by
  classical
  exact if σ = ∅ then p else insert (ZFSet.pair a σ) p

@[simp] theorem appendCoordinate_empty (a p : ZFSet.{v}) :
    appendCoordinate a p ∅ = p := by simp [appendCoordinate]

private theorem zfDef_appendCoordinate :
    ZFDef.{v} 4 (fun _ _ xs => (xs 3).val = appendCoordinate (xs 0).val (xs 1).val (xs 2).val) := by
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
noncomputable def flattenTwoStep (a c : ZFSet.{v}) : ZFSet.{v} := by
  classical
  exact if h : ∃ p σ, c = (ZFSet.pair p σ) then appendCoordinate a
    (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else ∅

@[simp] theorem flattenTwoStep_pair (a p σ : ZFSet.{v}) :
    flattenTwoStep a (ZFSet.pair p σ) = appendCoordinate a p σ := by
  classical
  let h : ∃ q τ, (ZFSet.pair p σ) = (ZFSet.pair q τ) := ⟨p, σ, rfl⟩
  rw [flattenTwoStep, dif_pos h]
  obtain ⟨hp, hσ⟩ := ZFSet.pair_injective (Classical.choose_spec (Classical.choose_spec h))
  exact congrArg₂ (appendCoordinate a) hp.symm hσ.symm

theorem zfDef_flattenTwoStep : ZFDef.{v} 3
    (fun _ _ xs => (xs 2).val = flattenTwoStep (xs 0).val (xs 1).val) := by
  have hdPair : ZFDef.{v} 3 (fun C _ xs => ∃ p σ : C, (xs 1).val = (ZFSet.pair p.val σ.val)) :=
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

theorem isDef_flattenTwoStep {C : ZFClass.{v}} (hC : C.IsZFModel) {a : ZFSet.{v}} (ha : a ∈ C) :
    IsDef C 2 (fun xs => (xs 1).val = flattenTwoStep a (xs 0).val) :=
  (zfDef_flattenTwoStep.toIsDef hC).fix ⟨a, ha⟩

theorem IsRudimentaryClosed.flattenTwoStep_mem {C : ZFClass.{v}} (hC : C.IsRudimentaryClosed)
    {a p σ : ZFSet.{v}} (ha : a ∈ C) (hp : p ∈ C) (hσ : σ ∈ C) :
    flattenTwoStep a (ZFSet.pair p σ) ∈ C := by
  classical
  rw [flattenTwoStep_pair, appendCoordinate]
  split
  · exact hp
  · exact hC.insert_mem (hC.pair_mem ha hσ) hp

theorem IsZFModel.flattenTwoStep_mem {C : ZFClass.{v}} (hC : C.IsZFModel)
    {a c : ZFSet.{v}} (ha : a ∈ C) (hc : c ∈ C) : flattenTwoStep a c ∈ C := by
  classical
  by_cases h : ∃ p σ, c = (ZFSet.pair p σ)
  · obtain ⟨p, σ, rfl⟩ := h
    exact hC.isRudimentaryClosed.flattenTwoStep_mem ha
      (pair_left_mem_of_isTransitive hC.isTransitiveClass hc)
      (pair_right_mem_of_isTransitive hC.isTransitiveClass hc)
  · simpa only [flattenTwoStep, dif_neg h] using hC.isRudimentaryClosed.empty_mem

private theorem appendCoordinate_inj {a p q σ τ : ZFSet.{v}}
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

variable {C : ZFClass.{v}} {P L A Q K R S : ZFSet.{v}}
  (h : TwoStepPresentation C P L ∅ A Q K R S)

include h in
theorem exists_flattened {a : ZFSet.{v}} (hC : C.IsZFModel)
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

variable {a U V : ZFSet.{v}} (hi : ForcingImage R S U V (flattenTwoStep a))
  (hP : ZFSet.IsZFForcingPoset P L ∅) (htop : (∅ : ZFSet.{v}) ∈ A)
  (hposet : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L ∅ G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅))

include h hi htop hposet in
theorem flattened_subset : P ⊆ U := by
  intro p hp
  simpa only [flattenTwoStep_pair, appendCoordinate_empty] using hi.map_mem (h.mem_top htop hposet hp)

include h hi htop hposet in
theorem flattened_le_iff {p q : ZFSet.{v}} (hp : p ∈ P) (hq : q ∈ P) :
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

theorem TreeSpecializationNames.generic_specialization_flattened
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
theorem IsZFCModel.exists_insert_injection {C : ZFClass.{v}} (hC : C.IsZFCModel)
    {F κ e z : ZFSet.{v}} (hF : F ∈ C) (hAdjoin : z ∈ C) (hκ : κ ∈ C) (he : e ∈ C) (hei : ZFSet.IsZFInjection F κ e)
    (hz : (∅ : ZFSet.{v}) ∈ κ) (hnext : ∀ a ∈ κ, insert a a ∈ κ) :
    ∃ k ∈ C, ZFSet.IsZFInjection (insert z F) κ k := by
  let hZ := hC.isZFModel
  let hr := hZ.isRudimentaryClosed
  let ht := hZ.isTransitiveClass
  let R (f y : ZFSet.{v}) := (f = z ∧ y = ∅) ∨
    (f ≠ z ∧ ∃ b : C, (ZFSet.pair f b.val) ∈ e ∧ y = insert b.val b.val)
  have hd : IsDef C 2 (fun xs => R (xs 0).val (xs 1).val) := by
    let he₀ := zfDef_isEmpty.toIsDef hZ
    let hdMarker := IsDef.of_const_eq (0 : Fin 2) (⟨z, hAdjoin⟩ : C)
    exact IsDef.congr (fun _ => by simp [R]) <|
      (hdMarker.and (he₀.relabel ![1])).or
        (hdMarker.not.and (IsDef.ex ((isDef_pairMem_const hZ ⟨e, he⟩ 1 0).and
          ((zfDef_isSucc.toIsDef hZ).relabel ![0, 2]))))
  have htot (f : ZFSet.{v}) (hf : f ∈ insert z F) : ∃ y ∈ κ, R f y := by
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

namespace ZFSet

universe v

theorem IsZFInjection.mono_right {A B D f : ZFSet.{v}}
    (h : IsZFInjection A B f) (hBD : B ⊆ D) : IsZFInjection A D f := by
  refine ⟨⟨fun z hz => ?_, h.1.2⟩, h.2⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (h.1.1 hz)
  exact pair_mem_prod.mpr ⟨ha, hBD hb⟩

end ZFSet

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

theorem TransitiveRepresentation.omegaOne_succ_mem {M : Type} {E : M → M → Prop}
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

namespace ZFClass

universe v

open scoped Cardinal

private theorem isDef_selectedName {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {n : ℕ} {F : ZFClass.{v} → (Fin (n + 1) → ZFSet.{v}) → Prop}
    (hF : ZFDef.{v} (n + 1) (fun W _ xs => F W (Subtype.val ∘ xs))) :
    IsDef C (n + 5) (fun xs => (xs 4).val = selectedName C (xs 1).val (xs 2).val
      (xs 3).val (xs 0).val (fun i => (xs i.succ.succ.succ.succ.succ).val) F) := by
  let f : Fin (n + 5) → Fin (n + 8) :=
    Fin.cases 0 (Fin.cases 4 (Fin.cases 5 (Fin.cases 6 (Fin.cases 1
      (fun i => i.succ.succ.succ.succ.succ.succ.succ.succ)))))
  let Q (z : ZFSet.{v}) (xs : Fin (n + 5) → C) := ∃ σ p : C,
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
  have hm (xs : Fin (n + 5) → C) (z : ZFSet.{v}) :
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

private theorem isDef_checkNameImage {C : ZFClass.{v}} (hC : C.IsZFModel)
    {one : ZFSet.{v}} (hone : one ∈ C) :
    IsDef C 2 (fun xs => ∀ y : C, y.val ∈ (xs 1).val ↔
      ∃ x ∈ (xs 0).val, y.val = ZFSet.checkName one x) := by
  refine (IsDef.all ((IsDef.of_mem 0 2).iff (IsDef.ex ((IsDef.of_mem 0 2).and
    ((hC.checkName_mem_and_def hone).2.relabel ![0, 1]))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact forall_congr' fun y => iff_congr Iff.rfl <|
    ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hC.isTransitiveClass (xs 0).property hx⟩, hx, he⟩,
      fun ⟨x, hx, he⟩ => ⟨x, hx, he⟩⟩

private theorem isDef_pairNameImage {C : ZFClass.{v}} (hC : C.IsZFModel)
    {one : ZFSet.{v}} (hone : one ∈ C) :
    IsDef C 3 (fun xs => ∀ z : C, z.val ∈ (xs 2).val ↔
      ∃ x ∈ (xs 0).val, ∃ y ∈ (xs 1).val, z.val = ZFSet.pairName one x y) := by
  refine (IsDef.all ((IsDef.of_mem 0 3).iff (IsDef.ex ((IsDef.of_mem 0 2).and
    (IsDef.ex ((IsDef.of_mem 0 4).and ((isDef_pairName hC hone).relabel ![1, 0, 2]))))))).congr fun xs => ?_
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact forall_congr' fun z => iff_congr Iff.rfl <|
    ⟨fun ⟨x, hx, y, hy, he⟩ => ⟨⟨x, hC.isTransitiveClass (xs 0).property hx⟩, hx,
      ⟨y, hC.isTransitiveClass (xs 1).property hy⟩, hy, he⟩,
      fun ⟨x, hx, y, hy, he⟩ => ⟨x, hx, y, hy, he⟩⟩

private theorem isDef_countableNameCandidates {C : ZFClass.{v}} (hC : C.IsZFModel) :
    IsDef C 3 (fun xs => ∀ τ : C, τ.val ∈ (xs 2).val ↔
      C.IsModelCountable τ.val ∧ τ.val ⊆ (xs 0).val.prod (xs 1).val) :=
  (IsDef.all ((IsDef.of_mem 0 3).iff ((hC.isDef_modelCountable.relabel ![0]).and
    ((zfDef_subset_prod.toIsDef hC).relabel ![0, 1, 2])))).congr fun _ => by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem isDef_finiteNameCandidates {C : ZFClass.{v}} (hC : C.IsZFModel)
    {one : ZFSet.{v}} (hone : one ∈ C) :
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

private theorem isDef_twoStepCarrier {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{v}} (hone : one ∈ C) :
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

private theorem isDef_twoStepOrder {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{v}} (hone : one ∈ C) :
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

theorem isDef_twoStepPresentation {C : ZFClass.{v}} (hC : C.IsZFModel) (hc : C.Countable)
    {one : ZFSet.{v}} (hone : one ∈ C) :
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
    have hsub {z : ZFSet.{v}} (hz : z ∈ (xs 5).val) : z ∈ (xs 0).val.prod (xs 2).val := by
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

private theorem isDef_forcingImage {C : ZFClass.{v}} (hC : C.IsZFModel) :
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
    let asSub (x : ZFSet.{v}) (hx : x ∈ (xs 1).val) : C := ⟨x, ht (xs 1).property hx⟩
    refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, ?_, hSub, ?_⟩
    · obtain ⟨p, hp, he⟩ := (hImage ⟨y, ht (xs 3).property hy⟩).mp hy
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hImage (map (asSub p hp))).mpr ⟨asSub p hp, hp, rfl⟩
    · intro p hp q hq e
      exact hInj (asSub p hp) (asSub q hq) (map (asSub p hp)) hp hq rfl e
    · intro p hp q hq
      exact hOrder (asSub p hp) (asSub q hq) (map (asSub p hp)) (map (asSub q hq)) hp hq rfl rfl

private theorem TwoStepPresentation.unique {C : ZFClass.{v}} {P L one A Q K R S R' S' : ZFSet.{v}}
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

private theorem ForcingImage.unique {P L U V U' V' : ZFSet.{v}} {f : ZFSet.{v} → ZFSet.{v}}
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

variable {C : ZFClass.{v}} {P L A Q K R S U V a : ZFSet.{v}}
  (hR : TwoStepPresentation C P L ∅ A Q K R S)
  (hi : ForcingImage R S U V (flattenTwoStep a))
  (htop : (∅ : ZFSet.{v}) ∈ A)
  (hposet : ∀ G : Set ZFSet.{v}, C.IsGenericFilter P L ∅ G →
    ZFSet.IsZFForcingPoset (ZFSet.nameVal G Q) (ZFSet.nameVal G K) (ZFSet.nameVal G ∅))

include hR hi htop hposet in
theorem flattened_le_base {p q σ : ZFSet.{v}} (hpσ : (ZFSet.pair p σ) ∈ R) (hq : q ∈ P)
    (hpq : (ZFSet.pair p q) ∈ L) : (ZFSet.pair (appendCoordinate a p σ) q) ∈ V := by
  have hq₀ := hR.mem_top htop hposet hq
  have hrel := (hR.le_iff p σ q ∅).mpr ⟨hpσ, hq₀, hpq, fun G hG hpG =>
    (hposet G hG).2.2.2.2 _ (((hR.mem_iff p σ).mp hpσ).2.2 G hG hpG)⟩
  simpa only [flattenTwoStep_pair, appendCoordinate_empty] using (hi.le_iff _ hpσ _ hq₀).mpr hrel

include hR hi hposet in
theorem flattened_strengthen {p q σ : ZFSet.{v}} (hq : q ∈ P)
    (hqp : (ZFSet.pair q p) ∈ L) (hpσ : (ZFSet.pair p σ) ∈ R) :
    appendCoordinate a q σ ∈ U ∧ (ZFSet.pair (appendCoordinate a q σ) (appendCoordinate a p σ)) ∈ V := by
  obtain ⟨hqσ, hle⟩ := hR.strengthen hposet hq hqp hpσ
  exact ⟨by simpa only [flattenTwoStep_pair] using hi.map_mem hqσ,
    by simpa only [flattenTwoStep_pair] using (hi.le_iff _ hqσ _ hpσ).mpr hle⟩

include hR hi htop hposet in
theorem flattened_amalgamate {v p q σ τ : ZFSet.{v}} (hv : v ∈ P)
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
  obtain ⟨R, hR, hsub, hanti, hread⟩ := exists_nice_subset_relation hC hs.poset hP hL hz hX hτ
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

private def BoundedPartialCondition (C : ZFClass.{0}) (H B p : ZFSet.{0}) : Prop :=
  (∃ b ∈ H, p ⊆ b.prod B) ∧ p ∈ C ∧
    ∀ x y z, ZFSet.pair x y ∈ p → ZFSet.pair x z ∈ p → y = z

private theorem BoundedPartialCondition.subset {C : ZFClass.{0}} {H B p : ZFSet.{0}}
    (hp : BoundedPartialCondition C H B p) (hH : H.IsTransitive) : p ⊆ H.prod B := by
  obtain ⟨b, hb, hpb⟩ := hp.1
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hpb hx)
  exact ZFSet.pair_mem_prod.mpr ⟨hH.mem_trans hu hb, hv⟩

private theorem exists_bounded_partial_forcing {C : ZFClass.{0}} (hC : C.IsZFModel)
    {H B : ZFSet.{0}} (hH : H ∈ C) (hB : B ∈ C) (hHo : H.IsOrdinal) (h0 : (∅ : ZFSet.{0}) ∈ H) :
    ∃ P ∈ C, ∃ L ∈ C, ZFSet.IsZFForcingPoset P L ∅ ∧
      (∀ p, p ∈ P ↔ BoundedPartialCondition C H B p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) := by
  let hr := hC.isRudimentaryClosed
  let ht := hC.isTransitiveClass
  let X := H.prod B
  let Y := X.powerset.sep (· ∈ C)
  let P := Y.sep (BoundedPartialCondition C H B)
  have hd : IsDef C 1 (fun xs => BoundedPartialCondition C H B (xs 0).val) := by
    let hdp := ((zfDef_subset_prod.toIsDef hC).relabel (n := 3) ![2, 1, 0]).fix ⟨B, hB⟩
    have hdb : IsDef C 1 (fun xs => ∃ b ∈ H, (xs 0).val ⊆ b.prod B) :=
      IsDef.ex_mem (P := fun b (xs : Fin 1 → C) => (xs 0).val ⊆ b.prod B) ht ⟨H, hH⟩ hdp
    exact (hdb.and (isDef_functional hC)).congr fun xs => by simp [BoundedPartialCondition, (xs 0).property]
  have hP : P ∈ C := hd.sep_mem ht hC.satisfiesComprehension (hC.satisfiesPowerset _ (hr.prod_mem hH hB))
  have hmem (p : ZFSet.{0}) : p ∈ P ↔ BoundedPartialCondition C H B p :=
    ⟨fun hp => (ZFSet.mem_sep.mp hp).2, fun hp => ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (hp.subset hHo.isTransitive), hp.2.1⟩, hp⟩⟩
  have h₀ : (∅ : ZFSet.{0}) ∈ P := (hmem _).mpr
    ⟨⟨∅, h0, ZFSet.empty_subset _⟩, hr.empty_mem, fun _ _ _ hp => (ZFSet.notMem_empty _ hp).elim⟩
  obtain ⟨L, hL, hposet, hLiff⟩ := hC.exists_reverse_subset_order hP h₀
  exact ⟨P, hP, L, hL, hposet, hmem, hLiff⟩

private theorem BoundedPartialCondition.extend {C : ZFClass.{0}} (hC : C.IsZFModel)
    {H B p x y : ZFSet.{0}} (hH : H ∈ C) (hB : B ∈ C) (hHo : H.IsOrdinal)
    (hsucc : ∀ a ∈ H, insert a a ∈ H) (hp : BoundedPartialCondition C H B p)
    (hx : x ∈ H) (hy : y ∈ B) (hfresh : ∀ b, ZFSet.pair x b ∉ p) :
    BoundedPartialCondition C H B (insert (ZFSet.pair x y) p) := by
  let ht := hC.isTransitiveClass
  let hr := hC.isRudimentaryClosed
  obtain ⟨a, ha, hpa⟩ := hp.1
  have bound : ∃ b ∈ H, x ∈ b ∧ a ⊆ b := by
    rcases (hHo.mem hx).mem_trichotomous (hHo.mem ha) with hl | he | hg
    · exact ⟨a, ha, hl, le_rfl⟩
    · exact ⟨insert x x, hsucc x hx, ZFSet.mem_insert _ _, fun u hu => ZFSet.mem_insert_of_mem _ (he.symm ▸ hu)⟩
    · exact ⟨insert x x, hsucc x hx, ZFSet.mem_insert _ _, fun u hu =>
        ZFSet.mem_insert_of_mem _ ((hHo.mem hx).isTransitive.mem_trans hu hg)⟩
  obtain ⟨b, hb, hxb, hab⟩ := bound
  refine ⟨⟨b, hb, ?_⟩, hr.insert_mem (hr.pair_mem (ht hH hx) (ht hB hy)) hp.2.1, ?_⟩
  · intro v hv
    rcases ZFSet.mem_insert_iff.mp hv with rfl | hv
    · exact ZFSet.pair_mem_prod.mpr ⟨hxb, hy⟩
    · obtain ⟨s, hs, t, ht, rfl⟩ := ZFSet.mem_prod.mp (hpa hv)
      exact ZFSet.pair_mem_prod.mpr ⟨hab hs, ht⟩
  · intro s t u hst hsu
    rcases ZFSet.mem_insert_iff.mp hst with hstI | hstP <;>
      rcases ZFSet.mem_insert_iff.mp hsu with hsuI | hsuP
    · exact (ZFSet.pair_injective (hstI.trans hsuI.symm)).2
    · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hstI
      exact (hfresh u hsuP).elim
    · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hsuI
      exact (hfresh t hstP).elim
    · exact hp.2.2 s t u hstP hsuP

private theorem BoundedPartialCondition.exists_fresh {C : ZFClass.{0}} {H B p : ZFSet.{0}}
    (hp : BoundedPartialCondition C H B p) : ∃ x ∈ H, ∀ b, ZFSet.pair x b ∉ p := by
  obtain ⟨a, ha, hpa⟩ := hp.1
  exact ⟨a, ha, fun b hab => ZFSet.mem_irrefl a (ZFSet.pair_mem_prod.mp (hpa hab)).1⟩

private theorem TransitiveRepresentation.bounded_partial_generic_surjection
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {A B P L g : ZFSet.{0}} (hA : A ∈ Set.range j.toSet) (hB : B ∈ Set.range j.toSet)
    (hAo : A.IsOrdinal) (hsucc : ∀ a ∈ A, insert a a ∈ A) (hne : ∃ b, b ∈ B)
    (hPC : P ∈ Set.range j.toSet)
    (hP : ∀ p, p ∈ P ↔ BoundedPartialCondition (Set.range j.toSet) A B p)
    (hL : ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p)
    {G : Set ZFSet.{0}} (hG : IsGenericFilter (Set.range j.toSet) P L ∅ G)
    (hg : ∀ p, p ∈ g ↔ p ∈ G) :
    ZFSet.IsFunc A B g.sUnion ∧ ∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ g.sUnion := by
  classical
  let C : ZFClass.{0} := Set.range j.toSet
  have hC := (j.paperLibModel_iff.mpr hZ).isZFModel
  let ht := hC.isTransitiveClass
  have hcon {p : ZFSet.{0}} (hp : p ∈ G) := (hP p).mp (hG.1 p hp)
  have hsub : g.sUnion ⊆ A.prod B := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := ZFSet.mem_sUnion.mp hz
    exact ((hcon ((hg p).mp hp)).subset hAo.isTransitive) hz
  have huniq {x y z : ZFSet.{0}} (hy : ZFSet.pair x y ∈ g.sUnion)
      (hz : ZFSet.pair x z ∈ g.sUnion) : y = z := by
    obtain ⟨p, hp, hy'⟩ := ZFSet.mem_sUnion.mp hy
    obtain ⟨q, hq, hz'⟩ := ZFSet.mem_sUnion.mp hz
    have hpG := (hg p).mp hp
    have hqG := (hg q).mp hq
    obtain ⟨r, hr, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
    exact (hcon hr).2.2 x y z
      ((hL r (hG.1 r hr) p (hG.1 p hpG)).mp hrp hy')
      ((hL r (hG.1 r hr) q (hG.1 q hqG)).mp hrq hz')
  refine ⟨⟨hsub, ?_⟩, ?_⟩
  · intro x hx
    let R (p : ZFSet.{0}) := ∃ y ∈ B, ZFSet.pair x y ∈ p
    have hd : IsDef C 1 (fun xs => R (xs 0).val) :=
      IsDef.ex_mem (P := fun y xs => ZFSet.pair x y ∈ (xs 0).val)
        ht ⟨B, hB⟩ ((zfDef_pairMem.toIsDef hC).fix ⟨x, ht hA hx⟩)
    let D := P.sep R
    have hD : D ∈ C := hd.sep_mem ht hC.satisfiesComprehension hPC
    have hdense (p : ZFSet.{0}) (hp : p ∈ P) : ∃ q ∈ D, ZFSet.pair q p ∈ L := by
      by_cases h : ∃ b, ZFSet.pair x b ∈ p
      · obtain ⟨b, hb⟩ := h
        have hbB := (ZFSet.pair_mem_prod.mp (((hP p).mp hp).subset hAo.isTransitive hb)).2
        exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, b, hbB, hb⟩, (hL p hp p hp).mpr le_rfl⟩
      · obtain ⟨b, hb⟩ := hne
        let q := insert (ZFSet.pair x b) p
        have hq := (hP q).mpr (BoundedPartialCondition.extend hC hA hB hAo hsucc
          ((hP p).mp hp) hx hb (not_exists.mp h))
        exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, b, hb, ZFSet.mem_insert _ _⟩,
          (hL q hq p hp).mpr (fun _ hz => ZFSet.mem_insert_of_mem _ hz)⟩
    obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hD ZFSet.sep_subset hdense
    obtain ⟨_, y, hy, hp⟩ := ZFSet.mem_sep.mp hpD
    have hxy := ZFSet.mem_sUnion.mpr ⟨p, (hg p).mpr hpG, hp⟩
    exact ⟨y, hxy, fun z hz => huniq hz hxy⟩
  · intro y hy
    let R (p : ZFSet.{0}) := ∃ x ∈ A, ZFSet.pair x y ∈ p
    have hd : IsDef C 1 (fun xs => R (xs 0).val) :=
      IsDef.ex_mem (P := fun x xs => ZFSet.pair x y ∈ (xs 0).val)
        ht ⟨A, hA⟩ (((zfDef_pairMem.toIsDef hC).relabel ![1, 0, 2]).fix ⟨y, ht hB hy⟩)
    let D := P.sep R
    have hD : D ∈ C := hd.sep_mem ht hC.satisfiesComprehension hPC
    have hdense (p : ZFSet.{0}) (hp : p ∈ P) : ∃ q ∈ D, ZFSet.pair q p ∈ L := by
      have hp' := (hP p).mp hp
      obtain ⟨x, hx, hfresh⟩ := hp'.exists_fresh
      let q := insert (ZFSet.pair x y) p
      have hq := (hP q).mpr (BoundedPartialCondition.extend hC hA hB hAo hsucc hp' hx hy hfresh)
      exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, x, hx, ZFSet.mem_insert _ _⟩,
        (hL q hq p hp).mpr (fun _ hz => ZFSet.mem_insert_of_mem _ hz)⟩
    obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hD ZFSet.sep_subset hdense
    obtain ⟨_, x, hx, hxy⟩ := ZFSet.mem_sep.mp hqD
    exact ⟨x, hx, ZFSet.mem_sUnion.mpr ⟨q, (hg q).mpr hqG, hxy⟩⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.bounded_choice_of_nextCardinal
    {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E) (hZ : ModelsZFC E)
    {κ θ : M} (hθ : NextCardinal E κ θ)
    (hκκ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f)
    {A : ZFSet.{0}} (hA : A ∈ Set.range j.toSet) (hAK : A ⊆ j.toSet κ)
    {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : IsDef (Set.range j.toSet) 2 (fun xs => R (xs 0).val (xs 1).val))
    (hTotal : ∀ i ∈ A, ∃ b ∈ j.toSet θ, R i b) :
    ∃ d ∈ j.toSet θ, ∀ i ∈ A, ∃ b ∈ j.toSet θ, R i b ∧ b ⊆ d := by
  let C : ZFClass.{0} := Set.range j.toSet
  let H := j.toSet θ
  let hC := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  let ht := hF.isTransitiveClass
  have hH : H ∈ C := ⟨θ, rfl⟩
  obtain ⟨f, hf, hfun, hread⟩ := hC.exists_isFunc_of_isDef_rel hA hH hR hTotal
  let U := H.sep (fun b => ∃ i ∈ A, ZFSet.pair i b ∈ f)
  have hU : U ∈ C :=
    (IsDef.ex_mem (P := fun i (xs : Fin 1 → C) => ZFSet.pair i (xs 0).val ∈ f)
      ht ⟨A, hA⟩ (isDef_pairMem_const hF ⟨f, hf⟩ 0 1)).sep_mem ht hF.satisfiesComprehension hH
  have hfu : ZFSet.IsFunc A U f := ⟨fun z hz => by
    obtain ⟨i, hi, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hfun.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨hi, ZFSet.mem_sep.mpr ⟨hb, i, hi, hz⟩⟩, hfun.2⟩
  obtain ⟨e, he, hei⟩ := hC.exists_injection_of_surjection hA hU hf hfu
    (fun b hb => (ZFSet.mem_sep.mp hb).2)
  obtain ⟨d, hd, hbound⟩ := j.bounded_of_injection hZ hθ hU ZFSet.sep_subset
    ⟨e, he, hei.mono_right hAK⟩ hκκ
  refine ⟨d, hd, fun i hi => ?_⟩
  obtain ⟨b, hb, _⟩ := hfu.2 i hi
  have hbU := (ZFSet.pair_mem_prod.mp (hfu.1 hb)).2
  have hdo := (j.ordinal_iff.mpr hθ.1).mem hd
  exact ⟨b, ZFSet.sep_subset hbU, hread i b hb,
    (hbound b hbU).elim (fun h => h.symm ▸ le_rfl) hdo.subset_of_mem⟩

private theorem TransitiveRepresentation.bounded_partial_hasCodedClosure {M : Type} {E : M → M → Prop}
    (j : TransitiveRepresentation E) (hZ : ModelsZFC E) {κ θ : M} (hθ : NextCardinal E κ θ)
    (hκκ : ∃ f ∈ Set.range j.toSet,
      ZFSet.IsZFInjection ((j.toSet κ).prod (j.toSet κ)) (j.toSet κ) f)
    {B P L : ZFSet.{0}} (hB : B ∈ Set.range j.toSet)
    (hP : ∀ p, p ∈ P ↔ BoundedPartialCondition (Set.range j.toSet) (j.toSet θ) B p)
    (hL : ∀ p ∈ P, ∀ q ∈ P, ZFSet.pair p q ∈ L ↔ q ⊆ p) :
    HasCodedClosure (Set.range j.toSet) (j.toSet κ) P L := by
  classical
  let C := Set.range j.toSet
  let hC := j.paperLibModel_iff.mpr hZ
  let hF := hC.isZFModel
  let ht := hF.isTransitiveClass
  let hr := hF.isRudimentaryClosed
  let H := j.toSet θ
  have hH : H ∈ C := ⟨θ, rfl⟩
  have hHo := j.ordinal_iff.mpr hθ.1
  intro a ha hao haK F hFC hf hfD p hp hpF
  have hpC := ((hP p).mp hp).2.1
  have hFP {i q : ZFSet.{0}} (hq : ZFSet.pair i q ∈ F) : q ∈ P :=
    (ZFSet.pair_mem_prod.mp (hf.1 hq)).2
  let Fits (i b : ZFSet.{0}) := ∃ q : C, ZFSet.pair i q.val ∈ F ∧ q.val ⊆ b.prod B
  have hFit : IsDef C 2 (fun xs => Fits (xs 0).val (xs 1).val) := by
    let hSub := ((zfDef_subset_prod.toIsDef hF).relabel (n := 3) ![1, 2, 0]).fix ⟨B, hB⟩
    exact (IsDef.ex ((isDef_pairMem_const hF ⟨F, hFC⟩ 1 0).and
      (hSub.relabel ![0, 2]))).congr (fun _ => Iff.rfl)
  obtain ⟨b, hb, hchoice⟩ := j.bounded_choice_of_nextCardinal hZ hθ hκκ ha haK hFit (by
    intro i hi
    obtain ⟨q, hq, _⟩ := hf.2 i hi
    have hq' := (hP q).mp (hFP hq)
    obtain ⟨b, hb, hsub⟩ := hq'.1
    exact ⟨b, hb, ⟨q, hq'.2.1⟩, hq, hsub⟩)
  obtain ⟨b₀, hb₀, hpSub⟩ := ((hP p).mp hp).1
  obtain ⟨d, hd, hbd, hpd⟩ : ∃ d ∈ H, b ⊆ d ∧ b₀ ⊆ d := by
    rcases (hHo.mem hb).mem_trichotomous (hHo.mem hb₀) with h | h | h
    · exact ⟨b₀, hb₀, fun _ hx => (hHo.mem hb₀).isTransitive.mem_trans hx h, le_rfl⟩
    · exact ⟨b, hb, le_rfl, h.symm ▸ le_rfl⟩
    · exact ⟨b, hb, le_rfl, fun _ hx => (hHo.mem hb).isTransitive.mem_trans hx h⟩
  have hSubProd {x y : ZFSet.{0}} (hh : x ⊆ y) : x.prod B ⊆ y.prod B := by
    intro z hz
    obtain ⟨i, hi, v, hv, rfl⟩ := ZFSet.mem_prod.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hh hi, hv⟩
  have hFPsub {i q : ZFSet.{0}} (hq : ZFSet.pair i q ∈ F) : q ⊆ d.prod B := by
    have hi := (ZFSet.pair_mem_prod.mp (hf.1 hq)).1
    obtain ⟨c, _, ⟨q', hq', hqSub⟩, hcb⟩ := hchoice i hi
    have heq := (hf.2 i hi).unique hq hq'
    exact heq.symm ▸ hqSub.trans (hSubProd (hcb.trans hbd))
  let R (z : ZFSet.{0}) := z ∈ p ∨ ∃ i q : C, ZFSet.pair i.val q.val ∈ F ∧ z ∈ q.val
  let r := (d.prod B).sep R
  have hR : IsDef C 1 (fun xs => R (xs 0).val) :=
    ((IsDef.of_mem_const 0 ⟨p, hpC⟩).or (IsDef.ex (IsDef.ex
      ((isDef_pairMem_const hF ⟨F, hFC⟩ 1 0).and (IsDef.of_mem 2 0))))).congr
        (fun _ => Iff.rfl)
  have hrC : r ∈ C := hR.sep_mem ht hF.satisfiesComprehension (hr.prod_mem (ht hH hd) hB)
  have hps : p ⊆ r := fun z hz => ZFSet.mem_sep.mpr ⟨hSubProd hpd (hpSub hz), .inl hz⟩
  have hFs (i q : ZFSet.{0}) (hq : ZFSet.pair i q ∈ F) : q ⊆ r := fun z hz =>
    ZFSet.mem_sep.mpr ⟨hFPsub hq hz, .inr ⟨⟨i, ht ha (ZFSet.pair_mem_prod.mp (hf.1 hq)).1⟩,
      ⟨q, ((hP q).mp (hFP hq)).2.1⟩, hq, hz⟩⟩
  have hrP : r ∈ P := (hP r).mpr ⟨⟨d, hd, ZFSet.sep_subset⟩, hrC, by
    have hchoose (z : ZFSet.{0}) (hz : z ∈ r) :
        ∃ q ∈ P, z ∈ q ∧ (q = p ∨ ∃ i ∈ a, ZFSet.pair i q ∈ F) := by
      rcases (ZFSet.mem_sep.mp hz).2 with h | ⟨i, q, hq, hz⟩
      · exact ⟨p, hp, h, .inl rfl⟩
      · exact ⟨q.val, hFP hq, hz, .inr ⟨i.val, (ZFSet.pair_mem_prod.mp (hf.1 hq)).1, hq⟩⟩
    intro x y z hy hz
    obtain ⟨q, hq, hy', hqi⟩ := hchoose _ hy
    obtain ⟨s, hs, hz', hsj⟩ := hchoose _ hz
    have hcomp : q ⊆ s ∨ s ⊆ q := by
      rcases hqi with he | ⟨i, hi, hqi⟩
      · subst q
        rcases hsj with he | ⟨j, hj, hsj⟩
        · exact .inl (he.symm ▸ le_rfl)
        · exact .inl ((hL s hs p hp).mp (hpF j s hsj))
      · rcases hsj with he | ⟨j, hj, hsj⟩
        · subst s
          exact .inr ((hL q hq p hp).mp (hpF i q hqi))
        · rcases (hao.mem hi).mem_trichotomous (hao.mem hj) with h | rfl | h
          · exact .inl ((hL s hs q hq).mp (hfD i j q s h hqi hsj))
          · exact .inl ((hf.2 i hi).unique hqi hsj ▸ le_rfl)
          · exact .inr ((hL q hq s hs).mp (hfD j i s q h hsj hqi))
    exact hcomp.elim (fun h => ((hP s).mp hs).2.2 x y z (h hy') hz')
      (fun h => ((hP q).mp hq).2.2 x y z hy' (h hz'))⟩
  exact ⟨r, hrP, (hL r hrP p hp).mpr hps, fun i q hq => (hL r hrP q (hFP hq)).mpr (hFs i q hq)⟩

end OMA.Mo271154.Ground

namespace ZFClass

private theorem old_subset_injection_of_no_new_functions {C W : ZFClass.{0}}
    (hC : C.IsZFCModel) (hW : W.IsZFCModel) (hCW : C ⊆ W)
    {A B X : ZFSet.{0}} (hA : A ∈ C) (hB : B ∈ C) (hX : X ∈ W) (hXB : X ⊆ B)
    (hsmall : ∃ e ∈ W, ZFSet.IsZFInjection X A e)
    (hseq : ∀ F ∈ W, ZFSet.IsFunc A B F → F ∈ C) :
    X ∈ C ∧ ∃ f ∈ C, ZFSet.IsZFInjection X A f := by
  let hZ := hC.isZFModel
  let ht := hZ.isTransitiveClass
  by_cases hempty : X = ∅
  · subst X
    exact ⟨hZ.isRudimentaryClosed.empty_mem, ∅, hZ.isRudimentaryClosed.empty_mem, ZFSet.isZFInjection_empty _⟩
  obtain ⟨x, hx, _⟩ := ZFSet.regularity X hempty
  obtain ⟨e, he, hef⟩ := hsmall
  obtain ⟨F, hF, hf, hsurj⟩ := hW.exists_reverse_surjection hX (hCW hA) he hx hef
  have hfB : ZFSet.IsFunc A B F := ⟨fun z hz => by
    obtain ⟨a, ha, x, hx, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hXB hx⟩, hf.2⟩
  have hfC := hseq F hF hfB
  have hd : IsDef C 1 (fun xs => ∃ a ∈ A, ZFSet.pair a (xs 0).val ∈ F) :=
    IsDef.ex_mem (P := fun a (xs : Fin 1 → C) => ZFSet.pair a (xs 0).val ∈ F)
      ht ⟨A, hA⟩ (isDef_pairMem_const hZ ⟨F, hfC⟩ 0 1)
  have hEq : X = B.sep (fun x => ∃ a ∈ A, ZFSet.pair a x ∈ F) := by
    ext x
    exact ⟨fun hx => ZFSet.mem_sep.mpr ⟨hXB hx, hsurj x hx⟩, fun hx => by
      obtain ⟨_, a, _, hax⟩ := ZFSet.mem_sep.mp hx
      exact (ZFSet.pair_mem_prod.mp (hf.1 hax)).2⟩
  have hXC : X ∈ C := hEq.symm ▸ hd.sep_mem ht hZ.satisfiesComprehension hB
  exact ⟨hXC, hC.exists_injection_of_surjection hA hXC hfC hf hsurj⟩

private theorem omega_subsets_of_no_new_functions {C W : ZFClass.{0}}
    (hC : C.IsZFModel) (hW : W.IsZFCModel)
    (hseq : ∀ F ∈ W, ZFSet.IsFunc ZFSet.omega ZFSet.omega F → F ∈ C)
    {u : ZFSet.{0}} (hu : u ∈ W) (huω : u ⊆ ZFSet.omega) : u ∈ C := by
  classical
  let hZ := hW.isZFModel
  let hr := hZ.isRudimentaryClosed
  let one : ZFSet.{0} := insert (∅ : ZFSet.{0}) (∅ : ZFSet.{0})
  let D (x y : ZFSet.{0}) := (x ∈ u ∧ y = ∅) ∨ (x ∉ u ∧ y = one)
  have hD : IsDef W 2 (fun xs => D (xs 0).val (xs 1).val) :=
    let d := IsDef.of_mem_const (0 : Fin 2) ⟨u, hu⟩
    (d.and (IsDef.of_const_eq 1 ⟨∅, hr.empty_mem⟩)).or
      (d.not.and (IsDef.of_const_eq 1 ⟨one, hr.succ_mem hr.empty_mem⟩))
  obtain ⟨F, hF, hf, hread⟩ := hW.exists_isFunc_of_isDef_rel hr.omega_mem hr.omega_mem hD (by
    intro x _
    by_cases h : x ∈ u
    · exact ⟨∅, ZFSet.omega_zero, .inl ⟨h, rfl⟩⟩
    · exact ⟨one, ZFSet.omega_succ ZFSet.omega_zero, .inr ⟨h, rfl⟩⟩)
  have hFC := hseq F hF hf
  have hne : (∅ : ZFSet.{0}) ≠ one := by
    intro h
    have hm : (∅ : ZFSet.{0}) ∈ one := ZFSet.mem_insert ∅ ∅
    exact ZFSet.notMem_empty ∅ (Eq.mpr (congrArg (fun x : ZFSet.{0} => (∅ : ZFSet.{0}) ∈ x) h) hm)
  have hEq : u = ZFSet.omega.sep (fun x => ZFSet.pair x ∅ ∈ F) := by
    ext x
    rw [ZFSet.mem_sep]
    constructor
    · intro hx
      obtain ⟨y, hy, _⟩ := hf.2 x (huω hx)
      have hy' := (hread _ _ hy).elim And.right (fun h => (h.1 hx).elim)
      exact ⟨huω hx, hy' ▸ hy⟩
    · rintro ⟨_, hx⟩
      exact (hread _ _ hx).elim And.left (fun h => (hne h.2).elim)
  exact hEq.symm ▸ (isDef_pairMem_fixedRight hC ⟨F, hFC⟩ ⟨∅, hC.isRudimentaryClosed.empty_mem⟩).sep_mem
    hC.isTransitiveClass hC.satisfiesComprehension hC.isRudimentaryClosed.omega_mem

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem TransitiveRepresentation.nextCardinal_of_no_new_functions {M N : Type}
    {E : M → M → Prop} {D : N → N → Prop} (j : TransitiveRepresentation E)
    (k : TransitiveRepresentation D) (hZ : ModelsZFC E) (hNZ : ModelsZFC D)
    (hCW : Set.range j.toSet ⊆ Set.range k.toSet)
    {a b : M} (hb : NextCardinal E a b) {a' b' : N} (ha' : k.toSet a' = j.toSet a)
    (hb' : k.toSet b' = j.toSet b)
    (hseq : ∀ F ∈ Set.range k.toSet, ZFSet.IsFunc (j.toSet a) (j.toSet b) F → F ∈ Set.range j.toSet) :
    NextCardinal D a' b' := by
  refine ⟨k.ordinal_iff.mp (hb'.symm ▸ j.ordinal_iff.mpr hb.1), ?_, ?_⟩
  · intro hi
    obtain ⟨g, hg, hgi⟩ := k.injects_iff.mp hi
    rw [ha', hb'] at hgi
    have hStay := (old_subset_injection_of_no_new_functions (j.paperLibModel_iff.mpr hZ)
      (k.paperLibModel_iff.mpr hNZ) hCW ⟨a, rfl⟩ ⟨b, rfl⟩ (hCW ⟨b, rfl⟩)
      le_rfl ⟨g, hg, hgi⟩ hseq).2
    exact hb.2.1 (j.injects_iff.mpr hStay)
  · intro x hx
    have hx' : k.toSet x ∈ j.toSet b := hb' ▸ k.mem_iff.mpr hx
    obtain ⟨z, hz⟩ := j.transitive hx'
    obtain ⟨g, hg, hgf⟩ := j.injects_iff.mp (hb.2.2 z (j.mem_iff.mp (hz.symm ▸ hx')))
    exact k.injects_iff.mpr ⟨g, hCW hg, hz ▸ ha'.symm ▸ hgf⟩

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

set_option maxHeartbeats 1000000 in
private theorem solution_proof : type_of% @OMA.S_mo_271154.main := by
  obtain ⟨S, _, hSc, hSt, hseed⟩ := exists_countable_numerical_seed
  obtain ⟨M, E, hc, hZ, j, hS₀, hSquares⟩ := exists_countable_transitive_zfc_containing S hSc hSt
  obtain ⟨w, hw⟩ := Internal.exists_omega hZ
  obtain ⟨κ, hκ⟩ := exists_nextCardinal hZ j.wellFounded w
  have hωC : ZFSet.omega ∈ Set.range j.toSet := j.omega_eq hZ hw ▸ ⟨w, rfl⟩
  have hπ := hSquares ZFSet.omega hωC le_rfl
  obtain ⟨⟨r, hrSeed, _, hlin, _, _⟩, _⟩ := hseed j hS₀ hZ hw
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
  have hκo := j.ordinal_iff.mpr hκ.1
  have hθo := j.ordinal_iff.mpr hθ.1
  have hκκ := hSquares _ hκC hωκ
  have hκθ : j.toSet κ ⊆ j.toSet θ := by
    rcases hκo.mem_trichotomous hθo with h | h | h
    · exact fun _ hx => hθo.isTransitive.mem_trans hx h
    · exact h ▸ le_rfl
    · exfalso
      exact hθ.2.1 (Internal.injects_of_subset hZ
        (j.subset_iff.mp (fun _ hx => hκo.isTransitive.mem_trans hx h)) (Internal.injects_refl hZ κ))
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
  let W := C.genericExtension G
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
  -- Collapse the continuum after the iteration. The collapse adds no sequences of
  -- length at most ω₁, so the old colorings still cover all small node families.
  obtain ⟨reals', hp'⟩ := hDZ.powerSet w'
  let C₁ : ZFClass.{0} := Set.range k.toSet
  let B := k.toSet reals'
  let K := k.toSet κ'
  let H := k.toSet θ'
  have hZ₁ : C₁.IsZFCModel := k.paperLibModel_iff.mpr hDZ
  let hR₁ := hZ₁.isZFModel.isRudimentaryClosed
  have hBC : B ∈ C₁ := ⟨reals', rfl⟩
  have hKC : K ∈ C₁ := ⟨κ', rfl⟩
  have hHC : H ∈ C₁ := ⟨θ', rfl⟩
  have hPow (x : ZFSet.{0}) : x ∈ B ↔ x ⊆ ZFSet.omega ∧ x ∈ C₁ := by
    change x ∈ k.toSet reals' ↔ _
    rw [k.powerSetOf_iff.mp hp', k.omega_eq hDZ hw', ZFSet.mem_sep, ZFSet.mem_powerset]
  have hBne : ∃ x, x ∈ B := ⟨∅, (hPow ∅).mpr ⟨ZFSet.empty_subset _, hR₁.empty_mem⟩⟩
  have hωH : ZFSet.omega ⊆ H := by
    change ZFSet.omega ⊆ k.toSet θ'
    rw [hθ']
    exact hωκ.trans hκθ
  have hωK : ZFSet.omega ⊆ K := by
    change ZFSet.omega ⊆ k.toSet κ'
    rwa [hκ']
  have hKK : ∃ f ∈ C₁, ZFSet.IsZFInjection (K.prod K) K f := by
    obtain ⟨e, he, hei⟩ := hκκ
    refine ⟨e, hsub he, ?_⟩
    change ZFSet.IsZFInjection ((k.toSet κ').prod (k.toSet κ')) (k.toSet κ') e
    rwa [hκ']
  have hπ₁ : ∃ e ∈ C₁, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega e :=
    ⟨π, hsub hπC, hπinj⟩
  have hHo := k.ordinal_iff.mpr nextθ.1
  have hsucc := fun b => k.omegaTwo_succ_mem hDZ hw' nextκ nextθ hπ₁ (b := b)
  obtain ⟨P₁, hP₁, L₁, hL₁, hposet₁, hp₁, hl₁⟩ :=
    exists_bounded_partial_forcing hZ₁.isZFModel hHC hBC hHo (hωH ZFSet.omega_zero)
  obtain ⟨J, _, hJ, N₂, D₂, _, hDZ₂, k₂, hk₂, hsub₂, g, hg⟩ :=
    exists_countable_generic_model k hNc hDZ hposet₁ hP₁ hL₁ hR₁.empty_mem hposet₁.1
  let C₂ : ZFClass.{0} := Set.range k₂.toSet
  have hZ₂ : C₂.IsZFCModel := k₂.paperLibModel_iff.mpr hDZ₂
  have hclose := k.bounded_partial_hasCodedClosure hDZ nextθ hKK hBC hp₁ hl₁
  have hseq (A X : ZFSet.{0}) (hA : A ∈ C₁) (hAo : A.IsOrdinal) (hAK : A ⊆ K)
      (hX : X ∈ C₁) (F : ZFSet.{0}) (hF : F ∈ C₂) (hf : ZFSet.IsFunc A X F) : F ∈ C₁ := by
    change F ∈ Set.range k₂.toSet at hF
    rw [hk₂] at hF
    obtain ⟨τ, hτ, rfl⟩ := mem_genericExtension_iff.mp hF
    exact k.nameVal_function_mem_of_closed hDZ hNc hposet₁ hP₁ hL₁ hR₁.empty_mem hX hτ hA hAo hAK hclose hJ hf
  have hNoReals {x : ZFSet.{0}} (hx : x ∈ C₂) (hω : x ⊆ ZFSet.omega) : x ∈ C₁ :=
    omega_subsets_of_no_new_functions hZ₁.isZFModel hZ₂
      (hseq _ _ hR₁.omega_mem ZFSet.isOrdinal_omega hωK hR₁.omega_mem) hx hω
  obtain ⟨w₂', hw₂'⟩ := Internal.exists_omega hDZ₂
  obtain ⟨κ₂, hκ₂⟩ := hsub₂ hKC
  obtain ⟨θ₂, hθ₂⟩ := hsub₂ hHC
  have hw₂k : k₂.toSet w₂' = k.toSet w' := (k₂.omega_eq hDZ₂ hw₂').trans (k.omega_eq hDZ hw').symm
  have nextκ₂ := k.nextCardinal_of_no_new_functions k₂ hDZ hDZ₂ hsub₂ nextκ hw₂k hκ₂ (by
    rw [k.omega_eq hDZ hw']
    exact hseq _ _ hR₁.omega_mem ZFSet.isOrdinal_omega hωK hKC)
  have nextθ₂ := k.nextCardinal_of_no_new_functions k₂ hDZ hDZ₂ hsub₂ nextθ hκ₂ hθ₂
    (hseq _ _ hKC (k.ordinal_iff.mpr nextκ.1) le_rfl hHC)
  obtain ⟨reals₂, hpow₂⟩ := hDZ₂.powerSet w₂'
  have hB₂ : k₂.toSet reals₂ = B := by
    rw [k₂.powerSetOf_iff.mp hpow₂, k₂.omega_eq hDZ₂ hw₂']
    ext x
    rw [ZFSet.mem_sep, ZFSet.mem_powerset, hPow]
    exact and_congr_right fun hx => ⟨fun h => hNoReals h hx, fun h => hsub₂ h⟩
  have hMax : Injects D₂ reals₂ θ₂ := by
    obtain ⟨hf, hsurj⟩ := k.bounded_partial_generic_surjection hDZ hHC hBC hHo hsucc hBne hP₁ hp₁ hl₁ hJ hg
    have hgC : k₂.toSet g ∈ C₂ := ⟨g, rfl⟩
    obtain ⟨e, he, hei⟩ := hZ₂.exists_injection_of_surjection (hsub₂ hHC) (hsub₂ hBC)
      (hZ₂.isZFModel.isRudimentaryClosed.sUnion_mem hgC) hf hsurj
    exact k₂.injects_iff.mpr ⟨e, he, hB₂.symm ▸ hθ₂.symm ▸ hei⟩
  obtain ⟨⟨r₂, hrSeed₂, hrD₂, hlin₂, hdense₂, hpair₂⟩, hfinite₂⟩ :=
    hseed k₂ (fun x hx => hsub₂ (hsub (hS₀ hx))) hDZ₂ hw₂'
  have hr₂ := hrSeed₂.trans hrSeed.symm
  have hprod₂ (p : N₂) (hp : ∀ z, D₂ z p ↔ ∃ n m, D₂ n w₂' ∧ D₂ m w₂' ∧ OrderedPairOf D₂ z n m) :
      Injects D₂ p w₂' := k₂.injects_iff.mpr ⟨π, hsub₂ (hsub hπC), by
        rw [k₂.product_eq hDZ₂ hp, k₂.omega_eq hDZ₂ hw₂']
        exact hπinj⟩
  have hspec := j.iteration_specializes_small hc hZ hw hκ hθ hlin ⟨π, hπC, hπinj⟩ hκω hκκ G hG
  have hsmall (c : N₂) (hnode : ∀ s, D₂ s c → Internal.InternalNode (E := D₂) w₂' r₂ s)
      (hi : Injects D₂ c κ₂) :
      ∃ g, FunctionFrom D₂ g c w₂' ∧ ∀ s u n, D₂ s c → D₂ u c →
        Internal.ModelEndExt (E := D₂) r₂ s u → s ≠ u →
        Relates D₂ g s n → Relates D₂ g u n → False := by
    have hc₂ : k₂.toSet c ∈ C₂ := ⟨c, rfl⟩
    have hnode₂ (x : ZFSet.{0}) (hx : x ∈ k₂.toSet c) : ClassNode C₂ ZFSet.omega (j.toSet r) x := by
      obtain ⟨s, rfl⟩ := k₂.transitive hx
      have hh := k₂.classNode_iff.mpr (hnode s (k₂.mem_iff.mp hx))
      rwa [k₂.omega_eq hDZ₂ hw₂', hr₂] at hh
    have hcB : k₂.toSet c ⊆ B := fun x hx => by
      have hxω := (hnode₂ x hx).1
      exact (hPow x).mpr ⟨hxω, hNoReals (hZ₂.isZFModel.isTransitiveClass hc₂ hx) hxω⟩
    obtain ⟨e, he, hEi⟩ := k₂.injects_iff.mp hi
    obtain ⟨hc₁, e₁, he₁, hEi₁⟩ := old_subset_injection_of_no_new_functions hZ₁ hZ₂ hsub₂ hKC hBC hc₂ hcB
      ⟨e, he, hκ₂ ▸ hEi⟩ (hseq _ _ hKC (k.ordinal_iff.mpr nextκ.1) le_rfl hBC)
    have hnode₁ (x : ZFSet.{0}) (hx : x ∈ k₂.toSet c) : ClassNode W ZFSet.omega (j.toSet r) x := by
      have hh := ClassNode.downward hZ₁.isZFModel.isTransitiveClass hsub₂ hR₁.omega_mem (hnode₂ x hx)
      change ClassNode (C.genericExtension G) ZFSet.omega (j.toSet r) x
      rw [← hk]
      exact hh
    obtain ⟨g', hg', hfun, hsep⟩ := hspec _ (hk ▸ hc₁) hnode₁ ⟨e₁, hk ▸ he₁, hκ' ▸ hEi₁⟩
    obtain ⟨g₂, hg₂⟩ := hsub₂ (hk.symm ▸ hg')
    refine ⟨g₂, k₂.functionFrom_iff.mpr (by rw [hg₂, k₂.omega_eq hDZ₂ hw₂']; exact hfun), ?_⟩
    intro s u n _ _ hsu hne hs' hu'
    apply hne
    exact k₂.injective (hsep _ _ _ (hr₂ ▸ k₂.modelEndExt_iff.mp hsu)
      (hg₂ ▸ k₂.relates_iff.mp hs') (hg₂ ▸ k₂.relates_iff.mp hu'))
  obtain ⟨hCH, p, hp, hpO, hinit, hall⟩ := k₂.internal_omegaTwo_example
    hDZ₂ hw₂' nextθ₂ hpow₂ hMax hrD₂ hlin₂ hdense₂ hpair₂ hprod₂ hfinite₂ hsmall
  exact ⟨N₂, D₂, hDZ₂, w₂', κ₂, θ₂, reals₂, p, hw₂', nextκ₂, nextθ₂, hpow₂, hCH, hp, hpO, hinit, hall⟩

end OMA.Mo271154.Ground

theorem OMA.solution : type_of% @OMA.S_mo_271154.main :=
  OMA.Mo271154.Ground.solution_proof
