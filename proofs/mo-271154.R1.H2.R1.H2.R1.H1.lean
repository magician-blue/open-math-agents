import OMAReductions.R_mo_271154_R1_H2_R1_H2_R1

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

def LexLess (w x y : M) : Prop :=
  ∃ n, E n w ∧ ¬ E n x ∧ E n y ∧ ∀ j, E j n → (E j x ↔ E j y)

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

def PrefixMaximum (w c n : M) : Prop :=
  E n w ∧ E n c ∧ ∀ j, E j c → ¬ E n j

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

theorem injects_refl (hZ : ModelsZFC E) (w : M) : Injects E w w := by
  have hR : FO E (fun v : Fin 2 → M => v 0 = v 1) := fo_eq (Sum.inr 0) (Sum.inr 1)
  obtain ⟨f, hf, hgraph⟩ := definable_function_graph hZ hR (fun x hx =>
    ⟨x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩)
  exact ⟨f, hf, fun x y z hx hy => (((hgraph x z).mp hx).2.2).trans (((hgraph y z).mp hy).2.2).symm⟩

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean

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

end PaperLibBridge

end OMA.Mo271154.Ground

section GenericFilters

open scoped Ordinal

namespace ZFSet

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L36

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

end ZFSet

namespace ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/FineStructureDeterminacy/Premouse/CoreModelPredicates.lean#L170

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L252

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

end FirstOrder.Language.BoundedFormula

/-! ### 2. Check-Name Membership API -/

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

end TransitiveClosureAndRecursion

end ZFClass

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingSyntax.lean#L31

/-! ### 2. Uniform First-Order Definability of `ForcesEq`, `ForcesMem`, and `Forces` -/

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ForcingExtension.lean#L33
namespace ZFSet

theorem isOrdinal_sUnion {A : ZFSet.{u}} (h : ∀ z ∈ A, z.IsOrdinal) : A.sUnion.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨fun u hu v hvu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact mem_sUnion.mpr ⟨α, hαA, (h α hαA).isTransitive.mem_trans hvu huα⟩
  · obtain ⟨α, hαA, huα⟩ := mem_sUnion.mp hu
    exact ((h α hαA).mem huα).isTransitive

end ZFSet

namespace ZFClass

/-! ### 3. Relativized $\mathrm{ZF}$ Axioms in $M[G]$ -/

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

end ZFClass

end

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

end ZFClass

namespace OMA.Mo271154.Ground

open scoped Cardinal Ordinal

def ZFEndExt (r s t : ZFSet.{0}) : Prop :=
  s ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, ZFSet.pair y x ∈ r → y ∈ s

def SpecializationCondition (t r p : ZFSet.{0}) : Prop :=
  p ⊆ t.prod ZFSet.omega ∧ p.card < ℵ₀ ∧
  (∀ x i j, ZFSet.pair x i ∈ p → ZFSet.pair x j ∈ p → i = j) ∧
  ∀ x y i, ZFEndExt r x y → ZFSet.pair x i ∈ p → ZFSet.pair y i ∈ p → x = y

end OMA.Mo271154.Ground

namespace ZFClass

universe v

variable {C : ZFClass.{v}}

theorem IsZFModel.isDef_isZFBijection (hC : C.IsZFModel) :
    IsDef C 3 (fun xs => ZFSet.IsZFBijection (xs 0).val (xs 1).val (xs 2).val) :=
  zfDef_isZFBijection.toIsDef hC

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

end SpecializingForcing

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

namespace OMA.Mo271154.Ground

open FirstOrder OMA.S_mo_271154 ZFClass
open scoped Cardinal

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

section Numerical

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
  let := ZFClass.instSetStructure V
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

namespace ZFClass

open FirstOrder
universe v

variable {C : ZFClass.{v}} {P L one : ZFSet.{v}}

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

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {P L Q K one : ZFSet.{v}} {f : ZFSet.{v} → ZFSet.{v}}

end ZFClass

namespace ZFClass

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L742

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

private theorem leafH1 : OMA.R_mo_271154_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun s hs htr => ?_, ?_⟩
  · obtain ⟨M, E, hc, hZ, j, hs', hsq⟩ := exists_countable_transitive_zfc_containing s hs htr
    exact ⟨M, E, j.toSet, hc, hZ, j.injective, fun a b => j.mem_iff, fun a z => j.transitive, hs', hsq⟩
  · intro M E k hinj hmem htr hZ w r t hw hπ hlin hnodes P L hP hL
    exact TransitiveRepresentation.specialization_hasCodedCCC
      ⟨k, hinj, fun {a b} => hmem a b, fun {a z} => htr a z⟩ hZ hw hπ hlin hnodes hP hL

end OMA.Mo271154.Ground

/-- Step `H1` of the reduction `mo-271154.R1.H2.R1.H2.R1`. -/
theorem OMA.solution : OMA.R_mo_271154_R1_H2_R1_H2_R1.H1 :=
  OMA.Mo271154.Ground.leafH1
