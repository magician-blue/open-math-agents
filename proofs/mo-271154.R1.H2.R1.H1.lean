import OMAReductions.R_mo_271154_R1_H2_R1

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

variable [DecidableEq V]

end Formula

section ZFSetModel

variable {M : Type} {E : M → M → Prop}

local instance : setLanguage.Structure ZFSet.{0} := membershipStructure (· ∈ ·)

-- Source: https://github.com/openai/math/blob/HEAD/lean/OAI/SetTheory/PartitionConsistency/Logic/GroundModels.lean#L317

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

end TransitiveRepresentation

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

def IsZFBijection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
  ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

@[simp] theorem isZFBijection_iff {x y f : ZFSet.{u}} : IsZFBijection x y f ↔
    IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
    ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := Iff.rfl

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

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelCombinatorics.lean#L90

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

private theorem isDef_common_extension {C : ZFClass.{v}} (hC : C.IsZFModel)
    {P L : ZFSet.{v}} (hPC : P ∈ C) (hLC : L ∈ C) :
    IsDef C 2 (fun xs => ∃ r ∈ P,
      ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L) :=
  IsDef.ex_mem (P := fun r (xs : Fin 2 → C) =>
    ZFSet.pair r (xs 0).val ∈ L ∧ ZFSet.pair r (xs 1).val ∈ L)
    hC.isTransitiveClass ⟨P, hPC⟩ ((isDef_pairMem_const hC ⟨L, hLC⟩ 0 1).and
      (isDef_pairMem_const hC ⟨L, hLC⟩ 0 2))

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDeltaSystem.lean#L602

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

end ZFClass

open scoped Cardinal

namespace ZFClass

universe v
variable {C : ZFClass.{v}}

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/ModelForcing/Basic.lean#L200
def IsModelCountable (C : ZFClass.{v}) (A : ZFSet.{v}) : Prop :=
  A ∈ C ∧ ∃ f ∈ C, ZFSet.IsZFInjection A ZFSet.omega f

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

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ

end OMA.Mo271154.Ground

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {B : ZFSet.{v}} {R : ZFSet.{v} → ZFSet.{v} → Prop}

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)
    (hZ : ModelsZFC E) {w : M} (hw : IsOmega E w)
    (hπ : ∃ f ∈ Set.range j.toSet, ZFSet.IsZFInjection
      (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f)

include hZ hw hπ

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

include hπ

omit hw hπ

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

end ZFClass

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass FirstOrder FirstOrder.Language Internal

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

end OMA.Mo271154.Ground

namespace OMA.Mo271154.Internal

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop}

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

open FirstOrder
universe v

variable {C : ZFClass.{v}} {P L one : ZFSet.{v}}

section ForcesInModel

variable (hC : C.IsZFModel) (hc : C.Countable) (hP : ZFSet.IsZFForcingPoset P L one)
  (hPC : P ∈ C) (hLC : L ∈ C) (hone : one ∈ C)
  {n : ℕ} {F : ZFClass.{v} → (Fin n → ZFSet.{v}) → Prop}

include hC hc hP hPC hLC hone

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

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/TwoStep/ChainCondition.lean#L95

end ZFClass.TwoStepPresentation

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

end ZFClass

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

set_option maxHeartbeats 1000000 in
private theorem step_main : OMA.R_mo_271154_R1_H2_R1.H1 := by
  unfold OMA.R_mo_271154_R1_H2_R1.H1
  intro N D k0 hNc hk1 hk2 hk3 hDZ w' κ' θ' hw' nextκ nextθ hπ₀ hKK₀
  let k : TransitiveRepresentation D := ⟨k0, hk1, fun {a b} => hk2 a b, fun {a z} => hk3 a z⟩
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
  have hωK : ZFSet.omega ⊆ K := k.omega_subset_of_nextCardinal hDZ hw' nextκ
  have hKo := k.ordinal_iff.mpr nextκ.1
  have hHo := k.ordinal_iff.mpr nextθ.1
  have hKH : k.toSet κ' ⊆ k.toSet θ' := by
    rcases hKo.mem_trichotomous hHo with h | h | h
    · exact fun _ hx => hHo.isTransitive.mem_trans hx h
    · exact h ▸ le_rfl
    · exfalso
      exact nextθ.2.1 (Internal.injects_of_subset hDZ
        (k.subset_iff.mp (fun _ hx => hKo.isTransitive.mem_trans hx h)) (Internal.injects_refl hDZ κ'))
  have hωH : ZFSet.omega ⊆ H := hωK.trans hKH
  have hKK : ∃ f ∈ C₁, ZFSet.IsZFInjection (K.prod K) K f := hKK₀
  have hπ₁ : ∃ e ∈ C₁, ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega e := hπ₀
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
  refine ⟨N₂, D₂, k₂.toSet, k₂.injective, fun a b => k₂.mem_iff, fun a z => k₂.transitive, hDZ₂,
    hsub₂, fun A X F hA hAo hAK hX hF hf => hseq A X hA hAo hAK hX F hF hf, ?_⟩
  intro w₂' reals₂ θ₂ hw₂' hpow₂ hθ₀
  have hθ₂ : k₂.toSet θ₂ = H := hθ₀
  have hB₂ : k₂.toSet reals₂ = B := by
    rw [k₂.powerSetOf_iff.mp hpow₂, k₂.omega_eq hDZ₂ hw₂']
    ext x
    rw [ZFSet.mem_sep, ZFSet.mem_powerset, hPow]
    exact and_congr_right fun hx => ⟨fun h => hNoReals h hx, fun h => hsub₂ h⟩
  obtain ⟨hf, hsurj⟩ := k.bounded_partial_generic_surjection hDZ hHC hBC hHo hsucc hBne hP₁ hp₁ hl₁ hJ hg
  have hgC : k₂.toSet g ∈ C₂ := ⟨g, rfl⟩
  obtain ⟨e, he, hei⟩ := hZ₂.exists_injection_of_surjection (hsub₂ hHC) (hsub₂ hBC)
    (hZ₂.isZFModel.isRudimentaryClosed.sUnion_mem hgC) hf hsurj
  exact k₂.injects_iff.mpr ⟨e, he, hB₂.symm ▸ hθ₂.symm ▸ hei⟩

end OMA.Mo271154.Ground

/-- Step `H1` of the reduction `mo-271154.R1.H2.R1`. -/
theorem OMA.solution : OMA.R_mo_271154_R1_H2_R1.H1 :=
  OMA.Mo271154.Ground.step_main
