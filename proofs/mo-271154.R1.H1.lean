import OMAReductions.R_mo_271154_R1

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

theorem wellFounded (j : TransitiveRepresentation E) : WellFounded E :=
  Subrelation.wf (fun {_ _} h => j.mem_iff.mpr h) (InvImage.wf j.toSet ZFSet.mem_wf)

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

def IsZFBijection (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
  ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f

@[simp] theorem isZFBijection_iff {x y f : ZFSet.{u}} : IsZFBijection x y f ↔
    IsFunc x y f ∧ (∀ a₁ ∈ x, ∀ a₂ ∈ x, ∀ b, pair a₁ b ∈ f → pair a₂ b ∈ f → a₁ = a₂) ∧
    ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := Iff.rfl

theorem IsZFBijection.isZFInjection {x y f : ZFSet.{u}} (hf : IsZFBijection x y f) :
    IsZFInjection x y f := ⟨hf.1, hf.2.1⟩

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

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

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

namespace OMA.Mo271154.Ground

open OMA.S_mo_271154 ZFClass

variable {M : Type} {E : M → M → Prop} (j : TransitiveRepresentation E)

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

namespace ZFClass

open FirstOrder
universe v

variable {C : ZFClass.{v}} {P L one : ZFSet.{v}}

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

end OMA.Mo271154.Internal

namespace ZFClass.TwoStepPresentation

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/TwoStep/ChainCondition.lean#L95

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

namespace ZFClass

universe v

variable {C : ZFClass.{v}} {P L Q K one : ZFSet.{v}} {f : ZFSet.{v} → ZFSet.{v}}

end ZFClass

namespace ZFClass

universe v

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/SetTheory/IteratedProperForcing/SolovayTennenbaum/ModelDefinability.lean#L742

end ZFClass

/-- Step `H1` of the reduction `mo-271154.R1`: the combinatorial theorem inside a transitive
model, from `TransitiveRepresentation.internal_omegaTwo_example`. -/
theorem OMA.solution : OMA.R_mo_271154_R1.H1 := by
  unfold OMA.R_mo_271154_R1.H1
  intro M E t ht hmem htr hZ w w₁ w₂ reals r hw hn₂ hpow hinj hr hlin hdense hpair hprod hfin hspec
  exact OMA.Mo271154.Ground.TransitiveRepresentation.internal_omegaTwo_example
    ⟨t, ht, fun {a b} => hmem a b, fun {a z} => htr a z⟩ hZ hw hn₂ hpow hinj hr hlin hdense hpair
    hprod hfin hspec
