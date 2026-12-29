module

public import LeanFormalizations.CategoryTheory.BatchInversion
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Projective lifting for chart-indexed cells

In the proof of [HTT A.3.5.10, p. 895](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913),
intervals are attached simultaneously in many charts. Choosing unrelated diagonals in the
charts would not give a natural transformation. Here the occurrences admit a natural section
of the free occurrence diagram onto the index diagram. We can therefore choose diagonals at
the source occurrences and transport them. Principal upper supports give such a section.
-/

@[expose] public section
open CategoryTheory Limits
universe u v t w z

namespace LeanFormalizations.ProjectiveChartCells
set_option backward.isDefEq.respectTransparency false

variable {J : Type u} [Category.{v} J] (I : J ⥤ Type t)

/-- A freely propagated occurrence remembers its source label and the path to this chart. -/
structure Seed (a : J) where
  source : J
  label : I.obj source
  path : source ⟶ a

variable {I}

/-- Postcompose the path, leaving its source and label fixed. -/
def Seed.next {a b : J} (s : Seed I a) (f : a ⟶ b) : Seed I b := ⟨s.source, s.label, s.path ≫ f⟩

/-- Evaluate a freely propagated occurrence in the original index diagram. -/
def Seed.value {a : J} (s : Seed I a) : I.obj a := I.map s.path s.label

variable (I)

/-- A section of the forgetful map on occurrences which commutes with propagation.
It is data about the set of labels alone, independent of the lifting square in the target. -/
structure Anchors where
  pick (a : J) : I.obj a → Seed I a
  value_pick (a : J) (i : I.obj a) : (pick a i).value = i
  pick_map {a b : J} (f : a ⟶ b) (i : I.obj a) : pick b (I.map f i) = (pick a i).next f

section Poset
variable {R : Type u} [Preorder R] {W : Type t}
    (visible : R → W → Prop) (birth : W → R) (hb : ∀ a i, visible a i ↔ birth i ≤ a)

/-- The original visible subtypes, with transition by inclusion (no reindexing of marks). -/
def occurrences : R ⥤ Type t where
  obj a := {i // visible a i}
  map {a b} f := ↾fun i ↦ ⟨i.val, (hb b i.val).2 (((hb a i.val).1 i.property).trans (leOfHom f))⟩

/-- For a mark whose support has a birth rank, all occurrences choose that same mark at birth. -/
def birthAnchors : Anchors (occurrences visible birth hb) where
  pick a i := ⟨birth i.val, ⟨i.val, (hb _ _).2 le_rfl⟩, homOfLE ((hb a i.val).1 i.property)⟩
  value_pick _ _ := rfl
  pick_map _ _ := rfl

/-- For ordered endpoints a mark is in a full lower chart iff its target is there.
In particular the transition from `(a,x)` to `(b,P_ab x)` in HTT A.3.5.11 is born at `b`. -/
theorem endpoints_iff (s t : W → R) (ord : ∀ i, s i ≤ t i) (a : R) (i : W) :
    (s i ≤ a ∧ t i ≤ a) ↔ t i ≤ a := ⟨And.right, fun h ↦ ⟨(ord i).trans h, h⟩⟩

/-- Keep the actual subtypes of marks with *both* endpoints in the chart. -/
abbrev endpointIndices (s t : W → R) (ord : ∀ i, s i ≤ t i) : R ⥤ Type t :=
  occurrences (fun a i ↦ s i ≤ a ∧ t i ≤ a) t (endpoints_iff s t ord)

/-- The simultaneous intervals for ordered marks have coherent source occurrences. -/
def endpointAnchors (s t : W → R) (ord : ∀ i, s i ≤ t i) : Anchors (endpointIndices s t ord) :=
  birthAnchors _ t (endpoints_iff s t ord)

end Poset

variable {C : Type w} [Category.{z} C] [∀ a, HasCoproductsOfShape (I.obj a) C]

/-- The chartwise copowers; transition carries each original summand to its image label. -/
noncomputable def copies (A : C) : J ⥤ C where
  obj a := BatchInversion.copies (I.obj a) A
  map {a b} f := Sigma.desc fun i ↦ Sigma.ι (fun _ : I.obj b ↦ A) (I.map f i)
  map_id a := by apply Sigma.hom_ext; intro i; simp
  map_comp f g := by apply Sigma.hom_ext; intro i; simp

/-- The inclusion of an original summand. -/
noncomputable abbrev ι (A : C) (a : J) (i : I.obj a) : A ⟶ (copies I A).obj a :=
  Sigma.ι (fun _ : I.obj a ↦ A) i

@[reassoc] theorem ι_map (A : C) {a b : J} (f : a ⟶ b) (i : I.obj a) :
    ι I A a i ≫ (copies I A).map f = ι I A b (I.map f i) := Sigma.ι_comp_desc ..

variable {B E : C} (j : B ⟶ E)

/-- The simultaneous maps of copowers, using the original `BatchInversion.family` at every stage. -/
noncomputable def cell : copies I B ⟶ copies I E where
  app a := BatchInversion.family (I.obj a) j
  naturality {a b} f := by
    apply Sigma.hom_ext; intro i
    change ι I B a i ≫ (copies I B).map f ≫ _ = _
    rw [ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc, ι_map]

@[reassoc] theorem ι_cell (a : J) (i : I.obj a) :
    ι I B a i ≫ (cell I j).app a = j ≫ ι I E a i := Limits.Sigma.ι_map (fun _ : I.obj a ↦ j) i

variable {I} {X Y : J ⥤ C}

private theorem transport_slot {A : C} (x : copies I A ⟶ X) {a b : J} (f : a ⟶ b) (i : I.obj a) :
    (ι I A a i ≫ x.app a) ≫ X.map f = ι I A b (I.map f i) ≫ x.app b := by
  rw [Category.assoc, ← x.naturality, ι_map_assoc]

variable {j} {x : copies I B ⟶ X} {p : X ⟶ Y} {y : copies I E ⟶ Y}

/-- Restrict the square to one of its actual labelled summands. -/
theorem slotSquare (sq : CommSq x (cell I j) p y) (a : J) (i : I.obj a) :
    CommSq (ι I B a i ≫ x.app a) j (p.app a) (ι I E a i ≫ y.app a) := by
  constructor
  rw [Category.assoc, ← ι_cell_assoc]
  exact congrArg (ι I B a i ≫ ·) (NatTrans.congr_app sq.w a)

variable (anchors : Anchors I) (sq : CommSq x (cell I j) p y)
    (hp : ∀ a : J, HasLiftingProperty j (p.app a))

/-- Choose the local diagonal at the source of a free occurrence, then transport it. -/
noncomputable def seedLift {a : J} (s : Seed I a) : E ⟶ X.obj a := by
  let _ := hp s.source
  exact (slotSquare sq s.source s.label).lift ≫ X.map s.path

theorem seedLift_next {a b : J} (s : Seed I a) (f : a ⟶ b) :
    seedLift sq hp (s.next f) = seedLift sq hp s ≫ X.map f := by simp [seedLift, Seed.next]

private theorem seedLift_left {a : J} (s : Seed I a) :
    j ≫ seedLift sq hp s = ι I B a s.value ≫ x.app a := by
  let _ := hp s.source
  rw [seedLift, (slotSquare sq s.source s.label).fac_left_assoc, transport_slot]; rfl

private theorem seedLift_right {a : J} (s : Seed I a) :
    seedLift sq hp s ≫ p.app a = ι I E a s.value ≫ y.app a := by
  let _ := hp s.source
  rw [seedLift, Category.assoc, p.naturality, ← Category.assoc,
    (slotSquare sq s.source s.label).fac_right, transport_slot]; rfl

/-- Transport the selected birth diagonals and descend on each actual copower. -/
noncomputable def diagonal : copies I E ⟶ X where
  app a := Sigma.desc fun i ↦ seedLift sq hp (anchors.pick a i)
  naturality {a b} f := by
    apply Sigma.hom_ext; intro i
    change ι I E a i ≫ (copies I E).map f ≫ _ = _
    rw [ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, anchors.pick_map, seedLift_next]

@[reassoc] theorem cell_diagonal : cell I j ≫ diagonal anchors sq hp = x := by
  ext a : 2
  apply Sigma.hom_ext; intro i
  change ι I B a i ≫ (cell I j).app a ≫ _ = _
  rw [ι_cell_assoc, diagonal, Sigma.ι_comp_desc, seedLift_left, anchors.value_pick]

@[reassoc] theorem diagonal_right : diagonal anchors sq hp ≫ p = y := by
  ext a : 2
  apply Sigma.hom_ext; intro i
  change ι I E a i ≫ (diagonal anchors sq hp).app a ≫ _ = _
  rw [diagonal, Sigma.ι_comp_desc_assoc, seedLift_right, anchors.value_pick]

include anchors in
/-- A cell which lifts against `P` gives a natural cell lifting against objectwise `P`. -/
theorem cell_llp {P : MorphismProperty C} (hj : P.llp j) : (P.functorCategory J).llp (cell I j) := by
  intro X Y p h
  constructor
  intro x y sq
  let hp a := hj (p.app a) (h a)
  exact CommSq.HasLift.mk' ⟨diagonal anchors sq hp, cell_diagonal anchors sq hp,
    diagonal_right anchors sq hp⟩

end LeanFormalizations.ProjectiveChartCells
