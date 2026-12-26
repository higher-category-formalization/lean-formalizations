module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The strict slice of a strict 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma B.4.5 and the
right-hand pullback in the proof of Proposition 3.6.2. Restrict the
slice objects by a property of their projections. In each hom category
keep precisely the 2-cells over the identity on the source projection.
Whiskerings and coherence cells have their original underlying cells,
so the strict forgetful 2-functor is locally faithful.

This construction uses Mathlib's
[`MorphismProperty/Comma.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Comma.lean#L605-L668)
by Christian Merten (copyright (c) 2024 Christian Merten),
[`Bicategory/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L130)
and [`Bicategory/Strict/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L84)
by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno).
The local-category and forgetful constructions follow the approach of
[`Bicategory/InducedBicategory.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/InducedBicategory.lean#L77-L156)
and use [`Bicategory/Functor/StrictPseudofunctor.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L154-L171)
by Calle Sönne (copyright (c) 2025 Calle Sönne). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]

/-- Strict slice on those objects whose projections have property `P`.
Every strictly commuting triangle is a 1-cell. -/
def StrictSlice (P : MorphismProperty D) (A : D) := P.Over ⊤ A

namespace StrictSlice

variable {P : MorphismProperty D} {A : D}

instance category : Category (StrictSlice P A) :=
  inferInstanceAs (Category (P.Over ⊤ A))

/-- The slice object given by a projection in the distinguished class. -/
def mk {B : D} (p : B ⟶ A) (hp : P p) : StrictSlice P A :=
  MorphismProperty.Over.mk ⊤ p hp

variable {X Y Z : StrictSlice P A}

/-- The triangle attached to a morphism of the slice. -/
theorem triangle (f : X ⟶ Y) : f.left ≫ Y.hom = X.hom :=
  MorphismProperty.Over.w f

/-- Construct a 1-cell from its map of domains and triangle. -/
def homMk (f : X.left ⟶ Y.left) (h : f ≫ Y.hom = X.hom) : X ⟶ Y :=
  MorphismProperty.Over.homMk f h

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.left = g.left) : f = g :=
  MorphismProperty.Over.Hom.ext h

/-- A 2-cell whose image under the target projection is the identity,
written as a cast between the two composites. -/
structure Cell (f g : X ⟶ Y) where
  /-- The underlying 2-cell. -/
  hom : f.left ⟶ g.left
  /-- The image in the base hom category. -/
  over : hom ▷ Y.hom = eqToHom ((triangle f).trans (triangle g).symm)

instance homCategory (X Y : StrictSlice P A) : Category (X ⟶ Y) where
  Hom := Cell
  id f := ⟨𝟙 f.left, by simp⟩
  comp η θ := ⟨η.hom ≫ θ.hom, by rw [comp_whiskerRight, η.over, θ.over, eqToHom_trans]⟩
  id_comp η := by cases η; congr 1; exact Category.id_comp _
  comp_id η := by cases η; congr 1; exact Category.comp_id _
  assoc _ _ _ := by congr 1; exact Category.assoc _ _ _

@[ext]
theorem cell_ext {f g : X ⟶ Y} {η θ : f ⟶ g} (h : η.hom = θ.hom) : η = θ := by
  cases η
  cases θ
  congr

/-- Precompose a cell over the base by a commuting triangle. -/
def whiskerL (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h :=
  ⟨f.left ◁ η.hom, by
    erw [whisker_assoc, η.over, Strict.associator_eqToIso, Strict.associator_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_trans]
    rfl⟩

omit [Bicategory.Strict D] in
private theorem whisker_cast {U V W : D} {f g : U ⟶ V} (η : f ⟶ g)
    {k l : V ⟶ W} (h : k = l) :
    η ▷ k = eqToHom (congrArg (f ≫ ·) h) ≫ η ▷ l ≫ eqToHom (congrArg (g ≫ ·) h.symm) := by
  subst l
  simp

/-- Postcompose a cell over the base by a commuting triangle. -/
def whiskerR {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    f ≫ h ⟶ g ≫ h :=
  ⟨η.hom ▷ h.left, by
    erw [whiskerRight_comp_symm, whisker_cast η.hom (triangle h), η.over,
      Strict.associator_eqToIso, Strict.associator_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    rfl⟩

@[simp]
theorem eqToHom_hom {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).hom = eqToHom (congrArg (fun t : X ⟶ Y ↦ t.left) h) := by
  subst g
  rfl

/-- Lift a structural isomorphism, keeping both underlying 2-cells
definitionally equal to those of the given isomorphism. -/
def liftIso {f g : X ⟶ Y} (h : f = g) (e : f.left ≅ g.left)
    (he : e = eqToIso (congrArg (fun t : X ⟶ Y ↦ t.left) h)) : f ≅ g where
  hom := ⟨e.hom, by rw [he, eqToIso.hom, eqToHom_whiskerRight]⟩
  inv := ⟨e.inv, by rw [he, eqToIso.inv, eqToHom_whiskerRight]⟩
  hom_inv_id := cell_ext e.hom_inv_id
  inv_hom_id := cell_ext e.inv_hom_id

instance bicategory : Bicategory (StrictSlice P A) where
  whiskerLeft := whiskerL
  whiskerRight := whiskerR
  associator f g h := liftIso (Category.assoc f g h) (α_ f.left g.left h.left)
    (Strict.associator_eqToIso _ _ _)
  leftUnitor f := liftIso (Category.id_comp f) (λ_ f.left) (Strict.leftUnitor_eqToIso _)
  rightUnitor f := liftIso (Category.comp_id f) (ρ_ f.left) (Strict.rightUnitor_eqToIso _)
  whiskerLeft_id f g := cell_ext (whiskerLeft_id f.left g.left)
  whiskerLeft_comp {_ _ _} f {_ _ _} η θ :=
    cell_ext (whiskerLeft_comp f.left (Cell.hom η) (Cell.hom θ))
  id_whiskerLeft η := cell_ext (id_whiskerLeft (Cell.hom η))
  comp_whiskerLeft {_ _ _ _} f g {_ _} η := cell_ext (comp_whiskerLeft f.left g.left (Cell.hom η))
  id_whiskerRight f g := cell_ext (id_whiskerRight f.left g.left)
  comp_whiskerRight η θ i := cell_ext (comp_whiskerRight (Cell.hom η) (Cell.hom θ) i.left)
  whiskerRight_id η := cell_ext (whiskerRight_id (Cell.hom η))
  whiskerRight_comp η g h := cell_ext (whiskerRight_comp (Cell.hom η) g.left h.left)
  whisker_assoc {_ _ _ _} f {_ _} η h := cell_ext (whisker_assoc f.left (Cell.hom η) h.left)
  whisker_exchange η θ := cell_ext (whisker_exchange (Cell.hom η) (Cell.hom θ))
  pentagon f g h i := cell_ext (pentagon f.left g.left h.left i.left)
  triangle f g := cell_ext (Bicategory.triangle f.left g.left)

instance strict : Strict (StrictSlice P A) where
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply cell_ext
    rw [eqToIso.hom, eqToHom_hom]
    exact congrArg Iso.hom (Strict.leftUnitor_eqToIso f.left)
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply cell_ext
    rw [eqToIso.hom, eqToHom_hom]
    exact congrArg Iso.hom (Strict.rightUnitor_eqToIso f.left)
  associator_eqToIso f g h := by
    apply Iso.ext
    apply cell_ext
    rw [eqToIso.hom, eqToHom_hom]
    exact congrArg Iso.hom (Strict.associator_eqToIso f.left g.left h.left)

/-- The strict 2-functor taking a projection to its domain. -/
def forget (P : MorphismProperty D) (A : D) : StrictPseudofunctor (StrictSlice P A) D :=
  StrictPseudofunctor.mk'' {
    obj X := X.left
    map f := f.left
    map₂ η := η.hom
    map₂_whisker_left := by
      intro a b c f g g' η
      exact ((Category.id_comp _).trans (Category.comp_id (f.left ◁ η.hom))).symm
    map₂_whisker_right := by
      intro a b c f f' η g
      exact ((Category.id_comp _).trans (Category.comp_id (η.hom ▷ g.left))).symm }

/-- The forgetful 2-functor is faithful on every hom category. -/
theorem forget_map₂_injective {f g : X ⟶ Y} :
    Function.Injective (fun η : f ⟶ g ↦ (forget P A).map₂ η) :=
  fun _ _ h ↦ cell_ext h

end StrictSlice

end

end LeanFormalizations.InfinityCosmos
