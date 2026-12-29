module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# Two presentations of a simplicial category

[Elements 1.2.4](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=30) and
[Exercise 1.2.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=41).
Use the same object type in each degree of (1.2.5). Operators fix objects,
while a map of diagrams has one arbitrary object function. Mathlib lists
composable arrows in diagrammatic order, reversing the two product factors
of the displayed composition map in the book.

The degreewise formulas agree with
[the Book construction](https://github.com/higher-category-formalization/higher-topos-theory/blob/216d3e0c7a702096b411429ecd0a5c5a79e688af/HigherToposTheory/Chapter1/SimplicialCategoryDegreewise.lean).
Here the two universes may differ. The strict formulation avoids transporting
along object identifications when assembling the inverse functor.

Mathlib [enrichment](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean)
by Kim Morrison (copyright 2021), [bundling](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/EnrichedCat.lean)
by Jakob von Raumer (copyright 2025) and
[Cat](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean)
by Yury Kudryashov (copyright 2019) and
[simplicial categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean)
by Joël Riou (copyright 2024), Apache-2.0,
see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory

universe v u

namespace LeanFormalizations.SimplicialPresentations

noncomputable section

/-- The categories of n-arrows and the identity-on-objects simplex operators. -/
structure Diagram where
  Obj : Type u
  cat (n : SimplexCategoryᵒᵖ) : Category.{v} Obj
  res {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) {x y : Obj} :
    (cat m).Hom x y → (cat n).Hom x y
  res_id {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (x : Obj) :
    res a ((cat m).id x) = (cat n).id x
  res_comp {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) {x y z : Obj}
      (f : (cat m).Hom x y) (g : (cat m).Hom y z) :
    res a ((cat m).comp f g) = (cat n).comp (res a f) (res a g)
  id_res {m : SimplexCategoryᵒᵖ} {x y : Obj} (f : (cat m).Hom x y) : res (𝟙 m) f = f
  comp_res {l m n : SimplexCategoryᵒᵖ} (a : l ⟶ m) (b : m ⟶ n)
      {x y : Obj} (f : (cat l).Hom x y) : res (a ≫ b) f = res b (res a f)

/-- Families of functors commuting with every simplex operator. -/
structure Map (C D : Diagram.{v,u}) where
  obj : C.Obj → D.Obj
  map (n : SimplexCategoryᵒᵖ) {x y : C.Obj} :
    (C.cat n).Hom x y → (D.cat n).Hom (obj x) (obj y)
  map_id (n : SimplexCategoryᵒᵖ) (x : C.Obj) : map n ((C.cat n).id x) = (D.cat n).id (obj x)
  map_comp (n : SimplexCategoryᵒᵖ) {x y z : C.Obj}
      (f : (C.cat n).Hom x y) (g : (C.cat n).Hom y z) :
    map n ((C.cat n).comp f g) = (D.cat n).comp (map n f) (map n g)
  naturality {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) {x y : C.Obj} (f : (C.cat m).Hom x y) :
    map n (C.res a f) = D.res a (map m f)

instance : Category.{max v u} Diagram.{v,u} where
  Hom := Map
  id _ := ⟨id, fun _ {_ _} f ↦ f, fun _ _ ↦ rfl, fun _ {_ _ _} _ _ ↦ rfl,
    fun {_ _} _ {_ _} _ ↦ rfl⟩
  comp F G := {
    obj := fun x ↦ G.obj (F.obj x)
    map n {_ _} f := G.map n (F.map n f)
    map_id n x := by rw [F.map_id, G.map_id]
    map_comp n {_ _ _} f g := by rw [F.map_comp, G.map_comp]
    naturality {_ _} a {_ _} f := by rw [F.naturality, G.naturality] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Mathlib's bundled enriched categories with the ordinary category of
enriched functors, generalizing RightMappingComparison.enrichedFunctorCategory. -/
@[instance_reducible] def enrichedCategory : Category.{max v u} (EnrichedCat.{v, v + 1, u} SSet.{v}) where
  toCategoryStruct := EnrichedCat.bicategory.toCategoryStruct
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

attribute [local instance] enrichedCategory

/-- Extract the categories of arrows and their restriction operators. -/
def degrees (C : EnrichedCat.{v, v + 1, u} SSet.{v}) : Diagram.{v,u} where
  Obj := C
  cat n := {
    Hom x y := (x ⟶[SSet.{v}] y).obj n
    id x := (eId SSet x).app n PUnit.unit
    comp {x y z} f g := (eComp SSet x y z).app n ⟨f, g⟩
    id_comp {x y} f := congr($(e_id_comp SSet x y).app n f)
    comp_id {x y} f := congr($(e_comp_id SSet x y).app n f)
    assoc {w x y z} f g h := congr($(e_assoc SSet w x y z).app n ⟨f, g, h⟩) }
  res {_ _} a {x y} f := (x ⟶[SSet.{v}] y).map a f
  res_id {_ _} a x := ((eId SSet x).naturality_apply a PUnit.unit).symm
  res_comp {_ _} a {x y z} f g := ((eComp SSet x y z).naturality_apply a ⟨f, g⟩).symm
  id_res {m x y} f := Functor.map_id_apply (x ⟶[SSet.{v}] y) m f
  comp_res {_ _ _} a b {x y} f := Functor.map_comp_apply (x ⟶[SSet.{v}] y) a b f

/-- The degreewise action of enriched functors. -/
def unpack : EnrichedCat.{v, v + 1, u} SSet.{v} ⥤ Diagram.{v,u} where
  obj := degrees
  map F := {
    obj := F.obj
    map n {x y} f := (F.map x y).app n f
    map_id n x := congr($(F.map_id x).app n PUnit.unit)
    map_comp n {x y z} f g := congr($(F.map_comp x y z).app n ⟨f, g⟩)
    naturality {_ _} a {x y} f := (F.map x y).naturality_apply a f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Assemble the hom simplicial sets with the given restriction operators. -/
def Diagram.hom (C : Diagram.{v,u}) (x y : C.Obj) : SSet.{v} where
  obj n := (C.cat n).Hom x y
  map a := ↾(C.res a)
  map_id _ := by ext f; exact C.id_res f
  map_comp a b := by ext f; exact C.comp_res a b f

def enrich (C : Diagram.{v,u}) : EnrichedCat.{v, v + 1, u} SSet.{v} :=
  @EnrichedCat.of SSet.{v} _ _ C.Obj {
    Hom := C.hom
    id x := {
      app n := ↾fun _ ↦ (C.cat n).id x
      naturality _ _ a := by ext; exact (C.res_id a x).symm }
    comp x y z := {
      app n := ↾fun p ↦ (C.cat n).comp p.1 p.2
      naturality _ _ a := by ext p; exact (C.res_comp a p.1 p.2).symm }
    id_comp _ _ := by ext n f; exact (C.cat n).id_comp f
    comp_id _ _ := by ext n f; exact (C.cat n).comp_id f
    assoc _ _ _ _ := by ext n p; exact (C.cat n).assoc p.1 p.2.1 p.2.2 }

/-- Assemble a strictly simplicial family of functors into an enriched functor. -/
def pack : Diagram.{v,u} ⥤ EnrichedCat.{v, v + 1, u} SSet.{v} where
  obj := enrich
  map F := {
    obj := F.obj
    map x y := {
      app n := ↾(F.map n)
      naturality _ _ a := by ext f; exact F.naturality a f }
    map_id x := by ext n; exact F.map_id n x
    map_comp x y z := by ext n p; exact F.map_comp n p.1 p.2 }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Exercise 1.2.i. The two ways of grouping these data are inverse on
the nose, including object functions and all degrees of the hom maps. -/
def equivalence : Diagram.{v,u} ≌ EnrichedCat.{v, v + 1, u} SSet.{v} where
  functor := pack
  inverse := unpack
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

/-- The ordinary category at a given degree of (1.2.5). -/
abbrev level (C : Diagram.{v,u}) (n : SimplexCategoryᵒᵖ) : Cat.{v,u} :=
  letI := C.cat n
  Cat.of C.Obj

abbrev diagram (C : Diagram.{v,u}) : SimplexCategoryᵒᵖ ⥤ Cat.{v,u} where
  obj := level C
  map {m n} a := (show level C m ⥤ level C n from {
    obj x := x
    map f := C.res a f
    map_id := C.res_id a
    map_comp := C.res_comp a }).toCatHom
  map_id _ := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact C.id_res f
  map_comp a b := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact C.comp_res a b f

/-- Realize both the simplicial diagram of categories and the natural
transformations of such diagrams in Cat. -/
def realize : Diagram.{v,u} ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{v,u} where
  obj := diagram
  map {C D} F := {
    app n := (show level C n ⥤ level D n from {
      obj := F.obj
      map := F.map n
      map_id := F.map_id n
      map_comp := F.map_comp n }).toCatHom
    naturality _ _ a := by
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro x y f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact F.naturality a f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The n-arrows are precisely the hom n-simplices. -/
theorem arrows (C : EnrichedCat.{v, v + 1, u} SSet.{v}) (x y : C) (n : SimplexCategoryᵒᵖ) :
    ((unpack.obj C).cat n).Hom x y = (x ⟶[SSet.{v}] y).obj n := rfl

/-- Higher identity arrows are degeneracies of the identity vertex. -/
theorem identity (C : EnrichedCat.{v, v + 1, u} SSet.{v}) (x : C) (n : SimplexCategoryᵒᵖ) :
    (degrees C).res (n.unop.const ⦋0⦌ 0).op (((degrees C).cat (op ⦋0⦌)).id x) =
      ((degrees C).cat n).id x :=
  (degrees C).res_id _ _

variable (A : Type u) [Category.{v} A] [SimplicialCategory A]

/-- The given category underlying an ordinary simplicial category such as
an ∞-cosmos maps by the vertex bijection to the category of 0-arrows. -/
abbrev vertices : A ⥤ level (degrees (EnrichedCat.of SSet.{v} A)) (op ⦋0⦌) where
  obj x := x
  map {x y} f := SimplicialCategory.homEquiv' x y f
  map_id x := congr($(eHomEquiv_id SSet x).app (op ⦋0⦌) PUnit.unit)
  map_comp f g := congr($(eHomEquiv_comp SSet f g).app (op ⦋0⦌) PUnit.unit)

/-- The zero degree recovers the original category, including composition. -/
def zeroIso : Cat.of A ≅ level (degrees (EnrichedCat.of SSet.{v} A)) (op ⦋0⦌) where
  hom := (vertices A).toCatHom
  inv := (show level (degrees (EnrichedCat.of SSet.{v} A)) (op ⦋0⦌) ⥤ A from {
    obj x := x
    map {x y} f := (SimplicialCategory.homEquiv' (show A from x) (show A from y)).symm f
    map_id x := (Equiv.symm_apply_eq _).2 ((vertices A).map_id x).symm
    map_comp {x y z} f g := by
      apply (Equiv.symm_apply_eq _).2
      symm
      refine ((vertices A).map_comp _ _).trans ?_
      exact congrArg₂ (fun a b ↦ a ≫ b)
        (Equiv.apply_symm_apply (SimplicialCategory.homEquiv' (show A from x) (show A from y)) f)
        (Equiv.apply_symm_apply (SimplicialCategory.homEquiv' (show A from y) (show A from z)) g) }).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.symm_apply_apply (SimplicialCategory.homEquiv' (show A from x) (show A from y)) f
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.apply_symm_apply (SimplicialCategory.homEquiv' (show A from x) (show A from y)) f

end

end LeanFormalizations.SimplicialPresentations
