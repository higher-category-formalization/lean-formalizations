module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Realizing both triangles of an adjunction on specified edges

For Riehl–Verity, *Elements of ∞-Category Theory*, Definition 2.1.1, the two identities in the homotopy 2-category
are equivalent to filling two prescribed boundaries. Use enriched composition
with a degenerate edge for each whiskering. The long edges are degenerate at
the original arrows. This tests existence at each vertex of a family, without
making a coherent choice of fillers.

The triangle conventions use [Mathlib's adjunctions][adj] by Yuma Mizuno and
Fernando Chu (copyright 2023 Yuma Mizuno). The [edge and composition APIs][edge] are by
Joël Riou and Arnoud van der Leer (copyright 2025 Joël Riou). Both use
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.

[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L102
[edge]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L129-L211
-/

public section

open CategoryTheory SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial Bicategory

universe v u w

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

namespace AdjunctionTriangles

private theorem homMk_ofEq {Q : SSet.{v}} {x y a b : Q _⦋0⦌} (e : Q.Edge x y)
    (hx : x = a) (hy : y = b) :
    homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst a b
  simp
  rfl

local notation "V" => SimplicialCategory.homEquiv'

private theorem compVertex (f : of X ⟶ of Y) (g : of Y ⟶ of Z) :
    (sHomComp X Y Z).app _ (V X Y f, V Y Z g) = V X Z (f ≫ g) :=
  congrArg (HomotopyCategory.objEquiv (X := sHom X Z))
    (CatEnrichedOrdinary.homEquiv_comp f g).symm

variable {f₀ f₁ : of X ⟶ of Y} {g₀ g₁ : of Y ⟶ of Z}

/-- Horizontal composition of the actual edges, with prescribed composite endpoints. -/
def horizontal (e : (sHom X Y).Edge (V X Y f₀) (V X Y f₁))
    (d : (sHom Y Z).Edge (V Y Z g₀) (V Y Z g₁)) :
    (sHom X Z).Edge (V X Z (f₀ ≫ g₀)) (V X Z (f₁ ≫ g₁)) :=
  (Edge.ofTruncated (X := sHom X Z) ((e.toTruncated.tensor d.toTruncated).map
    ((SSet.truncation 2).map (sHomComp X Y Z)))).ofEq (compVertex f₀ g₀) (compVertex f₁ g₁)

/-- The endpoint identifications preserve the underlying 1-simplex. -/
theorem horizontal_edge (e : (sHom X Y).Edge (V X Y f₀) (V X Y f₁))
    (d : (sHom Y Z).Edge (V Y Z g₀) (V Y Z g₁)) :
    (horizontal e d).edge = (sHomComp X Y Z).app _ (e.edge, d.edge) := by rfl

private theorem post_cell (e : (sHom X Y).Edge (V X Y f₀) (V X Y f₁)) (g : of Y ⟶ of Z) :
    edgeTwoCell (horizontal e (Edge.id (V Y Z g))) = edgeTwoCell e ▷ g := by
  apply twoCellEquiv.injective
  exact homMk_ofEq (Edge.ofTruncated (X := sHom X Z)
    ((e.toTruncated.tensor (Edge.id (V Y Z g)).toTruncated).map
      ((SSet.truncation 2).map (sHomComp X Y Z)))) (compVertex f₀ g) (compVertex f₁ g)

private theorem pre_cell (f : of X ⟶ of Y) (d : (sHom Y Z).Edge (V Y Z g₀) (V Y Z g₁)) :
    edgeTwoCell (horizontal (Edge.id (V X Y f)) d) = f ◁ edgeTwoCell d := by
  apply twoCellEquiv.injective
  exact homMk_ofEq (Edge.ofTruncated (X := sHom X Z)
    (((Edge.id (V X Y f)).toTruncated.tensor d.toTruncated).map
      ((SSet.truncation 2).map (sHomComp X Y Z)))) (compVertex f g₀) (compVertex f g₁)

private theorem fills_iff [Quasicategory (sHom X Y)] {a b : of X ⟶ of Y}
    (e : (sHom X Y).Edge (V X Y a) (V X Y b))
    (d : (sHom X Y).Edge (V X Y b) (V X Y a)) :
    Nonempty (Edge.CompStruct e d (Edge.id (V X Y a))) ↔
      edgeTwoCell e ≫ edgeTwoCell d = 𝟙 a := by
  rw [← twoCellEquiv.injective.eq_iff]
  change _ ↔ homMk e ≫ homMk d = 𝟙 _
  rw [← HomotopyCategory.homMk_id]
  exact ⟨fun ⟨t⟩ ↦ HomotopyCategory.homMk_comp_homMk t,
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq⟩

/-- Composition with the first source and last target identified and the two
middle vertices related by associativity. -/
private theorem normalized_iff [Quasicategory (sHom X Y)] {a b c d t : of X ⟶ of Y}
    (e : (sHom X Y).Edge (V X Y a) (V X Y b))
    (k : (sHom X Y).Edge (V X Y c) (V X Y d))
    (ha : a = t) (h : b = c) (hd : d = t) :
    Nonempty (Edge.CompStruct
      (e.ofEq (congrArg (V X Y) ha) (congrArg (V X Y) h))
      (k.ofEq (congrArg (V X Y) (Eq.refl c)) (congrArg (V X Y) hd))
      (Edge.id (V X Y t))) ↔
    edgeTwoCell e ≫ eqToHom h ≫ edgeTwoCell k = eqToHom ha ≫ eqToHom hd.symm := by
  subst a b d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact fills_iff e k

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

/-- The first spine edge of the left triangle. -/
@[expose]
def leftFirst := (horizontal η (Edge.id (V X Y f))).ofEq
  (congrArg (V X Y) (Category.id_comp f)) (congrArg (V X Y) (Category.assoc f g f))

/-- The second spine edge of the left triangle. -/
@[expose]
def leftSecond := (horizontal (Edge.id (V X Y f)) ε).ofEq
  rfl (congrArg (V X Y) (Category.comp_id f))

/-- The first spine edge of the right triangle. -/
@[expose]
def rightFirst := (horizontal (Edge.id (V Y X g)) η).ofEq
  (congrArg (V Y X) (Category.comp_id g)) (congrArg (V Y X) (Category.assoc g f g).symm)

/-- The second spine edge of the right triangle. -/
@[expose]
def rightSecond := (horizontal ε (Edge.id (V Y X g))).ofEq
  rfl (congrArg (V Y X) (Category.id_comp g))

/-- Triangle with long edge the degeneracy of the left adjoint. -/
@[expose]
def LeftFiller :=
  Edge.CompStruct (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))

/-- Triangle with long edge the degeneracy of the right adjoint. -/
@[expose]
def RightFiller :=
  Edge.CompStruct (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))

variable [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]

omit [Quasicategory (sHom Y X)] in
private theorem left_iff :
    Nonempty (LeftFiller f g η ε) ↔
      Bicategory.leftZigzag (edgeTwoCell η) (edgeTwoCell ε) = (λ_ f).hom ≫ (ρ_ f).inv := by
  have h := normalized_iff (horizontal η (Edge.id (V X Y f)))
    (horizontal (Edge.id (V X Y f)) ε) (Category.id_comp f) (Category.assoc f g f)
      (Category.comp_id f)
  erw [post_cell η f, pre_cell f ε] at h
  simp [Bicategory.leftZigzag, bicategoricalComp]
  exact h

omit [Quasicategory (sHom X Y)] in
private theorem right_iff :
    Nonempty (RightFiller f g η ε) ↔
      Bicategory.rightZigzag (edgeTwoCell η) (edgeTwoCell ε) = (ρ_ g).hom ≫ (λ_ g).inv := by
  have h := normalized_iff (horizontal (Edge.id (V Y X g)) η)
    (horizontal ε (Edge.id (V Y X g))) (Category.comp_id g) (Category.assoc g f g).symm
      (Category.id_comp g)
  erw [pre_cell g η, post_cell ε g] at h
  simp [Bicategory.rightZigzag, bicategoricalComp]
  exact h

/-- Realizability of the two prescribed triangle boundaries. No assumption
on the two endomorphism homs or on individual eligibility is needed. -/
theorem exists_adjunction_iff :
    (∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η ∧ a.counit = edgeTwoCell ε) ↔
      Nonempty (LeftFiller f g η ε × RightFiller f g η ε) := by
  rw [nonempty_prod, left_iff, right_iff]
  constructor
  · rintro ⟨a, hu, hc⟩
    erw [← hu, ← hc]
    exact ⟨a.left_triangle, a.right_triangle⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨_, _, hl, hr⟩, rfl, rfl⟩

end AdjunctionTriangles

open MonoidalCategory AdjunctionTriangles

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "W" => (eligibleCounitRepresentatives f g : SSet)

/-- Both boundaries of the pair at this vertex have actual fillers. -/
@[expose]
def HasAdjunctionTriangles (z : (U ⊗ W) _⦋0⦌) : Prop :=
  let η := cylinderMappingFiberVertexEquiv _ _ ((fst U W).app _ z).val
  let ε := cylinderMappingFiberVertexEquiv _ _ ((snd U W).app _ z).val
  Nonempty (LeftFiller f g η ε × RightFiller f g η ε)

/-- On a vertex the component test exactly detects simultaneous realizability. -/
theorem jointAdjunctionComponent_mk_iff (z : (U ⊗ W) _⦋0⦌) :
    jointAdjunctionComponent f g (π₀.mk z) ↔ HasAdjunctionTriangles f g z := by
  unfold jointAdjunctionComponent HasAdjunctionTriangles
  simp only [eligibleUnitComponentsEquiv_val, eligibleCounitComponentsEquiv_val, mapπ₀_mk,
    unitMappingComponentsEquiv, counitMappingComponentsEquiv]
  erw [cylinderMappingFiberTwoCellEquiv_mk (a := 𝟙 (of X)) (b := f ≫ g)
    ((fst U W).app _ z).val, cylinderMappingFiberTwoCellEquiv_mk (a := g ≫ f) (b := 𝟙 (of Y))
    ((snd U W).app _ z).val]
  exact AdjunctionTriangles.exists_adjunction_iff f g _ _

/-- Factorization of a pair of families tests the actual two triangle boundaries
at every vertex. There is no requirement of a simplicial family of fillers. -/
theorem factors_jointAdjunctionRepresentatives_iff_fillers {T : SSet.{v}} (m : T ⟶ U ⊗ W) :
    (∃ t : T ⟶ (jointAdjunctionRepresentatives f g : SSet),
      t ≫ (jointAdjunctionRepresentatives f g).ι = m) ↔
      ∀ x : T _⦋0⦌, HasAdjunctionTriangles f g (m.app _ x) := by
  rw [jointAdjunctionRepresentatives, factors_componentSubcomplex_iff]
  exact forall_congr' fun x ↦ jointAdjunctionComponent_mk_iff f g (m.app _ x)

/-- Postcomposition on the individual eligible representatives preserves and
reflects the existence of both triangles. No identification of filler spaces
is asserted. -/
theorem hasAdjunctionTriangles_map_iff {D : Type w} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D)
    [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
    [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
    (hXX : categoricalEquivalences (F.map X X)) (hXY : categoricalEquivalences (F.map X Y))
    (hYX : categoricalEquivalences (F.map Y X)) (hYY : categoricalEquivalences (F.map Y Y))
    (z : (U ⊗ W) _⦋0⦌) :
    HasAdjunctionTriangles f g z ↔
      HasAdjunctionTriangles ((mapHom F X Y).obj f) ((mapHom F Y X).obj g)
        (((eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY) ⊗ₘ
          (eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY)).app _ z) := by
  rw [← jointAdjunctionComponent_mk_iff, ← jointAdjunctionComponent_mk_iff, ← mapπ₀_mk]
  exact jointAdjunctionComponent_iff f g F hXX hXY hYX hYY _

end

end LeanFormalizations.InfinityCosmos
