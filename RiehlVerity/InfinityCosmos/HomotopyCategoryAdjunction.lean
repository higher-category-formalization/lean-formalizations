module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjunctions on homotopy categories

Riehl–Verity, *Elements*, [Exercise 2.1.iv][ex]. Apply postcomposition
to the specified adjunction in the homotopy 2-category. Then restrict
along the inverses of the hom comparisons to get an ordinary adjunction
on the actual homotopy categories of the functor spaces, as in
[Proposition 2.1.7(ii)][probe]. At the terminal probe these are the
homotopy categories of [Definition 1.4.11][def].

[ex]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=61
[probe]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=55
[def]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=51

Mathlib APIs (Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`).
[Bicategorical whiskering and adjunctions][bic] by Yuma Mizuno and
Fernando Chu, [restriction][res] by Kim Morrison, [ordinary adjunctions][adj]
by Reid Barton, Johan Commelin and Bhavik Mehta, and [equivalence transport][equiv]
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn.

[bic]: https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory
[res]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Restrict.lean#L42-L81
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L672-L677
[equiv]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Equivalence.lean#L717-L737
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

section

variable {D : Type u} [Bicategory.{w, v} D] {A B : D} {f : A ⟶ B} {g : B ⟶ A}

/-- Whisker both given cells, retaining the associators and unitors. -/
def whiskeredAdjunction (X : D) (a : Bicategory.Adjunction f g) :
    CategoryTheory.Adjunction (postcomp X f) (postcomp X g) where
  unit := (rightUnitorNatIso X A).inv ≫ (postcomposing X A A).map a.unit ≫
    (associatorNatIsoLeft X f g).inv
  counit := (associatorNatIsoLeft X g f).hom ≫ (postcomposing X B B).map a.counit ≫
    (rightUnitorNatIso X B).hom
  left_triangle_components x := by
    change ((ρ_ x).inv ≫ x ◁ a.unit ≫ (α_ x f g).inv) ▷ f ≫
      (α_ (x ≫ f) g f).hom ≫ (x ≫ f) ◁ a.counit ≫ (ρ_ (x ≫ f)).hom = 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ x ◁ leftZigzag a.unit a.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by rw [a.left_triangle]; bicategory
  right_triangle_components y := by
    change ((ρ_ (y ≫ g)).inv ≫ (y ≫ g) ◁ a.unit ≫ (α_ (y ≫ g) f g).inv) ≫
      ((α_ y g f).hom ≫ y ◁ a.counit ≫ (ρ_ y).hom) ▷ g = 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ y ◁ rightZigzag a.unit a.counit ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = _ := by rw [a.right_triangle]; bicategory

end

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}
    (K : InfinityCosmos C) (X : C) {f : A ⟶ B} {g : B ⟶ A}

/-- The native functor on hFun induced by simplicial postcomposition. -/
abbrev onHomotopyCategory (X : C) (f : A ⟶ B) :
    (sHom X A).HomotopyCategory ⥤ (sHom X B).HomotopyCategory :=
  SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} X).map f)

/-- Return from the native homotopy category to the corresponding hom of hK. -/
abbrev homComparisonInverse (X A : C) := (homFunctor X A).asEquivalence.inverse

/-- The postcomposition square viewed along the inverse hom comparisons. -/
def homComparisonInversePostcompIso (K : InfinityCosmos C) (X : C) (f : A ⟶ B) :
    homComparisonInverse X A ⋙ postcomp (of X) (ofHom f) ≅
      onHomotopyCategory X f ⋙ homComparisonInverse X B := by
  letI := K.functorSpaceQuasicategory X A
  have i : postcomp (of X) (ofHom f) ⋙ homFunctor X B ≅
      homFunctor X A ⋙ onHomotopyCategory X f :=
    eqToIso (postcomp_comp_homFunctor X f)
  exact Iso.isoCompInverse (H := (homFunctor X B).asEquivalence)
    ((Functor.associator _ _ _) ≪≫
      Iso.inverseCompIso (G := (homFunctor X A).asEquivalence) i)

/-- The ordinary adjunction of Elements 2.1.7(ii) at any probe. -/
def homotopyCategoryAdjunction (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    CategoryTheory.Adjunction (onHomotopyCategory X f) (onHomotopyCategory X g) :=
  (whiskeredAdjunction (of X) a).restrictFullyFaithful
    (.ofFullyFaithful (homComparisonInverse X A)) (.ofFullyFaithful (homComparisonInverse X B))
    (homComparisonInversePostcompIso K X f) (homComparisonInversePostcompIso K X g)

/-- On comparison with the hom-category, the unit is exactly the whiskered
input unit followed by the changes of endpoints. -/
theorem homotopyCategoryAdjunction_unit (a : Bicategory.Adjunction (ofHom f) (ofHom g))
    (x : (sHom X A).HomotopyCategory) :
    (homComparisonInverse X A).map ((homotopyCategoryAdjunction K X a).unit.app x) =
      (whiskeredAdjunction (of X) a).unit.app ((homComparisonInverse X A).obj x) ≫
        (postcomp (of X) (ofHom g)).map ((homComparisonInversePostcompIso K X f).hom.app x) ≫
        (homComparisonInversePostcompIso K X g).hom.app ((onHomotopyCategory X f).obj x) :=
  CategoryTheory.Adjunction.map_restrictFullyFaithful_unit_app _ _ _ _ _ _

/-- The counit has the inverse changes of endpoints before the whiskered
input counit. -/
theorem homotopyCategoryAdjunction_counit (a : Bicategory.Adjunction (ofHom f) (ofHom g))
    (y : (sHom X B).HomotopyCategory) :
    (homComparisonInverse X B).map ((homotopyCategoryAdjunction K X a).counit.app y) =
      (homComparisonInversePostcompIso K X f).inv.app ((onHomotopyCategory X g).obj y) ≫
        (postcomp (of X) (ofHom f)).map ((homComparisonInversePostcompIso K X g).inv.app y) ≫
        (whiskeredAdjunction (of X) a).counit.app ((homComparisonInverse X B).obj y) :=
  CategoryTheory.Adjunction.map_restrictFullyFaithful_counit_app _ _ _ _ _ _

/-- At each probe both induced cells are invertible if the input cells
are invertible. Use precisely this adjunction for the equivalence. -/
def homotopyCategoryEquivalence (a : Bicategory.Adjunction (ofHom f) (ofHom g))
    [IsIso a.unit] [IsIso a.counit] :
    CategoryTheory.Equivalence (sHom X A).HomotopyCategory (sHom X B).HomotopyCategory := by
  let hu (x) : IsIso ((homotopyCategoryAdjunction K X a).unit.app x) := by
    suffices IsIso ((homComparisonInverse X A).map
        ((homotopyCategoryAdjunction K X a).unit.app x)) from
      (homFunctor X A).asEquivalence.fullyFaithfulInverse.isIso_of_isIso_map _
    rw [homotopyCategoryAdjunction_unit K X a x]
    have h (z : of X ⟶ of A) : IsIso ((whiskeredAdjunction (of X) a).unit.app z) := by
      change IsIso ((ρ_ z).inv ≫ z ◁ a.unit ≫ (α_ z (ofHom f) (ofHom g)).inv)
      infer_instance
    infer_instance
  let hc (y) : IsIso ((homotopyCategoryAdjunction K X a).counit.app y) := by
    suffices IsIso ((homComparisonInverse X B).map
        ((homotopyCategoryAdjunction K X a).counit.app y)) from
      (homFunctor X B).asEquivalence.fullyFaithfulInverse.isIso_of_isIso_map _
    rw [homotopyCategoryAdjunction_counit K X a y]
    have h (z : of X ⟶ of B) : IsIso ((whiskeredAdjunction (of X) a).counit.app z) := by
      change IsIso ((α_ z (ofHom g) (ofHom f)).hom ≫ z ◁ a.counit ≫ (ρ_ z).hom)
      infer_instance
    infer_instance
  exact (homotopyCategoryAdjunction K X a).toEquivalence

/-- Probe with the conical terminal object from the ∞-cosmos axioms. -/
abbrev terminalProbe (K : InfinityCosmos C) : C :=
  letI : HasConicalTerminal SSet.{v} C := K.terminal
  ⊤_ C

/-- Elements 1.4.11. The homotopy category of the underlying quasicategory. -/
abbrev underlyingHomotopyCategory (K : InfinityCosmos C) (A : C) :=
  (sHom (terminalProbe K) A).HomotopyCategory

/-- Elements 2.1.iv. An adjoint equivalence descends to an adjoint
equivalence of the underlying homotopy categories. -/
def descendAdjointEquivalence (e : Bicategory.Equivalence (of A) (of B)) :
    CategoryTheory.Equivalence (underlyingHomotopyCategory K A) (underlyingHomotopyCategory K B) :=
  let _ : IsIso e.adj.unit := e.unit.isIso_hom
  let _ : IsIso e.adj.counit := e.counit.isIso_hom
  homotopyCategoryEquivalence (A := A) (B := B) (f := e.hom) (g := e.inv) K (terminalProbe K) e.adj

/-- The descended adjunction uses the given unit and counit through the
representable construction. In particular neither cell is readjusted. -/
theorem descendAdjointEquivalence_toAdjunction (e : Bicategory.Equivalence (of A) (of B)) :
    (descendAdjointEquivalence K e).toAdjunction =
      homotopyCategoryAdjunction (A := A) (B := B) (f := e.hom) (g := e.inv)
        K (terminalProbe K) e.adj := rfl

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
