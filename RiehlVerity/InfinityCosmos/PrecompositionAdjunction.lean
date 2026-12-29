module

public import LeanFormalizations.InfinityCosmos.QuasicategoryEnrichedLimits
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryBinaryProduct
public import RiehlVerity.InfinityCosmos.InternalAdjunctionInitialFinal
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunctions by precomposition

[Riehl–Verity, Elements, Remark 2.1.8 and footnote 4][rv]. Reversing
1-cells only sends f ⊣ g to g* ⊣ f*. Here we construct the action on
Fun(−,D) and the adjunction on hFun(−,D). The two versions for powers
are already DiagramLimits.restrictionAdjunction and
InternalAdjunctionInitialFinal.restrictionAdjunction.

The endpoint transports follow [DiagramRestrictionAdjunction][diag].
The uncurrying calculation adapts [the covariant composition law][cov]
and the inverse comparison follows [the covariant hFun square][ho].
The actual action here uses the braiding, and the ordinary adjunction
uses the first mate correspondence.

Uses Mathlib's [enriched opposites][op] by Daniel Carranza, [closed
composition][closed] by Kim Morrison, Bhavik Mehta, Daniel Carranza
and Joël Riou, [strict adjunction transport][adj] by Yuma Mizuno and
Fernando Chu, [mates][mate] by Yuma Mizuno and Joël Riou,
[adjunctions from hom equivalences][mk] by Reid Barton, Johan Commelin
and Bhavik Mehta and [restriction][res] by Kim Morrison.
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=56
[diag]: https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/RiehlVerity/InfinityCosmos/DiagramRestrictionAdjunction.lean#L138-L165
[cov]: https://github.com/higher-category-formalization/lean-formalizations/blob/f0d3f8447e0d5ff828fb38e0c69f72968c314026/RiehlVerity/InfinityCosmos/RepresentableAdjunction.lean
[ho]: https://github.com/higher-category-formalization/lean-formalizations/blob/90d58f8d7de8948d2c656d07bd737656479d3069/RiehlVerity/InfinityCosmos/HomotopyCategoryAdjunction.lean
[op]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Opposite.lean#L67-L134
[closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L383-L405
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L384-L401
[mate]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L64-L86
[mk]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L435-L451
[res]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Restrict.lean#L42-L68
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory Opposite

universe v u w

namespace LeanFormalizations.InfinityCosmos.PrecompositionAdjunction

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (D : C) {A B : C}

/-- The native quasicategory of functors *into* D. -/
abbrev into (A : C) : SSet.QCat.{v} := ⟨sHom A D, K.functorSpaceQuasicategory A D⟩

/-- Actual simplicial precomposition, with no change of the functor spaces. -/
def pre (f : A ⟶ B) : into K D B ⟶ into K D A :=
  ObjectProperty.homMk (eHomWhiskerRight SSet.{v} f D)

private theorem uncurry_comp {X Y Z P Q : SSet.{v}}
    (m : X ⊗ P ⟶ Y) (n : Y ⊗ Q ⟶ Z) :
    uncurry ((curry m ⊗ₘ curry n) ≫ eComp SSet.{v} X Y Z) =
      (α_ X P Q).inv ≫ m ▷ Q ≫ n := by
  rw [SSet.eComp_eq_monoidalClosed_comp, MonoidalClosed.comp_eq, uncurry_natural_left,
    uncurry_curry, compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [← uncurry_eq, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
/-- Enriched precomposition. The braiding puts the indexing arrow first. -/
def enriched : EnrichedFunctor SSet.{v} Cᵒᵖ SSet.QCat.{v} where
  obj A := into K D A.unop
  map A B := curry ((β_ _ _).hom ≫ sHomComp B.unop A.unop D)
  map_id A := by
    change eId SSet.{v} A.unop ≫ curry ((β_ _ _).hom ≫ sHomComp A.unop A.unop D) =
      curry (ρ_ (sHom A.unop D)).hom
    rw [← curry_natural_left]
    congr 1
    ext n t
    exact congrArg (fun m ↦ m.app n t.1) (e_id_comp SSet.{v} A.unop D)
  map_comp A B E := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    change _ = uncurry ((curry _ ⊗ₘ curry _) ≫
      eComp SSet.{v} (sHom A.unop D) (sHom B.unop D) (sHom E.unop D))
    rw [uncurry_comp]
    ext n t
    rcases t with ⟨d, b, a⟩
    exact SimplicialCotensor.assoc_app (X := E.unop) (A := B.unop) (B := A.unop)
      (D := D) a b d


/-- The strict 2-functor on the enriched opposite. -/
abbrev action :
    StrictPseudofunctor (HomotopyTwoCategory Cᵒᵖ) (HomotopyTwoCategory SSet.QCat.{v}) :=
  mapEnriched (enriched K D)

set_option backward.isDefEq.respectTransparency false in
/-- The 1-cells of this action really are precomposition. -/
theorem action_map (f : A ⟶ B) :
    (action K D).map (opOneCell (ofHom f)) = ofHom (pre K D f) := by
  change (eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} f.op ≫
    (enriched K D).map (op B) (op A)) = pre K D f
  apply (Equiv.symm_apply_eq _).2
  change eHomEquiv SSet.{v} f ≫ curry ((β_ _ _).hom ≫ sHomComp A B D) =
    curry' (eHomWhiskerRight SSet.{v} f D)
  rw [← curry_natural_left, curry']
  congr 1

variable {f : A ⟶ B} {g : B ⟶ A}

/-- On parallel arrows, the direction of the 2-cell is unchanged. -/
def preCell {h : A ⟶ B} (c : ofHom f ⟶ ofHom h) :
    ofHom (pre K D f) ⟶ ofHom (pre K D h) :=
  eqToHom (action_map K D f).symm ≫ (action K D).map₂ (opTwoCell c) ≫
    eqToHom (action_map K D h)
/-- Precomposition by an identity is the identity. -/
theorem pre_id (A : C) : ofHom (pre K D (𝟙 A)) = 𝟙 (of (into K D A)) := by
  rw [← action_map]
  exact (action K D).map_id (of (op A))

/-- The two factors occur in reverse order. -/
theorem pre_comp {E : C} (f : A ⟶ B) (h : B ⟶ E) :
    ofHom (pre K D (f ≫ h)) = ofHom (pre K D h) ≫ ofHom (pre K D f) := by
  rw [← action_map, ← action_map, ← action_map]
  exact (action K D).map_comp (opOneCell (ofHom h)) (opOneCell (ofHom f))

open Bicategory

/-- Reversal transports both cells of the specified adjunction. -/
def onFun (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    Bicategory.Adjunction (ofHom (pre K D g)) (ofHom (pre K D f)) :=
  transportRightAdjoint
    (transportLeftAdjoint ((action K D).mapAdjunction (opAdjunction a))
      (eqToIso (action_map K D g).symm))
    (eqToIso (action_map K D f).symm)


set_option backward.isDefEq.respectTransparency false in
/-- The original unit, applied by precomposition, gives the new unit. -/
theorem onFun_unit (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    (onFun K D a).unit = eqToHom (pre_id K D A).symm ≫
      preCell K D (f := 𝟙 A) (h := f ≫ g) a.unit ≫ eqToHom (pre_comp K D f g) := by
  simp only [onFun, transportRightAdjoint, transportLeftAdjoint,
    StrictPseudofunctor.mapAdjunction_unit', opAdjunction_unit, preCell,
    eqToIso.inv, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The original counit gives the new counit, again without reversing 2-cells. -/
theorem onFun_counit (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    (onFun K D a).counit = eqToHom (pre_comp K D g f).symm ≫
      preCell K D (f := g ≫ f) (h := 𝟙 B) a.counit ≫ eqToHom (pre_id K D B) := by
  simp only [onFun, transportRightAdjoint, transportLeftAdjoint,
    StrictPseudofunctor.mapAdjunction_counit', opAdjunction_counit, preCell,
    eqToIso.hom, Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]


set_option backward.isDefEq.respectTransparency false in
/-- The precomposition adjunction in a hom category is the first
mate correspondence, read from right to left. -/
def onHom {L : Type u} [Bicategory.{w,v} L] {X Y : L} (Z : L) {p : X ⟶ Y} {q : Y ⟶ X}
    (a : Bicategory.Adjunction p q) :
    CategoryTheory.Adjunction (precomp Z q) (precomp Z p) :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ ↦ a.homEquiv₁.symm
    homEquiv_naturality_left_symm := by
      intro x' x y b c
      dsimp only [precomp] at *
      simp only [Equiv.symm_symm, Bicategory.Adjunction.homEquiv₁_apply,
        Bicategory.whiskerLeft_comp, Category.assoc]
    homEquiv_naturality_right := by
      intro x y y' b c
      dsimp only [precomp] at *
      simp only [Bicategory.Adjunction.homEquiv₁_symm_apply,
        Bicategory.whiskerLeft_comp, Category.assoc] }


/-- Actual precomposition after passage to homotopy categories. -/
abbrev preHo (f : A ⟶ B) :=
  SSet.mapHomotopyCategory (eHomWhiskerRight SSet.{v} f D)

/-- Read a homotopy class as a 2-cell in the original hom category. -/
abbrev back (A : C) := (homFunctor A D).asEquivalence.inverse

/-- The comparison square for the inverse equivalences on hom categories. -/
def preIso (K : InfinityCosmos C) (D : C) (f : A ⟶ B) :
    back D B ⋙ precomp (of D) (ofHom f) ≅ preHo D f ⋙ back D A := by
  letI := K.functorSpaceQuasicategory B D
  have i : precomp (of D) (ofHom f) ⋙ homFunctor A D ≅ homFunctor B D ⋙ preHo D f :=
    eqToIso (precomp_comp_homFunctor D f)
  exact Iso.isoCompInverse (H := (homFunctor A D).asEquivalence)
    ((Functor.associator _ _ _) ≪≫
      Iso.inverseCompIso (G := (homFunctor B D).asEquivalence) i)

/-- The contravariant version for hFun, on the functors induced by
the same two simplicial maps as in the quasicategory statement. -/
def onHFun (K : InfinityCosmos C) (D : C) (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    CategoryTheory.Adjunction (preHo D g) (preHo D f) :=
  (onHom (of D) a).restrictFullyFaithful
    (.ofFullyFaithful (back D A)) (.ofFullyFaithful (back D B))
    (preIso K D g) (preIso K D f)

/-- The unit in hFun recovers the unit of the mate correspondence. -/
theorem onHFun_unit (a : Bicategory.Adjunction (ofHom f) (ofHom g))
    (x : (sHom A D).HomotopyCategory) :
    (back D A).map ((onHFun K D a).unit.app x) =
      (onHom (of D) a).unit.app ((back D A).obj x) ≫
        (precomp (of D) (ofHom f)).map ((preIso K D g).hom.app x) ≫
        (preIso K D f).hom.app ((preHo D g).obj x) :=
  CategoryTheory.Adjunction.map_restrictFullyFaithful_unit_app _ _ _ _ _ _

/-- The counit in hFun recovers the counit under the inverse comparisons. -/
theorem onHFun_counit (a : Bicategory.Adjunction (ofHom f) (ofHom g))
    (y : (sHom B D).HomotopyCategory) :
    (back D B).map ((onHFun K D a).counit.app y) =
      (preIso K D g).inv.app ((preHo D f).obj y) ≫
        (precomp (of D) (ofHom g)).map ((preIso K D f).inv.app y) ≫
        (onHom (of D) a).counit.app ((back D B).obj y) :=
  CategoryTheory.Adjunction.map_restrictFullyFaithful_counit_app _ _ _ _ _ _

end

end LeanFormalizations.InfinityCosmos.PrecompositionAdjunction
