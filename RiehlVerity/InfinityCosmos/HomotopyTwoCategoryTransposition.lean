module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryBinaryProduct

/-!
# Joint 2-naturality of exponential transposition

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.4.5(ii), print pp. 34–35
([author PDF](https://math.jhu.edu/~eriehl/elements.pdf#page=49)).
We compare the two transposition functors on simultaneous variations of both input maps,
the uncurried map, and the target map. The native hom comparisons send all four slots to a
common simplicial parameter. Compatibility with the monoidal comparison then reduces the
two equalities of functors to enriched naturality on simplices.

We use these Mathlib APIs.

* Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro) prove
  [compatibility with composition of 1-cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L184-L197)
  and give [native horizontal composition with endpoint transports and interchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L255-L278).
  Kim Morrison (copyright (c) 2021) gives the [composition under change of enrichment](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L116-L126).
* Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright (c) 2019
  Kim Morrison and Adam Topaz) establish the [cartesian pairing laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L232-L311)
  and the [monoidal comparison with pairing and projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L914-L924).
* Joël Riou (copyright (c) 2025) gives the [monoidal structure of the homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L395-L408).
  The [simplicial vertex equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
  is due to Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou),
  and Joël Riou (copyright (c) 2024) gives the [degreewise tensor and projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/FunctorCategory.lean#L64-L75).
* Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison) give the
  [product projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L170-L182)
  and [functor pairing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L260-L276).
  The [chosen product in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Cat.lean#L48-L61)
  is due to Nicolas Rolland (copyright (c) 2024).
  Yury Kudryashov (copyright (c) 2019) [bundles functors as morphisms in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L68-L89).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory SimplicialCategory
open CartesianMonoidalCategory (fst snd lift)

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Joint composition in the native hom-categories. -/
def nativeCompositionFunctor (X Y Z : C) :
    (of X ⟶ of Y) × (of Y ⟶ of Z) ⥤ (of X ⟶ of Z) where
  obj p := p.1 ≫ p.2
  map α := CatEnrichedOrdinary.hComp α.1 α.2
  map_id p := CatEnrichedOrdinary.id_hComp_id p.1 p.2
  map_comp α β := (CatEnrichedOrdinary.hComp_comp α.1 β.1 α.2 β.2).symm

/-- On 1-cells the composition functor is ordinary composition. -/
@[simp]
theorem nativeCompositionFunctor_obj {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (nativeCompositionFunctor X Y Z).obj (ofHom f, ofHom g) = ofHom (f ≫ g) :=
  rfl

/-- On 2-cells the composition functor is native horizontal composition, with the
endpoint transports in `CatEnrichedOrdinary.hComp`. -/
@[simp]
theorem nativeCompositionFunctor_map {X Y Z : C}
    {p q : (of X ⟶ of Y) × (of Y ⟶ of Z)} (α : p ⟶ q) :
    (nativeCompositionFunctor X Y Z).map α = CatEnrichedOrdinary.hComp α.1 α.2 :=
  rfl

/-- Native joint composition agrees with the induced functor of simplicial composition. -/
theorem nativeCompositionFunctor_comp_homFunctor (X Y Z : C) :
    nativeCompositionFunctor X Y Z ⋙ homFunctor X Z =
      (homFunctor X Y).prod (homFunctor Y Z) ⋙
        (Functor.LaxMonoidal.μ SSet.hoFunctor (sHom X Y) (sHom Y Z)).toFunctor ⋙
        SSet.mapHomotopyCategory (sHomComp X Y Z) := by
  exact CategoryTheory.Functor.ext
    (fun p ↦ CatEnrichedOrdinary.homEquiv_comp p.1 p.2) (fun _ _ _ ↦ rfl)

/-- Native joint composition is the functor induced by the simplicial composition map. -/
theorem nativeCompositionFunctor_eq_binarySimplicialHomFunctor (X Y Z : C) :
    nativeCompositionFunctor X Y Z = binarySimplicialHomFunctor (sHomComp X Y Z) := by
  apply homFunctor_comp_injective X Z
  dsimp only
  rw [nativeCompositionFunctor_comp_homFunctor, binarySimplicialHomFunctor_comp_homFunctor]

-- Use bundled morphisms here so that pairing and the monoidal comparison use the
-- same chosen products in Cat.
private def InducedBy {G : Cat.{v, v}} {P : SSet.{v}} {X Y : C}
    (t : G ⟶ SSet.hoFunctor.obj P) (F : G ⥤ (of X ⟶ of Y)) (a : P ⟶ sHom X Y) : Prop :=
  F.toCatHom ≫ (homFunctor X Y).toCatHom = t ≫ SSet.hoFunctor.map a

private theorem InducedBy.binary {G : Cat.{v, v}} {P : SSet.{v}} {A B X Y E F : C}
    {t : G ⟶ SSet.hoFunctor.obj P} {p : G ⥤ (of A ⟶ of B)} {q : G ⥤ (of X ⟶ of Y)}
    {a : P ⟶ sHom A B} {b : P ⟶ sHom X Y}
    (hp : InducedBy t p a) (hq : InducedBy t q b)
    (m : sHom A B ⊗ sHom X Y ⟶ sHom E F) :
    InducedBy t (p.prod' q ⋙ binarySimplicialHomFunctor m) (lift a b ≫ m) := by
  let M : Cat.of (of A ⟶ of B) ⊗ Cat.of (of X ⟶ of Y) ⟶ Cat.of (of E ⟶ of F) :=
    (binarySimplicialHomFunctor m).toCatHom
  have hm : M ≫ (homFunctor E F).toCatHom =
      ((homFunctor A B).toCatHom ⊗ₘ (homFunctor X Y).toCatHom) ≫
        Functor.LaxMonoidal.μ SSet.hoFunctor (sHom A B) (sHom X Y) ≫ SSet.hoFunctor.map m :=
    congrArg Functor.toCatHom (binarySimplicialHomFunctor_comp_homFunctor m)
  unfold InducedBy at hp hq
  change (lift p.toCatHom q.toCatHom ≫ M) ≫ (homFunctor E F).toCatHom = _
  rw [Category.assoc, hm, CartesianMonoidalCategory.lift_map_assoc, hp, hq,
    ← CartesianMonoidalCategory.comp_lift, Category.assoc, Functor.Monoidal.lift_μ_assoc,
    SSet.hoFunctor.map_comp]

private theorem InducedBy.comp {G : Cat.{v, v}} {P : SSet.{v}} {X Y Z : C}
    {t : G ⟶ SSet.hoFunctor.obj P} {p : G ⥤ (of X ⟶ of Y)} {q : G ⥤ (of Y ⟶ of Z)}
    {a : P ⟶ sHom X Y} {b : P ⟶ sHom Y Z}
    (hp : InducedBy t p a) (hq : InducedBy t q b) :
    InducedBy t (p.prod' q ⋙ nativeCompositionFunctor X Y Z) (lift a b ≫ sHomComp X Y Z) := by
  rw [nativeCompositionFunctor_eq_binarySimplicialHomFunctor]
  exact hp.binary hq _

private theorem InducedBy.iso {G : Cat.{v, v}} {P : SSet.{v}} {X Y A B : C}
    {t : G ⟶ SSet.hoFunctor.obj P} {p : G ⥤ (of X ⟶ of Y)} {a : P ⟶ sHom X Y}
    (hp : InducedBy t p a) (i : sHom X Y ≅ sHom A B) :
    InducedBy t (p ⋙ (homIsoOfSimplicialIso i).hom.toFunctor) (a ≫ i.hom) := by
  have h := congrArg Functor.toCatHom (homIsoOfSimplicialIso_hom_comp_homFunctor i)
  change (homIsoOfSimplicialIso i).hom ≫ (homFunctor A B).toCatHom =
    (homFunctor X Y).toCatHom ≫ SSet.hoFunctor.map i.hom at h
  change (p.toCatHom ≫ (homIsoOfSimplicialIso i).hom) ≫ (homFunctor A B).toCatHom = _
  rw [Category.assoc, h, ← Category.assoc, hp, Category.assoc, SSet.hoFunctor.map_comp]

private theorem InducedBy.eq {G : Cat.{v, v}} {P : SSet.{v}} {X Y : C}
    {t : G ⟶ SSet.hoFunctor.obj P} {p q : G ⥤ (of X ⟶ of Y)} {a : P ⟶ sHom X Y}
    (hp : InducedBy t p a) (hq : InducedBy t q a) : p = q :=
  homFunctor_comp_injective X Y (congrArg Cat.Hom.toFunctor (hp.trans hq.symm))

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)

/-- The joint action on powers in the native hom-categories, contravariant in the exponent
and covariant in the target. -/
def powerFunctor (B' B D D' : C) :
    (of B' ⟶ of B) × (of D ⟶ of D') ⥤
      (of (S.exponential B D).obj ⟶ of (S.exponential B' D').obj) :=
  binarySimplicialHomFunctor ((S.exponential B D).actionHom (S.exponential B' D'))

/-- The native power functor is the homotopy category of the joint simplicial power action
under the binary comparison and the native hom comparisons. -/
theorem powerFunctor_comp_homFunctor (B' B D D' : C) :
    powerFunctor S B' B D D' ⋙ homFunctor (S.exponential B D).obj (S.exponential B' D').obj =
      (homFunctor B' B).prod (homFunctor D D') ⋙
        (Functor.LaxMonoidal.μ SSet.hoFunctor (sHom B' B) (sHom D D')).toFunctor ⋙
        SSet.mapHomotopyCategory ((S.exponential B D).actionHom (S.exponential B' D')) :=
  binarySimplicialHomFunctor_comp_homFunctor _

/-- On 1-cells the native power functor is the ordinary power map defined by evaluation
and transposition. -/
@[simp]
theorem powerFunctor_obj {B' B D D' : C} (a : B' ⟶ B) (b : D ⟶ D') :
    (powerFunctor S B' B D D').obj (ofHom a, ofHom b) =
      ofHom ((S.exponential B D).action (S.exponential B' D') a b) := by
  let T := S.exponential B D
  let U := S.exponential B' D'
  apply (homFunctor_obj_bijective T.obj U.obj).injective
  rw [← Functor.comp_obj, powerFunctor_comp_homFunctor]
  exact congrArg (fun f ↦ SSet.HomotopyCategory.mk ((sHom T.obj U.obj).unitHomEquiv f))
    (T.vertex_actionHom U a b)

/-- The common domain of the two joint transposition equations. Its four slots vary the
first input, second input, uncurried map and target, respectively. -/
abbrev TranspositionInputs (X' X B' B D D' : C) :=
  ((of X' ⟶ of X) × (of B' ⟶ of B)) × ((of (X ⨯ B) ⟶ of D) × (of D ⟶ of D'))

variable {X' X B' B D D' : C}

namespace TranspositionInputs

/-- Projection onto the first input variation. -/
abbrev firstInput : TranspositionInputs X' X B' B D D' ⥤ (of X' ⟶ of X) :=
  CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- Projection onto the second input variation. -/
abbrev secondInput : TranspositionInputs X' X B' B D D' ⥤ (of B' ⟶ of B) :=
  CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _

/-- Projection onto the uncurried map. -/
abbrev uncurriedInput : TranspositionInputs X' X B' B D D' ⥤ (of (X ⨯ B) ⟶ of D) :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- Projection onto the target variation. -/
abbrev targetInput : TranspositionInputs X' X B' B D D' ⥤ (of D ⟶ of D') :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _

end TranspositionInputs

open TranspositionInputs

variable (X' X B' B D D')

/-- Compose the product of the input variations with the uncurried map and target variation. -/
def uncurriedCompositeFunctor (K : InfinityCosmos C) :
    TranspositionInputs X' X B' B D D' ⥤ (of (X' ⨯ B') ⟶ of D') :=
  (((firstInput.prod' secondInput ⋙ binaryProductFunctor K X' B' X B).prod' uncurriedInput ⋙
    nativeCompositionFunctor (X' ⨯ B') (X ⨯ B) D).prod' targetInput) ⋙
    nativeCompositionFunctor (X' ⨯ B') D D'

/-- Compose the first input variation with the right transpose and the power action. -/
def curriedCompositeFunctor :
    TranspositionInputs X' X B' B D D' ⥤ (of X' ⟶ of (S.exponential B' D').obj) :=
  ((firstInput.prod' (uncurriedInput ⋙ (transposeIso S X B D).hom.toFunctor) ⋙
    nativeCompositionFunctor X' X (S.exponential B D).obj).prod'
      (secondInput.prod' targetInput ⋙ powerFunctor S B' B D D')) ⋙
    nativeCompositionFunctor X' (S.exponential B D).obj (S.exponential B' D').obj

/-- Compose the second input variation with the left transpose and the power action. -/
def curriedLeftCompositeFunctor :
    TranspositionInputs X' X B' B D D' ⥤ (of B' ⟶ of (S.exponential X' D').obj) :=
  ((secondInput.prod' (uncurriedInput ⋙ (transposeLeftIso S X B D).hom.toFunctor) ⋙
    nativeCompositionFunctor B' B (S.exponential X D).obj).prod'
      (firstInput.prod' targetInput ⋙ powerFunctor S X' X D D')) ⋙
    nativeCompositionFunctor B' (S.exponential X D).obj (S.exponential X' D').obj

private def homotopyPair {G : Cat.{v, v}} {A B : SSet.{v}}
    (p : G ⟶ SSet.hoFunctor.obj A) (q : G ⟶ SSet.hoFunctor.obj B) :
    G ⟶ SSet.hoFunctor.obj (A ⊗ B) :=
  lift p q ≫ Functor.LaxMonoidal.μ SSet.hoFunctor A B

@[reassoc]
private theorem homotopyPair_fst {G : Cat.{v, v}} {A B : SSet.{v}}
    (p : G ⟶ SSet.hoFunctor.obj A) (q : G ⟶ SSet.hoFunctor.obj B) :
    homotopyPair p q ≫ SSet.hoFunctor.map (fst A B) = p := by
  simp only [homotopyPair, Category.assoc, Functor.Monoidal.μ_fst, CartesianMonoidalCategory.lift_fst]

@[reassoc]
private theorem homotopyPair_snd {G : Cat.{v, v}} {A B : SSet.{v}}
    (p : G ⟶ SSet.hoFunctor.obj A) (q : G ⟶ SSet.hoFunctor.obj B) :
    homotopyPair p q ≫ SSet.hoFunctor.map (snd A B) = q := by
  simp only [homotopyPair, Category.assoc, Functor.Monoidal.μ_snd, CartesianMonoidalCategory.lift_snd]

private abbrev TranspositionParameter :=
  (sHom X' X ⊗ sHom B' B) ⊗ (sHom (X ⨯ B) D ⊗ sHom D D')

private abbrev firstProjection :
    TranspositionParameter X' X B' B D D' ⟶ sHom X' X :=
  fst _ _ ≫ fst _ _

private abbrev secondProjection :
    TranspositionParameter X' X B' B D D' ⟶ sHom B' B :=
  fst _ _ ≫ snd _ _

private abbrev uncurriedProjection :
    TranspositionParameter X' X B' B D D' ⟶ sHom (X ⨯ B) D :=
  snd _ _ ≫ fst _ _

private abbrev targetProjection :
    TranspositionParameter X' X B' B D D' ⟶ sHom D D' :=
  snd _ _ ≫ snd _ _

private def transpositionParameterFunctor :
    Cat.of (TranspositionInputs X' X B' B D D') ⟶
      SSet.hoFunctor.obj (TranspositionParameter X' X B' B D D') :=
  homotopyPair
    (homotopyPair (firstInput.toCatHom ≫ (homFunctor X' X).toCatHom)
      (secondInput.toCatHom ≫ (homFunctor B' B).toCatHom))
    (homotopyPair (uncurriedInput.toCatHom ≫ (homFunctor (X ⨯ B) D).toCatHom)
      (targetInput.toCatHom ≫ (homFunctor D D').toCatHom))

private theorem inducedBy_firstInput :
    InducedBy (transpositionParameterFunctor X' X B' B D D') firstInput
      (firstProjection X' X B' B D D') := by
  unfold InducedBy firstProjection transpositionParameterFunctor
  rw [Functor.map_comp, homotopyPair_fst_assoc, homotopyPair_fst]

private theorem inducedBy_secondInput :
    InducedBy (transpositionParameterFunctor X' X B' B D D') secondInput
      (secondProjection X' X B' B D D') := by
  unfold InducedBy secondProjection transpositionParameterFunctor
  rw [Functor.map_comp, homotopyPair_fst_assoc, homotopyPair_snd]

private theorem inducedBy_uncurriedInput :
    InducedBy (transpositionParameterFunctor X' X B' B D D') uncurriedInput
      (uncurriedProjection X' X B' B D D') := by
  unfold InducedBy uncurriedProjection transpositionParameterFunctor
  rw [Functor.map_comp, homotopyPair_snd_assoc, homotopyPair_fst]

private theorem inducedBy_targetInput :
    InducedBy (transpositionParameterFunctor X' X B' B D D') targetInput
      (targetProjection X' X B' B D D') := by
  unfold InducedBy targetProjection transpositionParameterFunctor
  rw [Functor.map_comp, homotopyPair_snd_assoc, homotopyPair_snd]

private def uncurriedCompositeMap (K : InfinityCosmos C) :
    TranspositionParameter X' X B' B D D' ⟶ sHom (X' ⨯ B') D' :=
  lift (lift (lift (firstProjection X' X B' B D D') (secondProjection X' X B' B D D') ≫
      SimplicialBinaryProduct.mapHom K X' B' X B) (uncurriedProjection X' X B' B D D') ≫
        sHomComp (X' ⨯ B') (X ⨯ B) D) (targetProjection X' X B' B D D') ≫
    sHomComp (X' ⨯ B') D D'

private theorem inducedBy_uncurriedComposite (K : InfinityCosmos C) :
    InducedBy (transpositionParameterFunctor X' X B' B D D')
      (uncurriedCompositeFunctor X' X B' B D D' K) (uncurriedCompositeMap X' X B' B D D' K) :=
  (((inducedBy_firstInput X' X B' B D D').binary (inducedBy_secondInput X' X B' B D D')
      (SimplicialBinaryProduct.mapHom K X' B' X B)).comp
      (inducedBy_uncurriedInput X' X B' B D D')).comp (inducedBy_targetInput X' X B' B D D')

/-- Right transposition is jointly 2-natural in both inputs and the target.
This is an equality of functors on the product of all four native hom-categories. -/
theorem transpose_naturality :
    uncurriedCompositeFunctor X' X B' B D D' K ⋙ (transposeIso S X' B' D').hom.toFunctor =
      curriedCompositeFunctor S X' X B' B D D' := by
  have left := (inducedBy_uncurriedComposite X' X B' B D D' K).iso (S.transpose X' B' D')
  have right := ((inducedBy_firstInput X' X B' B D D').comp
      ((inducedBy_uncurriedInput X' X B' B D D').iso (S.transpose X B D))).comp
    ((inducedBy_secondInput X' X B' B D D').binary (inducedBy_targetInput X' X B' B D D')
      ((S.exponential B D).actionHom (S.exponential B' D')))
  change InducedBy (transpositionParameterFunctor X' X B' B D D')
    (curriedCompositeFunctor S X' X B' B D D') _ at right
  refine left.eq ?_
  convert right using 1
  ext n p
  exact S.transpose_naturality_app n p.1.1 p.1.2 p.2.1 p.2.2

/-- Left transposition using the same chosen product is jointly 2-natural in both inputs
and the target, as an equality of functors on the four native hom-categories. -/
theorem transposeLeft_naturality :
    uncurriedCompositeFunctor X' X B' B D D' K ⋙ (transposeLeftIso S X' B' D').hom.toFunctor =
      curriedLeftCompositeFunctor S X' X B' B D D' := by
  have left := (inducedBy_uncurriedComposite X' X B' B D D' K).iso (S.transposeLeft X' B' D')
  have right := ((inducedBy_secondInput X' X B' B D D').comp
      ((inducedBy_uncurriedInput X' X B' B D D').iso (S.transposeLeft X B D))).comp
    ((inducedBy_firstInput X' X B' B D D').binary (inducedBy_targetInput X' X B' B D D')
      ((S.exponential X D).actionHom (S.exponential X' D')))
  change InducedBy (transpositionParameterFunctor X' X B' B D D')
    (curriedLeftCompositeFunctor S X' X B' B D D') _ at right
  refine left.eq ?_
  convert right using 1
  ext n p
  exact S.transposeLeft_naturality_app n p.1.1 p.1.2 p.2.1 p.2.2

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
