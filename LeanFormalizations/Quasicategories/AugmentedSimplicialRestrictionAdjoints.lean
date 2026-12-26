module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Both adjoints of augmented simplicial restriction

Cisinski 3.4.9, with the actual augmented-simplex presheaf category and
its equivalent triple category. The left augmentation uses the connected
components quotient; the right augmentation uses the singleton. The
extension comparisons include the actual degree-minus-one object and
the canonical degree-zero augmentation arrow.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Simplicial

universe u
namespace SSet.CisinskiAugmented

noncomputable section

abbrev RawAugmented := AugmentedSimplexCategoryᵒᵖ ⥤ Type u

/-- Actual augmented presheaves are the stated comma (triple) category. -/
def tripleEquivalence : RawAugmented.{u} ≌ SSet.Augmented.{u} :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject

/-- Restriction along the original inclusion Δ → Δ_aug. -/
abbrev restriction : RawAugmented.{u} ⥤ SSet.{u} :=
  (CategoryTheory.Functor.whiskeringLeft _ _ (Type u)).obj
    AugmentedSimplexCategory.inclusion.op

/-- This restriction really is forgetting the augmentation. -/
def restrictionIso :
    tripleEquivalence.{u}.functor ⋙ SimplicialObject.Augmented.drop ≅ restriction.{u} :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompDropIso

private theorem equalComponentOrdered (X : SSet.{u}) (n : ℕ)
    (x : X _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) =
      π₀.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) := by
  let e := mkOfLe i j h
  have hi : SimplexCategory.δ (1 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ ⦋n⦌ i :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hj : SimplexCategory.δ (0 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ ⦋n⦌ j :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hs : X.δ 1 (X.map e.op x) = X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x := by
    rw [SimplicialObject.δ_def, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, hi]
  have ht : X.δ 0 (X.map e.op x) = X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x := by
    rw [SimplicialObject.δ_def, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, hj]
  have hr := π₀.sound (Edge.mk' (X.map e.op x))
  change π₀.mk (X.δ 1 (X.map e.op x)) = π₀.mk (X.δ 0 (X.map e.op x)) at hr
  rwa [hs, ht] at hr

theorem componentAugWitness (X : SSet.{u}) (d : SimplexCategory)
    (g h : ⦋0⦌ ⟶ d) :
    X.map g.op ≫ (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) =
      X.map h.op ≫ (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) := by
  induction d using SimplexCategory.rec with
  | _ n =>
    ext x
    let i := g.toOrderHom 0
    let j := h.toOrderHom 0
    have hi : g = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := eq_const_of_zero g
    have hj : h = SimplexCategory.const ⦋0⦌ ⦋n⦌ j := eq_const_of_zero h
    change π₀.mk (X.map g.op x) = π₀.mk (X.map h.op x)
    rw [hi, hj]
    obtain h | h := le_total i j
    · exact equalComponentOrdered X n x i j h
    · exact (equalComponentOrdered X n x j i h).symm

/-- The literal augmentation by the actual connected components quotient. -/
def componentAugmentation (X : SSet.{u}) : SSet.Augmented.{u} :=
  X.augment (π₀ X) (↾π₀.mk) (componentAugWitness X)

theorem componentAugmentation_zero (X : SSet.{u}) :
    (componentAugmentation X).hom.app (op ⦋0⦌) = (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) :=
  SimplicialObject.augment_hom_zero _ _ _ (componentAugWitness X)

theorem componentDesc_respects {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) :
    ∀ ⦃x y : X _⦋0⦌⦄ (_ : X.Edge x y), a.app (op ⦋0⦌) x = a.app (op ⦋0⦌) y := by
    intro x y e
    have hs := CategoryTheory.NatTrans.naturality_apply a (SimplexCategory.δ (1 : Fin 2)).op e.edge
    have ht := CategoryTheory.NatTrans.naturality_apply a (SimplexCategory.δ (0 : Fin 2)).op e.edge
    change a.app _ (X.δ 1 e.edge) = a.app _ e.edge at hs
    change a.app _ (X.δ 0 e.edge) = a.app _ e.edge at ht
    rw [e.src_eq] at hs
    rw [e.tgt_eq] at ht
    exact hs.trans ht.symm

/-- Every actual augmentation factors uniquely through π₀. -/
def componentDesc {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) : π₀ X ⟶ E :=
  ↾π₀.lift (fun x => a.app (op ⦋0⦌) x) (componentDesc_respects a)

@[simp]
theorem componentDesc_mk {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) (x : X _⦋0⦌) :
    componentDesc a (π₀.mk x) = a.app _ x :=
  π₀.lift_mk (fun y => a.app (op ⦋0⦌) y) (componentDesc_respects a) x

theorem componentDesc_fac {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) :
    (componentAugmentation X).hom ≫ (SimplicialObject.const (Type u)).map (componentDesc a) = a := by
  ext U x
  change componentDesc a (π₀.mk (X.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x)) =
    a.app U x
  rw [componentDesc_mk]
  exact CategoryTheory.NatTrans.naturality_apply a
    (SimplexCategory.const ⦋0⦌ U.unop 0).op x

theorem componentDesc_unique {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) (v : π₀ X ⟶ E)
    (h : (componentAugmentation X).hom ≫ (SimplicialObject.const (Type u)).map v = a) :
    componentDesc a = v := by
  ext z
  obtain ⟨x, rfl⟩ := π₀.mk_surjective z
  have h₀ := congrArg (fun b : X ⟶ (SimplicialObject.const (Type u)).obj E =>
    b.app (op ⦋0⦌)) h
  change (componentAugmentation X).hom.app (op ⦋0⦌) ≫ v = a.app (op ⦋0⦌) at h₀
  rw [componentAugmentation_zero] at h₀
  change componentDesc a (π₀.mk x) = v (π₀.mk x)
  exact (componentDesc_mk a x).trans
    (congrArg (fun k : X _⦋0⦌ ⟶ E => k x) h₀).symm

/-- The left adjoint on the language of triples has the genuine π₀ action. -/
def componentAugmentationFunctor : SSet.{u} ⥤ SSet.Augmented.{u} where
  obj := componentAugmentation
  map {X Y} f :=
    { left := f
      right := π₀Functor.map f
      w := by
        ext U x
        change π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ U.unop 0).op (f.app U x)) =
          mapπ₀ f (π₀.mk (X.map (SimplexCategory.const ⦋0⦌ U.unop 0).op x))
        rw [mapπ₀_mk]
        exact congrArg (π₀.mk (X := Y)) (CategoryTheory.NatTrans.naturality_apply f
          (SimplexCategory.const ⦋0⦌ U.unop 0).op x).symm }
  map_id X := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · exact CategoryTheory.Functor.map_id π₀Functor X
  map_comp f g := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · exact CategoryTheory.Functor.map_comp π₀Functor f g

def componentHomEquiv (X : SSet.{u}) (A : SSet.Augmented.{u}) :
    (componentAugmentationFunctor.obj X ⟶ A) ≃
      (X ⟶ SimplicialObject.Augmented.drop.obj A) where
  toFun f := f.left
  invFun f :=
    { left := f
      right := componentDesc (f ≫ A.hom)
      w := (componentDesc_fac (f ≫ A.hom)).symm }
  left_inv f := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · exact componentDesc_unique (f.left ≫ A.hom) f.right f.w.symm
  right_inv f := rfl

def componentAugmentationAdjunction :
    componentAugmentationFunctor.{u} ⊣ SimplicialObject.Augmented.drop :=
  Adjunction.mkOfHomEquiv
    { homEquiv := componentHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X A f g
        apply (componentHomEquiv X' A).injective
        rfl
      homEquiv_naturality_right := by intros; rfl }

/-- The right adjoint on the language of triples uses the literal singleton. -/
def terminalAugmentation (X : SSet.{u}) : SSet.Augmented.{u} :=
  X.augmentOfIsTerminal Types.isTerminalPUnit

def terminalAugmentationFunctor : SSet.{u} ⥤ SSet.Augmented.{u} where
  obj := terminalAugmentation
  map f :=
    { left := f
      right := 𝟙 (PUnit : Type u)
      w := (CategoryTheory.Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _ }
  map_id X := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · rfl
  map_comp f g := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · change 𝟙 (PUnit : Type u) = 𝟙 (PUnit : Type u) ≫ 𝟙 (PUnit : Type u)
      exact (Category.id_comp (𝟙 (PUnit : Type u))).symm

def terminalHomEquiv (A : SSet.Augmented.{u}) (X : SSet.{u}) :
    (SimplicialObject.Augmented.drop.obj A ⟶ X) ≃
      (A ⟶ terminalAugmentationFunctor.obj X) where
  toFun f :=
    { left := f
      right := Types.isTerminalPUnit.from A.right
      w := (CategoryTheory.Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _ }
  invFun f := f.left
  left_inv f := rfl
  right_inv f := by
    apply SimplicialObject.Augmented.hom_ext
    · rfl
    · exact Types.isTerminalPUnit.hom_ext _ _

def terminalAugmentationAdjunction :
    SimplicialObject.Augmented.drop ⊣ terminalAugmentationFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := terminalHomEquiv
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intro A X Y f g
        apply (terminalHomEquiv A Y).symm.injective
        rfl }

/-- Both adjoints transferred to the actual augmented presheaf category. -/
def leftExtension : SSet.{u} ⥤ RawAugmented.{u} :=
  componentAugmentationFunctor ⋙ tripleEquivalence.inverse

def rightExtension : SSet.{u} ⥤ RawAugmented.{u} :=
  terminalAugmentationFunctor ⋙ tripleEquivalence.inverse

def leftExtensionAdjunction : leftExtension.{u} ⊣ restriction.{u} :=
  (componentAugmentationAdjunction.comp tripleEquivalence.symm.toAdjunction).ofNatIsoRight restrictionIso

def rightExtensionAdjunction : restriction.{u} ⊣ rightExtension.{u} :=
  (tripleEquivalence.toAdjunction.comp terminalAugmentationAdjunction).ofNatIsoLeft restrictionIso

/-- Under the actual triple equivalence the left extension is the actual
components augmentation, not an arbitrary object with the same underlying X. -/
def leftExtensionTripleIso (X : SSet.{u}) :
    tripleEquivalence.functor.obj (leftExtension.obj X) ≅ componentAugmentation X :=
  tripleEquivalence.counitIso.app (componentAugmentation X)

def rightExtensionTripleIso (X : SSet.{u}) :
    tripleEquivalence.functor.obj (rightExtension.obj X) ≅ terminalAugmentation X :=
  tripleEquivalence.counitIso.app (terminalAugmentation X)

/-- Actual original degree -1 of the augmented presheaf is the claimed quotient. -/
def leftExtensionMinusOneIso (X : SSet.{u}) :
    (leftExtension.obj X).obj (op (WithInitial.star : AugmentedSimplexCategory)) ≅ π₀ X :=
  ((AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompPointIso
    (C := Type u)).app (leftExtension.obj X)).symm ≪≫
      SimplicialObject.Augmented.point.mapIso (leftExtensionTripleIso X)

def rightExtensionMinusOneIso (X : SSet.{u}) :
    (rightExtension.obj X).obj (op (WithInitial.star : AugmentedSimplexCategory)) ≅ (PUnit : Type u) :=
  ((AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompPointIso
    (C := Type u)).app (rightExtension.obj X)).symm ≪≫
      SimplicialObject.Augmented.point.mapIso (rightExtensionTripleIso X)

/-- The map from actual degree zero to degree minus one of an augmented
presheaf is obtained by the unique original arrow [−1] → [0]. -/
abbrev rawZeroAugmentation (X : RawAugmented.{u}) : Arrow (Type u) :=
  Arrow.mk (X.map (WithInitial.homTo (SimplexCategory.mk 0)).op)

/-- The actual raw augmentation arrow of the left extension is identified
with the quotient map, including its source and target, not just the point. -/
def leftExtensionAugmentationArrowIso (X : SSet.{u}) :
    rawZeroAugmentation (leftExtension.obj X) ≅
      Arrow.mk (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) :=
  ((AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompToArrowIso
    (C := Type u)).app (leftExtension.obj X)).symm ≪≫
      SimplicialObject.Augmented.toArrow.mapIso (leftExtensionTripleIso X) ≪≫
        Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
          change (𝟙 (X _⦋0⦌)) ≫ (↾π₀.mk) =
            (componentAugmentation X).hom.app (op ⦋0⦌) ≫ 𝟙 (π₀ X)
          have hz : (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) =
              (componentAugmentation X).hom.app (op ⦋0⦌) :=
            (componentAugmentation_zero X).symm
          exact (Category.id_comp (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X)).trans
            (hz.trans (Category.comp_id ((componentAugmentation X).hom.app (op ⦋0⦌))).symm))

/-- The actual raw augmentation arrow of the right extension is identified
with the unique map to the singleton. -/
def rightExtensionAugmentationArrowIso (X : SSet.{u}) :
    rawZeroAugmentation (rightExtension.obj X) ≅
      Arrow.mk (Types.isTerminalPUnit.from (X _⦋0⦌)) :=
  ((AugmentedSimplexCategory.equivAugmentedSimplicialObjectFunctorCompToArrowIso
    (C := Type u)).app (rightExtension.obj X)).symm ≪≫
      SimplicialObject.Augmented.toArrow.mapIso (rightExtensionTripleIso X) ≪≫
        Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
          change (𝟙 (X _⦋0⦌)) ≫ Types.isTerminalPUnit.from _ =
            (terminalAugmentation X).hom.app (op ⦋0⦌) ≫ 𝟙 (PUnit : Type u)
          exact Types.isTerminalPUnit.hom_ext _ _)

end
end SSet.CisinskiAugmented
