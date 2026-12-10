module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The join of simplicial sets

The augmented ordinal sum includes the empty ordinal as its unit. Extend each
simplicial set to take a singleton value there, form the pointwise left Kan extension
of their external product along ordinal sum, and restrict to the ordinary simplex
category. This is the join construction in HTT Definition 1.2.8.1.

In the pointwise colimit at an ordinal `K`, a map from `K` to an ordinal sum cuts
`K` into the preimages of its two blocks. For each cut, the identity map from
`K` to the sum of those two preimages gives the terminal object of that part of
the indexing category. The colimit therefore has one summand per cut, with the
empty preimage contributing the singleton augmentation.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Presheaves on the simplex category with its empty ordinal. -/
abbrev AugmentedSSet := AugmentedSimplexCategoryᵒᵖ ⥤ Type u

/-- Extend a simplicial set by a singleton at the empty ordinal. -/
def terminalAugmentation : SSet.{u} ⥤ AugmentedSSet.{u} :=
  let augment : SSet.{u} ⥤ Comma (𝟭 SSet.{u}) (SimplicialObject.const (Type u)) :=
    { obj := fun X ↦ X.augmentOfIsTerminal Types.isTerminalPUnit
      map := fun f ↦ { left := f, right := 𝟙 _, w := by ext d x; rfl } }
  augment ⋙ AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse

/-- The opposite of ordinal sum on augmented finite ordinals. -/
def augmentedOrdinalSum :
    AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ⥤ AugmentedSimplexCategoryᵒᵖ :=
  (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory).inverse ⋙
    (tensor AugmentedSimplexCategory).op

/-- Day convolution on presheaves on augmented finite ordinals. -/
def augmentedJoinBifunctor : AugmentedSSet.{u} × AugmentedSSet.{u} ⥤ AugmentedSSet.{u} :=
  externalProductBifunctor _ _ _ ⋙ augmentedOrdinalSum.lan

/-- The Day convolution satisfies the pointwise left Kan extension property. -/
def augmentedJoinIsPointwiseLeftKanExtension (X Y : AugmentedSSet.{u}) :
    (Functor.LeftExtension.mk (augmentedJoinBifunctor.obj (X, Y))
      (augmentedOrdinalSum.lanUnit.app (X ⊠ Y))).IsPointwiseLeftKanExtension :=
  augmentedOrdinalSum.isPointwiseLeftKanExtensionLeftKanExtensionUnit _

/-- The simplicial join, functorial in both inputs. -/
def simplicialJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} :=
  terminalAugmentation.prod terminalAugmentation ⋙ augmentedJoinBifunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op

/-- The join of two simplicial sets. -/
abbrev simplicialJoin (X Y : SSet.{u}) : SSet.{u} :=
  simplicialJoinBifunctor.obj (X, Y)

local notation "included" => AugmentedSimplexCategory.inclusion.op
local notation "emptyOrdinal" => (op WithInitial.star : AugmentedSimplexCategoryᵒᵖ)
local notation "joinUnit" => augmentedOrdinalSum.lanUnit

/-- The left inclusion into the join, obtained by using the empty right ordinal. -/
def simplicialJoinInl (X Y : SSet.{u}) : X ⟶ simplicialJoin X Y where
  app d := ↾fun x ↦ ((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)).app
    ((included).obj d, emptyOrdinal) (x, PUnit.unit)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := ((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)).naturality
      ((included).map f ×ₘ 𝟙 emptyOrdinal)
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, PUnit.unit)

/-- The right inclusion into the join, obtained by using the empty left ordinal. -/
def simplicialJoinInr (X Y : SSet.{u}) : Y ⟶ simplicialJoin X Y where
  app d := ↾fun y ↦ ((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)).app
    (emptyOrdinal, (included).obj d) (PUnit.unit, y)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro y
    have h := ((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)).naturality
      (𝟙 emptyOrdinal ×ₘ (included).map f)
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (PUnit.unit, y)

/-- The left inclusion into the join is natural in both simplicial sets. -/
theorem simplicialJoinInl_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      f ≫ simplicialJoinInl X' Y' := by
  ext d x
  let e := (externalProductBifunctor _ _ _).map
    (terminalAugmentation.map f ×ₘ terminalAugmentation.map g)
  have h := NatTrans.congr_app ((joinUnit).naturality e) ((included).obj d, emptyOrdinal)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h.symm (x, PUnit.unit)

/-- The right inclusion into the join is natural in both simplicial sets. -/
theorem simplicialJoinInr_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinInr X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      g ≫ simplicialJoinInr X' Y' := by
  ext d y
  let e := (externalProductBifunctor _ _ _).map
    (terminalAugmentation.map f ×ₘ terminalAugmentation.map g)
  have h := NatTrans.congr_app ((joinUnit).naturality e) (emptyOrdinal, (included).obj d)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h.symm (PUnit.unit, y)

/-- The join with fixed left factor `K`, as a functor to the category under `K`.
Composing with the standard simplex functor gives the indexing for undercategories
in HTT §1.2.9. -/
def simplicialJoinUnderLeft (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  let fixed := (Functor.const SSet.{u}).obj K
  Under.lift ((fixed.prod' (𝟭 SSet.{u})) ⋙ simplicialJoinBifunctor)
    { app := simplicialJoinInl K
      naturality := by
        intro Y Y' f
        simpa [fixed] using (simplicialJoinInl_naturality (𝟙 K) f).symm }

/-- The join with fixed right factor `K`, as a functor to the category under `K`.
Composing with the standard simplex functor gives the indexing for overcategories
in HTT §1.2.9. -/
def simplicialJoinUnderRight (K : SSet.{u}) : SSet.{u} ⥤ Under K :=
  let fixed := (Functor.const SSet.{u}).obj K
  Under.lift (((𝟭 SSet.{u}).prod' fixed) ⋙ simplicialJoinBifunctor)
    { app := fun Y ↦ simplicialJoinInr Y K
      naturality := by
        intro Y Y' f
        simpa [fixed] using (simplicialJoinInr_naturality f (𝟙 K)).symm }

example : ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map
    (SSet.stdSimplex.δ (1 : Fin 2))).right =
    simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) := rfl

example : ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).map
    (SSet.stdSimplex.δ (0 : Fin 2))).right =
    simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := rfl

-- Join a vertex inclusion on the left or the right with an unchanged point.
example :
    simplicialJoinInl Δ[0] Δ[0] ≫
      simplicialJoinBifunctor.map (SSet.stdSimplex.{u}.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl Δ[1] Δ[0] :=
  simplicialJoinInl_naturality _ _

example :
    simplicialJoinInr Δ[0] Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.{u}.δ (0 : Fin 2)) =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr Δ[0] Δ[1] :=
  simplicialJoinInr_naturality _ _

/-- The terminal augmentation of a standard simplex is the corresponding augmented representable. -/
def terminalAugmentationStdIso (p : SimplexCategory) :
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ≅
      uliftYoneda.{u}.obj (WithInitial.of p) := by
  fapply NatIso.ofComponents
  · rintro ⟨d⟩
    cases d with
    | of d => exact Iso.refl _
    | star =>
      exact Equiv.toIso
        { toFun := fun _ ↦ ULift.up (WithInitial.starInitial.to _)
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun x ↦ by
            apply ULift.ext
            exact WithInitial.starInitial.hom_ext _ _ }
  · rintro ⟨d⟩ ⟨e⟩ f
    cases d <;> cases e
    · rfl
    · apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact WithInitial.starInitial.hom_ext _ _
    · cases f.unop
    · apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact WithInitial.starInitial.hom_ext _ _

local notation "ordSum" => tensor AugmentedSimplexCategory
local notation "productOpposite" =>
  Equivalence.inverse (prodOpEquiv (D := AugmentedSimplexCategory) AugmentedSimplexCategory)

/-- The external product of the augmented standard simplices is represented by their
pair in the product category. -/
def augmentedStdPairIso (p q : SimplexCategory) :
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ⊠
      terminalAugmentation.obj (SSet.stdSimplex.obj q) ≅
    productOpposite ⋙ uliftYoneda.{u}.obj
      ((WithInitial.of p, WithInitial.of q) : AugmentedSimplexCategory × AugmentedSimplexCategory) :=
  (externalProductBifunctor _ _ _).mapIso
      ((terminalAugmentationStdIso p).prod (terminalAugmentationStdIso q)) ≪≫
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun (x, y) ↦ ⟨(x.down, y.down)⟩
        invFun := fun x ↦ (⟨x.down.1⟩, ⟨x.down.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- Applying ordinal sum to maps of augmented ordinals gives the comparison unit
for the join of representables. -/
def augmentedJoinStdUnit (p q : SimplexCategory) :
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ⊠
      terminalAugmentation.obj (SSet.stdSimplex.obj q) ⟶
    augmentedOrdinalSum ⋙ uliftYoneda.{u}.obj (WithInitial.of p ⊗ WithInitial.of q) :=
  (augmentedStdPairIso p q).hom ≫
    Functor.whiskerLeft productOpposite
      (uliftYonedaMap.{u} ordSum (WithInitial.of p, WithInitial.of q)) ≫
      (Functor.associator _ _ _).inv

/-- The augmented join of standard simplices is the representable of their ordinal sum. -/
def augmentedJoinStdIso (p q : SimplexCategory) :
    augmentedJoinBifunctor.{u}.obj
      (terminalAugmentation.obj (SSet.stdSimplex.obj p),
        terminalAugmentation.obj (SSet.stdSimplex.obj q)) ≅
    uliftYoneda.{u}.obj (WithInitial.of p ⊗ WithInitial.of q) := by
  let γ := uliftYonedaMap.{u} ordSum (WithInitial.of p, WithInitial.of q)
  let β := Functor.whiskerLeft productOpposite γ ≫ (Functor.associator _ _ _).inv
  have hβ : (uliftYoneda.{u}.obj (WithInitial.of p ⊗ WithInitial.of q)).IsLeftKanExtension β :=
    (Functor.isLeftKanExtension_iff_precomp _ productOpposite γ).1 inferInstance
  have : (uliftYoneda.{u}.obj (WithInitial.of p ⊗ WithInitial.of q)).IsLeftKanExtension
      (augmentedJoinStdUnit p q) :=
    (Functor.isLeftKanExtension_iff_of_iso₂ (augmentedJoinStdUnit p q) β
      (augmentedStdPairIso p q) (Iso.refl _) (by
        simp only [Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id]
        rfl)).2 hβ
  exact Functor.leftKanExtensionUnique _ ((joinUnit).app
    (terminalAugmentation.obj (SSet.stdSimplex.obj p) ⊠
      terminalAugmentation.obj (SSet.stdSimplex.obj q))) _ (augmentedJoinStdUnit p q)

/-- The representable comparison commutes with the left Kan extension unit. -/
theorem augmentedJoinStdIso_fac (p q : SimplexCategory) :
    (joinUnit).app (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ⊠
      terminalAugmentation.obj (SSet.stdSimplex.obj q)) ≫
      Functor.whiskerLeft augmentedOrdinalSum (augmentedJoinStdIso p q).hom =
        augmentedJoinStdUnit p q := by
  simp [augmentedJoinStdIso]

/-- Joining two standard simplices gives the standard simplex of their ordered sum. -/
def simplicialJoinStdIso (p q : ℕ) :
    simplicialJoin (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≅ Δ[p + q + 1] :=
  ((Functor.whiskeringLeft _ _ _).obj included).mapIso (augmentedJoinStdIso ⦋p⦌ ⦋q⦌)

/-- Under the representable comparison, the left inclusion is the first ordinal block. -/
theorem simplicialJoinStdIso_inl (p q : ℕ) :
    simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have h := congr_app (augmentedJoinStdIso_fac.{u} ⦋p⦌ ⦋q⦌)
    ((included).obj (op ⦋p⦌), emptyOrdinal)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h
    (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u})), PUnit.unit)

/-- Under the representable comparison, the right inclusion is the second ordinal block. -/
theorem simplicialJoinStdIso_inr (p q : ℕ) :
    simplicialJoinInr (Δ[p] : SSet.{u}) Δ[q] ≫ (simplicialJoinStdIso p q).hom =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have h := congr_app (augmentedJoinStdIso_fac.{u} ⦋p⦌ ⦋q⦌)
    (emptyOrdinal, (included).obj (op ⦋q⦌))
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h
    (PUnit.unit, SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u})))

example : ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[0]).hom ≫
    (simplicialJoinStdIso 0 0).hom =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  change simplicialJoinInl Δ[0] Δ[0] ≫ _ = _
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  change (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 0
  rw [AugmentedSimplexCategory.inl'_eval]
  exact Fin.ext rfl

example : ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj Δ[0]).hom ≫
    (simplicialJoinStdIso 0 0).hom =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  change simplicialJoinInr Δ[0] Δ[0] ≫ _ = _
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  change (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 1
  rw [AugmentedSimplexCategory.inr'_eval]
  exact Fin.ext rfl

end

end LeanFormalizations.Quasicategories
