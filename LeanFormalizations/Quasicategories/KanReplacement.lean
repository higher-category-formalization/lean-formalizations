module

public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Functorial Kan replacement and homotopy enrichment

Functorial factorization of the terminal map by Kan horns gives an anodyne
map from every simplicial set to a Kan complex. A comparison between two
anodyne replacements is a simplicial homotopy equivalence, by extending a
map and the two constant cylinders along the original anodyne maps.

The resulting functor to the simplicial homotopy category of Kan complexes
preserves finite products. It thus transports a simplicial enrichment
and acts on actual enriched functors. At a map between Kan complexes,
invertibility in this model is equivalent to the existence of a simplicial
homotopy inverse. This supplies a simplicial model for the homotopy
enrichment used in HTT §1.1.4. The comparison with the localization of
spaces described there is a separate step.
-/

public section

open CategoryTheory EnrichedCategory Limits SSet HomotopicalAlgebra MorphismProperty MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped SSet.modelCategoryQuillen

universe u v

namespace LeanFormalizations.Quasicategories
noncomputable section

private def terminalArrow : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _f _g := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private abbrev J : MorphismProperty SSet.{u} := SSet.modelCategoryQuillen.J

private def hornFactorization : J.rlp.llp.FunctorialFactorizationData J.rlp :=
  MorphismProperty.functorialFactorizationData J.rlp.llp J.rlp

/-- Functorial Kan replacement obtained by factoring the map to the terminal object. -/
def kanReplacement : SSet.{u} ⥤ SSet.{u} := terminalArrow ⋙ hornFactorization.Z

/-- The natural comparison from a simplicial set to its Kan replacement. -/
def kanReplacementUnit : 𝟭 SSet.{u} ⟶ kanReplacement.{u} :=
  Functor.whiskerLeft terminalArrow hornFactorization.i

/-- The values of the replacement functor are Kan complexes. -/
theorem kanComplex_kanReplacement (X : SSet.{u}) : (kanReplacement.obj X).KanComplex := by
  apply (isFibrant_iff _).2
  have hp : hornFactorization.p.app (terminalArrow.obj X) = terminal.from (kanReplacement.obj X) :=
    terminal.hom_ext _ _
  exact hp ▸ (SSet.modelCategoryQuillen.fibration_iff _).2 (hornFactorization.hp (terminalArrow.obj X))

/-- The unit is a Kan-anodyne extension for every simplicial set. -/
theorem anodyneExtensions_kanReplacementUnit (X : SSet.{u}) :
    anodyneExtensions (kanReplacementUnit.app X) := hornFactorization.hi (terminalArrow.obj X)

/-- At a Kan complex, the anodyne unit has an actual simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_kanReplacementUnit (X : SSet.{u}) [X.KanComplex] :
    HasSimplicialHomotopyInverse (kanReplacementUnit.app X) := by
  let : (kanReplacement.obj X).KanComplex := kanComplex_kanReplacement X
  let i : X ⟶ kanReplacement.obj X := kanReplacementUnit.app X
  have hi : anodyneExtensions i := anodyneExtensions_kanReplacementUnit X
  obtain ⟨r, w, H, h₀, h₁, _⟩ :=
    exists_relativeDeformationRetraction_of_anodyne i hi
  exact hasSimplicialHomotopyInverse_of_strictRetraction i r w H h₀ h₁

private def replacementClassObj (X : SSet.{u}) : KanHomotopyCategory.{u} :=
  ⟨kanReplacement.obj X, kanComplex_kanReplacement X⟩

/-- Take the Kan replacement and pass to its simplicial homotopy class on maps. -/
def toKanHomotopyCategory : SSet.{u} ⥤ KanHomotopyCategory.{u} where
  obj := replacementClassObj
  map f := classOf (kanReplacement.map f)
  map_id X :=
    (congrArg (classOf (X := replacementClassObj X) (Y := replacementClassObj X))
      (CategoryTheory.Functor.map_id kanReplacement X)).trans (classOf_id _)
  map_comp {X Y Z} f g :=
    (congrArg (classOf (X := replacementClassObj X) (Y := replacementClassObj Z))
      (CategoryTheory.Functor.map_comp kanReplacement f g)).trans
        (classOf_comp (X := replacementClassObj X) (Y := replacementClassObj Y)
          (Z := replacementClassObj Z) (kanReplacement.map f) (kanReplacement.map g))

/-- On maps between Kan complexes, invertibility after replacement is equivalent
to an actual simplicial homotopy inverse of the original map. -/
theorem isIso_toKanHomotopyCategory_map_iff_of_kan
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    IsIso (toKanHomotopyCategory.map f) ↔ HasSimplicialHomotopyInverse f := by
  let A : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let B : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let i : X ⟶ kanReplacement.obj X := kanReplacementUnit.app X
  let j : Y ⟶ kanReplacement.obj Y := kanReplacementUnit.app Y
  let u := classOf (X := A) (Y := replacementClassObj X) i
  let v := classOf (X := B) (Y := replacementClassObj Y) j
  let k : A ⟶ B := classOf f
  let s : replacementClassObj X ⟶ replacementClassObj Y := toKanHomotopyCategory.map f
  have hu : IsIso u := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit X)
  have hv : IsIso v := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit Y)
  have sq : k ≫ v = u ≫ s := by
    exact (classOf_comp (X := A) (Y := B) (Z := replacementClassObj Y) f j).symm.trans
      ((congrArg (classOf (X := A) (Y := replacementClassObj Y))
        (kanReplacementUnit.naturality f)).trans
        (classOf_comp (X := A) (Y := replacementClassObj X) (Z := replacementClassObj Y) i (kanReplacement.map f)))
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B)]
  change IsIso s ↔ IsIso k
  constructor
  · intro hs
    let : IsIso v := hv
    let : IsIso (k ≫ v) := sq.symm ▸ IsIso.comp_isIso' hu hs
    exact IsIso.of_isIso_comp_right _ v
  · intro hk
    let : IsIso u := hu
    let : IsIso (u ≫ s) := sq ▸ IsIso.comp_isIso' hk hv
    exact IsIso.of_isIso_comp_left u _


private theorem homotopic_of_equal_after_anodyne {A B Q : SSet.{u}} [Q.KanComplex]
    {i : A ⟶ B} (hi : anodyneExtensions i) {f g : B ⟶ Q} (h : i ≫ f = i ≫ g) :
    Nonempty (SSet.Homotopy f g) := by
  obtain ⟨K, _, h₀, h₁⟩ := exists_cylinderExtension_of_anodyne i hi f g
    (fst A Δ[1] ≫ i ≫ f) (SSet.ι₀_fst_assoc _ _)
    ((SSet.ι₁_fst_assoc _ _).trans h)
  exact ⟨simplicialHomotopyOfCylinder K h₀ h₁⟩

/-- A comparison under a common simplicial set between its two anodyne Kan
replacements is a simplicial homotopy equivalence. -/
theorem homotopyInverse_of_anodyne_comparison {A B C : SSet.{u}} [B.KanComplex] [C.KanComplex]
    {i : A ⟶ B} {j : A ⟶ C} (hi : anodyneExtensions i) (hj : anodyneExtensions j)
    (q : B ⟶ C) (hq : i ≫ q = j) : HasSimplicialHomotopyInverse q := by
  have sq : CommSq i j (terminal.from B) (terminal.from C) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hj (terminal.from B) (mem_fibrations _)).sq_hasLift sq).exists_lift
  refine ⟨fill.l, homotopic_of_equal_after_anodyne hi ?_,
    homotopic_of_equal_after_anodyne hj ?_⟩
  · rw [← Category.assoc, hq, fill.fac_left, Category.comp_id]
  · rw [← Category.assoc, fill.fac_left, hq, Category.comp_id]

private theorem anodyneExtensions_whiskerRight {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : anodyneExtensions i) (Z : SSet.{u}) :
    anodyneExtensions (i ▷ Z) := by
  let sq := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet) i (initial.to Z)
    initialIsInitial
  exact anodyneExtensions_pushoutObjObjι' sq hi

private theorem anodyneExtensions_whiskerLeft (Z : SSet.{u}) {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : anodyneExtensions i) :
    anodyneExtensions (Z ◁ i) := by
  let e : Arrow.mk (Z ◁ i) ≅ Arrow.mk (i ▷ Z) :=
    Arrow.isoMk (β_ Z X) (β_ Z Y) (BraidedCategory.braiding_naturality_right Z i).symm
  exact (anodyneExtensions.arrow_mk_iso_iff e).2 (anodyneExtensions_whiskerRight hi Z)

private theorem anodyneExtensions_tensorHom {W X Y Z : SSet.{u}}
    {i : W ⟶ X} {j : Y ⟶ Z} (hi : anodyneExtensions i) (hj : anodyneExtensions j) :
    anodyneExtensions (i ⊗ₘ j) := by
  rw [tensorHom_def]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions_whiskerRight hi _)
    (anodyneExtensions_whiskerLeft _ hj)

private theorem kanComplex_tensor (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := by
  have hY : Fibration (terminal.from Y) := inferInstance
  have hfst : Fibration (fst X Y) := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y) terminalIsTerminal).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hY))
  have := hfst
  exact isFibrant_of_fibration (fst X Y)

/-- The two actual projection maps define the binary product comparison for replacement. -/
def kanReplacementTensorComparison (X Y : SSet.{u}) :
    kanReplacement.obj (X ⊗ Y) ⟶ kanReplacement.obj X ⊗ kanReplacement.obj Y :=
  lift (kanReplacement.map (fst X Y)) (kanReplacement.map (snd X Y))

/-- The product comparison carries the anodyne unit to the product of the
two anodyne units. -/
theorem kanReplacementTensorComparison_unit (X Y : SSet.{u}) :
    kanReplacementUnit.app (X ⊗ Y) ≫ kanReplacementTensorComparison X Y =
      kanReplacementUnit.app X ⊗ₘ kanReplacementUnit.app Y := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, kanReplacementTensorComparison, CartesianMonoidalCategory.lift_fst,
      ← kanReplacementUnit.naturality, CartesianMonoidalCategory.tensorHom_fst, CategoryTheory.Functor.id_map]
    rfl
  · rw [Category.assoc, kanReplacementTensorComparison, CartesianMonoidalCategory.lift_snd,
      ← kanReplacementUnit.naturality, CartesianMonoidalCategory.tensorHom_snd, CategoryTheory.Functor.id_map]
    rfl

/-- Binary product comparison is a simplicial homotopy equivalence. -/
theorem homotopyInverse_kanReplacementTensorComparison (X Y : SSet.{u}) :
    HasSimplicialHomotopyInverse (kanReplacementTensorComparison X Y) := by
  let : (kanReplacement.obj (X ⊗ Y)).KanComplex := kanComplex_kanReplacement _
  let : (kanReplacement.obj X).KanComplex := kanComplex_kanReplacement X
  let : (kanReplacement.obj Y).KanComplex := kanComplex_kanReplacement Y
  let : (kanReplacement.obj X ⊗ kanReplacement.obj Y).KanComplex := kanComplex_tensor _ _
  refine homotopyInverse_of_anodyne_comparison (anodyneExtensions_kanReplacementUnit (X ⊗ Y))
    (anodyneExtensions_tensorHom (anodyneExtensions_kanReplacementUnit X)
      (anodyneExtensions_kanReplacementUnit Y)) (kanReplacementTensorComparison X Y)
    (kanReplacementTensorComparison_unit X Y)

private def kanTensor (X Y : KanHomotopyCategory.{u}) : KanHomotopyCategory.{u} :=
  ⟨X.obj ⊗ Y.obj, kanComplex_tensor X.obj Y.obj⟩

private def homotopyPair {A X Y : SSet.{u}} {f₀ f₁ : A ⟶ X} {g₀ g₁ : A ⟶ Y}
    (H : SSet.Homotopy f₀ f₁) (K : SSet.Homotopy g₀ g₁) :
    SSet.Homotopy (lift f₀ g₀) (lift f₁ g₁) :=
  simplicialHomotopyOfCylinder (lift H.h K.h)
    (by apply CartesianMonoidalCategory.hom_ext <;> simp)
    (by apply CartesianMonoidalCategory.hom_ext <;> simp)

private def kanTensorPair {T X Y : KanHomotopyCategory.{u}} (f : T ⟶ X) (g : T ⟶ Y) :
    T ⟶ kanTensor X Y :=
  Quot.map₂ (fun f g ↦ lift f g)
    (fun _ _ _ ⟨H⟩ ↦ ⟨homotopyPair (RelativeMorphism.Homotopy.refl _) H⟩)
    (fun _ _ _ ⟨H⟩ ↦ ⟨homotopyPair H (RelativeMorphism.Homotopy.refl _)⟩) f g

private def kanBinaryFan (X Y : KanHomotopyCategory.{u}) : BinaryFan X Y :=
  BinaryFan.mk (classOf (X := kanTensor X Y) (Y := X) (fst X.obj Y.obj))
    (classOf (X := kanTensor X Y) (Y := Y) (snd X.obj Y.obj))

private def kanBinaryFanIsLimit (X Y : KanHomotopyCategory.{u}) :
    IsLimit (kanBinaryFan X Y) := by
  refine BinaryFan.IsLimit.mk _ (fun f g ↦ kanTensorPair f g) ?_ ?_ ?_
  · intro T f g
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    change classOf (lift f g ≫ fst X.obj Y.obj) = classOf f
    rw [CartesianMonoidalCategory.lift_fst]
  · intro T f g
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    change classOf (lift f g ≫ snd X.obj Y.obj) = classOf g
    rw [CartesianMonoidalCategory.lift_snd]
  · intro T f g m left right
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    obtain ⟨m, rfl⟩ := Quot.mk_surjective m
    change classOf (m ≫ fst X.obj Y.obj) = classOf f at left
    change classOf (m ≫ snd X.obj Y.obj) = classOf g at right
    obtain ⟨H⟩ := (classOf_eq_iff_homotopy _ _).1 left
    obtain ⟨K⟩ := (classOf_eq_iff_homotopy _ _).1 right
    change classOf m = classOf (X := T) (Y := kanTensor X Y) (lift f g)
    apply (classOf_eq_iff_homotopy _ _).2
    have eq : lift (m ≫ fst X.obj Y.obj) (m ≫ snd X.obj Y.obj) = m :=
      by
        apply CartesianMonoidalCategory.hom_ext
        · exact CartesianMonoidalCategory.lift_fst _ _
        · exact CartesianMonoidalCategory.lift_snd _ _
    exact ⟨eq ▸ homotopyPair H K⟩

private theorem toKanHomotopyCategory_preservesPair (X Y : SSet.{u}) :
    PreservesLimit (pair X Y) toKanHomotopyCategory.{u} := by
  let F := toKanHomotopyCategory.{u}
  let X' := F.obj X
  let Y' := F.obj Y
  let q : F.obj (X ⊗ Y) ⟶ kanTensor X' Y' :=
    classOf (kanReplacementTensorComparison X Y)
  have hq : IsIso q := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (homotopyInverse_kanReplacementTensorComparison X Y)
  apply preservesLimit_of_preserves_limit_cone
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y)
  apply (isLimitMapConeBinaryFanEquiv F _ _).symm _
  refine (kanBinaryFanIsLimit X' Y').ofIsoLimit
    ((BinaryFan.ext (@asIso _ _ _ _ q hq) ?_ ?_).symm)
  · change F.map (fst X Y) = classOf (kanReplacementTensorComparison X Y ≫ fst X'.obj Y'.obj)
    exact congrArg (classOf (X := F.obj (X ⊗ Y)) (Y := X'))
      (CartesianMonoidalCategory.lift_fst _ _).symm
  · change F.map (snd X Y) = classOf (kanReplacementTensorComparison X Y ≫ snd X'.obj Y'.obj)
    exact congrArg (classOf (X := F.obj (X ⊗ Y)) (Y := Y'))
      (CartesianMonoidalCategory.lift_snd _ _).symm


private theorem kanComplex_terminal : (⊤_ SSet.{u}).KanComplex := by
  refine (isFibrant_iff _).2 ?_
  rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.id_mem _)

private def kanTerminal : KanHomotopyCategory.{u} :=
  ⟨⊤_ SSet.{u}, kanComplex_terminal⟩

private def kanTerminalIsTerminal : IsTerminal kanTerminal.{u} :=
  IsTerminal.ofUnique _ (h := fun X ↦ {
    default := classOf (terminal.from X.obj)
    uniq f := by
      obtain ⟨g, rfl⟩ := Quot.mk_surjective f
      exact congrArg (classOf (X := X) (Y := kanTerminal)) (terminal.hom_ext _ _) })

private theorem toKanHomotopyCategory_preservesTerminal :
    PreservesLimit (CategoryTheory.Functor.empty.{0} SSet.{u}) toKanHomotopyCategory.{u} := by
  let F := toKanHomotopyCategory.{u}
  let q : kanTerminal.{u} ⟶ F.obj (⊤_ SSet.{u}) :=
    classOf (kanReplacementUnit.app (⊤_ SSet.{u}))
  have := kanComplex_terminal.{u}
  have hq : IsIso q :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit _)
  apply preservesLimit_of_preserves_limit_cone terminalIsTerminal
  apply (isLimitMapConeEmptyConeEquiv F _).symm _
  exact kanTerminalIsTerminal.ofIso (@asIso _ _ _ _ q hq)

/-- The Kan homotopy model of simplicial sets preserves finite products. -/
theorem toKanHomotopyCategory_preservesFiniteProducts :
    PreservesFiniteProducts toKanHomotopyCategory.{u} := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) toKanHomotopyCategory.{u} :=
    ⟨fun {K} ↦ by
      have := toKanHomotopyCategory_preservesPair (K.obj ⟨WalkingPair.left⟩)
        (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have := toKanHomotopyCategory_preservesTerminal.{u}
  have := preservesLimitsOfShape_pempty_of_preservesTerminal toKanHomotopyCategory.{u}
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _


/-- The cartesian structure whose binary objects are the products of Kan complexes. -/
@[implicit_reducible]
def kanHomotopyCartesian : CartesianMonoidalCategory KanHomotopyCategory.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, kanTerminalIsTerminal⟩ (fun X Y ↦ ⟨_, kanBinaryFanIsLimit X Y⟩)

instance : CartesianMonoidalCategory KanHomotopyCategory.{u} := kanHomotopyCartesian

instance : toKanHomotopyCategory.{u}.Monoidal := by
  let := toKanHomotopyCategory_preservesFiniteProducts.{u}
  exact Functor.Monoidal.ofChosenFiniteProducts _

/-- Transport an actual simplicial enriched functor to the Kan homotopy model. -/
def kanHomotopyEnrichmentMap {C D : Type v} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedFunctor KanHomotopyCategory.{u} (TransportEnrichment toKanHomotopyCategory C)
      (TransportEnrichment toKanHomotopyCategory D) where
  obj := F.obj
  map x y := toKanHomotopyCategory.map (F.map x y)
  map_id x := by
    change (Functor.LaxMonoidal.ε toKanHomotopyCategory ≫ toKanHomotopyCategory.map (eId SSet (show C from x))) ≫
      toKanHomotopyCategory.map (F.map x x) =
        Functor.LaxMonoidal.ε toKanHomotopyCategory ≫ toKanHomotopyCategory.map (eId SSet (F.obj x))
    rw [Category.assoc, ← Functor.map_comp, F.map_id]
  map_comp x y z := by
    change (Functor.LaxMonoidal.μ toKanHomotopyCategory _ _ ≫
        toKanHomotopyCategory.map (eComp SSet (show C from x) (show C from y) (show C from z))) ≫
      toKanHomotopyCategory.map (F.map x z) =
        (toKanHomotopyCategory.map (F.map x y) ⊗ₘ toKanHomotopyCategory.map (F.map y z)) ≫
          Functor.LaxMonoidal.μ toKanHomotopyCategory _ _ ≫
            toKanHomotopyCategory.map (eComp SSet (F.obj x) (F.obj y) (F.obj z))
    rw [Category.assoc, ← Functor.map_comp, F.map_comp, Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc]

end
end LeanFormalizations.Quasicategories
