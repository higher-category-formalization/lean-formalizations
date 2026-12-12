module

public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Localization.Predicate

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
homotopy inverse. It is a localization of simplicial sets at the anodyne
extensions, or at any larger class it inverts. This gives the universal
property in the Kan model for the homotopy enrichment of
[HTT §1.1.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec1-formalism.tex#L793-L811).
Comparison with the geometric weak homotopy equivalences is a separate step.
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

/-- The Kan replacement as an object of the homotopy category of Kan complexes. -/
@[expose]
def replacementClassObj (X : SSet.{u}) : KanHomotopyCategory.{u} :=
  ⟨kanReplacement.obj X, kanComplex_kanReplacement X⟩

/-- Take the Kan replacement and pass to its simplicial homotopy class on maps. -/
@[expose]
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

private def kanClassUnitIso (X : KanHomotopyCategory.{u}) :
    X ≅ toKanHomotopyCategory.obj X.obj := by
  let i := classOf (X := X) (Y := replacementClassObj X.obj) (kanReplacementUnit.app X.obj)
  have : IsIso i := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_kanReplacementUnit X.obj)
  exact @asIso _ _ _ _ i this

private theorem kanClassUnitIso_naturality {X Y : KanHomotopyCategory.{u}}
    (f : X.obj ⟶ Y.obj) :
    classOf f ≫ (kanClassUnitIso Y).hom =
      (kanClassUnitIso X).hom ≫ toKanHomotopyCategory.map f :=
  congrArg (classOf (X := X) (Y := replacementClassObj Y.obj))
    (kanReplacementUnit.naturality f)

/-- On maps between Kan complexes, invertibility after replacement is equivalent
to an actual simplicial homotopy inverse of the original map. -/
theorem isIso_toKanHomotopyCategory_map_iff_of_kan
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    IsIso (toKanHomotopyCategory.map f) ↔ HasSimplicialHomotopyInverse f := by
  let A : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let B : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B),
    ← isIso_comp_left_iff (kanClassUnitIso A).hom,
    ← kanClassUnitIso_naturality (X := A) (Y := B) f, isIso_comp_right_iff]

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

/-! ## Localization at anodyne extensions -/

/-- Kan replacement sends every anodyne extension to an isomorphism of
homotopy classes, even when neither simplicial set is Kan. -/
theorem isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    {A B : SSet.{u}} {i : A ⟶ B} (hi : anodyneExtensions i) :
    IsIso (toKanHomotopyCategory.map i) := by
  let : (kanReplacement.obj A).KanComplex := kanComplex_kanReplacement A
  let : (kanReplacement.obj B).KanComplex := kanComplex_kanReplacement B
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := replacementClassObj A) (Y := replacementClassObj B) (kanReplacement.map i)).2
      (homotopyInverse_of_anodyne_comparison (anodyneExtensions_kanReplacementUnit A)
        (anodyneExtensions.comp_mem i _ hi (anodyneExtensions_kanReplacementUnit B))
        (kanReplacement.map i) (kanReplacementUnit.naturality i).symm)

/-- Any functor that inverts anodyne extensions identifies simplicially homotopic maps. -/
theorem map_eq_of_homotopy_of_inverts_anodyneExtensions {E : Type*} [Category* E]
    (F : SSet.{u} ⥤ E) (hF : anodyneExtensions.IsInvertedBy F)
    {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    F.map f = F.map g := by
  have : IsIso (F.map (SSet.ι₁ (X := A))) :=
    hF _ (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_terminalCylinderEndpoint A))
  have : IsIso (F.map (SSet.ι₁ (X := A)) ≫ F.map (fst A Δ[1])) := by
    rw [← F.map_comp, SSet.ι₁_fst, F.map_id]
    infer_instance
  have : IsIso (F.map (fst A Δ[1])) := IsIso.of_isIso_comp_left (F.map SSet.ι₁) _
  have h : F.map (SSet.ι₀ (X := A)) = F.map (SSet.ι₁ (X := A)) := by
    rw [← cancel_mono (F.map (fst A Δ[1])), ← F.map_comp, ← F.map_comp,
      SSet.ι₀_fst, SSet.ι₁_fst]
  refine (congrArg F.map H.h₀).symm.trans (Eq.trans ?_ (congrArg F.map H.h₁))
  rw [F.map_comp, F.map_comp, h]

private def kanClassLift {E : Type*} [Category* E] (F : SSet.{u} ⥤ E)
    (hF : anodyneExtensions.IsInvertedBy F) : KanHomotopyCategory.{u} ⥤ E where
  obj X := F.obj X.obj
  map {X Y} := Quot.lift (fun f : X.obj ⟶ Y.obj ↦ F.map f)
    (fun _ _ ⟨H⟩ ↦ map_eq_of_homotopy_of_inverts_anodyneExtensions F hF H)
  map_id X := F.map_id X.obj
  map_comp f g := by
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    obtain ⟨g, rfl⟩ := Quot.mk_surjective g
    exact F.map_comp f g

private def kanClassLiftIso {E : Type*} [Category* E] (F : SSet.{u} ⥤ E)
    (hF : anodyneExtensions.IsInvertedBy F) :
    F ≅ toKanHomotopyCategory ⋙ kanClassLift F hF :=
  NatIso.ofComponents (fun X ↦
    @asIso _ _ _ _ (F.map (kanReplacementUnit.app X))
      (hF _ (anodyneExtensions_kanReplacementUnit X))) (by
      intro X Y f
      change F.map f ≫ F.map (kanReplacementUnit.app Y) =
        F.map (kanReplacementUnit.app X) ≫ F.map (kanReplacement.map f)
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (kanReplacementUnit.naturality f))

/-- For any class containing the anodyne extensions, it suffices for Kan
replacement to invert the class for it to give the localization. -/
theorem toKanHomotopyCategory_isLocalization_of_le
    (W : MorphismProperty SSet.{u}) (hW : anodyneExtensions ≤ W)
    (h : W.IsInvertedBy toKanHomotopyCategory) :
    toKanHomotopyCategory.IsLocalization W := by
  have hQ : anodyneExtensions.IsInvertedBy W.Q := W.Q_inverts.of_le _ _ _ hW
  -- The formal localization functor descends to homotopy classes of Kan maps.
  let G := kanClassLift W.Q hQ
  let L := Localization.Construction.lift toKanHomotopyCategory h
  refine ⟨h, Functor.IsEquivalence.mk' G ?_ ?_⟩
  · exact Localization.liftNatIso W.Q W W.Q (toKanHomotopyCategory ⋙ G)
      (𝟭 W.Localization) (L ⋙ G) (kanClassLiftIso W.Q hQ)
  · -- On a Kan complex the class of its replacement unit gives the inverse counit.
    let e : W.Q ⋙ L ≅ toKanHomotopyCategory :=
      eqToIso (Localization.Construction.fac _ h)
    refine Iso.symm (NatIso.ofComponents (fun X ↦ kanClassUnitIso X ≪≫ e.symm.app X.obj) ?_)
    intro X Y f
    obtain ⟨f, rfl⟩ := Quot.mk_surjective f
    change classOf f ≫ (kanClassUnitIso Y).hom ≫ e.inv.app Y.obj =
      ((kanClassUnitIso X).hom ≫ e.inv.app X.obj) ≫ (W.Q ⋙ L).map f
    rw [← Category.assoc, kanClassUnitIso_naturality, Category.assoc,
      e.inv.naturality, Category.assoc]

/-- The category of Kan complexes with simplicial homotopy classes of maps
is the localization of all simplicial sets at the anodyne extensions. -/
theorem toKanHomotopyCategory_isLocalization :
    toKanHomotopyCategory.{u}.IsLocalization anodyneExtensions :=
  toKanHomotopyCategory_isLocalization_of_le _ le_rfl
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi)

/-! ## Preservation of finite products -/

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
