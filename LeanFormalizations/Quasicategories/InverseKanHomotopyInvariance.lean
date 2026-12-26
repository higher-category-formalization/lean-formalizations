module

public import LeanFormalizations.Quasicategories.InverseLimitMatching
public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import all LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Homotopy invariance of well-founded inverse Kan diagrams

The mapping-path factorization of an objectwise equivalence gives two
natural projections. Their relative matching comparisons are trivial Kan
fibrations by the matching comparison and a well-founded induction. The
actual limit maps then give a homotopy inverse for the original limit map.
This supplies the inverse-limit step for the corrected strict-relative-fibre
argument following HTT A.3.2.26, and generalizes the countable tower result.

Upstreamed from the independently reviewed HTT Book stack at
`6fb00e15f2bdfc6c853ba3f1f26b6d16245ef6c4`, for the native Shared lock.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MonoidalCategory MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u w

namespace LeanFormalizations.Quasicategories.InverseLimitMatching

open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialMappingPath

noncomputable section

variable {J : Type w} [PartialOrder J]
variable {F G : Jᵒᵖ ⥤ SSet.{u}}

/-- The actual arrow-valued diagram of a natural transformation. -/
@[expose] def arrowDiagram (η : F ⟶ G) : Jᵒᵖ ⥤ Arrow SSet.{u} where
  obj j := Arrow.mk (η.app j)
  map a := Arrow.homMk (F.map a) (G.map a) (η.naturality a)
  map_id j := Arrow.hom_ext _ _ (F.map_id j) (G.map_id j)
  map_comp f g := Arrow.hom_ext _ _ (F.map_comp f g) (G.map_comp f g)

/-- The natural mapping-path diagram of the given transformation. -/
abbrev pathDiagram (η : F ⟶ G) := arrowDiagram η ⋙ SimplicialMappingPath.functor

/-- The original source projection of the mapping-path diagram. -/
@[expose] def pathSource (η : F ⟶ G) : pathDiagram η ⟶ F :=
  Functor.whiskerLeft (arrowDiagram η) sourceNat

/-- The original target projection of the mapping-path diagram. -/
@[expose] def pathTarget (η : F ⟶ G) : pathDiagram η ⟶ G :=
  Functor.whiskerLeft (arrowDiagram η) targetNat

/-- The original constant-path inclusion. -/
@[expose] def pathInclusion (η : F ⟶ G) : F ⟶ pathDiagram η :=
  Functor.whiskerLeft (arrowDiagram η) inclusionNat

@[simp] theorem pathInclusion_source (η : F ⟶ G) : pathInclusion η ≫ pathSource η = 𝟙 F := by
  apply NatTrans.ext
  funext j
  exact inclusion_source (η.app j)

@[simp] theorem pathInclusion_target (η : F ⟶ G) : pathInclusion η ≫ pathTarget η = η := by
  apply NatTrans.ext
  funext j
  exact inclusion_target (η.app j)

variable [HasLimitsOfSize.{w,w} SSet.{u}]

/-- The actual naturality square between the stage arrow and its matching arrow. -/
@[expose] def matchingSquare (η : F ⟶ G) (j : J) :
    Arrow.mk (η.app (op j)) ⟶ Arrow.mk (limMap (restrictMap η (Set.Iio j))) :=
  Arrow.homMk (matchingMap F j) (matchingMap G j) (matchingMap_naturality η j)

set_option backward.isDefEq.respectTransparency false in
private def matchingArrowCone (η : F ⟶ G) (j : J) : Cone (restrict (arrowDiagram η) (Set.Iio j)) :=
  Cone.mk (Arrow.mk (limMap (restrictMap η (Set.Iio j)))) {
    app k := Arrow.homMk (limit.π (restrict F (Set.Iio j)) k) (limit.π (restrict G (Set.Iio j)) k)
      (limMap_π (restrictMap η (Set.Iio j)) k).symm
    naturality k l a := by
      apply Arrow.hom_ext
      · change 𝟙 _ ≫ limit.π (restrict F (Set.Iio j)) l =
          limit.π (restrict F (Set.Iio j)) k ≫ (restrict F (Set.Iio j)).map a
        rw [Category.id_comp, limit.w]
      · change 𝟙 _ ≫ limit.π (restrict G (Set.Iio j)) l =
          limit.π (restrict G (Set.Iio j)) k ≫ (restrict G (Set.Iio j)).map a
        rw [Category.id_comp, limit.w] }

private def leftDiagramIso (η : F ⟶ G) (j : J) :
    restrict (arrowDiagram η) (Set.Iio j) ⋙ Arrow.leftFunc ≅ restrict F (Set.Iio j) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {k l} a ↦ by simp [arrowDiagram])

private def rightDiagramIso (η : F ⟶ G) (j : J) :
    restrict (arrowDiagram η) (Set.Iio j) ⋙ Arrow.rightFunc ≅ restrict G (Set.Iio j) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {k l} a ↦ by simp [arrowDiagram])

private def matchingArrowLeftLimit (η : F ⟶ G) (j : J) :
    IsLimit (Arrow.leftFunc.mapCone (matchingArrowCone η j)) := by
  let e := leftDiagramIso η j
  apply (IsLimit.postcomposeHomEquiv e _).1
  exact (limit.isLimit (restrict F (Set.Iio j))).ofIsoLimit
    (Cone.ext (Iso.refl _) (fun k ↦ by
      change 𝟙 _ ≫ limit.π (restrict F (Set.Iio j)) k = limit.π (restrict F (Set.Iio j)) k ≫ 𝟙 _
      simp))

private def matchingArrowRightLimit (η : F ⟶ G) (j : J) :
    IsLimit (Arrow.rightFunc.mapCone (matchingArrowCone η j)) := by
  let e := rightDiagramIso η j
  apply (IsLimit.postcomposeHomEquiv e _).1
  exact (limit.isLimit (restrict G (Set.Iio j))).ofIsoLimit
    (Cone.ext (Iso.refl _) (fun k ↦ by
      change 𝟙 _ ≫ limit.π (restrict G (Set.Iio j)) k = limit.π (restrict G (Set.Iio j)) k ≫ 𝟙 _
      simp))

private abbrev pathAssociator (η : F ⟶ G) (j : J) :=
  Functor.associator (Set.Iio j).mono_coe.functor.op (arrowDiagram η) SimplicialMappingPath.functor

private def matchingPathCone (η : F ⟶ G) (j : J) : LimitCone (restrict (pathDiagram η) (Set.Iio j)) where
  cone := (Cone.postcompose (pathAssociator η j).hom).obj
    (SimplicialMappingPath.functor.mapCone (matchingArrowCone η j))
  isLimit := (IsLimit.postcomposeHomEquiv (pathAssociator η j) _).symm
    (isLimit_mapCone_of_projections (matchingArrowCone η j)
      (matchingArrowLeftLimit η j) (matchingArrowRightLimit η j))

/-- The actual matching object of mapping paths is the mapping path of the
actual matching comparison, with its limit legs. -/
def matchingPathIso (η : F ⟶ G) (j : J) :
    matchingObject (pathDiagram η) j ≅ obj (limMap (restrictMap η (Set.Iio j))) :=
  limit.isoLimitCone (matchingPathCone η j)

@[reassoc] private theorem matchingPathIso_inv_π (η : F ⟶ G) (j : J) (k : (Set.Iio j)ᵒᵖ) :
    (matchingPathIso η j).inv ≫ limit.π (restrict (pathDiagram η) (Set.Iio j)) k =
      map ((matchingArrowCone η j).π.app k) := by
  refine (limit.isoLimitCone_inv_π (matchingPathCone η j) k).trans ?_
  change map ((matchingArrowCone η j).π.app k) ≫ 𝟙 _ = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem matchingPathIso_inv_source (η : F ⟶ G) (j : J) :
    (matchingPathIso η j).inv ≫ limMap (restrictMap (pathSource η) (Set.Iio j)) =
      source (limMap (restrictMap η (Set.Iio j))) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limMap_π, ← Category.assoc, matchingPathIso_inv_π]
  change map ((matchingArrowCone η j).π.app k) ≫ source (η.app (op k.unop.val)) = _
  exact map_source ((matchingArrowCone η j).π.app k)

set_option backward.isDefEq.respectTransparency false in
theorem matchingPathIso_inv_target (η : F ⟶ G) (j : J) :
    (matchingPathIso η j).inv ≫ limMap (restrictMap (pathTarget η) (Set.Iio j)) =
      target (limMap (restrictMap η (Set.Iio j))) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limMap_π, ← Category.assoc, matchingPathIso_inv_π]
  change map ((matchingArrowCone η j).π.app k) ≫ target (η.app (op k.unop.val)) = _
  exact map_target ((matchingArrowCone η j).π.app k)

set_option backward.isDefEq.respectTransparency false in
/-- The matching map itself is the actual mapping-path map of the matching square. -/
theorem matchingMap_pathDiagram (η : F ⟶ G) (j : J) :
    map (matchingSquare η j) ≫ (matchingPathIso η j).inv = matchingMap (pathDiagram η) j := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, matchingPathIso_inv_π, matchingMap_π]
  change SimplicialMappingPath.functor.map (matchingSquare η j) ≫
    SimplicialMappingPath.functor.map ((matchingArrowCone η j).π.app k) =
      SimplicialMappingPath.functor.map ((arrowDiagram η).map (homOfLE k.unop.property.le).op)
  rw [← Functor.map_comp]
  apply congrArg (fun f ↦ SimplicialMappingPath.functor.map f)
  apply Arrow.hom_ext
  · exact matchingMap_π F j k
  · exact matchingMap_π G j k

private def pullbackLeftIso {X X' Y Z : SSet.{u}} (e : X ≅ X') {f : X ⟶ Z} {f' : X' ⟶ Z}
    (g : Y ⟶ Z) (he : e.hom ≫ f' = f) : pullback f g ≅ pullback f' g where
  hom := pullback.lift (pullback.fst f g ≫ e.hom) (pullback.snd f g) (by
    rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst f' g ≫ e.inv) (pullback.snd f' g) (by
    simp only [← he, Category.assoc, Iso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private def sourceRelativeIso (η : F ⟶ G) (j : J) :
    pullback (limMap (restrictMap (pathSource η) (Set.Iio j))) (matchingMap F j) ≅
      pullback (source (limMap (restrictMap η (Set.Iio j)))) (matchingMap F j) :=
  pullbackLeftIso (matchingPathIso η j) (matchingMap F j) (by
    rw [← matchingPathIso_inv_source, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])

private def targetRelativeIso (η : F ⟶ G) (j : J) :
    pullback (limMap (restrictMap (pathTarget η) (Set.Iio j))) (matchingMap G j) ≅
      pullback (target (limMap (restrictMap η (Set.Iio j)))) (matchingMap G j) :=
  pullbackLeftIso (matchingPathIso η j) (matchingMap G j) (by
    rw [← matchingPathIso_inv_target, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
private theorem sourceRelativeIso_comparison (η : F ⟶ G) (j : J) :
    relativeComparison (pathSource η) j ≫ (sourceRelativeIso η j).hom = sourceComparison (matchingSquare η j) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sourceRelativeIso, pullbackLeftIso, pullback.lift_fst,
      relativeComparison_fst_assoc]
    rw [← matchingMap_pathDiagram, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (sourceComparison_fst (matchingSquare η j)).symm
  · simp only [Category.assoc, sourceRelativeIso, pullbackLeftIso, pullback.lift_snd, relativeComparison_snd]
    exact (sourceComparison_snd (matchingSquare η j)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem targetRelativeIso_comparison (η : F ⟶ G) (j : J) :
    relativeComparison (pathTarget η) j ≫ (targetRelativeIso η j).hom = targetComparison (matchingSquare η j) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, targetRelativeIso, pullbackLeftIso, pullback.lift_fst,
      relativeComparison_fst_assoc]
    rw [← matchingMap_pathDiagram, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (targetComparison_fst (matchingSquare η j)).symm
  · simp only [Category.assoc, targetRelativeIso, pullbackLeftIso, pullback.lift_snd, relativeComparison_snd]
    exact (targetComparison_snd (matchingSquare η j)).symm

/-- The natural source projection of the path diagram has trivial Kan relative
comparisons at every index where the target matching map is a Kan fibration. -/
theorem pathSource_relative_rlp (η : F ⟶ G) (j : J) [Fibration (matchingMap G j)] :
    (monomorphisms SSet.{u}).rlp (relativeComparison (pathSource η) j) := by
  rw [← (monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso _ (sourceRelativeIso η j).hom,
    sourceRelativeIso_comparison]
  let : Fibration (matchingSquare η j).right := inferInstanceAs (Fibration (matchingMap G j))
  exact sourceComparison_rlp (matchingSquare η j)

/-- The natural terminal-endpoint projection of the path diagram has fibrational
relative comparisons where both original matching maps are Kan fibrations. -/
theorem pathTarget_relative_fibration (η : F ⟶ G) (j : J)
    [Fibration (matchingMap F j)] [Fibration (matchingMap G j)] :
    Fibration (relativeComparison (pathTarget η) j) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  rw [← SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ (targetRelativeIso η j).hom,
    targetRelativeIso_comparison]
  let : Fibration (matchingSquare η j).left := inferInstanceAs (Fibration (matchingMap F j))
  let : Fibration (matchingSquare η j).right := inferInstanceAs (Fibration (matchingMap G j))
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 (targetComparison_fibration (matchingSquare η j))

section KanTowers

variable [WellFoundedLT J]

private abbrev TrivialKan := (monomorphisms SSet.{u}).rlp

omit [HasLimitsOfSize.{w,w} SSet.{u}] in
private theorem fibration_of_trivialKan {X Y : SSet.{u}} {p : X ⟶ Y} (h : TrivialKan p) : Fibration p :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms p h)

private theorem pathSource_limit_rlp (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (hG : ∀ j ∈ S, Fibration (matchingMap G j)) : TrivialKan (limMap (restrictMap (pathSource η) S)) :=
  rlp_limitMap_of_relativeComparisons _ (pathSource η) hS (fun j hj ↦ by
    let := hG j hj
    exact pathSource_relative_rlp η j)

private theorem pathSource_app_rlp (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (hG : ∀ j ∈ S, Fibration (matchingMap G j)) (j : J) (hj : j ∈ S) :
    TrivialKan ((pathSource η).app (op j)) := by
  let := hG j hj
  have h := pathSource_relative_rlp η j
  have hlim := pathSource_limit_rlp η (isLowerSet_Iio j) (fun k hk ↦ hG k (hS (le_of_lt hk) hj))
  have hp := (monomorphisms SSet.{u}).rlp.pullback_snd _ (matchingMap F j) hlim
  exact relativeComparison_snd (pathSource η) j ▸
    (monomorphisms SSet.{u}).rlp.comp_mem _ _ h hp

omit [HasLimitsOfSize.{w,w} SSet.{u}] in
private theorem homotopyInverse_of_comp_left {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g := by
  let : IsIso (toKanHomotopyCategory.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hf
  let : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

omit [HasLimitsOfSize.{w,w} SSet.{u}] in
private theorem homotopyInverse_of_comp_right {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  let : IsIso (toKanHomotopyCategory.map g) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hg
  let : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hfg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g))

private theorem pathDiagram_kan (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (hF : ∀ j ∈ S, (F.obj (op j)).KanComplex) (hGfib : ∀ j ∈ S, Fibration (matchingMap G j))
    (j : J) (hj : j ∈ S) : ((pathDiagram η).obj (op j)).KanComplex := by
  let := hF j hj
  let := fibration_of_trivialKan (pathSource_app_rlp η hS hGfib j hj)
  exact isFibrant_of_fibration ((pathSource η).app (op j))

private theorem pathTarget_app_inverse (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (hF : ∀ j ∈ S, (F.obj (op j)).KanComplex) (hG : ∀ j ∈ S, (G.obj (op j)).KanComplex)
    (hGfib : ∀ j ∈ S, Fibration (matchingMap G j))
    (hη : ∀ j ∈ S, HasSimplicialHomotopyInverse (η.app (op j))) (j : J) (hj : j ∈ S) :
    HasSimplicialHomotopyInverse ((pathTarget η).app (op j)) := by
  let := hF j hj
  let := hG j hj
  let := pathDiagram_kan η hS hF hGfib j hj
  let a := (pathInclusion η).app (op j)
  let l := (pathSource η).app (op j)
  let r := (pathTarget η).app (op j)
  have hsplit : a ≫ l = 𝟙 _ := inclusion_source (η.app (op j))
  have hfac : a ≫ r = η.app (op j) := inclusion_target (η.app (op j))
  have ha := homotopyInverse_of_comp_right a l (hasSimplicialHomotopyInverse_of_rlp_monomorphisms l
    (pathSource_app_rlp η hS hGfib j hj)) (hsplit ▸ (hasSimplicialHomotopyInverse_of_rlp_monomorphisms (𝟙 _)
      (fun _ _ _ _ ↦ inferInstance)))
  exact homotopyInverse_of_comp_left a r ha (hfac ▸ hη j hj)

/-- Over a lower subset, the relative matching comparisons for the path target
lift against all monomorphisms, with hypotheses only on that subset. -/
theorem pathTarget_relative_rlp_on_lowerSet (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (hF : ∀ j ∈ S, (F.obj (op j)).KanComplex) (hG : ∀ j ∈ S, (G.obj (op j)).KanComplex)
    (hFfib : ∀ j ∈ S, Fibration (matchingMap F j)) (hGfib : ∀ j ∈ S, Fibration (matchingMap G j))
    (hη : ∀ j ∈ S, HasSimplicialHomotopyInverse (η.app (op j))) :
    ∀ j ∈ S, (monomorphisms SSet.{u}).rlp (relativeComparison (pathTarget η) j) := by
  intro j
  refine (wellFounded_lt (α := J)).induction
    (C := fun j ↦ j ∈ S → TrivialKan (relativeComparison (pathTarget η) j)) j ?_
  intro j ih hj
  have hlim := rlp_limitMap_of_relativeComparisons (monomorphisms SSet.{u}) (pathTarget η) (isLowerSet_Iio j)
    (fun k hk ↦ ih k hk (hS (le_of_lt hk) hj))
  let q := pullback.snd (limMap (restrictMap (pathTarget η) (Set.Iio j))) (matchingMap G j)
  have hq : TrivialKan q := (monomorphisms SSet.{u}).rlp.pullback_snd _ _ hlim
  let := hG j hj
  let := fibration_of_trivialKan hq
  let : (pullback (limMap (restrictMap (pathTarget η) (Set.Iio j))) (matchingMap G j)).KanComplex :=
    isFibrant_of_fibration q
  let := pathDiagram_kan η hS hF hGfib j hj
  let := hFfib j hj
  let := hGfib j hj
  let := pathTarget_relative_fibration η j
  have hcomp : HasSimplicialHomotopyInverse (relativeComparison (pathTarget η) j ≫ q) :=
    relativeComparison_snd (pathTarget η) j ▸ pathTarget_app_inverse η hS hF hG hGfib hη j hj
  obtain ⟨u, ⟨H⟩, ⟨K⟩⟩ := homotopyInverse_of_comp_right (relativeComparison (pathTarget η) j) q
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms q hq) hcomp
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ u H K

/-- If the diagrams are matching-fibrant and the original comparison has a
pointwise homotopy inverse, the path target relative comparisons lift against
all simplicial monomorphisms. -/
theorem pathTarget_relative_rlp (η : F ⟶ G) (hF : ∀ j, (F.obj (op j)).KanComplex)
    (hG : ∀ j, (G.obj (op j)).KanComplex) (hFfib : ∀ j, Fibration (matchingMap F j))
    (hGfib : ∀ j, Fibration (matchingMap G j)) (hη : ∀ j, HasSimplicialHomotopyInverse (η.app (op j))) :
    ∀ j, (monomorphisms SSet.{u}).rlp (relativeComparison (pathTarget η) j) :=
  fun j ↦ pathTarget_relative_rlp_on_lowerSet η (S := Set.univ) isLowerSet_univ
    (fun k _ ↦ hF k) (fun k _ ↦ hG k) (fun k _ ↦ hFfib k) (fun k _ ↦ hGfib k)
    (fun k _ ↦ hη k) j (Set.mem_univ j)

/-- The actual limit comparison on a lower subset of a well-founded order has
a homotopy inverse using only the Kan, fibrational matching and homotopy
equivalence hypotheses on that subset. -/
theorem hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet (η : F ⟶ G)
    {S : Set J} (hS : IsLowerSet S)
    (hF : ∀ j ∈ S, (F.obj (op j)).KanComplex) (hG : ∀ j ∈ S, (G.obj (op j)).KanComplex)
    (hFfib : ∀ j ∈ S, Fibration (matchingMap F j)) (hGfib : ∀ j ∈ S, Fibration (matchingMap G j))
    (hη : ∀ j ∈ S, HasSimplicialHomotopyInverse (η.app (op j))) :
    HasSimplicialHomotopyInverse (limMap (restrictMap η S)) := by
  let l := limMap (restrictMap (pathSource η) S)
  let r := limMap (restrictMap (pathTarget η) S)
  let a := limMap (restrictMap (pathInclusion η) S)
  have hl : TrivialKan l := pathSource_limit_rlp η hS hGfib
  have hr : TrivialKan r := rlp_limitMap_of_relativeComparisons (monomorphisms SSet.{u}) (pathTarget η) hS
    (pathTarget_relative_rlp_on_lowerSet η hS hF hG hFfib hGfib hη)
  have hsplit : a ≫ l = 𝟙 _ := by
    change lim.map _ ≫ lim.map _ = _
    rw [← Functor.map_comp]
    have he : restrictMap (pathInclusion η) S ≫ restrictMap (pathSource η) S = 𝟙 _ := by
      apply NatTrans.ext
      funext j
      exact inclusion_source (η.app (op j.unop.val))
    rw [he, CategoryTheory.Functor.map_id]
    rfl
  have hfac : a ≫ r = limMap (restrictMap η S) := by
    change lim.map _ ≫ lim.map _ = _
    rw [← Functor.map_comp]
    have he : restrictMap (pathInclusion η) S ≫ restrictMap (pathTarget η) S = restrictMap η S := by
      apply NatTrans.ext
      funext j
      exact inclusion_target (η.app (op j.unop.val))
    rw [he]
    rfl
  rw [← hfac]
  exact hasInverse_comp_of_sections a hsplit hl hr

/-- A pointwise homotopy equivalence between inverse Kan diagrams whose
actual matching maps are fibrations is a homotopy equivalence on the
actual limits over every lower subset of a well-founded partial order. -/
theorem hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams (η : F ⟶ G)
    (hF : ∀ j, (F.obj (op j)).KanComplex) (hG : ∀ j, (G.obj (op j)).KanComplex)
    (hFfib : ∀ j, Fibration (matchingMap F j)) (hGfib : ∀ j, Fibration (matchingMap G j))
    (hη : ∀ j, HasSimplicialHomotopyInverse (η.app (op j))) {S : Set J} (hS : IsLowerSet S) :
    HasSimplicialHomotopyInverse (limMap (restrictMap η S)) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet η hS
    (fun j _ ↦ hF j) (fun j _ ↦ hG j) (fun j _ ↦ hFfib j) (fun j _ ↦ hGfib j) (fun j _ ↦ hη j)

private def terminalDiagram : Jᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj (⊤_ SSet.{u})

private def toTerminalDiagram (F : Jᵒᵖ ⥤ SSet.{u}) : F ⟶ terminalDiagram where
  app j := terminal.from (F.obj j)
  naturality _ _ _ := terminal.hom_ext _ _

private def terminalLimit (S : Set J) :
    IsTerminal (limit (restrict (terminalDiagram : Jᵒᵖ ⥤ SSet.{u}) S)) := by
  let D := restrict (terminalDiagram : Jᵒᵖ ⥤ SSet.{u}) S
  refine IsTerminal.ofUniqueHom (fun X ↦ limit.lift D (Cone.mk (F := D) X {
    app _ := terminal.from X
    naturality _ _ _ := terminal.hom_ext _ _ })) (fun X f ↦ limit.hom_ext (fun j ↦ terminal.hom_ext _ _))

/-- The actual limit of a diagram with fibrational matching maps over any
lower subset is a Kan complex, including the empty subset. -/
theorem kanComplex_limit_of_matchingFibrations (F : Jᵒᵖ ⥤ SSet.{u})
    {S : Set J} (hS : IsLowerSet S) (h : ∀ j ∈ S, Fibration (matchingMap F j)) :
    (limit (restrict F S)).KanComplex := by
  let T : Jᵒᵖ ⥤ SSet.{u} := terminalDiagram
  let η : F ⟶ T := toTerminalDiagram F
  have hf : ∀ j ∈ S, Fibration (relativeComparison η j) := by
    intro j hj
    let : IsIso (matchingMap T j) :=
      isIso_of_isTerminal terminalIsTerminal (terminalLimit (Set.Iio j)) _
    let : IsIso (pullback.fst (limMap (restrictMap η (Set.Iio j))) (matchingMap T j)) :=
      inferInstance
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    rw [← SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _
      (pullback.fst (limMap (restrictMap η (Set.Iio j))) (matchingMap T j)),
      relativeComparison_fst]
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 (h j hj)
  have hlim := rlp_limitMap_of_relativeComparisons SSet.modelCategoryQuillen.J η hS (fun j hj ↦
    (SSet.modelCategoryQuillen.fibration_iff _).1 (hf j hj))
  exact (isFibrant_iff_of_isTerminal (limMap (restrictMap η S)) (terminalLimit S)).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2 hlim)

end KanTowers

end
end LeanFormalizations.Quasicategories.InverseLimitMatching
