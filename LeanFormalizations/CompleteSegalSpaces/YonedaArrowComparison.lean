module

public import LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.PointFatJoinAdjunction
public import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.CompleteSegalSpaces.RezkRestrictionTranspose
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Fixed-source arrows and the join model for covariant Yoneda

The mate of the pointed fat-join comparison sends a join simplex to
a fixed-source arrow family. It lies over the base and carries the
identity to the constant arrow. For a complete Segal space its rows
are categorical anodyne: pullback along the standard section of the
fat comparison is a trivial fibration on pointed weights, and the
comparison induces a section of that fibration.

Thus, for every Reedy fibration (in particular a Reedy left fibration),
restriction on vertical sections is a trivial Kan fibration. Evaluation
commutes strictly in the common vertex fiber, so the two evaluations
are invertible in the Kan homotopy category precisely together.
This does not establish invertibility of either evaluation.

See [Rasekh, *Yoneda Lemma for Simplicial Spaces*](https://arxiv.org/abs/1711.03160)
for the covariant Yoneda problem.
-/

@[expose] public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction

universe u
namespace LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

/-- The fat-to-ordinary point-join map in the category under the source vertex. -/
noncomputable def pointedComparison : pointFatJoinUnderLeft.{u} ⟶ simplicialJoinUnderLeft Δ[0] where
  app T := Under.homMk (pointFatJoinComparison T) (pointFatJoinComparison_onPoint T)
  naturality _ _ f := Under.UnderMorphism.ext (pointFatJoinComparison_naturality f)

theorem stdSection_onPoint (n : ℕ) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫ pointFatJoinStdSection n =
      pointFatJoinPoint Δ[n] := by
  have e := congrArg (SSet.ι₀ ≫ ·) (pointFatJoinStdDeformation_onPoint.{u} n)
  rw [SSet.ι₀_comp_assoc, ι₀_pointFatJoinStdDeformation, ← Category.assoc,
    pointFatJoinComparison_onPoint, ← Category.assoc, SSet.ι₀_fst, Category.id_comp] at e
  exact e

/-- A section at each standard simplex, not asserted to be natural in the weight. -/
noncomputable def pointedSection (n : ℕ) :
    (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n] ⟶ pointFatJoinUnderLeft.obj Δ[n] :=
  Under.homMk (pointFatJoinStdSection n) (stdSection_onPoint n)

theorem pointedSection_comparison (n : ℕ) : pointedSection.{u} n ≫ pointedComparison.app Δ[n] = 𝟙 _ :=
  Under.UnderMorphism.ext (pointFatJoinStdSection_comp n)

theorem categoricalAnodyneExtensions_pointedSection (n : ℕ) :
    SSet.categoricalAnodyneExtensions (pointedSection.{u} n).right := by
  change SSet.categoricalAnodyneExtensions (pointFatJoinStdSection.{u} n)
  have h : IsSplitMono (pointFatJoinStdSection.{u} n) :=
    IsSplitMono.mk' ⟨_, pointFatJoinStdSection_comp n⟩
  refine ⟨inferInstance, SSet.categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_pointFatJoinComparison_stdSimplex n) ?_⟩
  rw [pointFatJoinStdSection_comp]
  exact SSet.categoricalEquivalences.id_mem _

/-- Transpose against the vertical test, using the isofibration criterion for completeness. -/
theorem rlp_monomorphisms_horizontalRestriction {X : BisimplicialSet.{u}}
    (hx : IsCompleteSegalSpaceSpec X)
    {K L : SSet.{u}} {k : K ⟶ L} (hk : SSet.categoricalAnodyneExtensions k) :
    (monomorphisms SSet).rlp (horizontalRestriction X k) := by
  intro A B j hj
  let : Mono j := hj
  let : SSet.Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace X) A) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hx.1 A
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose X k j).mpr
  have hf := ((isCompleteSegalSpaceSpec_iff_transpose_isofibrations X).mp hx).2 j
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations hf k hk

/-- The vertical space of column diagrams whose distinguished vertex is fixed at `a`. -/
noncomputable abbrev pointedWeight (X : BisimplicialSet.{u}) (a : Vertex X)
    (P : Under (Δ[0] : SSet.{u})) : SSet.{u} :=
  pointedColumns X a ⋙ coyoneda.obj (op P)

/-- Precomposition of diagrams preserving the distinguished vertex. -/
noncomputable abbrev restrictPointed (X : BisimplicialSet.{u}) (a : Vertex X)
    {P Q : Under (Δ[0] : SSet.{u})} (k : P ⟶ Q) : pointedWeight X a Q ⟶ pointedWeight X a P :=
  whiskerLeft (pointedColumns X a) (coyoneda.map k.op)

/-- Forget the equation fixing the distinguished vertex. -/
noncomputable def forgetPoint (X : BisimplicialSet.{u}) (a : Vertex X)
    (P : Under (Δ[0] : SSet.{u})) :
    pointedWeight X a P ⟶ horizontalWeightedLimit X P.right where
  app _ := ↾fun x => x.right
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- An unpointed extension necessarily respects the given point since it restricts along `k`. -/
theorem rlp_monomorphisms_restrictPointed {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) {P Q : Under (Δ[0] : SSet.{u})} {k : P ⟶ Q}
    (hk : SSet.categoricalAnodyneExtensions k.right) :
    (monomorphisms SSet).rlp (restrictPointed X a k) := by
  intro A B j hj
  constructor
  intro u v sq
  have hf : restrictPointed X a k ≫ forgetPoint X a P =
      forgetPoint X a Q ≫ horizontalRestriction X k.right := rfl
  have s : CommSq (u ≫ forgetPoint X a Q) j (horizontalRestriction X k.right)
      (v ≫ forgetPoint X a P) := by
    constructor
    rw [Category.assoc, ← hf, ← Category.assoc, sq.w, Category.assoc]
  have := rlp_monomorphisms_horizontalRestriction hx hk j hj
  have hpoint (d : SimplexCategoryᵒᵖ) (x : B.obj d) :
      Q.hom ≫ s.lift.app d x = ((pointedColumns X a).obj d).hom := by
    have h : k.right ≫ s.lift.app d x = (v.app d x).right :=
      ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right d) x
    rw [← Under.w k, Category.assoc, h, Under.w]
  let w : B ⟶ pointedWeight X a Q :=
    { app := fun d => ↾fun x => Under.homMk (s.lift.app d x) (hpoint d x)
      naturality := by
        intro d e θ
        apply ConcreteCategory.hom_ext
        intro x
        apply Under.UnderMorphism.ext
        exact ConcreteCategory.congr_hom (s.lift.naturality θ) x }
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Under.UnderMorphism.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_left d) x
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply Under.UnderMorphism.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right d) x

/-- Precomposition is a section of the trivial fibration induced by the pointed section. -/
theorem categoricalAnodyneExtensions_restrictPointed_comparison {X : BisimplicialSet.{u}}
    (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) (n : ℕ) :
    SSet.categoricalAnodyneExtensions (restrictPointed X a (pointedComparison.app Δ[n])) := by
  have hr : restrictPointed X a (pointedComparison.app Δ[n]) ≫
      restrictPointed X a (pointedSection n) = 𝟙 _ := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    change pointedSection n ≫ pointedComparison.app Δ[n] ≫ x = x
    rw [← Category.assoc, pointedSection_comparison, Category.id_comp]
  have : IsSplitMono (restrictPointed X a (pointedComparison.app Δ[n])) := IsSplitMono.mk' ⟨_, hr⟩
  refine ⟨inferInstance, SSet.categoricalEquivalences.of_postcomp _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_restrictPointed hx a (categoricalAnodyneExtensions_pointedSection n))) ?_⟩
  rw [hr]
  exact SSet.categoricalEquivalences.id_mem _

/-- Mate of the pointed comparison between the right adjoints of the two join functors. -/
noncomputable def columnMate :
    joinExtensionsArrow (Δ[0] : SSet.{u}) ⋙ CategoryTheory.Arrow.leftFunc ⟶
      fixedSourceArrowsFunctor :=
  conjugateEquiv (simplicialJoinUnderLeftAdjunction _) pointFatJoinUnderAdjunction pointedComparison

theorem columnMate_homEquiv {K : SSet.{u}} (P : Under (Δ[0] : SSet.{u}))
    (s : K ⟶ (joinExtensionsArrow Δ[0] ⋙ CategoryTheory.Arrow.leftFunc).obj P) :
    (pointFatJoinUnderAdjunction.homEquiv K P).symm (s ≫ columnMate.app P) =
      pointedComparison.app K ≫ ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv K P).symm s := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    columnMate, conjugateEquiv_counit, ← Category.assoc, pointedComparison.naturality, Category.assoc]

/-- The simplicial space of arrows with source fixed at `a`, computed columnwise. -/
noncomputable abbrev arrows (X : BisimplicialSet.{u}) (a : Vertex X) :=
  transposeSimplicialSpace (pointedColumns X a ⋙ fixedSourceArrowsFunctor)

/-- Compare the join representable to fixed-source arrows by the actual column mate. -/
noncomputable def joinToArrow (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentable X a ⟶ arrows X a :=
  horizontalColumnFunctors.flip.map (whiskerLeft (pointedColumns X a) columnMate)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted limit of the transposed right adjoint is the pointed diagram space. -/
noncomputable def pointedWeightIso {L : SSet.{u} ⥤ Under (Δ[0] : SSet.{u})}
    {R : Under (Δ[0] : SSet.{u}) ⥤ SSet.{u}} (ad : L ⊣ R) (X : BisimplicialSet.{u})
    (a : Vertex X) (K : SSet.{u}) :
    horizontalWeightedLimit (transposeSimplicialSpace (pointedColumns X a ⋙ R)) K ≅
      pointedWeight X a (L.obj K) :=
  NatIso.ofComponents (fun d => (ad.homEquiv K ((pointedColumns X a).obj d)).symm.toIso)
    (by
      intro d e φ
      apply ConcreteCategory.hom_ext
      intro s
      exact ad.homEquiv_naturality_right_symm s ((pointedColumns X a).map φ))

theorem joinToArrow_weighted (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    horizontalWeightedLimitMap (joinToArrow X a) K ≫
        (pointedWeightIso pointFatJoinUnderAdjunction X a K).hom =
      (pointedWeightIso (simplicialJoinUnderLeftAdjunction Δ[0]) X a K).hom ≫
        restrictPointed X a (pointedComparison.app K) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact columnMate_homEquiv ((pointedColumns X a).obj d) x

set_option backward.isDefEq.respectTransparency false in
/-- At a horizontal simplex the mate is categorically anodyne in the vertical direction. -/
theorem categoricalAnodyneExtensions_joinToArrow_app {X : BisimplicialSet.{u}}
    (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) (n : ℕ) :
    SSet.categoricalAnodyneExtensions ((joinToArrow X a).app (op ⦋n⦌)) := by
  let e : Arrow.mk (horizontalWeightedLimitMap (joinToArrow X a) Δ[n]) ≅
      Arrow.mk ((joinToArrow X a).app (op ⦋n⦌)) :=
    Arrow.isoMk (horizontalWeightedLimitStdSimplex _ _) (horizontalWeightedLimitStdSimplex _ _)
      (horizontalWeightedLimitStdSimplex_natural (joinToArrow X a) n).symm
  let t : Arrow.mk (horizontalWeightedLimitMap (joinToArrow X a) Δ[n]) ≅
      Arrow.mk (restrictPointed X a (pointedComparison.app Δ[n])) :=
    Arrow.isoMk (pointedWeightIso (simplicialJoinUnderLeftAdjunction Δ[0]) X a Δ[n])
      (pointedWeightIso pointFatJoinUnderAdjunction X a Δ[n]) (joinToArrow_weighted X a Δ[n]).symm
  have h := categoricalAnodyneExtensions_restrictPointed_comparison hx a n
  exact ⟨((monomorphisms SSet).arrow_mk_iso_iff (e.symm ≪≫ t)).mpr h.1,
    (SSet.categoricalEquivalences.arrow_mk_iso_iff (e.symm ≪≫ t)).mpr h.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem columnMate_target (P : Under (Δ[0] : SSet.{u})) :
    columnMate.app P ≫ fixedSourceArrowsTarget (SSet.yonedaEquiv P.hom) =
      joinExtensionsProjection P.hom := by
  let s := 𝟙 ((joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj P)
  let t := ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv _ P).symm s
  have h := columnMate_homEquiv P s
  rw [pointFatJoinUnderAdjunction_homEquiv, Category.id_comp] at h
  have g := congrArg (pointFatJoinUnderHomEquiv _ P) h
  rw [Equiv.apply_symm_apply] at g
  rw [g, ← fixedSourceArrowsHomEquiv_target, pointFatJoinUnderHomEquiv_onCylinder,
    Under.comp_right]
  change leftCylinderEndpoint 1 _ ≫ pointFatJoinCylinder _ ≫ pointFatJoinComparison _ ≫ t.right = _
  rw [← Category.assoc (pointFatJoinCylinder _), pointFatJoinComparison_onCylinder,
    ← Category.assoc, leftCylinderEndpoint_one_cylinderToPrefixJoin,
    ← simplicialJoinUnderLeft_homEquiv_projection]
  exact (congrArg (fun u => u ≫ joinExtensionsProjection P.hom)
    ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv _ P |>.apply_symm_apply s)).trans
      (Category.id_comp _)

/-- The target of a fixed-source arrow, natural in pointed simplicial sets. -/
noncomputable def columnTarget :
    fixedSourceArrowsFunctor.{u} ⟶ Under.forget (Δ[0] : SSet.{u}) where
  app P := fixedSourceArrowsTarget (SSet.yonedaEquiv P.hom)
  naturality P Q f := by
    change fixedSourceArrowsMap f ≫ fixedSourceArrowsTarget _ =
      fixedSourceArrowsTarget _ ≫ f.right
    rw [← fixedSourceArrowsHomEquiv_target]
    have h := fixedSourceArrowsMap_onCylinder f (𝟙 _)
    rw [Category.id_comp] at h
    rw [h, ← Category.assoc, fixedSourceArrowsHomEquiv_target, Category.id_comp]

/-- The target projection of the fixed-source arrow object. -/
noncomputable def target (X : BisimplicialSet.{u}) (a : Vertex X) : arrows X a ⟶ X :=
  horizontalColumnFunctors.flip.map (whiskerLeft (pointedColumns X a) columnTarget)

set_option backward.isDefEq.respectTransparency false in
/-- The mate is a map over the given base, with its actual target projection. -/
theorem joinToArrow_target (X : BisimplicialSet.{u}) (a : Vertex X) :
    joinToArrow X a ≫ target X a = covariantRepresentableProjection X a := by
  unfold joinToArrow target
  rw [← Functor.map_comp]
  apply congrArg horizontalColumnFunctors.flip.map
  apply NatTrans.ext
  funext d
  exact columnMate_target ((pointedColumns X a).obj d)

/-- No rowwise equivalences or input lifting premises: the actual mate
of the fat-point comparison has the mixed lifting property over the base. -/
theorem hasLiftingProperty_joinToArrow_pushoutProduct {X E K L : BisimplicialSet.{u}}
    (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) {p : E ⟶ X} (hp : IsReedyFibration p) {j : K ⟶ L} [Mono j]
    (s : (curriedTensor BisimplicialSet).PushoutObjObj (joinToArrow X a) j) :
    HasLiftingProperty s.ι p :=
  hasLiftingProperty_pushoutProduct (categoricalAnodyneExtensions_joinToArrow_app hx a) s hp hx.1.1

theorem rlp_monomorphisms_precomp {X E : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) {p : E ⟶ X} (hp : IsReedyFibration p) :
    (monomorphisms SSet).rlp (restriction (joinToArrow X a) p (target X a)) :=
  rlp_monomorphisms_restriction (categoricalAnodyneExtensions_joinToArrow_app hx a) hp hx.1.1 _

noncomputable abbrev pointed {Z : SSet.{u}} (z : Z _⦋0⦌) : Under (Δ[0] : SSet.{u}) :=
  Under.mk (SSet.const z)

noncomputable def joinConst {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (simplicialJoinUnderLeft Δ[0]).obj Δ[0] ⟶ pointed z :=
  Under.homMk (SSet.const z) (SSet.comp_const _ _)

noncomputable def fatConst {Z : SSet.{u}} (z : Z _⦋0⦌) :
    pointFatJoinUnderLeft.obj Δ[0] ⟶ pointed z :=
  Under.homMk (SSet.const z) (SSet.comp_const _ _)

/-- The vertex classified by the constant pointed fat cylinder. -/
noncomputable def constArrow {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ fixedSourceArrowsFunctor.obj (pointed z) :=
  pointFatJoinUnderHomEquiv Δ[0] (pointed z) (fatConst z)

/-- The cylinder underlying this vertex is the constant cylinder at `z`. -/
theorem constArrow_cylinder {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (fixedSourceArrowsHomEquiv (SSet.yonedaEquiv (pointed z).hom) (constArrow z)).val =
      SSet.const z :=
  (pointFatJoinUnderHomEquiv_onCylinder (fatConst z)).trans (SSet.comp_const _ _)

set_option backward.isDefEq.respectTransparency false in
theorem joinConst_identity {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv Δ[0] (pointed z) (joinConst z) =
      SSet.const (pointUndercategoryIdentity z) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply Under.UnderMorphism.ext
  change (((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv Δ[0] (pointed z)
    (joinConst z)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))).right = _
  rw [simplicialJoinUnderLeft_homEquiv_app_right]
  exact SSet.comp_const _ _

set_option backward.isDefEq.respectTransparency false in
theorem columnMate_identity {Z : SSet.{u}} (z : Z _⦋0⦌) :
    (columnMate.app (pointed z)).app (op ⦋0⦌) (pointUndercategoryIdentity z) =
      SSet.yonedaEquiv (constArrow z) := by
  have t : pointedComparison.app Δ[0] ≫ joinConst z = fatConst z :=
    Under.UnderMorphism.ext (SSet.comp_const _ _)
  have h := columnMate_homEquiv (pointed z)
    ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv Δ[0] (pointed z) (joinConst z))
  rw [Equiv.symm_apply_apply, t, joinConst_identity,
    pointFatJoinUnderAdjunction_homEquiv] at h
  have k := congrArg (pointFatJoinUnderHomEquiv _ _) h
  rw [Equiv.apply_symm_apply] at k
  have l := congrArg SSet.yonedaEquiv k
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at l
  exact l

/-- The marked point of the arrow object, defined independently of the mate. -/
noncomputable def constantArrowPoint (X : BisimplicialSet.{u}) (a : Vertex X) :
    vertexObject ⟶ arrows X a :=
  (vertexMapEquiv (arrows X a)).symm
    (SSet.yonedaEquiv (X := fixedSourceArrowsFunctor.obj (pointed (vertexInColumn X a (op ⦋0⦌))))
      (constArrow (vertexInColumn X a (op ⦋0⦌))))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison carries the join identity to the constant arrow. -/
theorem joinToArrow_identity (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentityMap X a ≫ joinToArrow X a = constantArrowPoint X a := by
  apply (vertexMapEquiv (arrows X a)).injective
  rw [constantArrowPoint, Equiv.apply_symm_apply]
  let t := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  rw [vertexMapEquiv_eq_app _ _ t, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ← vertexMapEquiv_eq_app,
    covariantRepresentableIdentityMap, Equiv.apply_symm_apply]
  exact columnMate_identity (vertexInColumn X a (op ⦋0⦌))

theorem constantArrowPoint_target (X : BisimplicialSet.{u}) (a : Vertex X) :
    verticalPoint (constantArrowPoint X a ≫ target X a) = SSet.const a := by
  rw [← joinToArrow_identity, Category.assoc, joinToArrow_target,
    covariantRepresentableIdentityMap_projection]

/-- Restrict arrow sections to join sections, identifying the two base diagrams. -/
noncomputable def sectionsToJoin {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (target X a) ⟶
      verticalSliceMappingSpace p (covariantRepresentableProjection X a) :=
  restriction (joinToArrow X a) p (target X a) ≫ eqToHom
    (congrArg (verticalSliceMappingSpace p) (joinToArrow_target X a))

/-- Restriction is a trivial Kan fibration. Only the Reedy part of left fibrancy is needed. -/
theorem rlp_monomorphisms_sectionsToJoin {X E : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) {p : E ⟶ X} (hp : IsReedyFibration p) :
    (monomorphisms SSet).rlp (sectionsToJoin p a) :=
  (monomorphisms SSet).rlp.comp_mem _ _ (rlp_monomorphisms_precomp hx a hp)
    ((monomorphisms SSet).rlp_of_isIso _)

/-- Evaluate at the constant arrow in the same strict vertex fiber as join evaluation. -/
noncomputable def arrowEvaluation {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (target X a) ⟶
      pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) :=
  verticalSlicePointEvaluation p (target X a) (constantArrowPoint X a) ≫
    eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) => pullback (p.app (op ⦋0⦌)) z)
      (constantArrowPoint_target X a))

theorem verticalSlicePointEvaluation_cast_fst {X E A : BisimplicialSet.{u}} (p : E ⟶ X) (g : A ⟶ X)
    (h : vertexObject ⟶ A) (a : Vertex X) (w : verticalPoint (h ≫ g) = SSet.const a) :
    verticalSlicePointEvaluation p g h ≫
      eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) => pullback (p.app (op ⦋0⦌)) z) w)
        ≫ pullback.fst _ _ =
      verticalSlicePointEvaluation p g h ≫ pullback.fst _ _ := by
  have t {Z B : SSet.{u}} {q : Z ⟶ B} {i j : (Δ[0] : SSet.{u}) ⟶ B} (e : i = j) :
      eqToHom (congrArg (fun z => pullback q z) e) ≫ pullback.fst _ _ = pullback.fst _ _ := by
    subst j
    rw [eqToHom_refl, Category.id_comp]
  rw [t w]

theorem cast_verticalSlicePointEvaluation_fst {X E A : BisimplicialSet.{u}} (p : E ⟶ X) {g f : A ⟶ X}
    {i j : vertexObject ⟶ A} (w : g = f) (h : i = j) :
    eqToHom (congrArg (verticalSliceMappingSpace p) w) ≫
      verticalSlicePointEvaluation p f j ≫ pullback.fst _ _ =
    verticalSlicePointEvaluation p g i ≫ pullback.fst _ _ := by
  subst f j
  rw [eqToHom_refl, Category.id_comp]

/-- Equality as maps of spaces, not just after Kan localization. -/
theorem sectionsToJoin_covariantYonedaEvaluation {X E : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    sectionsToJoin p a ≫ covariantYonedaEvaluation p a = arrowEvaluation p a := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, covariantYonedaEvaluation, Category.assoc,
    verticalSlicePointEvaluation_cast_fst _ _ _ _ (covariantRepresentableIdentityMap_projection X a),
    arrowEvaluation, Category.assoc,
    verticalSlicePointEvaluation_cast_fst _ _ _ _ (constantArrowPoint_target X a),
    sectionsToJoin, Category.assoc,
    cast_verticalSlicePointEvaluation_fst p (joinToArrow_target X a) rfl, restriction_evaluation_fst,
    joinToArrow_identity]

/-- Transport target invertibility using the literal comparison triangle.
No claim of invertibility is made without proof on one side. -/
theorem isIso_covariantYonedaEvaluation_iff_arrowEvaluation {X E : BisimplicialSet.{u}}
    (hx : IsCompleteSegalSpaceSpec X)
    (a : Vertex X) {p : E ⟶ X} (hp : IsReedyFibration p) :
    IsIso (toKanHomotopyCategory.map (covariantYonedaEvaluation p a)) ↔
      IsIso (toKanHomotopyCategory.map (arrowEvaluation p a)) := by
  let : IsIso (toKanHomotopyCategory.map (sectionsToJoin p a)) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_sectionsToJoin hx a hp))
  rw [← sectionsToJoin_covariantYonedaEvaluation, Functor.map_comp, isIso_comp_left_iff]

-- A two-valued coefficient over the point, not the identity or a terminal fiber.
private def discretePoint {A : BisimplicialSet.{0}} {U : Type} (b : U) :
    A ⟶ constantDiscrete U where
  app _ := SSet.const b
  naturality _ _ f := by
    change A.map f ≫ SSet.const (Y := (SimplicialObject.const (Type 0)).obj U) b =
      SSet.const b ≫ 𝟙 _
    rw [SSet.comp_const, Category.comp_id]

private def unitTerminal : IsTerminal (constantDiscrete Unit) := by
  refine IsTerminal.ofUniqueHom (fun _ => discretePoint ()) ?_
  intro A f
  ext d e x
  exact @Subsingleton.elim Unit _ _ _

private abbrev boolProjection : constantDiscrete Bool ⟶ constantDiscrete Unit :=
  discretePoint ()

private theorem boolProjection_left : IsReedyLeftFibration boolProjection := by
  refine ⟨(isReedyFibration_iff_isReedyFibrant_of_isTerminal unitTerminal _).2
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1, ?_⟩
  intro n
  let i := horizontalInitialVertex.{0} n
  have h : IsIso (horizontalRestriction (constantDiscrete Bool) i) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (isIso_iff_bijective _).2
    change Function.Bijective (fun f : (Δ[n] : SSet.{0}) ⟶
        (SimplicialObject.const (Type 0)).obj Bool => i ≫ f)
    constructor
    · intro f g e
      change i ≫ f = i ≫ g at e
      rw [SSet.stdSimplex.hom_to_const_eq f, SSet.stdSimplex.hom_to_const_eq g,
        SSet.comp_const, SSet.comp_const] at e
      rw [SSet.stdSimplex.hom_to_const_eq f, SSet.stdSimplex.hom_to_const_eq g]
      exact congrArg (fun b => (SSet.const (Y := (SimplicialObject.const (Type 0)).obj Bool) b :
        (Δ[n] : SSet.{0}) ⟶ _)) (ConcreteCategory.congr_hom
          (NatTrans.congr_app e (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Δ[0])))
    · intro f
      rw [SSet.stdSimplex.hom_to_const_eq f]
      exact ⟨SSet.const _, SSet.comp_const _ _⟩
  let : IsIso (horizontalRestriction (constantDiscrete Unit) i) :=
    isIso_of_isTerminal (unitTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) _)
      (unitTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) _) _
  let : IsIso (relativeHorizontalRestriction boolProjection i) := by
    rw [← relativeHorizontalRestriction_fst boolProjection i, isIso_comp_right_iff] at h
    exact h
  exact (monomorphisms SSet).rlp_of_isIso (relativeHorizontalRestriction boolProjection i)

private noncomputable def boolSection (b : Bool) :
    (Δ[0] : SSet.{0}) ⟶ verticalSliceMappingSpace boolProjection
      (target (constantDiscrete Unit) ()) :=
  pullback.lift (verticalDiagramPoint (discretePoint b)) (𝟙 _) (by
    rw [Category.id_comp]
    change verticalPoint (diagramMapPoint (discretePoint b)) ≫
        ((ihom (arrows (constantDiscrete Unit) ())).map boolProjection).app (op ⦋0⦌) =
      verticalPoint (diagramMapPoint (target (constantDiscrete Unit) ()))
    rw [verticalPoint_comp, diagramMapPoint_postcompose, unitTerminal.hom_ext
      (discretePoint b ≫ boolProjection) (target (constantDiscrete Unit) ())])

private theorem boolSection_value (b : Bool) :
    boolSection b ≫ sectionsToJoin boolProjection () ≫ covariantYonedaEvaluation boolProjection () ≫
      pullback.fst _ _ = SSet.const b := by
  rw [← Category.assoc (sectionsToJoin _ _), sectionsToJoin_covariantYonedaEvaluation,
    arrowEvaluation, Category.assoc, verticalSlicePointEvaluation_cast_fst _ _ _ _
      (constantArrowPoint_target (constantDiscrete Unit) ())]
  unfold verticalSlicePointEvaluation boolSection
  rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  change verticalPoint (diagramMapPoint (discretePoint b)) ≫
      (evaluationAtPoint (constantArrowPoint (constantDiscrete Unit) ())
        (constantDiscrete Bool)).app (op ⦋0⦌) = _
  rw [verticalPoint_comp, diagramMapPoint_evaluationAtPoint]
  unfold verticalPoint
  rw [NatTrans.comp_app, ← Category.assoc]
  exact SSet.comp_const _ _

-- Both values survive the actual comparison into the same strict fiber.
example : (monomorphisms SSet).rlp (sectionsToJoin boolProjection ()) ∧
    boolSection false ≫ sectionsToJoin boolProjection () ≠
      boolSection true ≫ sectionsToJoin boolProjection () := by
  refine ⟨rlp_monomorphisms_sectionsToJoin (isCompleteSegalSpaceSpec_constantDiscrete Unit)
    () boolProjection_left.1, ?_⟩
  intro eq
  have h := boolSection_value false
  rw [← Category.assoc, eq, Category.assoc, boolSection_value] at h
  exact Bool.noConfusion (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Δ[0])))

-- In the walking arrow, lift the identity section at the source.
-- Its value at the constant arrow is the specified identity in the vertex fiber.
example :
    let X := coherentNerve.obj (nerve (Fin 2))
    let a : Vertex X := ((coherentNerveCompRowZeroIso.inv.app (nerve (Fin 2))).app
      (op ⦋0⦌)) (nerveEquiv.symm (0 : Fin 2))
    let p := covariantRepresentableProjection X a
    ∃ s : (Δ[0] : SSet.{0}) ⟶ verticalSliceMappingSpace p (target X a),
      s ≫ sectionsToJoin p a = covariantRepresentableIdentitySection X a ∧
      s ≫ arrowEvaluation p a ≫ pullback.fst _ _ =
        verticalPoint (covariantRepresentableIdentityMap X a) := by
  intro X a p
  have hx : IsCompleteSegalSpaceSpec X :=
    coherentNerve_completeSegal_conditions_of_quasicategory (nerve (Fin 2))
  have hp : IsReedyLeftFibration p := isReedyLeftFibration_covariantRepresentableProjection hx.1 a
  have := rlp_monomorphisms_sectionsToJoin hx a hp.1 (SSet.boundary 0).ι
    (show Mono (SSet.boundary.{0} 0).ι from inferInstance)
  let sq : CommSq (initialBoundaryZero.to _) (SSet.boundary 0).ι (sectionsToJoin p a)
      (covariantRepresentableIdentitySection X a) := ⟨initialBoundaryZero.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  rw [← sectionsToJoin_covariantYonedaEvaluation, Category.assoc, ← Category.assoc sq.lift,
    sq.fac_right, covariantYonedaEvaluation_identity]

end LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
