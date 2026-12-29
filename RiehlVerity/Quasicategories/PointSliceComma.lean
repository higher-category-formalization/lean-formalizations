module

public import RiehlVerity.Quasicategories.CommaHomotopyComparison
public import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.CoconeFibersPushouts
public import LeanFormalizations.Quasicategories.OppositeCoconeFibers
public import LeanFormalizations.Quasicategories.OneSidedAnodyneProducts
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Point slices and simplicial comma objects

[Riehl–Verity, *Elements*, Corollary D.6.6, p.530](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=544).

Use the point undercategory comparison of Hub #566. For the dual, reverse the
interval, transport both the join slice and the strict endpoint fiber across
opposites and identify the two copies of the point. Pasting pullbacks then
restores the full comma bases with their free projections. The maps are
defined for simplicial sets. Categorical equivalence uses the quasicategory
hypothesis. This does not compare slices of arbitrary diagrams.

Mathlib [currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L140-L180)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison),
[opposites](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Op.lean#L76-L108)
by Joël Riou (copyright 2025), and
[pullback isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L186-L217)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial
universe u
namespace LeanFormalizations.Quasicategories.PointSlice
noncomputable section
private local instance : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
variable {X : SSet.{u}} (x : X _⦋0⦌)
local notation "a" => (SSet.const x : Δ[0] ⟶ X)

private def reverseMap (X : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj X).op ⟶ (ihom (Δ[1] : SSet.{u})).obj X.op :=
  curry ((cylinderReverse _).hom ≫ opFunctor.map ((ihom.ev (Δ[1] : SSet.{u})).app X))

private def reverse (X : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj X).op ≅ (ihom (Δ[1] : SSet.{u})).obj X.op := by
  let t (T : SSet.{u}) : (T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) ≃
      (T.op ⟶ (ihom (Δ[1] : SSet.{u})).obj X.op) :=
    ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv T X).symm.trans
      (opEquivalence.fullyFaithfulFunctor.homEquiv.trans
        (((cylinderReverse T).symm.homCongr (Iso.refl X.op)).trans
          ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv T.op X.op)))
  have : IsIso (reverseMap X) := by
    apply isIso_of_oppositeTestEquivs _ t
    intro T k
    change opFunctor.map k ≫ curry _ =
      curry (((cylinderReverse T).hom ≫ opFunctor.map (uncurry k)) ≫ 𝟙 _)
    rw [Category.comp_id, ← curry_natural_left, ← Category.assoc,
      cylinderReverse_hom_natural, Category.assoc, ← Functor.map_comp, uncurry_eq]
  exact asIso (reverseMap X)

private theorem endpoint (X : SSet.{u}) (i : Fin 2) :
    (reverse X).hom ≫ arrowEndpoint X.op i = opFunctor.map (arrowEndpoint X i.rev) := by
  change reverseMap X ≫ _ = _
  rw [reverseMap, curry_arrowEndpoint, ← Category.assoc, cylinderReverse_hom_endpoint,
    ← Functor.map_comp]
  rfl

local notation "b" => (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ X.op)

private theorem restrict_inverse {K L : SSet.{u}} {p : K ⟶ X} {q : L ⟶ X}
    (e : K ≅ L) (h : e.hom ≫ q = p) (k : e.inv ≫ p = q) :
    joinExtensionsRestrictTo e.hom h ≫ joinExtensionsRestrictTo e.inv k = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  apply Under.UnderMorphism.ext
  change ((joinExtensionsRestrictTo e.inv k).app d
    ((joinExtensionsRestrictTo e.hom h).app d f)).right = f.right
  rw [joinExtensionsRestrictTo_app_right, joinExtensionsRestrictTo_app_right]
  erw [← Category.assoc, ← Functor.map_comp]
  simp
  erw [simplicialJoinBifunctor.map_id (L, stdSimplex.obj d.unop), Category.id_comp]

private def underOp : (leftJoinExtensions a).op ≅ joinExtensions b :=
  let e := stdSimplex.opIso ⦋0⦌
  have h : e.hom ≫ b = opFunctor.map a := (opFunctor_map_const_vertex x).symm
  have k : e.inv ≫ opFunctor.map a = b := by rw [← h, Iso.inv_hom_id_assoc]
  leftJoinExtensionsOpIso a ≪≫
    ⟨joinExtensionsRestrictTo e.inv k, joinExtensionsRestrictTo e.hom h,
      restrict_inverse e.symm k h, restrict_inverse e h k⟩

private theorem underOp_projection :
    (underOp x).hom ≫ joinExtensionsProjection b = opFunctor.map (leftJoinExtensionsProjection a) := by
  unfold underOp
  rw [Iso.trans_hom, Category.assoc, joinExtensionsRestrictTo_projection,
    leftJoinExtensionsOpIso_projection]

local notation "V" => pullback (arrowEndpoint X 1) a

private def targetOp : (V).op ≅ fixedSourceArrows (opObjEquiv.symm x) :=
  (isPullback_oppositeVertexFiber (arrowEndpoint X 1) x (arrowEndpoint X.op 0)
    (reverse X) (endpoint X 0)).isoPullback

private theorem targetOp_projection :
    (targetOp x).hom ≫ fixedSourceArrowsTarget (opObjEquiv.symm x) =
      opFunctor.map (pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0) := by
  change (targetOp x).hom ≫ pullback.fst (arrowEndpoint X.op 0) b ≫ arrowEndpoint X.op 1 = _
  erw [← Category.assoc, targetOp, IsPullback.isoPullback_hom_fst, Category.assoc,
    endpoint, Functor.map_comp]
  rfl

private def target : leftJoinExtensions a ⟶ V :=
  opFunctor.preimage ((underOp x).hom ≫
    pointUndercategoryToFixedSourceArrows (opObjEquiv.symm x) ≫ (targetOp x).inv)

private theorem target_projection :
    target x ≫ pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0 =
      leftJoinExtensionsProjection a := by
  apply opFunctor.map_injective
  rw [Functor.map_comp, target, Functor.map_preimage, Category.assoc, Category.assoc,
    ← targetOp_projection, Iso.inv_hom_id_assoc, pointUndercategoryToFixedSourceArrows_target,
    underOp_projection]

private theorem target_equivalence [X.Quasicategory] : categoricalEquivalences (target x) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [← categoricalEquivalences_op_iff, target, Functor.map_preimage]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows _)
      (categoricalEquivalences.of_isIso _))

private theorem overSquare :
    IsPullback (pullback.snd (𝟙 X ⊗ₘ a) (arrowEndpoints X))
      (pullback.fst (𝟙 X ⊗ₘ a) (arrowEndpoints X) ≫ snd X Δ[0]) (arrowEndpoint X 1) a := by
  have t : IsPullback (snd X Δ[0]) (𝟙 X ⊗ₘ a) a (snd X X) := by
    rw [id_tensorHom]
    exact isPullback_whiskerLeft_snd a X
  have s := (IsPullback.of_hasPullback (𝟙 X ⊗ₘ a) (arrowEndpoints X)).paste_horiz t
  simp only [arrowEndpoints, CartesianMonoidalCategory.lift_snd] at s
  exact s.flip

private theorem over_free :
    (overSquare x).isoPullback.hom ≫ pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0 =
      pullback.fst (𝟙 X ⊗ₘ a) (arrowEndpoints X) ≫ fst X Δ[0] := by
  rw [← Category.assoc, IsPullback.isoPullback_hom_fst]
  simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.tensorHom_fst, Category.comp_id] using
      congrArg (· ≫ fst X X) (pullback.condition (f := 𝟙 X ⊗ₘ a) (g := arrowEndpoints X)).symm

private theorem underSquare :
    IsPullback (pullback.snd (a ⊗ₘ 𝟙 X) (arrowEndpoints X))
      (pullback.fst (a ⊗ₘ 𝟙 X) (arrowEndpoints X) ≫ fst Δ[0] X) (arrowEndpoint X 0) a := by
  have t : IsPullback (fst Δ[0] X) (a ⊗ₘ 𝟙 X) a (fst X X) := by
    refine (isPullback_whiskerLeft_snd a X).of_iso (β_ X Δ[0]) (Iso.refl _) (β_ X X)
      (Iso.refl _) (by simp) ?_ (by simp) (by simp)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have s := (IsPullback.of_hasPullback (a ⊗ₘ 𝟙 X) (arrowEndpoints X)).paste_horiz t
  simp only [arrowEndpoints, CartesianMonoidalCategory.lift_fst] at s
  exact s.flip

private theorem under_free :
    (underSquare x).isoPullback.hom ≫ pullback.fst (arrowEndpoint X 0) a ≫ arrowEndpoint X 1 =
      pullback.fst (a ⊗ₘ 𝟙 X) (arrowEndpoints X) ≫ snd Δ[0] X := by
  rw [← Category.assoc, IsPullback.isoPullback_hom_fst]
  simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.tensorHom_snd, Category.comp_id] using
      congrArg (· ≫ snd X X) (pullback.condition (f := a ⊗ₘ 𝟙 X) (g := arrowEndpoints X)).symm

open CommaHomotopyComparison

/-- The undercategory maps to arrows out of x, retaining the free target. -/
def under : joinExtensions a ⟶ comma a (𝟙 X) :=
  pointUndercategoryToFixedSourceArrows x ≫ (underSquare x).isoPullback.inv

theorem under_projection :
    under x ≫ pullback.fst (a ⊗ₘ 𝟙 X) (arrowEndpoints X) ≫ snd Δ[0] X =
      joinExtensionsProjection a := by
  erw [under, ← under_free, Category.assoc, Iso.inv_hom_id_assoc]
  exact pointUndercategoryToFixedSourceArrows_target x

theorem under_equivalence [X.Quasicategory] : categoricalEquivalences (under x) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
    (categoricalEquivalences.of_isIso (underSquare x).isoPullback.inv)

/-- The overcategory maps to arrows into x, retaining the free source. -/
def over : leftJoinExtensions a ⟶ comma (𝟙 X) a :=
  target x ≫ (overSquare x).isoPullback.inv

theorem over_projection :
    over x ≫ pullback.fst (𝟙 X ⊗ₘ a) (arrowEndpoints X) ≫ fst X Δ[0] =
      leftJoinExtensionsProjection a := by
  rw [over, ← over_free, Category.assoc, Iso.inv_hom_id_assoc, target_projection]

theorem over_equivalence [X.Quasicategory] : categoricalEquivalences (over x) :=
  categoricalEquivalences.comp_mem _ _ (target_equivalence x) (categoricalEquivalences.of_isIso _)

end

end LeanFormalizations.Quasicategories.PointSlice
