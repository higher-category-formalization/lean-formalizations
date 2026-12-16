module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# The apex inclusion of a simplicial cone

Postcomposition along a left fibration induces lifting against monomorphisms
on the undercategory of any vertex. Under the join–slice adjunction, a
generating boundary lifts as the left horn obtained by prepending the vertex.
Applying this property to the empty inclusion in the base gives the left
anodyne inclusion of the apex of an arbitrary cone.

See Lurie, *Higher Topos Theory*, Definition 1.2.8.1, Proposition 1.2.9.2,
and §2.1.2, and Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 1.7.1 for the downstream limit comparison.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A left fibration induces a map of vertex undercategories that lifts
against all simplicial monomorphisms. -/
theorem rlp_joinExtensionsPostcomp_point_of_leftFibration {X Y : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ X) (q : X ⟶ Y) (hq : leftFibrations q) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsPostcomp a q) := by
  rw [SSet.rlp_monomorphisms]
  rintro A B j' ⟨n⟩
  let P := (Δ[0] : SSet.{u})
  let H := (∂Δ[n] : SSet.{u})
  let D := (Δ[n] : SSet.{u})
  let j : H ⟶ D := (SSet.boundary n).ι
  let k := simplicialJoinBifunctor.map (𝟙 P ×ₘ j)
  let horn := (SSet.horn (n + 1) (0 : Fin (n + 2))).ι
  let shape := Arrow.isoMk' k horn (prefixPointJoinBoundaryIso n)
    (prefixPointJoinStdIso n) (prefixPointJoinBoundaryIso_hom_ι n)
  have liftJoin : HasLiftingProperty k q :=
    (HasLiftingProperty.iff_of_arrow_iso_left shape q).mpr
      (hq horn ⟨0, by change 0 < n + 1; omega⟩)
  refine ⟨fun {f g} sq ↦ ?_⟩
  let adj := simplicialJoinUnderLeftAdjunction P
  let af := (adj.homEquiv H (Under.mk a)).symm f
  let ag := (adj.homEquiv D (Under.mk (a ≫ q))).symm g
  have hf : adj.homEquiv H (Under.mk a) af = f :=
    (adj.homEquiv H (Under.mk a)).apply_symm_apply f
  have hg : adj.homEquiv D (Under.mk (a ≫ q)) ag = g :=
    (adj.homEquiv D (Under.mk (a ≫ q))).apply_symm_apply g
  have agree : af ≫ joinExtensionsPostcompUnder a q =
      (simplicialJoinUnderLeft P).map j ≫ ag := by
    apply (adj.homEquiv H (Under.mk (a ≫ q))).injective
    rw [← joinExtensionsPostcomp_homEquiv, adj.homEquiv_naturality_left, hf, hg]
    exact sq.w
  let sqJoin : CommSq af.right k q ag.right := ⟨congrArg Under.Hom.right agree⟩
  let : sqJoin.HasLift := liftJoin.sq_hasLift sqJoin
  have ha : simplicialJoinInl P D ≫ sqJoin.lift = a := by
    have hn := simplicialJoinInl_naturality (𝟙 P) j
    rw [Category.id_comp] at hn
    have hface : simplicialJoinInl P H ≫ k = simplicialJoinInl P D := hn
    calc
      simplicialJoinInl P D ≫ sqJoin.lift = simplicialJoinInl P H ≫ (k ≫ sqJoin.lift) := by
        rw [← Category.assoc, hface]
      _ = simplicialJoinInl P H ≫ af.right := congrArg (simplicialJoinInl P H ≫ ·) sqJoin.fac_left
      _ = a := Under.w af
  let l : (simplicialJoinUnderLeft P).obj D ⟶ Under.mk a := Under.homMk sqJoin.lift ha
  let fill := adj.homEquiv D (Under.mk a) l
  refine CommSq.HasLift.mk' ⟨fill, ?_, ?_⟩
  · have eq : (simplicialJoinUnderLeft P).map j ≫ l = af :=
      Under.UnderMorphism.ext sqJoin.fac_left
    exact (adj.homEquiv_naturality_left j l).symm.trans
      ((congrArg (adj.homEquiv H (Under.mk a)) eq).trans hf)
  · have eq : l ≫ joinExtensionsPostcompUnder a q = ag :=
      Under.UnderMorphism.ext sqJoin.fac_right
    exact (joinExtensionsPostcomp_homEquiv a q l).trans
      ((congrArg (adj.homEquiv D (Under.mk (a ≫ q))) eq).trans hg)

/-- The left inclusion of a point into its join with any simplicial set
is left anodyne. -/
theorem leftAnodyneExtensions_simplicialJoinInl_point (K : SSet.{u}) :
    leftAnodyneExtensions (simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  intro X Y q hq
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := (Δ[0] : SSet.{u})
  let adj := simplicialJoinUnderLeftAdjunction P
  let bUnder : (simplicialJoinUnderLeft P).obj K ⟶ Under.mk (a ≫ q) :=
    Under.homMk b sq.w.symm
  let b' := adj.homEquiv K (Under.mk (a ≫ q)) bUnder
  let j : (⊥_ SSet.{u}) ⟶ K := initial.to K
  let f : (⊥_ SSet.{u}) ⟶ joinExtensions a := initial.to _
  let sq' : CommSq f j (joinExtensionsPostcomp a q) b' := ⟨initialIsInitial.hom_ext _ _⟩
  have jmono : Mono j := by
    let e : (⊥_ SSet.{u}) ≅ ((⊥ : K.Subcomplex) : SSet.{u}) :=
      initialIsInitial.uniqueUpToIso SSet.Subcomplex.isInitialBot
    have he : j = e.hom ≫ (⊥ : K.Subcomplex).ι := initialIsInitial.hom_ext _ _
    rw [he]
    infer_instance
  have lift : HasLiftingProperty j (joinExtensionsPostcomp a q) :=
    rlp_joinExtensionsPostcomp_point_of_leftFibration a q hq _ jmono
  let : sq'.HasLift := lift.sq_hasLift sq'
  let l := (adj.homEquiv K (Under.mk a)).symm sq'.lift
  have eq : l ≫ joinExtensionsPostcompUnder a q = bUnder := by
    apply (adj.homEquiv K (Under.mk (a ≫ q))).injective
    rw [← joinExtensionsPostcomp_homEquiv,
      show (adj.homEquiv K (Under.mk a)) l = sq'.lift from
        (adj.homEquiv K (Under.mk a)).apply_symm_apply _]
    exact sq'.fac_right
  exact CommSq.HasLift.mk' ⟨l.right, Under.w l, congrArg Under.Hom.right eq⟩

private noncomputable def opJoinPointIso (K : SSet.{u}) :
    (simplicialJoin K (Δ[0] : SSet.{u})).op ≅ simplicialJoin (Δ[0] : SSet.{u}) K.op :=
  simplicialJoinOpIso K Δ[0] ≪≫
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso ⦋0⦌).prod (Iso.refl K.op))

private theorem opJoinPointIso_inr (K : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u})) ≫ (opJoinPointIso K).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] K.op := by
  rw [opJoinPointIso, Iso.trans_hom, ← Category.assoc, simplicialJoinOpIso_inr]
  exact simplicialJoinInl_naturality (SSet.stdSimplex.opIso ⦋0⦌).hom (𝟙 K.op)

/-- The right apex of a cone is right anodyne, by reversing the join. -/
theorem rightAnodyneExtensions_simplicialJoinInr_point (K : SSet.{u}) :
    rightAnodyneExtensions (simplicialJoinInr K (Δ[0] : SSet.{u})) := by
  intro E B p hp
  let F := SSet.opEquivalence.{u}.functor
  apply (F.hasLiftingProperty_iff_of_isEquivalence (simplicialJoinInr K Δ[0]) p).1
  let e : Arrow.mk (F.map (simplicialJoinInr K Δ[0])) ≅
      Arrow.mk (simplicialJoinInl (Δ[0] : SSet.{u}) K.op) :=
    Arrow.isoMk (SSet.stdSimplex.opIso ⦋0⦌) (opJoinPointIso K) (opJoinPointIso_inr K).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e (F.map p)).2
    (leftAnodyneExtensions_simplicialJoinInl_point K.op _
      ((rightFibrations_iff_op_leftFibrations p).1 hp))

end LeanFormalizations.Quasicategories
