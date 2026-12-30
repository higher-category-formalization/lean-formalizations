module

public import LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import all LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Covariant Yoneda on the zero row

Taking the vertical vertices of the join representable and of the strict
source fiber recovers their simplicial-set counterparts, with the same
comparison map, base projections and marked identity. These are the
representing objects and the marked input in the evaluation term
[`evid`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L75-L84).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces.RowZeroYoneda

open YonedaArrowComparison (arrows columnMate columnMate_homEquiv constArrow constArrow_cylinder
  constantArrowPoint joinToArrow pointed pointedComparison target)

noncomputable section

private abbrev point : SSet.{u} := Δ[0]

/-- The two fixed-source comparisons use the same mate. Relabel its strict
source fiber using the vertex of the specified point map. -/
private theorem columnMate_eq {Y : SSet.{u}} (x : Y _⦋0⦌) :
    columnMate.app (pointed x) ≫ eqToHom (congrArg (fixedSourceArrows (X := Y))
      (SSet.yonedaEquiv_const x)) = pointUndercategoryToFixedSourceArrows x := by
  let U := joinExtensions (SSet.const x : point.{u} ⟶ Y)
  let s := (pointed x).hom
  let e := pointFatJoinUnderHomEquiv U (pointed x)
  let f := pointedComparison.app U ≫
    ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv U (pointed x)).symm (𝟙 U)
  have h := columnMate_homEquiv (pointed x) (𝟙 U)
  erw [Category.id_comp, pointFatJoinUnderAdjunction_homEquiv] at h
  have hmate : columnMate.app (pointed x) = e f :=
    (e.apply_symm_apply _).symm.trans (congrArg e h)
  have hcast {y : Y _⦋0⦌} (w : SSet.yonedaEquiv s = y) :
      e f ≫ eqToHom (congrArg (fixedSourceArrows (X := Y)) w) =
        (Eq.ndrec (motive := fun z ↦ (pointFatJoinUnderLeft.obj U ⟶ pointed x) ≃
          (U ⟶ fixedSourceArrows z)) e w) f := by
    subst y
    rw [eqToHom_refl, Category.comp_id]
  calc
    _ = fatEquiv U x f := (congrArg (· ≫ _) hmate).trans (hcast (SSet.yonedaEquiv_const x))
    _ = _ := (compare_test x (𝟙 U)).trans (Category.id_comp _)

variable (X : BisimplicialSet.{u}) (a : Vertex X)

local notation "Z" => rowZero.obj X
local notation "z" => vertexInColumn X a (op ⦋0⦌)
local notation "v" => (SSet.const a : Δ[0] ⟶ Z)

/-- The zero row of the actual CSS join representable is the join
undercategory of the vertex in the zero row of the base. -/
def joinIso : rowZero.obj (covariantRepresentable X a) ≅ joinExtensions v :=
  eqToIso (congrArg (fun b : Z _⦋0⦌ ↦ joinExtensions (SSet.const b : point.{u} ⟶ Z))
    (vertexInColumn_zero X a))

/-- The zero row of the CSS arrow object is the actual strict source fiber
of the arrows in the zero row of the base. -/
def arrowIso : rowZero.obj (arrows X a) ≅ fixedSourceArrows (X := Z) a := by
  change fixedSourceArrows (SSet.yonedaEquiv ((pointedColumns X a).obj (op ⦋0⦌)).hom) ≅ _
  exact eqToIso (congrArg (fixedSourceArrows (X := Z))
    ((SSet.yonedaEquiv_const z).trans (vertexInColumn_zero X a)))

theorem joinIso_projection : (joinIso X a).hom ≫ joinExtensionsProjection v =
    rowZero.map (covariantRepresentableProjection X a) := by
  have relabel (b c : Z _⦋0⦌) (h : b = c) :
      eqToHom (congrArg (fun w : Z _⦋0⦌ ↦ joinExtensions (SSet.const w : point.{u} ⟶ Z)) h) ≫
        joinExtensionsProjection (SSet.const c) = joinExtensionsProjection (SSet.const b) := by
    subst c
    rw [eqToHom_refl, Category.id_comp]
  exact relabel z a (vertexInColumn_zero X a)

theorem arrowIso_projection :
    (arrowIso X a).hom ≫ fixedSourceArrowsTarget (X := Z) a =
    rowZero.map (target X a) := by
  have relabel (b c : Z _⦋0⦌) (h : b = c) :
      eqToHom (congrArg (fixedSourceArrows (X := Z)) h) ≫ fixedSourceArrowsTarget c =
        fixedSourceArrowsTarget b := by
    subst c
    rw [eqToHom_refl, Category.id_comp]
  exact relabel _ a ((SSet.yonedaEquiv_const z).trans (vertexInColumn_zero X a))

/-- On the zero row, the CSS join-to-arrow map is the actual fixed-source
comparison of simplicial sets. -/
theorem comparison :
    rowZero.map (joinToArrow X a) ≫ (arrowIso X a).hom =
      (joinIso X a).hom ≫ pointUndercategoryToFixedSourceArrows (X := Z) a := by
  have relabel (b c : Z _⦋0⦌) (h : b = c) :
      columnMate.app (pointed b) ≫ eqToHom (congrArg (fixedSourceArrows (X := Z))
        ((SSet.yonedaEquiv_const b).trans h)) =
      eqToHom (congrArg (fun w : Z _⦋0⦌ ↦ joinExtensions (SSet.const w : point.{u} ⟶ Z)) h) ≫
        pointUndercategoryToFixedSourceArrows c := by
    subst c
    simpa only [eqToHom_refl, Category.id_comp] using columnMate_eq b
  exact relabel z a (vertexInColumn_zero X a)

private theorem rowZero_point {W : BisimplicialSet.{u}} (f : vertexObject ⟶ W) :
    rowZero.map f = (SSet.const (vertexMapEquiv W f) : point.{u} ⟶ rowZero.obj W) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact (vertexMapEquiv_eq_app W f (SSet.yonedaEquiv (𝟙 point.{u}))).symm

/-- The marked vertex in the CSS join model becomes the join identity of
the zero row. -/
theorem joinIso_identity :
    rowZero.map (covariantRepresentableIdentityMap X a) ≫ (joinIso X a).hom =
      (SSet.const (pointUndercategoryIdentity (X := Z) a) : (Δ[0] : SSet.{u}) ⟶ joinExtensions v) := by
  rw [rowZero_point, covariantRepresentableIdentityMap, Equiv.apply_symm_apply]
  have relabel (b c : Z _⦋0⦌) (h : b = c) :
      (SSet.const (pointUndercategoryIdentity b) : point.{u} ⟶
          joinExtensions (SSet.const b : point.{u} ⟶ Z)) ≫
        eqToHom (congrArg (fun w : Z _⦋0⦌ ↦ joinExtensions (SSet.const w : point.{u} ⟶ Z)) h) =
          SSet.const (pointUndercategoryIdentity c) := by
    subst c
    rw [eqToHom_refl, Category.comp_id]
  exact relabel z a (vertexInColumn_zero X a)

/-- The marked arrow in the CSS arrow model has the literal constant
cylinder on the zero row. -/
theorem arrowIso_identity_cylinder :
    uncurry (rowZero.map (constantArrowPoint X a) ≫ (arrowIso X a).hom ≫
        fixedSourceArrowsInclusion (X := Z) a) =
      (SSet.const a : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Z) := by
  let q : point.{u} ⟶ rowZero.obj (arrows X a) := by
    change point.{u} ⟶ fixedSourceArrowsFunctor.obj (pointed z)
    exact constArrow z
  have h : rowZero.map (constantArrowPoint X a) = q := by
    rw [rowZero_point]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    let e := vertexMapEquiv (arrows X a)
    let d : Vertex (arrows X a) := SSet.yonedaEquiv (X := rowZero.obj (arrows X a)) q
    change e (e.symm d) = d
    exact e.apply_symm_apply d
  rw [h]
  let b : Z _⦋0⦌ := SSet.yonedaEquiv (SSet.const z : point.{u} ⟶ Z)
  let f : point.{u} ⟶ fixedSourceArrows b := constArrow z
  let w : b = a := (SSet.yonedaEquiv_const z).trans (vertexInColumn_zero X a)
  change uncurry (f ≫ eqToHom (congrArg (fixedSourceArrows (X := Z)) w) ≫
    fixedSourceArrowsInclusion (X := Z) a) = _
  rw [← Category.assoc, ← fixedSourceArrowsHomEquiv_uncurry]
  have relabel (b c : Z _⦋0⦌) (w : b = c) (f : point.{u} ⟶ fixedSourceArrows b) :
      (fixedSourceArrowsHomEquiv c
        (f ≫ eqToHom (congrArg (fixedSourceArrows (X := Z)) w))).val =
      (fixedSourceArrowsHomEquiv b f).val := by
    subst c
    rw [eqToHom_refl, Category.comp_id]
  exact (relabel b a w f).trans
    ((constArrow_cylinder z).trans
      (congrArg (fun b : Z _⦋0⦌ ↦ (SSet.const b : (Δ[1] : SSet.{u}) ⊗ point.{u} ⟶ Z))
        (vertexInColumn_zero X a)))

end

end LeanFormalizations.CompleteSegalSpaces.RowZeroYoneda
