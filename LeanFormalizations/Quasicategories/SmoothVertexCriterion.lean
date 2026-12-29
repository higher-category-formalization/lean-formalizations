module

public import LeanFormalizations.Quasicategories.RightHornFinalVertex
public import LeanFormalizations.Quasicategories.SmoothMapsRightHornCriterion
public import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange
import LeanFormalizations.Quasicategories.CofinalComposition
import all LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Testing smooth maps by cofinal vertices

For the HTT smoothness predicate it suffices to pull back right-anodyne vertex inclusions
in all base tests. For a right horn and its simplex, apply the test twice to their common
last vertex. Cancellation for cofinal maps gives cofinality of the pulled-back horn, and
that map is mono. The horn criterion now gives smoothness.

These are the vertex and horn tests of [Cisinski Proposition 4.4.4, printed pp. 155–156](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=171)
in the shared lifting and section-space predicates. A cofinal vertex means a right-cofinal
map from `Δ[0]`; it does not mean a strongly terminal vertex of an arbitrary simplicial
set. The comparison with weak equivalences in all contravariant model structures is separate.
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {S X : SSet.{u}} (p : X ⟶ S)

private theorem pullbackMap_square {A B : Over S} (i : A ⟶ B) :
    IsPullback (pullback.fst A.hom p) ((Over.pullback p).map i).left i.left (pullback.fst B.hom p) :=
  directMap_isPullback i.left i.w p

private theorem cofinal_map {A B : Over S} (hp : smoothMaps p) (i : A ⟶ B) (hi : IsRightCofinal i.left) :
    IsRightCofinal ((Over.pullback p).map i).left :=
  hi.of_isPullback_smooth (pullbackMap_square p i)
    (smoothMaps_of_isPullback (IsPullback.of_hasPullback B.hom p).flip hp)

private theorem rightAnodyne_of_cofinal_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsRightCofinal i) : rightAnodyneExtensions i := by
  let F := factorizationData rightAnodyneExtensions rightFibrations i
  let : HasLiftingProperty i F.p := (isRightCofinal_iff_rlp_rightFactor i F).1 hi i (monomorphisms.infer_property _)
  exact rightFibrations.llp.of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi

/-- Smoothness can be tested on single cofinal vertices, with arbitrary shape map to the
base. The conclusion concerns the actual pullback of the vertex inclusion, not just the
homotopy type of an isolated fiber of `p`. -/
public theorem smoothMaps_iff_preserves_cofinalVertices : smoothMaps p ↔
    ∀ {s : (Δ[0] : SSet.{u}) ⟶ S} {B : Over S} (v : Over.mk s ⟶ B), IsRightCofinal v.left →
      IsRightCofinal ((Over.pullback p).map v).left := by
  refine ⟨fun hp _ _ v hv ↦ cofinal_map p hp v hv, fun test ↦ (smoothMaps_iff_rightHornPullbacks p).2 ?_⟩
  intro n i hi b
  let v := (SSet.const (rightHornLastVertex.{u} n i hi) : Δ[0] ⟶ _)
  let j : Over.mk ((horn (n + 1) i).ι ≫ b) ⟶ Over.mk b := Over.homMk (horn (n + 1) i).ι
  let a : Over.mk (v ≫ (horn (n + 1) i).ι ≫ b) ⟶ Over.mk ((horn (n + 1) i).ι ≫ b) := Over.homMk v
  have hA : IsRightCofinal a.left := isRightCofinal_of_rightAnodyne (rightAnodyneExtensions_rightHornLastVertex n i hi)
  have hB : IsRightCofinal (a ≫ j).left := by
    change IsRightCofinal (v ≫ (horn (n + 1) i).ι)
    rw [show v ≫ (horn (n + 1) i).ι = _ from rightHornLastVertex_ι n i hi]
    exact isRightCofinal_of_rightAnodyne (rightAnodyneExtensions_stdSimplex_lastVertex _)
  let F := Over.pullback p
  have h₀ := test a hA
  have h₁ := test (a ≫ j) hB
  have eq : (F.map (a ≫ j)).left = (F.map a).left ≫ (F.map j).left := congrArg Over.Hom.left (F.map_comp a j)
  change IsRightCofinal (F.map (a ≫ j)).left at h₁
  rw [eq] at h₁
  let : Mono j.left := inferInstanceAs (Mono (horn (n + 1) i).ι)
  let : Mono (F.map j).left := (pullbackMap_square p j).flip.mono_fst_of_mono
  exact rightAnodyne_of_cofinal_mono (F.map j).left ((isRightCofinal_comp_iff h₀ _).1 h₁)

/-- In the vertex test one may use right-anodyne inclusions on both sides. -/
public theorem smoothMaps_iff_preserves_rightAnodyneVertices : smoothMaps p ↔
    ∀ {s : (Δ[0] : SSet.{u}) ⟶ S} {B : Over S} (v : Over.mk s ⟶ B), rightAnodyneExtensions v.left →
      rightAnodyneExtensions ((Over.pullback p).map v).left := by
  refine ⟨fun hp _ _ v hv ↦ hp v hv, fun test ↦ (smoothMaps_iff_preserves_cofinalVertices p).2 ?_⟩
  intro s B v hv
  let : Mono v.left := stdSimplex.isTerminalObj₀.mono_from v.left
  exact isRightCofinal_of_rightAnodyne (test v (rightAnodyne_of_cofinal_mono v.left hv))

/-- Equivalent all-arrow test, using section-space cofinality rather than a model structure. -/
public theorem smoothMaps_iff_preserves_rightCofinal : smoothMaps p ↔
    ∀ {A B : Over S} (i : A ⟶ B), IsRightCofinal i.left → IsRightCofinal ((Over.pullback p).map i).left :=
  ⟨fun hp _ _ i hi ↦ cofinal_map p hp i hi,
    fun h ↦ (smoothMaps_iff_preserves_cofinalVertices p).2 (fun {_ _} v hv ↦ h v hv)⟩

/-- Two Cartesian squares in the form of Cisinski 4.4.1.1, with `IsRightCofinal`
as the final-map test. Neither square must be a chosen pullback. -/
public theorem smoothMaps_iff_allBaseChanges_preserve_rightCofinal : smoothMaps p ↔
    ∀ {B U : SSet.{u}} {b : B ⟶ S} {u : U ⟶ X} {p' : U ⟶ B}, IsPullback u p' p b →
      ∀ {A V : SSet.{u}} {f : A ⟶ B} {v : V ⟶ A} {f' : V ⟶ U}, IsPullback v f' f p' →
        IsRightCofinal f → IsRightCofinal f' := by
  constructor
  · intro hp B U b u p' outer A V f v f' inner hf
    exact hf.of_isPullback_smooth inner (smoothMaps_of_isPullback outer hp)
  · intro h
    apply (smoothMaps_iff_preserves_rightCofinal p).2
    intro A B i hi
    exact h (IsPullback.of_hasPullback B.hom p).flip (pullbackMap_square p i) hi

/-- Equivalent test on maps carrying a cofinal vertex of the source to a cofinal vertex
of the target. Neither shape needs to be a quasicategory. -/
public theorem smoothMaps_iff_preserves_cofinalVertexPairs : smoothMaps p ↔
    ∀ {A B : Over S} (i : A ⟶ B) {s : (Δ[0] : SSet.{u}) ⟶ S} (v : Over.mk s ⟶ A),
      IsRightCofinal v.left → IsRightCofinal (v ≫ i).left → IsRightCofinal ((Over.pullback p).map i).left := by
  constructor
  · intro hp A B i s v hv hvi
    exact cofinal_map p hp i ((isRightCofinal_comp_iff hv i.left).1 hvi)
  · intro h
    apply (smoothMaps_iff_preserves_cofinalVertices p).2
    intro s B v hv
    exact h v (𝟙 _) (isRightCofinal_of_rightAnodyne (llp_of_isIso rightFibrations (𝟙 _))) hv

end
end LeanFormalizations.Quasicategories
