module

public import LeanFormalizations.Quasicategories.PointUndercategoryInitial
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FinalObjectCriteria
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.JoinExtensionsCategoricalEquivalence
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.PointUndercategoryLeftFibration
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# A universal element detects covariant representability

[RS17, Proposition 9.10, as stated in the pinned Rzk source](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L1372-L1598).

The total simplicial set of a left fibration models the dependent sum.
We evaluate a family map on the literal identity of the join undercategory.
The projection from the undercategory at this value detects initiality.
Postcomposition on the two slices compares this projection to the family
map itself. The fiber maps are taken from that same comparison.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial
namespace LeanFormalizations.Quasicategories.InitialTotal
universe u

noncomputable section

variable {X B : SSet.{u}}

private abbrev vertex (x : X _⦋0⦌) := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private theorem initialProjection [X.Quasicategory] (x : X _⦋0⦌) :
    IsInitial X x ↔ categoricalEquivalences (joinExtensionsProjection (vertex x)) := by
  let : X.op.Quasicategory := quasicategory_op
  let y := SSet.opObjEquiv.symm x
  have h : IsFinal X.op y ↔ categoricalEquivalences (leftJoinExtensionsProjection (vertex y)) :=
    (finalObjectCriteria_tfae y).out 6 4
  rw [← categoricalEquivalences_op_iff, ← oppositePointUndercategoryIso_projection]
  exact h.trans ⟨fun he ↦ categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) he, fun he ↦
    categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _) he⟩

-- Under i the two projections induced by p and by f ≫ p are trivial
-- fibrations. Cancel the first, keeping the associator on the diagram.
private theorem postcomp {T : SSet.{u}} [T.Quasicategory] [X.Quasicategory]
    (i : T _⦋0⦌) (f : T ⟶ X) (p : X ⟶ B) (hp : leftFibrations p)
    (hf : leftFibrations (f ≫ p)) :
    categoricalEquivalences (joinExtensionsPostcomp (vertex i) f) := by
  refine categoricalEquivalences.of_postcomp _ (joinExtensionsPostcomp (vertex i ≫ f) p)
    (categoricalEquivalence_of_rlp_monomorphisms
      (rlp_joinExtensionsPostcomp_point_of_leftFibration _ p hp)) ?_
  have e : joinExtensionsPostcomp (vertex i) f ≫ joinExtensionsPostcomp (vertex i ≫ f) p ≫
      (joinExtensionsAssocIso (vertex i) f p).hom =
      joinExtensionsPostcomp (vertex i) (f ≫ p) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro σ
    apply Under.UnderMorphism.ext
    change ((σ.right ≫ f) ≫ p) ≫ 𝟙 _ = σ.right ≫ f ≫ p
    rw [Category.comp_id, Category.assoc]
  exact categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences.of_isIso (joinExtensionsAssocIso (vertex i) f p).hom)
    (by rw [Category.assoc, e]
        exact categoricalEquivalence_of_rlp_monomorphisms
          (rlp_joinExtensionsPostcomp_point_of_leftFibration _ _ hf))

private theorem comparisonCriterion [B.Quasicategory] [X.Quasicategory]
    (p : X ⟶ B) (hp : leftFibrations p) (a : B _⦋0⦌)
    (f : joinExtensions (vertex a) ⟶ X) (w : f ≫ p = joinExtensionsProjection (vertex a)) :
    IsInitial X (f.app (op ⦋0⦌) (pointUndercategoryIdentity a)) ↔ categoricalEquivalences f := by
  let : (joinExtensions (vertex a)).Quasicategory := quasicategory_joinExtensions_point _
  let i := pointUndercategoryIdentity a
  -- The two composites to the total space agree by projection naturality.
  have h₀ := (initialProjection i).mp (isInitial_pointUndercategoryIdentity a)
  have h₁ := postcomp i f p hp (by rw [w]; exact leftFibrations_joinExtensionsProjection_point _)
  have he : SSet.const (f.app (op ⦋0⦌) i) = vertex i ≫ f := (SSet.const_comp _ _).symm
  rw [initialProjection, show vertex (f.app (op ⦋0⦌) (pointUndercategoryIdentity a)) =
    vertex i ≫ f from he]
  constructor
  · intro hv
    apply categoricalEquivalences.of_precomp _ _ h₀
    rw [← joinExtensionsPostcomp_projection]
    exact categoricalEquivalences.comp_mem _ _ h₁ hv
  · intro hf
    refine categoricalEquivalences.of_precomp _ _ h₁ ?_
    rw [joinExtensionsPostcomp_projection]
    exact categoricalEquivalences.comp_mem _ _ h₀ hf

/-- A strict coefficient comparison from the representable is a homotopy
equivalence on each strict vertex fiber exactly when its actual value on the
identity arrow is initial in the total quasicategory. -/
public theorem isInitial_iff_fiberwise [B.Quasicategory]
    (p : X ⟶ B) (hp : leftFibrations p) (a : B _⦋0⦌)
    (f : joinExtensions (SSet.const a : (Δ[0] : SSet.{u}) ⟶ B) ⟶ X)
    (w : f ≫ p = joinExtensionsProjection (SSet.const a)) :
    IsInitial X (f.app (op ⦋0⦌) (pointUndercategoryIdentity a)) ↔
      ∀ b : B _⦋0⦌, HasSimplicialHomotopyInverse
        (kanPullbackMapOver f w (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) := by
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have hq := leftFibrations_joinExtensionsProjection_point (vertex a)
  rw [comparisonCriterion p hp a f w]
  constructor
  · exact fun hf b ↦ hasSimplicialHomotopyInverse_pullbackMap_of_leftFibrations hq hp f w _ hf
  · intro he
    let g : Over.mk (joinExtensionsProjection (vertex a)) ⟶ Over.mk p := Over.homMk f w
    refine categoricalEquivalences_of_leftFibrations_of_vertexFibers g hq hp ?_
    intro t
    obtain ⟨b, rfl⟩ : ∃ b : B _⦋0⦌, vertex b = t :=
      ⟨SSet.yonedaEquiv t, by rw [vertex, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    let : KanComplex (pullback (joinExtensionsProjection (vertex a)) (vertex b)) :=
      kanComplex_pullback_of_leftFibrations _ hq _
    let : KanComplex (pullback p (vertex b)) := kanComplex_pullback_of_leftFibrations _ hp _
    exact isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan
        (kanPullbackMapOver f w (vertex b))).2 (he b))

/-- Prescribe the actual value of a comparison on the identity. This construction
needs only left fibrancy and the representing vertex. -/
public theorem exists_normalized [B.Quasicategory] (p : X ⟶ B) (hp : leftFibrations p)
    (x : X _⦋0⦌) :
    let a := p.app (op ⦋0⦌) x
    ∃ f : joinExtensions (SSet.const a : (Δ[0] : SSet.{u}) ⟶ B) ⟶ X,
      f ≫ p = joinExtensionsProjection (SSet.const a) ∧
      f.app (op ⦋0⦌) (pointUndercategoryIdentity a) = x := by
  let a := p.app (op ⦋0⦌) x
  let i := pointUndercategoryIdentity a
  let j := vertex i
  let q := joinExtensionsProjection (vertex a)
  have sq : CommSq (vertex x) j p q := ⟨by
    dsimp only [j, vertex]
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (joinExtensionsProjection_app_identity a).symm⟩
  have lift := (isInitial_pointUndercategoryIdentity a).leftAnodyneExtensions_point p hp
  obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
  refine ⟨l.l, l.fac_right, ?_⟩
  have e := congrArg (fun k ↦ SSet.yonedaEquiv k) l.fac_left
  simpa only [j, vertex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using e

/-- The covariant representability criterion of RS17, Proposition 9.10.
The witness includes a single family map, natural over the whole simplicial
base. Fiber equivalences refer to its actual restrictions. -/
public theorem representable_iff_has_initial_total [B.Quasicategory]
    (p : X ⟶ B) (hp : leftFibrations p) :
    (∃ (a : B _⦋0⦌) (f : joinExtensions (SSet.const a : (Δ[0] : SSet.{u}) ⟶ B) ⟶ X)
      (w : f ≫ p = joinExtensionsProjection (SSet.const a)),
      ∀ b : B _⦋0⦌, HasSimplicialHomotopyInverse
        (kanPullbackMapOver f w (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ↔
      ∃ x : X _⦋0⦌, IsInitial X x := by
  constructor
  · rintro ⟨a, f, w, h⟩
    exact ⟨_, (isInitial_iff_fiberwise p hp a f w).2 h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨f, w, he⟩ := exists_normalized p hp x
    exact ⟨_, f, w, (isInitial_iff_fiberwise p hp _ f w).1 (he.symm ▸ hx)⟩

end
end LeanFormalizations.Quasicategories.InitialTotal
