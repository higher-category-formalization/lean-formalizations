module

public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.RightMappingSpaces

import LeanFormalizations.InfinityCosmos.LeibnizIsofibrations
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.MappingSpaceTransport
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

/-!
# Transport of right mapping-space maps across equivalent vertices

Sections of the arrow endpoint projection over two coherent paths have
trivial evaluation maps to the strict cylinder fibers at both endpoints.
Naturality of these squares transports the equivalence test on the actual
cylinder maps. The natural right mapping-space comparison gives the same
test for the right mapping-space maps.

This is the endpoint comparison needed for the change of source in
[Kerodon Remark 4.8.2.18](https://kerodon.net/tag/05AD).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open SSet CartesianMonoidalCategory

universe u

noncomputable section

private theorem functionSpaceDiagramPoint_post {T B B' : SSet.{u}} (g : T ⟶ B) (b : B ⟶ B') :
    functionSpaceDiagramPoint g ≫ (ihom T).map b = functionSpaceDiagramPoint (g ≫ b) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_post g b

/-- A commuting square induces a map of sections over a diagram and its image. -/
private def sectionMap {T E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) (g : T ⟶ B) : sectionSpace p g ⟶ sectionSpace q (g ≫ b) :=
  pullback.lift (pullback.fst _ _ ≫ (ihom T).map a) (pullback.snd _ _)
    (by rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      pullback.condition, Category.assoc, functionSpaceDiagramPoint_post])

private theorem sectionMap_homEquiv {T E E' B B' K : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) (g : T ⟶ B) (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv q (g ≫ b) K (h ≫ sectionMap sq g)).val =
      (sectionSpaceHomEquiv p g K h).val ≫ a := by
  change uncurry ((h ≫ sectionMap sq g) ≫ pullback.fst _ _) =
    uncurry (h ≫ pullback.fst _ _) ≫ a
  rw [Category.assoc, show sectionMap sq g ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (ihom T).map a from pullback.lift_fst _ _ _,
    ← Category.assoc, uncurry_natural_right]

/-- The corresponding map of strict vertex fibers. -/
private def fiberMap {E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) {v : (Δ[0] : SSet.{u}) ⟶ B} {w : (Δ[0] : SSet.{u}) ⟶ B'}
    (h : v ≫ b = w) : pullback p v ⟶ pullback q w :=
  pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition, Category.assoc, h])

private theorem sectionMap_pointSectionEvaluation {T E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) (g : T ⟶ B) (i : (Δ[0] : SSet.{u}) ⟶ T) :
    sectionMap sq g ≫ pointSectionEvaluation q (g ≫ b) i =
      pointSectionEvaluation p g i ≫ fiberMap sq (Category.assoc i g b) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionEvaluation_fst_eq_family, Category.assoc,
      show fiberMap sq (Category.assoc i g b) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a
        from pullback.lift_fst _ _ _,
      ← Category.assoc (pointSectionEvaluation p g i)]
    have heval := pointSectionEvaluation_fst_eq_family p g i (𝟙 (sectionSpace p g))
    have hmap := sectionMap_homEquiv sq g (𝟙 (sectionSpace p g))
    rw [Category.id_comp] at heval hmap
    rw [heval, hmap]
    simp only [Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rlp_monomorphisms_pointSectionEvaluation_coherent {E B : SSet.{u}}
    {p : E ⟶ B} (hp : categoricalFibrations p) (g : coherentIso.{u} ⟶ B)
    (i : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
    (e : Arrow.mk coherentIso.sourceInclusion.{u} ≅ Arrow.mk i) :
    (monomorphisms SSet.{u}).rlp (pointSectionEvaluation p g i) := by
  let s := Functor.PullbackObjObj.ofHasPullback internalHom coherentIso.sourceInclusion.{u} p
  let t := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let iso : Arrow.mk s.π ≅ Arrow.mk t.π :=
    Functor.PullbackObjObj.π_iso_of_iso_left (G := MonoidalClosed.internalHom)
      (f₁ := Arrow.mk coherentIso.sourceInclusion.{u}) (f₁' := Arrow.mk i)
      (f₃ := Arrow.mk p) s t e
  let R := (monomorphisms SSet.{u}).rlp
  have ht : R t.π := (R.arrow_mk_iso_iff iso).1
    (rlp_monomorphisms_leibnizCotensor_coherentSource_of_categoricalFibration hp s)
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g t
  exact R.comp_mem _ _ (R.of_isPullback h ht) (R.of_isIso _)

private theorem isIso_sectionMap_iff {E E' B B' : SSet.{u}}
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {b : B ⟶ B'}
    (sq : CommSq a p q b) (hp : categoricalFibrations p) (hq : categoricalFibrations q)
    (g : coherentIso.{u} ⟶ B) (i : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
    (e : Arrow.mk coherentIso.sourceInclusion.{u} ≅ Arrow.mk i)
    {v : (Δ[0] : SSet.{u}) ⟶ B} {w : (Δ[0] : SSet.{u}) ⟶ B'}
    (hv : i ≫ g = v) (hw : i ≫ (g ≫ b) = w) :
    IsIso (toKanHomotopyCategory.map (sectionMap sq g)) ↔
      IsIso (toKanHomotopyCategory.map
        (fiberMap sq (v := v) (w := w) (by rw [← hv, Category.assoc, hw]))) := by
  subst v
  subst w
  let K := toKanHomotopyCategory.{u}
  let l := pointSectionEvaluation p g i
  let r := pointSectionEvaluation q (g ≫ b) i
  let : IsIso (K.map l) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_pointSectionEvaluation_coherent hp g i e))
  let : IsIso (K.map r) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_pointSectionEvaluation_coherent hq (g ≫ b) i e))
  change IsIso (K.map (sectionMap sq g)) ↔
    IsIso (K.map (fiberMap sq (Category.assoc i g b)))
  rw [← isIso_comp_right_iff _ (K.map r), ← K.map_comp]
  change IsIso (K.map (sectionMap sq g ≫ pointSectionEvaluation q (g ≫ b) i)) ↔ _
  rw [sectionMap_pointSectionEvaluation, K.map_comp, isIso_comp_left_iff]

private abbrev arrowEndpointsSquare {X Y : SSet.{u}} (f : X ⟶ Y) :
    CommSq ((ihom (Δ[1] : SSet.{u})).map f) (arrowEndpoints X) (arrowEndpoints Y) (f ⊗ₘ f) :=
  ⟨arrowEndpoints_postcomp f⟩

private theorem const_pair_postcomp {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X) ≫ (f ⊗ₘ f) =
      SSet.const (Y := Y ⊗ Y) (f.app (op ⦋0⦌) x, f.app (op ⦋0⦌) y) := by
  exact SSet.const_comp (X := Δ[0]) (Y := X ⊗ X) (x, y) (f ⊗ₘ f)

private theorem fiberMap_arrowEndpoints {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    fiberMap (arrowEndpointsSquare f) (const_pair_postcomp f x y) =
      cylinderMappingFiberMap f x y := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (cylinderMappingFiberMap_comp_fst f x y).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isIso_cylinderMappingFiberMap_iff_of_coherentPaths {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (α β : coherentIso.{u} ⟶ X) (z : coherentIso.{u} _⦋0⦌)
    (e : Arrow.mk coherentIso.sourceInclusion.{u} ≅
      Arrow.mk (SSet.const z : Δ[0] ⟶ coherentIso.{u}))
    (x y : X _⦋0⦌) (hx : α.app (op ⦋0⦌) z = x) (hy : β.app (op ⦋0⦌) z = y) :
    IsIso (toKanHomotopyCategory.map (sectionMap (arrowEndpointsSquare f) (lift α β))) ↔
      IsIso (toKanHomotopyCategory.map (cylinderMappingFiberMap f x y)) := by
  let : (X ⊗ X).Quasicategory := quasicategory_tensorSquare X
  let : (Y ⊗ Y).Quasicategory := quasicategory_tensorSquare Y
  let g := lift α β
  let i : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const z
  have hv : i ≫ g = (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X) := by
    change (SSet.const z : Δ[0] ⟶ _) ≫ lift α β = _
    rw [SSet.const_comp]
    change SSet.const (Y := X ⊗ X) (α.app (op ⦋0⦌) z, β.app (op ⦋0⦌) z) = _
    rw [hx, hy]
  have hw : i ≫ (g ≫ (f ⊗ₘ f)) =
      SSet.const (Y := Y ⊗ Y) (f.app (op ⦋0⦌) x, f.app (op ⦋0⦌) y) := by
    rw [← Category.assoc, hv, const_pair_postcomp]
  have h := isIso_sectionMap_iff (arrowEndpointsSquare f)
    (categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_arrowEndpoints X))
    (categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_arrowEndpoints Y))
    g i e hv hw
  rw [fiberMap_arrowEndpoints] at h
  exact h

/-- The literal right mapping-space map and its natural cylinder comparison
satisfy the same homotopy-inverse test. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (cylinderMappingFiberMap f x y) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex x' y'
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  let K := toKanHomotopyCategory.{u}
  let : IsIso (K.map (rightMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  let : IsIso (K.map (rightMappingSpaceToCylinderFiber x' y')) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x' y')
  have h := congrArg K.map (rightMappingSpaceToCylinderFiber_naturality f x y)
  simp only [Functor.map_comp] at h
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  change IsIso (K.map (rightMappingSpaceMap f x y)) ↔ IsIso (K.map (cylinderMappingFiberMap f x y))
  rw [← isIso_comp_right_iff _ (K.map (rightMappingSpaceToCylinderFiber x' y')), ← h,
    isIso_comp_left_iff]

/-- The right mapping-space equivalence test is invariant when both vertices
are replaced by isomorphic vertices in the source homotopy category. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_isomorphic_vertices
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (ex : HomotopyCategory.mk x₀ ≅ HomotopyCategory.mk x₁)
    (ey : HomotopyCategory.mk y₀ ≅ HomotopyCategory.mk y₁) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap f x₀ y₀) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap f x₁ y₁) := by
  obtain ⟨α, hx₀, hx₁⟩ := exists_coherentIso_of_isomorphic_vertices ex
  obtain ⟨β, hy₀, hy₁⟩ := exists_coherentIso_of_isomorphic_vertices ey
  let i₀ : Arrow.mk coherentIso.sourceInclusion.{u} ≅
      Arrow.mk (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :=
    eqToIso (congrArg Arrow.mk coherentIso.sourceInclusion_eq_const)
  let i₁ : Arrow.mk coherentIso.sourceInclusion.{u} ≅
      Arrow.mk (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) :=
    Arrow.isoMk (Iso.refl _) coherentEndpointSwap (by
      rw [Iso.refl_hom, Category.id_comp]
      exact sourceInclusion_comp_coherentEndpointSwap.symm)
  have h₀ := isIso_cylinderMappingFiberMap_iff_of_coherentPaths f α β coherentIso.x₀ i₀ x₀ y₀ hx₀ hy₀
  have h₁ := isIso_cylinderMappingFiberMap_iff_of_coherentPaths f α β coherentIso.x₁ i₁ x₁ y₁ hx₁ hy₁
  rw [hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap,
    hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap]
  let : (cylinderMappingFiber x₀ y₀).KanComplex := cylinderMappingFiber_kanComplex x₀ y₀
  let : (cylinderMappingFiber x₁ y₁).KanComplex := cylinderMappingFiber_kanComplex x₁ y₁
  let : (cylinderMappingFiber (f.app (op ⦋0⦌) x₀) (f.app (op ⦋0⦌) y₀)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : (cylinderMappingFiber (f.app (op ⦋0⦌) x₁) (f.app (op ⦋0⦌) y₁)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  exact h₀.symm.trans h₁

end

end LeanFormalizations.Quasicategories
