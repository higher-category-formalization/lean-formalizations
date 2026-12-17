module

public import LeanFormalizations.Quasicategories.ExInfinity
public import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation

/-!
# The last-vertex comparison is inverted by Kan replacement

On an actual subdivided standard simplex, enlarging each subset to the initial segment
ending at its maximum deforms the identity to the last-vertex map followed by its section.
The skeletal simplex test extends this to all simplicial sets, as in
[Kerodon, Proposition 3.3.4.8](https://kerodon.net/tag/00YR).
The universal property of subdivision identifies the resulting projection
with the last-vertex map used in the subdivision-extension adjunction.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder SSet MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private def lastVertexSection (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ SimplexCategory.sd.obj ⦋n⦌ :=
  (stdSimplex.isoNerve n).hom ≫
    nerveMap (SubdivisionCollapseQuotient.initialSegment n).monotone.functor

private theorem lastVertexSection_comp (n : ℕ) :
    lastVertexSection.{u} n ≫ subdivisionLastVertex.app ⦋n⦌ = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  exact congrArg ULift.down (SubdivisionCollapseQuotient.maximum_initialSegment
    (ULift.up.{u} ((stdSimplex.objEquiv x).toOrderHom j)))

private def lastVertexDeformation (n : ℕ) :
    SimplexCategory.sd.{u}.obj ⦋n⦌ ⊗ Δ[1] ⟶ SimplexCategory.sd.obj ⦋n⦌ where
  app _ := ↾fun p => SubdivisionCollapseQuotient.enlarge p.1 p.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    rfl

private theorem lastVertexDeformation_zero (n : ℕ) :
    ι₀ ≫ lastVertexDeformation.{u} n = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _)

private theorem lastVertexDeformation_one (n : ℕ) :
    ι₁ ≫ lastVertexDeformation.{u} n = subdivisionLastVertex.app ⦋n⦌ ≫ lastVertexSection n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _)

/-- Every functor inverting anodyne extensions inverts the last-vertex map of
an actual subdivided standard simplex. -/
theorem isIso_map_subdivisionLastVertex {E : Type*} [Category* E] (F : SSet.{u} ⥤ E)
    (hF : anodyneExtensions.IsInvertedBy F) (n : ℕ) :
    IsIso (F.map (subdivisionLastVertex.app ⦋n⦌)) := by
  let H := simplicialHomotopyOfCylinder (lastVertexDeformation n)
    (lastVertexDeformation_zero n) (lastVertexDeformation_one n)
  refine ⟨⟨F.map (lastVertexSection n), ?_, ?_⟩⟩
  · rw [← Functor.map_comp]
    exact (map_eq_of_homotopy_of_inverts_anodyneExtensions F hF H).symm.trans (F.map_id _)
  · rw [← Functor.map_comp, lastVertexSection_comp, F.map_id]

/-- Kan replacement inverts the natural last-vertex map of any simplicial set. -/
theorem isIso_toKanHomotopyCategory_map_subdivisionLastVertex (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map
      ((simplicialWeightRealizationProjection subdivisionLastVertex).app X)) :=
  isIso_map_simplicialWeightRealizationProjection subdivisionLastVertex
    (isIso_map_subdivisionLastVertex toKanHomotopyCategory
      (fun _ _ _ h => isIso_toKanHomotopyCategory_map_of_anodyneExtensions h)) X

private def subdivisionRealizationIso :
    SSet.sd.{u} ≅ SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.sd.{u} :=
  Functor.leftKanExtensionUnique _ SSet.stdSimplex.sdIso.inv _
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.sd.{u})

private theorem sdLastVertex_eq_realizationProjection :
    sdLastVertex.{u} =
      subdivisionRealizationIso.hom ≫
        simplicialWeightRealizationProjection subdivisionLastVertex := by
  have h (n : SimplexCategory) :
      SSet.stdSimplex.sdIso.inv.app n ≫
        subdivisionRealizationIso.{u}.hom.app (SSet.stdSimplex.obj n) =
          (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.sd.{u}).app n := by
    simp [subdivisionRealizationIso]
  apply Functor.hom_ext_of_isLeftKanExtension SSet.sd SSet.stdSimplex.sdIso.inv
  apply NatTrans.ext
  funext n
  change SSet.stdSimplex.sdIso.inv.app n ≫ sdLastVertex.app (SSet.stdSimplex.obj n) =
    SSet.stdSimplex.sdIso.inv.app n ≫
      (subdivisionRealizationIso.hom.app (SSet.stdSimplex.obj n) ≫
        (simplicialWeightRealizationProjection subdivisionLastVertex).app
          (SSet.stdSimplex.obj n))
  rw [← Category.assoc, h, simplicialWeightRealizationProjection_simplex, sdLastVertex_stdSimplex]

/-- Kan replacement inverts the last-vertex map used to define the extension unit. -/
theorem isIso_toKanHomotopyCategory_map_sdLastVertex (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (sdLastVertex.app X)) := by
  have := isIso_toKanHomotopyCategory_map_subdivisionLastVertex X
  rw [sdLastVertex_eq_realizationProjection, NatTrans.comp_app, Functor.map_comp]
  infer_instance

/-- After Kan replacement, actual subdivision is naturally isomorphic to the identity
by the last-vertex map. -/
def subdivisionKanIso : SSet.sd.{u} ⋙ toKanHomotopyCategory ≅ toKanHomotopyCategory := by
  let τ : SSet.sd.{u} ⋙ toKanHomotopyCategory ⟶ (𝟭 (SSet.{u})) ⋙ toKanHomotopyCategory :=
    Functor.whiskerRight sdLastVertex toKanHomotopyCategory
  haveI : IsIso τ := (NatTrans.isIso_iff_isIso_app τ).mpr
    isIso_toKanHomotopyCategory_map_sdLastVertex
  exact asIso τ ≪≫ toKanHomotopyCategory.leftUnitor

/-- Subdivision preserves and reflects the maps inverted by Kan replacement. -/
theorem isIso_toKanHomotopyCategory_map_sd_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (toKanHomotopyCategory.map (SSet.sd.map f)) ↔ IsIso (toKanHomotopyCategory.map f) :=
  NatIso.isIso_map_iff subdivisionKanIso f

end

end LeanFormalizations.Quasicategories
