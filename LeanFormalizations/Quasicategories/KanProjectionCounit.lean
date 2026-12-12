module

public import LeanFormalizations.Quasicategories.RightMappingRealizationProjection
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# The counit of a simplicial adjunction with a projection to the identity

For the Q-realization of [HTT Corollary 2.2.2.10](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L328-L352)
the counit on Kan complexes is inverted in the Kan homotopy category.
We use the Kan-target restriction criterion on the projection and show that
the right adjoint respects the resulting equality of function-space classes
after Kan replacement. The same argument works for any left adjoint with
a natural projection inverted by Kan replacement.
-/

public section

open CategoryTheory MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

section Adjunction

variable {F U : SSet.{u} ⥤ SSet.{u}} (adj : F ⊣ U) (p : F ⟶ 𝟭 SSet.{u})

/-- The natural map to the right adjoint obtained by transposing the projection. -/
@[expose] def projectionMate : 𝟭 SSet.{u} ⟶ U where
  app X := adj.homEquiv X X (p.app X)
  naturality _ _ f := adj.homEquiv_naturality_left_square f _ _ f (p.naturality f)

/-- The mate followed through the adjunction recovers the given projection. -/
theorem projectionMate_counit (X : SSet.{u}) :
    F.map ((projectionMate adj p).app X) ≫ adj.counit.app X = p.app X := by
  erw [← adj.homEquiv_symm_apply]
  exact (adj.homEquiv X X).symm_apply_apply _

-- The right adjoint preserves trivial fibrations because F preserves monos.
-- It therefore suffices to use the coherent cylinder at the common source.
include adj p in
private theorem map_right_eq {A X : SSet.{u}} [X.Quasicategory] {f g : A ⟶ X}
    (h : functionSpaceIsoClass f = functionSpaceIsoClass g) :
    toKanHomotopyCategory.map (U.map f) = toKanHomotopyCategory.map (U.map g) := by
  refine map_eq_of_functionSpaceIsoClass_eq_of_isIso_cylinder (U ⋙ toKanHomotopyCategory) ?_ h
  let := preservesMonomorphisms_of_projection adj p
  apply isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
  apply categoricalEquivalence_of_rlp_monomorphisms
  intro B C i hi
  have : Mono i := hi
  exact (adj.hasLiftingProperty_iff i (fst A coherentIso.{u})).mp
    (coherentIso.rlp_cylinder_fst A (F.map i) (show Mono _ from inferInstance))

variable (hp : ∀ T, IsIso (toKanHomotopyCategory.map (p.app T)))

include hp in
/-- On Kan targets the transpose of an objectwise inverted projection is inverted. -/
theorem isIso_map_projectionMate (X : SSet.{u}) [X.KanComplex] :
    IsIso (toKanHomotopyCategory.map ((projectionMate adj p).app X)) := by
  let s : X ⟶ U.obj X := (projectionMate adj p).app X
  let ε : F.obj (U.obj X) ⟶ X := adj.counit.app X
  -- Restrict along p at U(X), with target the original Kan complex X.
  obtain ⟨c, hc⟩ := ((isIso_toKanHomotopyCategory_map_iff_kanTests _).mp
    (hp (U.obj X)) X).surjective (functionSpaceIsoClass ε)
  obtain ⟨r, rfl⟩ := functionSpaceIsoClass_surjective (U.obj X) X c
  rw [pre_functionSpaceIsoClass] at hc
  have hr : functionSpaceIsoClass (F.map r ≫ p.app X) = functionSpaceIsoClass ε := by
    rw [p.naturality r]
    exact hc
  refine ⟨⟨toKanHomotopyCategory.map r, ?_, ?_⟩⟩
  · have := hp X
    have heq := map_eq_of_functionSpaceIsoClass_eq toKanHomotopyCategory
      (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_categoricalEquivalences h) hc
    erw [← cancel_epi (toKanHomotopyCategory.map (p.app X)), Category.comp_id,
      ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← p.naturality,
      Category.assoc, Functor.map_comp, heq, ← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (projectionMate_counit adj p X)
  · have heq := map_right_eq adj p (X := X) hr
    have he : r ≫ s = (adj.homEquiv (U.obj X) X) (F.map r ≫ p.app X) :=
      (adj.homEquiv_naturality_left r (p.app X)).symm
    change toKanHomotopyCategory.map r ≫ toKanHomotopyCategory.map s = _
    rw [← Functor.map_comp, he, adj.homEquiv_apply, Functor.map_comp, heq,
      ← Functor.map_comp, ← adj.homEquiv_apply]
    dsimp only [ε]
    erw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply, CategoryTheory.Functor.map_id]

include p hp in
/-- Kan replacement inverts the counit on every Kan target. -/
theorem isIso_map_counit_of_projection (X : SSet.{u}) [X.KanComplex] :
    IsIso (toKanHomotopyCategory.map (adj.counit.app X)) := by
  let s : X ⟶ U.obj X := (projectionMate adj p).app X
  have : IsIso (toKanHomotopyCategory.map s) := isIso_map_projectionMate adj p hp X
  have := hp X
  have := hp (U.obj X)
  have : IsIso (toKanHomotopyCategory.map (F.map s)) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (p.app (U.obj X))),
      ← Functor.map_comp, p.naturality, Functor.map_comp, Functor.id_map]
    infer_instance
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (F.map s)), ← Functor.map_comp]
  dsimp only [s]
  rw [projectionMate_counit]
  exact hp X

end Adjunction

open RightMappingComparison CoherentWeight
attribute [local instance] enrichedFunctorCategory

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)

/-- The Q-singular functor, using the universe lift of restricted Yoneda. -/
abbrev rightMappingSingular : SSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{u} (rightMappingCoherentWeight R v)

/-- Its simplices are maps from the actual coherent Hom weights. -/
@[expose] def rightMappingSingularSimplexEquiv (X : SSet.{u}) (d : SimplexCategory) :
    ((rightMappingSingular v).obj X).obj (.op d) ≃
      ((rightMappingCoherentWeight R v).obj d ⟶ X) :=
  Equiv.ulift

/-- Restriction of a singular simplex acts by the corresponding weight map. -/
theorem rightMappingSingularSimplexEquiv_restrict {X : SSet.{u}} {c d : SimplexCategory}
    (f : c ⟶ d) (a : ((rightMappingSingular v).obj X).obj (.op d)) :
    rightMappingSingularSimplexEquiv v X c (((rightMappingSingular v).obj X).map f.op a) =
      (rightMappingCoherentWeight R v).map f ≫ rightMappingSingularSimplexEquiv v X d a :=
  rfl

/-- The Yoneda extension adjunction for the coherent Hom weights. -/
abbrev rightMappingAdjunction : rightMappingRealization R v ⊣ rightMappingSingular v :=
  CompleteSegalSpaces.simplicialWeightsYonedaAdjunction (rightMappingCoherentWeight R v)

variable (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)

include e h in
/-- HTT Corollary 2.2.2.10 in the Kan homotopy category. -/
theorem isIso_map_rightMappingRealizationCounit (X : SSet.{u}) [X.KanComplex] :
    IsIso (toKanHomotopyCategory.map ((rightMappingAdjunction v).counit.app X)) :=
  isIso_map_counit_of_projection (rightMappingAdjunction v)
    (rightMappingRealizationProjection v e h)
    (isIso_map_rightMappingRealizationProjection v e h) X

end
end LeanFormalizations.Quasicategories
