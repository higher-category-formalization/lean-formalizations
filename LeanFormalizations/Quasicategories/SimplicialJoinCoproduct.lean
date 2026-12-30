module

public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# The canonical coproduct map into a simplicial join

For Cisinski 3.4.12 (printed pp. 101–102), the two factor inclusions give
a natural monomorphism from the coproduct into the ordinary ordered join.
The join with an empty factor identifies the coproduct square with the
pushout of joins over the two empty factors.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- The canonical map from the coproduct into the join is monic. -/
theorem simplicialJoin_coprod_desc_mono (X Y : SSet.{u}) :
    Mono (coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y)) := by
  let empty : SSet.{u} := ⊥_ SSet.{u}
  let := isIso_simplicialJoinInl_initial empty
  let := isIso_simplicialJoinInl_initial X
  let := isIso_simplicialJoinInr_initial Y
  let emptyIso := asIso (simplicialJoinInl empty empty)
  let leftIso := asIso (simplicialJoinInl X empty)
  let rightIso := asIso (simplicialJoinInr empty Y)
  let leftToCoproduct : simplicialJoin X empty ⟶ coprod X Y :=
    leftIso.inv ≫ coprod.inl
  let rightToCoproduct : simplicialJoin empty Y ⟶ coprod X Y :=
    rightIso.inv ≫ coprod.inr
  have joinPushout : IsPushout
      (simplicialJoinBifunctor.map (𝟙 empty ×ₘ initial.to Y))
      (simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 empty))
      rightToCoproduct leftToCoproduct := by
    refine (IsPushout.of_hasBinaryCoproduct' X Y).flip.of_iso
      emptyIso rightIso leftIso (Iso.refl _) ?_ ?_ ?_ ?_
    · exact initialIsInitial.hom_ext _ _
    · exact initialIsInitial.hom_ext _ _
    · simp [rightToCoproduct]
    · simp [leftToCoproduct]
  have monoInitial (Z : SSet.{u}) : Mono (initial.to Z) := by
    let e := initialIsInitial.uniqueUpToIso (SSet.Subcomplex.isInitialBot (X := Z))
    rw [initialIsInitial.hom_ext (initial.to Z) (e.hom ≫ (⊥ : Z.Subcomplex).ι)]
    infer_instance
  let := monoInitial X
  let := monoInitial Y
  refine mono_of_isPushout_join (initial.to X) (initial.to Y) joinPushout ?_ ?_
  · apply (cancel_epi rightIso.hom).1
    simp only [rightToCoproduct, Category.assoc, Iso.hom_inv_id_assoc, coprod.inr_desc]
    change _ = simplicialJoinInr empty Y ≫ _
    simpa only [Category.id_comp] using
      (simplicialJoinInr_naturality (initial.to X) (𝟙 Y)).symm
  · apply (cancel_epi leftIso.hom).1
    simp only [leftToCoproduct, Category.assoc, Iso.hom_inv_id_assoc, coprod.inl_desc]
    change _ = simplicialJoinInl X empty ≫ _
    simpa only [Category.id_comp] using
      (simplicialJoinInl_naturality (𝟙 X) (initial.to Y)).symm

/-- The canonical map from the coproduct into the join is natural in both factors. -/
theorem simplicialJoin_coprod_desc_naturality {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y) ≫
      simplicialJoinBifunctor.map (f ×ₘ g) =
        coprod.map f g ≫ coprod.desc (simplicialJoinInl X' Y') (simplicialJoinInr X' Y') := by
  apply coprod.hom_ext
  · simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc] using
      simplicialJoinInl_naturality f g
  · simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc] using
      simplicialJoinInr_naturality f g

end LeanFormalizations.Quasicategories
