module

public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Riehl–Verity D.2.6: inclusions from the augmented join unit

The ordinary join and its degreewise cuts already exist in Shared. Here the
two actual ordinary inclusions are identified with the restrictions of
joining the unique maps from the empty-ordinal representable, i.e. the
terminal augmentation of the initial ordinary simplicial set. Both maps
are genuine monomorphisms. The donor's two initial-inclusion isomorphism
proofs identify these actual arrows with the inverse Day unitors.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.RVJoinUnitEmbeddings

open Quasicategories

noncomputable section

private abbrev restriction : AugmentedSSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op

/-- The augmented unit is empty in each ordinary degree. This is the
terminal augmentation of the initial ordinary simplicial set. -/
def unitValueIsInitial (d : SimplexCategory) :
    IsInitial ((terminalAugmentation.obj (⊥_ SSet.{u})).obj
      (op (WithInitial.of d))) :=
  IsInitial.isInitialObj ((evaluation _ (Type u)).obj (op d)) _ initialIsInitial

/-- Its value at the empty ordinal is a singleton. -/
theorem unitValueAtEmpty :
    (terminalAugmentation.obj (⊥_ SSet.{u})).obj
      (op (WithInitial.star : AugmentedSimplexCategory)) = (PUnit : Type u) := rfl

/-- The map from the augmented unit selects the unique minus-one simplex
of an arbitrary terminal augmentation. -/
theorem unitMapAtEmpty (Y : SSet.{u}) :
    (terminalAugmentation.map (initial.to Y)).app
      (op (WithInitial.star : AugmentedSimplexCategory)) =
      (𝟙 (PUnit : Type u)) := rfl

/-- The inverse of the actual right Day unitor on ordinary restriction. -/
private def rightUnit (X : SSet.{u}) : X ≅ simplicialJoin X (⊥_ SSet.{u}) := by
  have := isIso_simplicialJoinInl_initial X
  exact asIso (simplicialJoinInl X (⊥_ SSet.{u}))

/-- The inverse of the actual left Day unitor on ordinary restriction. -/
private def leftUnit (Y : SSet.{u}) : Y ≅ simplicialJoin (⊥_ SSet.{u}) Y := by
  have := isIso_simplicialJoinInr_initial Y
  exact asIso (simplicialJoinInr (⊥_ SSet.{u}) Y)

/-- Apply the augmented join to the map from its unit into the right factor,
then restrict to ordinary simplicial degrees. -/
def viaInl (X Y : SSet.{u}) : X ⟶ simplicialJoin X Y :=
  (rightUnit X).hom ≫ restriction.map
    (augmentedJoinBifunctor.map
      (𝟙 (terminalAugmentation.obj X) ×ₘ terminalAugmentation.map (initial.to Y)))

/-- Apply the augmented join to the map from its unit into the left factor,
then restrict to ordinary simplicial degrees. -/
def viaInr (X Y : SSet.{u}) : Y ⟶ simplicialJoin X Y :=
  (leftUnit Y).hom ≫ restriction.map
    (augmentedJoinBifunctor.map
      (terminalAugmentation.map (initial.to X) ×ₘ 𝟙 (terminalAugmentation.obj Y)))

/-- The specified left embedding of D.2.6 is literally the unit-induced
map, not just a map isomorphic to the original one. -/
theorem viaInl_eq (X Y : SSet.{u}) : viaInl X Y = simplicialJoinInl X Y := by
  have h := simplicialJoinInl_naturality (𝟙 X) (initial.to Y)
  rw [Category.id_comp] at h
  change simplicialJoinInl X (⊥_ SSet.{u}) ≫ restriction.map
    (augmentedJoinBifunctor.map
      (terminalAugmentation.map (𝟙 X) ×ₘ terminalAugmentation.map (initial.to Y))) = _ at h
  have e : terminalAugmentation.map (𝟙 X) = 𝟙 (terminalAugmentation.obj X) :=
    terminalAugmentation.map_id X
  exact (congrArg (fun v : terminalAugmentation.obj X ⟶ terminalAugmentation.obj X =>
    simplicialJoinInl X (⊥_ SSet.{u}) ≫ restriction.map
      (augmentedJoinBifunctor.map
        (v ×ₘ terminalAugmentation.map (initial.to Y)))) e.symm).trans h

/-- The specified right embedding of D.2.6 is the other unit-induced map. -/
theorem viaInr_eq (X Y : SSet.{u}) : viaInr X Y = simplicialJoinInr X Y := by
  have h := simplicialJoinInr_naturality (initial.to X) (𝟙 Y)
  rw [Category.id_comp] at h
  change simplicialJoinInr (⊥_ SSet.{u}) Y ≫ restriction.map
    (augmentedJoinBifunctor.map
      (terminalAugmentation.map (initial.to X) ×ₘ terminalAugmentation.map (𝟙 Y))) = _ at h
  have e : terminalAugmentation.map (𝟙 Y) = 𝟙 (terminalAugmentation.obj Y) :=
    terminalAugmentation.map_id Y
  exact (congrArg (fun v : terminalAugmentation.obj Y ⟶ terminalAugmentation.obj Y =>
    simplicialJoinInr (⊥_ SSet.{u}) Y ≫ restriction.map
      (augmentedJoinBifunctor.map
        (terminalAugmentation.map (initial.to X) ×ₘ v))) e.symm).trans h

/-- Both literal embedding maps are monomorphisms. -/
theorem mono_inl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  let i := initial.to Y
  let : Mono i := by
    apply (NatTrans.mono_iff_mono_app i).2
    intro d
    apply (mono_iff_injective _).2
    have he : IsEmpty ((⊥_ SSet.{u}).obj d) := (Types.initial_iff_empty _).1
      ⟨IsInitial.isInitialObj ((evaluation _ (Type u)).obj d) _ initialIsInitial⟩
    intro x
    exact (he.false x).elim
  have : IsIso (simplicialJoinInl X (⊥_ SSet.{u})) :=
    isIso_simplicialJoinInl_initial X
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ i)) :=
    simplicialJoin_map_mono (𝟙 X) i
  have h := simplicialJoinInl_naturality (𝟙 X) i
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

theorem mono_inr (X Y : SSet.{u}) : Mono (simplicialJoinInr X Y) := by
  let i := initial.to X
  let : Mono i := by
    apply (NatTrans.mono_iff_mono_app i).2
    intro d
    apply (mono_iff_injective _).2
    have he : IsEmpty ((⊥_ SSet.{u}).obj d) := (Types.initial_iff_empty _).1
      ⟨IsInitial.isInitialObj ((evaluation _ (Type u)).obj d) _ initialIsInitial⟩
    intro x
    exact (he.false x).elim
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) Y) :=
    isIso_simplicialJoinInr_initial Y
  have : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y)) :=
    simplicialJoin_map_mono i (𝟙 Y)
  have h := simplicialJoinInr_naturality i (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

end

end LeanFormalizations.RVJoinUnitEmbeddings

