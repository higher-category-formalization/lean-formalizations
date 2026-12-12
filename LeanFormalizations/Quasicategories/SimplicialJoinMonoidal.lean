module

public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The monoidal structure of the simplicial join

HTT Definition 1.2.8.1 (IAS April 9, 2017, printed p. 40). The ordinary
join is monoidal with the empty simplicial set as unit. Its associator
comes from the augmented Day convolution. We check coherence for that
specific associator after restriction to ordinary simplicial sets.

The pentagon follows by restricting both paths to the first factor and
the join of the other three. The shorter path is an isomorphism, so
rigidity of join endomorphisms applies. The named monoidal structure
can be selected locally without affecting the cartesian instance.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem eq_join_iso_of_restrictions {T X Y : SSet.{u}}
    (f : T ⟶ simplicialJoin X Y) (e : T ≅ simplicialJoin X Y)
    (l : X ⟶ T) (r : Y ⟶ T)
    (el : l ≫ e.hom = simplicialJoinInl X Y) (er : r ≫ e.hom = simplicialJoinInr X Y)
    (fl : l ≫ f = simplicialJoinInl X Y) (fr : r ≫ f = simplicialJoinInr X Y) :
    f = e.hom := by
  apply (cancel_epi e.inv).1
  rw [e.inv_hom_id]
  apply simplicialJoin_endomorphism_eq_id
  · rw [← el, Category.assoc, e.hom_inv_id_assoc, fl, el]
  · rw [← er, Category.assoc, e.hom_inv_id_assoc, fr, er]

private theorem inl_inl_associator (X Y Z : SSet.{u}) :
    simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z ≫
        (simplicialJoinAssociator X Y Z).hom =
      simplicialJoinInl X (simplicialJoin Y Z) := by
  rw [simplicialJoinInl_comp_associator, simplicialJoinInl_naturality, Category.id_comp]

/-- The two reassociations of a fourfold simplicial join agree. -/
theorem simplicialJoin_pentagon (W X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map ((simplicialJoinAssociator W X Y).hom ×ₘ 𝟙 Z) ≫
        (simplicialJoinAssociator W (simplicialJoin X Y) Z).hom ≫
        simplicialJoinBifunctor.map (𝟙 W ×ₘ (simplicialJoinAssociator X Y Z).hom) =
      (simplicialJoinAssociator (simplicialJoin W X) Y Z).hom ≫
        (simplicialJoinAssociator W X (simplicialJoin Y Z)).hom := by
  let e := simplicialJoinAssociator (simplicialJoin W X) Y Z ≪≫
    simplicialJoinAssociator W X (simplicialJoin Y Z)
  let l := simplicialJoinInl W X ≫ simplicialJoinInl (simplicialJoin W X) Y ≫
    simplicialJoinInl (simplicialJoin (simplicialJoin W X) Y) Z
  let r := (simplicialJoinAssociator X Y Z).inv ≫
    simplicialJoinBifunctor.map
      (simplicialJoinBifunctor.map (simplicialJoinInr W X ×ₘ 𝟙 Y) ×ₘ 𝟙 Z)
  refine eq_join_iso_of_restrictions _ e l r ?_ ?_ ?_ ?_
  · simp only [l, e, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (inl_inl_associator (simplicialJoin W X) Y Z), inl_inl_associator]
  · simp only [r, e, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (simplicialJoinAssociator_naturality (simplicialJoinInr W X) (𝟙 Y) (𝟙 Z)),
      Iso.inv_hom_id_assoc]
    have h : simplicialJoinBifunctor.map (𝟙 Y ×ₘ 𝟙 Z) = 𝟙 (simplicialJoin Y Z) :=
      simplicialJoinBifunctor.map_id (Y, Z)
    rw [h, simplicialJoinMapInr_comp_associator]
  · simp only [l, Category.assoc]
    rw [reassoc_of% (simplicialJoinInl_naturality (simplicialJoinAssociator W X Y).hom (𝟙 Z)),
      reassoc_of% (inl_inl_associator W X Y),
      reassoc_of% (inl_inl_associator W (simplicialJoin X Y) Z),
      simplicialJoinInl_naturality, Category.id_comp]
  · simp only [r, Category.assoc]
    rw [← Functor.map_comp_assoc]
    change (simplicialJoinAssociator X Y Z).inv ≫
      simplicialJoinBifunctor.map
        ((simplicialJoinBifunctor.map (simplicialJoinInr W X ×ₘ 𝟙 Y) ≫
          (simplicialJoinAssociator W X Y).hom) ×ₘ (𝟙 Z ≫ 𝟙 Z)) ≫ _ = _
    rw [simplicialJoinMapInr_comp_associator, Category.id_comp,
      reassoc_of% (simplicialJoinMapInr_comp_associator W (simplicialJoin X Y) Z),
      simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]

/-- Joining the empty simplicial set on the left. The inverse is the
right inclusion. -/
@[expose] def simplicialJoinLeftUnitor (X : SSet.{u}) :
    simplicialJoin (⊥_ SSet.{u}) X ≅ X := by
  have := isIso_simplicialJoinInr_initial X
  exact (asIso (simplicialJoinInr (⊥_ SSet.{u}) X)).symm

/-- Joining the empty simplicial set on the right. The inverse is the
left inclusion. -/
@[expose] def simplicialJoinRightUnitor (X : SSet.{u}) :
    simplicialJoin X (⊥_ SSet.{u}) ≅ X := by
  have := isIso_simplicialJoinInl_initial X
  exact (asIso (simplicialJoinInl X (⊥_ SSet.{u}))).symm

/-- The left unitor is natural in the non-fixed input. -/
theorem simplicialJoinLeftUnitor_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u}) ×ₘ f) ≫ (simplicialJoinLeftUnitor Y).hom =
      (simplicialJoinLeftUnitor X).hom ≫ f := by
  apply (cancel_epi (simplicialJoinLeftUnitor X).inv).1
  rw [Iso.inv_hom_id_assoc, ← Category.assoc]
  change (simplicialJoinInr _ _ ≫ _) ≫ _ = _
  rw [simplicialJoinInr_naturality, Category.assoc]
  exact (simplicialJoinLeftUnitor Y).inv_hom_id.symm ▸ Category.comp_id f

/-- The right unitor is natural in the non-fixed input. -/
theorem simplicialJoinRightUnitor_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 (⊥_ SSet.{u})) ≫ (simplicialJoinRightUnitor Y).hom =
      (simplicialJoinRightUnitor X).hom ≫ f := by
  apply (cancel_epi (simplicialJoinRightUnitor X).inv).1
  rw [Iso.inv_hom_id_assoc, ← Category.assoc]
  change (simplicialJoinInl _ _ ≫ _) ≫ _ = _
  rw [simplicialJoinInl_naturality, Category.assoc]
  exact (simplicialJoinRightUnitor Y).inv_hom_id.symm ▸ Category.comp_id f

/-- Reassociating across the empty middle block commutes with deleting it. -/
theorem simplicialJoin_triangle (X Y : SSet.{u}) :
    (simplicialJoinAssociator X (⊥_ SSet.{u}) Y).hom ≫
        simplicialJoinBifunctor.map (𝟙 X ×ₘ (simplicialJoinLeftUnitor Y).hom) =
      simplicialJoinBifunctor.map ((simplicialJoinRightUnitor X).hom ×ₘ 𝟙 Y) := by
  let e := simplicialJoinBifunctor.mapIso ((simplicialJoinRightUnitor X).symm.prod (Iso.refl Y))
  apply (cancel_epi e.hom).1
  change simplicialJoinBifunctor.map (simplicialJoinInl X (⊥_ SSet.{u}) ×ₘ 𝟙 Y) ≫ _ =
    simplicialJoinBifunctor.map (simplicialJoinInl X (⊥_ SSet.{u}) ×ₘ 𝟙 Y) ≫ _
  rw [← Category.assoc, simplicialJoinMapInl_comp_associator, ← Functor.map_comp,
    ← Functor.map_comp]
  change simplicialJoinBifunctor.map
      ((𝟙 X ≫ 𝟙 X) ×ₘ ((simplicialJoinLeftUnitor Y).inv ≫ (simplicialJoinLeftUnitor Y).hom)) =
    simplicialJoinBifunctor.map
      (((simplicialJoinRightUnitor X).inv ≫ (simplicialJoinRightUnitor X).hom) ×ₘ (𝟙 Y ≫ 𝟙 Y))
  rw [Iso.inv_hom_id, Iso.inv_hom_id, Category.id_comp, Category.id_comp]

/-- The ordinary join of HTT Definition 1.2.8.1, with the empty simplicial
set as unit. Use `open scoped LeanFormalizations.Quasicategories.SimplicialJoinMonoidal`
to select both the structure and its laws locally. -/
@[expose, instance_reducible] def simplicialJoinMonoidalCategory : MonoidalCategory SSet.{u} :=
  letI : MonoidalCategoryStruct SSet.{u} := {
    tensorObj := simplicialJoin
    whiskerLeft := fun X {_ _} f ↦ simplicialJoinBifunctor.map (𝟙 X ×ₘ f)
    whiskerRight := fun {_ _} f Y ↦ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y)
    tensorHom := fun {_ _ _ _} f g ↦ simplicialJoinBifunctor.map (f ×ₘ g)
    tensorUnit := ⊥_ SSet.{u}
    associator := simplicialJoinAssociator
    leftUnitor := simplicialJoinLeftUnitor
    rightUnitor := simplicialJoinRightUnitor }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ simplicialJoinBifunctor.map_id (X, Y))
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f g h k ↦
      (simplicialJoinBifunctor.map_comp (f ×ₘ g) (h ×ₘ k)).symm)
    (associator_naturality := simplicialJoinAssociator_naturality)
    (leftUnitor_naturality := simplicialJoinLeftUnitor_naturality)
    (rightUnitor_naturality := simplicialJoinRightUnitor_naturality)
    (pentagon := simplicialJoin_pentagon)
    (triangle := simplicialJoin_triangle)

namespace SimplicialJoinMonoidal

-- Simplicial sets already have a functor-category instance for the data.
-- Select both classes together so that tensor notation uses the same join
-- as the coherence laws.
attribute [scoped instance high] simplicialJoinMonoidalCategory

/-- Tensor data for the opt-in join monoidal structure. -/
scoped instance (priority := high) joinMonoidalCategoryStruct :
    MonoidalCategoryStruct SSet.{u} :=
  simplicialJoinMonoidalCategory.{u}.toMonoidalCategoryStruct

end SimplicialJoinMonoidal

section

open scoped SimplicialJoinMonoidal
open MonoidalCategory

-- Check that the scoped tensor computes on arbitrary maps and that both
-- inverse unitors are the ordinary join inclusions.
example {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) = simplicialJoinBifunctor.map (f ×ₘ g) := rfl

example (X : SSet.{u}) : (λ_ X).inv = simplicialJoinInr (⊥_ SSet.{u}) X := rfl

example (X : SSet.{u}) : (ρ_ X).inv = simplicialJoinInl X (⊥_ SSet.{u}) := rfl

end

end

end LeanFormalizations.Quasicategories
