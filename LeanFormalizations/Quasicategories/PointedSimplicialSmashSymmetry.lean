module

public import LeanFormalizations.Quasicategories.PointedSimplicialSmash

/-!
# The pointed simplicial smash bifunctor and its symmetry

Pointed maps induce maps of the actual quotients in Cisinski (3.8.8.2).
The cartesian swap descends to the symmetry in (3.8.8.3).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

/-- Pointed maps from a smash product are determined by precomposition with its quotient. -/
theorem pointedSmash_hom_ext {X Y Z : Under (Δ[0] : SSet.{u})}
    {f g : pointedSmash X Y ⟶ Z}
    (h : pointedSmashQuot X Y ≫ f.right = pointedSmashQuot X Y ≫ g.right) :
    f = g := by
  apply (pointedSmashHomEquiv X Y Z).injective
  apply Subtype.ext
  simpa only [pointedSmashHomEquiv_apply_val] using h

private theorem pointedSmash_desc_quot {X Y Z : Under (Δ[0] : SSet.{u})}
    (f : {f : X.right ⊗ Y.right ⟶ Z.right //
      pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ f =
        SSet.stdSimplex.isTerminalObj₀.from X.right ≫ Z.hom ∧
      pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ f =
        SSet.stdSimplex.isTerminalObj₀.from Y.right ≫ Z.hom}) :
    pointedSmashQuot X Y ≫ ((pointedSmashHomEquiv X Y Z).symm f).right = f.val := by
  simpa only [pointedSmashHomEquiv_apply_val] using
    congrArg Subtype.val ((pointedSmashHomEquiv X Y Z).apply_symm_apply f)

private theorem pointedWedgeInl_tensorHom {X Y X' Y' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ (f.right ⊗ₘ g.right) =
      f.right ≫ pointedWedgeInl X' Y' ≫ (pointedWedgeSubcomplex X' Y').ι := by
  rw [← Category.assoc, pointedWedgeInl_ι, pointedWedgeInl_ι]
  have h : f.right ≫ SSet.stdSimplex.isTerminalObj₀.from X'.right =
      SSet.stdSimplex.isTerminalObj₀.from X.right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
      Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, Under.w g, reassoc_of% h]

private theorem pointedWedgeInr_tensorHom {X Y X' Y' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ (f.right ⊗ₘ g.right) =
      g.right ≫ pointedWedgeInr X' Y' ≫ (pointedWedgeSubcomplex X' Y').ι := by
  rw [← Category.assoc, pointedWedgeInr_ι, pointedWedgeInr_ι]
  have h : g.right ≫ SSet.stdSimplex.isTerminalObj₀.from Y'.right =
      SSet.stdSimplex.isTerminalObj₀.from Y.right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, Under.w f, reassoc_of% h]
  · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd,
      Category.id_comp, Category.comp_id]

/-- The pointed map on the actual smash quotients induced by the cartesian product map. -/
def pointedSmashMap {X Y X' Y' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') : pointedSmash X Y ⟶ pointedSmash X' Y' :=
  (pointedSmashHomEquiv X Y (pointedSmash X' Y')).symm
    ⟨(f.right ⊗ₘ g.right) ≫ pointedSmashQuot X' Y',
      by
        rw [reassoc_of% (pointedWedgeInl_tensorHom f g), pointedSmashInl_collapse, ← Category.assoc]
        exact congrArg (· ≫ (pointedSmash X' Y').hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      by
        rw [reassoc_of% (pointedWedgeInr_tensorHom f g), pointedSmashInr_collapse, ← Category.assoc]
        exact congrArg (· ≫ (pointedSmash X' Y').hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

@[reassoc]
theorem pointedSmashMap_quot {X Y X' Y' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pointedSmashQuot X Y ≫ (pointedSmashMap f g).right =
      (f.right ⊗ₘ g.right) ≫ pointedSmashQuot X' Y' := by
  unfold pointedSmashMap
  apply pointedSmash_desc_quot

@[simp]
theorem pointedSmashMap_id (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmashMap (𝟙 X) (𝟙 Y) = 𝟙 (pointedSmash X Y) := by
  apply pointedSmash_hom_ext
  rw [pointedSmashMap_quot]
  simp only [Under.id_right, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

@[simp]
theorem pointedSmashMap_comp {X Y X' Y' X'' Y'' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    pointedSmashMap (f ≫ f') (g ≫ g') = pointedSmashMap f g ≫ pointedSmashMap f' g' := by
  apply pointedSmash_hom_ext
  simp only [Under.comp_right, pointedSmashMap_quot_assoc, pointedSmashMap_quot,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The bifunctor whose values are the actual pointed smash quotients. -/
@[expose]
def pointedSmashBifunctor : Under (Δ[0] : SSet.{u}) × Under (Δ[0] : SSet.{u}) ⥤
    Under (Δ[0] : SSet.{u}) where
  obj X := pointedSmash X.1 X.2
  map f := pointedSmashMap f.1 f.2
  map_id X := pointedSmashMap_id X.1 X.2
  map_comp f g := pointedSmashMap_comp f.1 f.2 g.1 g.2

private theorem pointedWedgeInl_swap (X Y : Under (Δ[0] : SSet.{u})) :
    (pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι) ≫ (β_ X.right Y.right).hom =
      pointedWedgeInr Y X ≫ (pointedWedgeSubcomplex Y X).ι := by
  rw [pointedWedgeInl_ι, pointedWedgeInr_ι, lift_braiding_hom]

private theorem pointedWedgeInr_swap (X Y : Under (Δ[0] : SSet.{u})) :
    (pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι) ≫ (β_ X.right Y.right).hom =
      pointedWedgeInl Y X ≫ (pointedWedgeSubcomplex Y X).ι := by
  rw [pointedWedgeInr_ι, pointedWedgeInl_ι, lift_braiding_hom]

private def pointedSmashSwap (X Y : Under (Δ[0] : SSet.{u})) : pointedSmash X Y ⟶ pointedSmash Y X :=
  (pointedSmashHomEquiv X Y (pointedSmash Y X)).symm
    ⟨(β_ X.right Y.right).hom ≫ pointedSmashQuot Y X, by
      rw [← Category.assoc, ← Category.assoc, pointedWedgeInl_swap, Category.assoc,
        pointedSmashInr_collapse],
      by
        rw [← Category.assoc, ← Category.assoc, pointedWedgeInr_swap, Category.assoc,
          pointedSmashInl_collapse]⟩

@[reassoc]
private theorem pointedSmashSwap_quot (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmashQuot X Y ≫ (pointedSmashSwap X Y).right =
      (β_ X.right Y.right).hom ≫ pointedSmashQuot Y X := by
  unfold pointedSmashSwap
  apply pointedSmash_desc_quot

private theorem pointedSmashSwap_swap (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmashSwap X Y ≫ pointedSmashSwap Y X = 𝟙 (pointedSmash X Y) := by
  apply pointedSmash_hom_ext
  simp only [Under.comp_right, Under.id_right, Category.comp_id, pointedSmashSwap_quot_assoc,
    pointedSmashSwap_quot, SymmetricCategory.symmetry_assoc]

/-- The symmetry of the actual pointed smash quotients, induced in both directions
by the cartesian swap. -/
def pointedSmashSymmetry (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmash X Y ≅ pointedSmash Y X where
  hom := pointedSmashSwap X Y
  inv := pointedSmashSwap Y X
  hom_inv_id := pointedSmashSwap_swap X Y
  inv_hom_id := pointedSmashSwap_swap Y X

@[reassoc]
theorem pointedSmashSymmetry_hom_quot (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmashQuot X Y ≫ (pointedSmashSymmetry X Y).hom.right =
      (β_ X.right Y.right).hom ≫ pointedSmashQuot Y X :=
  pointedSmashSwap_quot X Y

@[reassoc]
theorem pointedSmashSymmetry_inv_quot (X Y : Under (Δ[0] : SSet.{u})) :
    pointedSmashQuot Y X ≫ (pointedSmashSymmetry X Y).inv.right =
      (β_ Y.right X.right).hom ≫ pointedSmashQuot X Y :=
  pointedSmashSwap_quot Y X

@[reassoc]
theorem pointedSmashSymmetry_naturality {X Y X' Y' : Under (Δ[0] : SSet.{u})}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pointedSmashMap f g ≫ (pointedSmashSymmetry X' Y').hom =
      (pointedSmashSymmetry X Y).hom ≫ pointedSmashMap g f := by
  apply pointedSmash_hom_ext
  simp only [Under.comp_right, pointedSmashMap_quot_assoc, pointedSmashSymmetry_hom_quot_assoc,
    pointedSmashSymmetry_hom_quot, pointedSmashMap_quot, BraidedCategory.braiding_naturality_assoc]

/-- The symmetry as a natural isomorphism of bifunctors. -/
@[expose]
def pointedSmashSymmetryNatIso :
    pointedSmashBifunctor.{u} ≅ CategoryTheory.Prod.swap _ _ ⋙ pointedSmashBifunctor.{u} :=
  NatIso.ofComponents (fun X => pointedSmashSymmetry X.1 X.2)
    (fun f => pointedSmashSymmetry_naturality f.1 f.2)

end

end LeanFormalizations.Quasicategories
