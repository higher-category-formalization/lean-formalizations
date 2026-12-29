module

public import LeanFormalizations.Quasicategories.FreePointedSimplicialSet
public import LeanFormalizations.Quasicategories.PointedSimplicialSmashSymmetry
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The left unit of the pointed simplicial smash product

The unit in Cisinski (3.8.8.3) is the standard point with a freely adjoined
point. Its old summand acts by projection, and its marked summand is collapsed.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

/-- The pointed zero-sphere, with the new right summand as its marking. -/
abbrev pointedSimplicialZeroSphere : Under (Δ[0] : SSet.{u}) :=
  freePointedSSet.obj (Δ[0] : SSet.{u})

private abbrev Point : SSet.{u} := Δ[0]

private abbrev oldPoint : Point ⟶ pointedSimplicialZeroSphere.{u}.right :=
  coprod.inl

private abbrev toPoint (T : SSet.{u}) : T ⟶ Point :=
  SSet.stdSimplex.isTerminalObj₀.from T

private abbrev unitProductCofan (X : Under Point.{u}) :
    IsColimit (BinaryCofan.mk (oldPoint ⊗ₘ 𝟙 X.right)
      (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right)) :=
  isColimitOfHasBinaryCoproductOfPreservesColimit (tensorRight X.right) Point Point

private def unitProductMap (X : Under Point.{u}) :
    pointedSimplicialZeroSphere.right ⊗ X.right ⟶ X.right :=
  BinaryCofan.IsColimit.desc (unitProductCofan X)
    (snd Point X.right) (toPoint (Point ⊗ X.right) ≫ X.hom)

@[reassoc]
private theorem unitProductMap_old (X : Under Point.{u}) :
    (oldPoint ⊗ₘ 𝟙 X.right) ≫ unitProductMap X = snd Point X.right :=
  BinaryCofan.IsColimit.inl_desc (unitProductCofan X) _ _

@[reassoc]
private theorem unitProductMap_marked (X : Under Point.{u}) :
    (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫ unitProductMap X =
      toPoint (Point ⊗ X.right) ≫ X.hom :=
  BinaryCofan.IsColimit.inr_desc (unitProductCofan X) _ _

private theorem unit_leftAxis_on_summand (X : Under Point.{u})
    (i : Point ⟶ pointedSimplicialZeroSphere.{u}.right) :
    i ≫ pointedWedgeInl pointedSimplicialZeroSphere X ≫
      (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι =
      lift (𝟙 _) X.hom ≫ (i ⊗ₘ 𝟙 X.right) := by
  have h : i ≫ toPoint _ = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [pointedWedgeInl_ι, comp_lift, lift_map, Category.comp_id, Category.id_comp,
    reassoc_of% h]

private theorem unit_rightAxis (X : Under Point.{u}) :
    pointedWedgeInr pointedSimplicialZeroSphere X ≫
      (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι =
      lift (toPoint X.right) (𝟙 _) ≫ (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) := by
  simp only [pointedWedgeInr_ι, lift_map, Category.id_comp]

private theorem unitProductMap_leftAxis (X : Under Point.{u}) :
    pointedWedgeInl pointedSimplicialZeroSphere X ≫
      (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι ≫ unitProductMap X =
      toPoint pointedSimplicialZeroSphere.right ≫ X.hom := by
  apply coprod.hom_ext
  · change oldPoint ≫ _ = oldPoint ≫ _
    have h : oldPoint ≫ toPoint pointedSimplicialZeroSphere.right = 𝟙 _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [reassoc_of% (unit_leftAxis_on_summand X oldPoint), unitProductMap_old, lift_snd,
      reassoc_of% h]
  · change pointedSimplicialZeroSphere.hom ≫ _ = pointedSimplicialZeroSphere.hom ≫ _
    rw [reassoc_of% (unit_leftAxis_on_summand X pointedSimplicialZeroSphere.hom),
      unitProductMap_marked, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ X.hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem unitProductMap_rightAxis (X : Under Point.{u}) :
    pointedWedgeInr pointedSimplicialZeroSphere X ≫
      (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι ≫ unitProductMap X =
      toPoint X.right ≫ X.hom := by
  rw [reassoc_of% (unit_rightAxis X), unitProductMap_marked, ← Category.assoc]
  exact congrArg (· ≫ X.hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private def unitHom (X : Under Point.{u}) :
    pointedSmash pointedSimplicialZeroSphere X ⟶ X :=
  (pointedSmashHomEquiv pointedSimplicialZeroSphere X X).symm
    ⟨unitProductMap X, unitProductMap_leftAxis X, unitProductMap_rightAxis X⟩

@[reassoc]
private theorem unitHom_quot (X : Under Point.{u}) :
    pointedSmashQuot pointedSimplicialZeroSphere X ≫ (unitHom X).right = unitProductMap X := by
  have h := (pointedSmashHomEquiv pointedSimplicialZeroSphere X X).apply_symm_apply
    ⟨unitProductMap X, unitProductMap_leftAxis X, unitProductMap_rightAxis X⟩
  simpa only [unitHom, pointedSmashHomEquiv_apply_val] using congrArg Subtype.val h

private def unitInv (X : Under Point.{u}) :
    X ⟶ pointedSmash pointedSimplicialZeroSphere X :=
  Under.homMk (lift (toPoint X.right ≫ oldPoint) (𝟙 _) ≫
    pointedSmashQuot pointedSimplicialZeroSphere X) (by
      have h : X.hom ≫ toPoint X.right = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have h' : oldPoint ≫ toPoint pointedSimplicialZeroSphere.right = 𝟙 _ :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have hi : lift oldPoint X.hom =
          oldPoint ≫ pointedWedgeInl pointedSimplicialZeroSphere X ≫
            (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι := by
        rw [unit_leftAxis_on_summand, lift_map, Category.id_comp, Category.comp_id]
      rw [comp_lift_assoc, reassoc_of% h, Category.comp_id, hi, Category.assoc, Category.assoc,
        pointedSmashInl_collapse, reassoc_of% h'])

private theorem unitHom_inv_id (X : Under Point.{u}) :
    unitHom X ≫ unitInv X = 𝟙 (pointedSmash pointedSimplicialZeroSphere X) := by
  apply pointedSmash_hom_ext
  simp only [Under.comp_right, Under.id_right, Category.comp_id, unitHom_quot_assoc]
  apply BinaryCofan.IsColimit.hom_ext (unitProductCofan X)
  · change (oldPoint ⊗ₘ 𝟙 X.right) ≫ unitProductMap X ≫
      lift (toPoint X.right ≫ oldPoint) (𝟙 _) ≫ _ = (oldPoint ⊗ₘ 𝟙 X.right) ≫ _
    rw [unitProductMap_old_assoc, comp_lift_assoc, ← Category.assoc (snd Point X.right),
      SSet.stdSimplex.isTerminalObj₀.hom_ext (snd Point X.right ≫ toPoint X.right)
        (fst Point X.right), ← lift_fst_comp_snd_comp, Category.comp_id]
  · change (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫ unitProductMap X ≫
      (unitInv X).right = (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫ _
    have h : snd Point X.right ≫ toPoint X.right = fst Point X.right :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have h' : snd Point X.right ≫ lift (toPoint X.right) (𝟙 X.right) = 𝟙 _ := by
      simp only [comp_lift, h, Category.comp_id, lift_fst_snd]
    rw [unitProductMap_marked_assoc, Under.w (unitInv X)]
    symm
    calc
      _ = snd Point X.right ≫
          (lift (toPoint X.right) (𝟙 _) ≫ (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right)) ≫
          pointedSmashQuot pointedSimplicialZeroSphere X := by
            simp only [← Category.assoc, h', Category.id_comp]
      _ = snd Point X.right ≫ pointedWedgeInr pointedSimplicialZeroSphere X ≫
          (pointedWedgeSubcomplex pointedSimplicialZeroSphere X).ι ≫
          pointedSmashQuot pointedSimplicialZeroSphere X := by
            simp only [← unit_rightAxis, Category.assoc]
      _ = _ := by
        rw [pointedSmashInr_collapse, ← Category.assoc]
        exact congrArg (· ≫ (pointedSmash pointedSimplicialZeroSphere X).hom)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem unitInv_hom_id (X : Under Point.{u}) :
    unitInv X ≫ unitHom X = 𝟙 X := by
  ext : 1
  change lift (toPoint X.right ≫ oldPoint) (𝟙 _) ≫
    pointedSmashQuot pointedSimplicialZeroSphere X ≫ (unitHom X).right = 𝟙 _
  rw [unitHom_quot, ← Category.comp_id (𝟙 X.right), ← lift_map_assoc,
    unitProductMap_old, lift_snd, Category.comp_id]

/-- The left unit isomorphism on the actual pointed smash quotient. -/
def pointedSmashLeftUnit (X : Under (Δ[0] : SSet.{u})) :
    pointedSmash pointedSimplicialZeroSphere X ≅ X where
  hom := unitHom X
  inv := unitInv X
  hom_inv_id := unitHom_inv_id X
  inv_hom_id := unitInv_hom_id X

/-- On the old summand of the point coproduct the unit map is projection. -/
@[reassoc]
theorem pointedSmashLeftUnit_hom_old (X : Under (Δ[0] : SSet.{u})) :
    ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pointedSimplicialZeroSphere.right) ⊗ₘ 𝟙 X.right) ≫
      pointedSmashQuot pointedSimplicialZeroSphere X ≫ (pointedSmashLeftUnit X).hom.right =
      snd Δ[0] X.right := by
  change (oldPoint ⊗ₘ 𝟙 X.right) ≫ pointedSmashQuot pointedSimplicialZeroSphere X ≫
    (unitHom X).right = snd Point X.right
  rw [unitHom_quot, unitProductMap_old]

/-- On the marked summand of the point coproduct the unit map is constant at the mark. -/
@[reassoc]
theorem pointedSmashLeftUnit_hom_marked (X : Under (Δ[0] : SSet.{u})) :
    (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫
      pointedSmashQuot pointedSimplicialZeroSphere X ≫ (pointedSmashLeftUnit X).hom.right =
      SSet.stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}) ⊗ X.right) ≫ X.hom := by
  change (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫
    pointedSmashQuot pointedSimplicialZeroSphere X ≫ (unitHom X).right = _
  rw [unitHom_quot, unitProductMap_marked]

/-- The inverse is induced by the old point and the identity of the second factor. -/
@[reassoc]
theorem pointedSmashLeftUnit_inv_right (X : Under (Δ[0] : SSet.{u})) :
    (pointedSmashLeftUnit X).inv.right =
      lift (SSet.stdSimplex.isTerminalObj₀.from X.right ≫ coprod.inl) (𝟙 X.right) ≫
        pointedSmashQuot pointedSimplicialZeroSphere X := by
  unfold pointedSmashLeftUnit unitInv
  rfl

/-- The left unit isomorphism is natural in the pointed second factor. -/
@[reassoc]
theorem pointedSmashLeftUnit_naturality {X Y : Under (Δ[0] : SSet.{u})} (f : X ⟶ Y) :
    pointedSmashMap (𝟙 pointedSimplicialZeroSphere) f ≫ (pointedSmashLeftUnit Y).hom =
      (pointedSmashLeftUnit X).hom ≫ f := by
  apply pointedSmash_hom_ext
  change pointedSmashQuot pointedSimplicialZeroSphere X ≫
      ((pointedSmashMap (𝟙 pointedSimplicialZeroSphere) f).right ≫ (unitHom Y).right) =
    pointedSmashQuot pointedSimplicialZeroSphere X ≫ ((unitHom X).right ≫ f.right)
  simp only [pointedSmashMap_quot_assoc, unitHom_quot, unitHom_quot_assoc, Under.id_right]
  have h (i : Point ⟶ pointedSimplicialZeroSphere.right) :
      (i ⊗ₘ 𝟙 X.right) ≫ (𝟙 pointedSimplicialZeroSphere.right ⊗ₘ f.right) =
        (𝟙 Point ⊗ₘ f.right) ≫ (i ⊗ₘ 𝟙 Y.right) := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  apply BinaryCofan.IsColimit.hom_ext (unitProductCofan X)
  · change (oldPoint ⊗ₘ 𝟙 X.right) ≫ _ = (oldPoint ⊗ₘ 𝟙 X.right) ≫ _
    rw [reassoc_of% (h oldPoint), unitProductMap_old, unitProductMap_old_assoc,
      tensorHom_snd]
  · change (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫ _ =
      (pointedSimplicialZeroSphere.hom ⊗ₘ 𝟙 X.right) ≫ _
    rw [reassoc_of% (h pointedSimplicialZeroSphere.hom), unitProductMap_marked,
      unitProductMap_marked_assoc, Under.w f, ← Category.assoc]
    exact congrArg (· ≫ Y.hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Smashing on the left with the pointed zero-sphere is naturally isomorphic to the identity. -/
@[expose]
def pointedSmashLeftUnitNatIso :
    CategoryTheory.Prod.sectR pointedSimplicialZeroSphere.{u} (Under (Δ[0] : SSet.{u})) ⋙
      pointedSmashBifunctor ≅
      𝟭 (Under (Δ[0] : SSet.{u})) :=
  NatIso.ofComponents pointedSmashLeftUnit (fun f => pointedSmashLeftUnit_naturality f)

end

end LeanFormalizations.Quasicategories
