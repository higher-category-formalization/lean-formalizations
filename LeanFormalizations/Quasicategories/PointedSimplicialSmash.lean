module

public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import LeanFormalizations.Quasicategories.PointedCoproductComparison

/-!
# The pointed simplicial smash quotient

In Cisinski (3.8.8.2) the wedge is the actual union of the two marked
axes in the cartesian product. The smash quotient collapses this subcomplex
to the standard point.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

/-- The union of the actual two pointed axes in the cartesian product. -/
@[expose]
def pointedWedgeSubcomplex (X Y : Under (Δ[0] : SSet.{u})) :
    (X.right ⊗ Y.right).Subcomplex :=
  (SSet.Subcomplex.range X.hom).unionProd (SSet.Subcomplex.range Y.hom)

private def pointRangeIso (X : Under (Δ[0] : SSet.{u})) :
    (Δ[0] : SSet.{u}) ≅ (SSet.Subcomplex.range X.hom : SSet.{u}) := by
  letI : Mono X.hom := SSet.stdSimplex.isTerminalObj₀.mono_from X.hom
  exact asIso (SSet.Subcomplex.toRange X.hom)

private theorem pointRangeIso_hom_ι (X : Under (Δ[0] : SSet.{u})) :
    (pointRangeIso X).hom ≫ (SSet.Subcomplex.range X.hom).ι = X.hom :=
  SSet.Subcomplex.toRange_ι X.hom

private def pointRangeTerminal (X : Under (Δ[0] : SSet.{u})) :
    IsTerminal (SSet.Subcomplex.range X.hom : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.ofIso (pointRangeIso X)

private def pointRangesIso (X Y : Under (Δ[0] : SSet.{u})) :
    (Δ[0] : SSet.{u}) ≅ ((SSet.Subcomplex.range X.hom : SSet.{u}) ⊗
      (SSet.Subcomplex.range Y.hom : SSet.{u})) where
  hom := lift (pointRangeIso X).hom (pointRangeIso Y).hom
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (pointRangeTerminal X).hom_ext _ _
    · exact (pointRangeTerminal Y).hom_ext _ _

private def leftAxisIso (X Y : Under (Δ[0] : SSet.{u})) :
    X.right ≅ X.right ⊗ (SSet.Subcomplex.range Y.hom : SSet.{u}) where
  hom := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from X.right ≫ (pointRangeIso Y).hom)
  inv := fst _ _
  hom_inv_id := lift_fst _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact (pointRangeTerminal Y).hom_ext _ _

private def rightAxisIso (X Y : Under (Δ[0] : SSet.{u})) :
    Y.right ≅ (SSet.Subcomplex.range X.hom : SSet.{u}) ⊗ Y.right where
  hom := lift (SSet.stdSimplex.isTerminalObj₀.from Y.right ≫ (pointRangeIso X).hom) (𝟙 _)
  inv := snd _ _
  hom_inv_id := lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (pointRangeTerminal X).hom_ext _ _
    · simp

/-- The inclusion of the axis with second coordinate the point of `Y`. -/
def pointedWedgeInl (X Y : Under (Δ[0] : SSet.{u})) :
    X.right ⟶ (pointedWedgeSubcomplex X Y : SSet.{u}) :=
  (leftAxisIso X Y).hom ≫ SSet.Subcomplex.unionProd.ι₁ _ _

/-- The inclusion of the axis with first coordinate the point of `X`. -/
def pointedWedgeInr (X Y : Under (Δ[0] : SSet.{u})) :
    Y.right ⟶ (pointedWedgeSubcomplex X Y : SSet.{u}) :=
  (rightAxisIso X Y).hom ≫ SSet.Subcomplex.unionProd.ι₂ _ _

theorem pointedWedgeInl_ι (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from X.right ≫ Y.hom) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointedWedgeInl, leftAxisIso, pointedWedgeSubcomplex]
  · simp [pointedWedgeInl, leftAxisIso, pointedWedgeSubcomplex, pointRangeIso_hom_ι]

theorem pointedWedgeInr_ι (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι =
      lift (SSet.stdSimplex.isTerminalObj₀.from Y.right ≫ X.hom) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointedWedgeInr, rightAxisIso, pointedWedgeSubcomplex, pointRangeIso_hom_ι]
  · simp [pointedWedgeInr, rightAxisIso, pointedWedgeSubcomplex]

/-- The actual union of the axes is the pushout of the two original markings. -/
theorem pointedWedge_isPushout (X Y : Under (Δ[0] : SSet.{u})) :
    IsPushout X.hom Y.hom (pointedWedgeInl X Y) (pointedWedgeInr X Y) := by
  refine (SSet.Subcomplex.unionProd.isPushout
    (SSet.Subcomplex.range X.hom) (SSet.Subcomplex.range Y.hom)).of_iso'
      (pointRangesIso X Y) (leftAxisIso X Y) (rightAxisIso X Y) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · simp [pointRangesIso, leftAxisIso, pointRangeIso_hom_ι]
    · exact (pointRangeTerminal Y).hom_ext _ _
  · apply CartesianMonoidalCategory.hom_ext
    · exact (pointRangeTerminal X).hom_ext _ _
    · simp [pointRangesIso, rightAxisIso, pointRangeIso_hom_ι]
  · exact (Category.comp_id _).symm
  · exact (Category.comp_id _).symm

/-- The two marked points coincide in the actual union. -/
theorem pointedWedge_point_eq (X Y : Under (Δ[0] : SSet.{u})) :
    X.hom ≫ pointedWedgeInl X Y = Y.hom ≫ pointedWedgeInr X Y :=
  (pointedWedge_isPushout X Y).w

/-- The actual axes union pointed at the common image of the markings. -/
@[expose]
def pointedWedge (X Y : Under (Δ[0] : SSet.{u})) : Under (Δ[0] : SSet.{u}) :=
  Under.mk (X.hom ≫ pointedWedgeInl X Y)

def pointedWedgeLeft (X Y : Under (Δ[0] : SSet.{u})) : X ⟶ pointedWedge X Y :=
  Under.homMk (pointedWedgeInl X Y) rfl

def pointedWedgeRight (X Y : Under (Δ[0] : SSet.{u})) : Y ⟶ pointedWedge X Y :=
  Under.homMk (pointedWedgeInr X Y) (pointedWedge_point_eq X Y).symm

/-- The two pointed summands indexed in the same way as the Shared coproduct. -/
abbrev pointedWedgeFamily (X Y : Under (Δ[0] : SSet.{u})) : ULift.{u} Bool → Under (Δ[0] : SSet.{u})
  | ⟨false⟩ => X
  | ⟨true⟩ => Y

private def pointedWedgeCofan (X Y : Under (Δ[0] : SSet.{u})) : Cofan (pointedWedgeFamily X Y) :=
  Cofan.mk (pointedWedge X Y) fun
    | ⟨false⟩ => pointedWedgeLeft X Y
    | ⟨true⟩ => pointedWedgeRight X Y

private def pointedWedgeCofanIsColimit (X Y : Under (Δ[0] : SSet.{u})) :
    IsColimit (pointedWedgeCofan X Y) := by
  let h := pointedWedge_isPushout X Y
  let desc (s : Cofan (pointedWedgeFamily X Y)) : pointedWedge X Y ⟶ s.pt :=
    Under.homMk
      (h.desc (s.inj ⟨false⟩).right (s.inj ⟨true⟩).right
        ((Under.w (s.inj ⟨false⟩)).trans (Under.w (s.inj ⟨true⟩)).symm))
      (by
        change (X.hom ≫ pointedWedgeInl X Y) ≫ _ = _
        rw [Category.assoc, h.inl_desc]
        exact Under.w (s.inj ⟨false⟩))
  refine Cofan.IsColimit.mk _ desc ?_ ?_
  · intro s i
    induction i using ULift.rec with
    | up b =>
      cases b
      · ext : 1
        exact h.inl_desc _ _ _
      · ext : 1
        exact h.inr_desc _ _ _
  · intro s m hm
    ext : 1
    apply h.hom_ext
    · exact (congrArg (fun b ↦ b.right) (hm ⟨false⟩)).trans (h.inl_desc _ _ _).symm
    · exact (congrArg (fun b ↦ b.right) (hm ⟨true⟩)).trans (h.inr_desc _ _ _).symm

/-- The literal union of axes identifies with the existing pointed coproduct. -/
def pointedWedgeIsoCoproduct (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedge X Y ≅ (underPointCofan (pointedWedgeFamily X Y)).pt :=
  (pointedWedgeCofanIsColimit X Y).coconePointUniqueUpToIso
    (underPointCofanIsColimit (pointedWedgeFamily X Y))

theorem pointedWedgeLeft_isoCoproduct (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeLeft X Y ≫ (pointedWedgeIsoCoproduct X Y).hom =
      (underPointCofan (pointedWedgeFamily X Y)).inj ⟨false⟩ :=
  (pointedWedgeCofanIsColimit X Y).comp_coconePointUniqueUpToIso_hom
    (underPointCofanIsColimit (pointedWedgeFamily X Y)) ⟨⟨false⟩⟩

theorem pointedWedgeRight_isoCoproduct (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeRight X Y ≫ (pointedWedgeIsoCoproduct X Y).hom =
      (underPointCofan (pointedWedgeFamily X Y)).inj ⟨true⟩ :=
  (pointedWedgeCofanIsColimit X Y).comp_coconePointUniqueUpToIso_hom
    (underPointCofanIsColimit (pointedWedgeFamily X Y)) ⟨⟨true⟩⟩

/-- The actual smash quotient, pointed by the inclusion of the collapse point. -/
@[expose]
def pointedSmash (X Y : Under (Δ[0] : SSet.{u})) : Under (Δ[0] : SSet.{u}) :=
  Under.mk (pushout.inr (pointedWedgeSubcomplex X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _))

/-- The map from the cartesian product to the actual smash quotient. -/
@[expose]
def pointedSmashQuot (X Y : Under (Δ[0] : SSet.{u})) : X.right ⊗ Y.right ⟶ (pointedSmash X Y).right :=
  pushout.inl (pointedWedgeSubcomplex X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _)

/-- The original square in (3.8.8.2). -/
theorem pointedSmash_isPushout (X Y : Under (Δ[0] : SSet.{u})) :
    IsPushout (pointedWedgeSubcomplex X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _)
      (pointedSmashQuot X Y) (pointedSmash X Y).hom :=
  IsPushout.of_hasPushout _ _

theorem pointedSmashInl_collapse (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ pointedSmashQuot X Y =
      SSet.stdSimplex.isTerminalObj₀.from X.right ≫ (pointedSmash X Y).hom :=
  (congrArg (pointedWedgeInl X Y ≫ ·) (pointedSmash_isPushout X Y).w).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (pointedSmash X Y).hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

theorem pointedSmashInr_collapse (X Y : Under (Δ[0] : SSet.{u})) :
    pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ pointedSmashQuot X Y =
      SSet.stdSimplex.isTerminalObj₀.from Y.right ≫ (pointedSmash X Y).hom :=
  (congrArg (pointedWedgeInr X Y ≫ ·) (pointedSmash_isPushout X Y).w).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (pointedSmash X Y).hom) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- Pointed maps out of the smash quotient are maps out of the product that
send the two full axes to the target marking. -/
def pointedSmashHomEquiv (X Y Z : Under (Δ[0] : SSet.{u})) :
    (pointedSmash X Y ⟶ Z) ≃
      {f : X.right ⊗ Y.right ⟶ Z.right //
        pointedWedgeInl X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ f =
          SSet.stdSimplex.isTerminalObj₀.from X.right ≫ Z.hom ∧
        pointedWedgeInr X Y ≫ (pointedWedgeSubcomplex X Y).ι ≫ f =
          SSet.stdSimplex.isTerminalObj₀.from Y.right ≫ Z.hom} where
  toFun g := ⟨pointedSmashQuot X Y ≫ g.right, by
    constructor
    · simpa only [Category.assoc, Under.w g] using
        congrArg (· ≫ g.right) (pointedSmashInl_collapse X Y)
    · simpa only [Category.assoc, Under.w g] using
        congrArg (· ≫ g.right) (pointedSmashInr_collapse X Y)⟩
  invFun f := by
    have h : (pointedWedgeSubcomplex X Y).ι ≫ f.val =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ Z.hom := by
      apply (pointedWedge_isPushout X Y).hom_ext
      · exact f.prop.1.trans (by rw [← Category.assoc]; congr 1)
      · exact f.prop.2.trans (by rw [← Category.assoc]; congr 1)
    exact Under.homMk (pushout.desc f.val Z.hom h) (pushout.inr_desc _ _ _)
  left_inv g := by
    ext : 1
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact (pushout.inr_desc _ _ _).trans (Under.w g).symm
  right_inv f := Subtype.ext (pushout.inl_desc _ _ _)

theorem pointedSmashHomEquiv_apply_val (X Y Z : Under (Δ[0] : SSet.{u}))
    (g : pointedSmash X Y ⟶ Z) :
    ((pointedSmashHomEquiv X Y Z) g).val = pointedSmashQuot X Y ≫ g.right := by
  unfold pointedSmashHomEquiv
  rfl

end

end LeanFormalizations.Quasicategories
