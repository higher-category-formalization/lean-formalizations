module

public import LeanFormalizations.CategoryTheory.CoproductSwitch
public import LeanFormalizations.CategoryTheory.CoproductSwitchCoordinates
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.SetTheory.Cardinal.Order

/-!
# A continuous refinement with the selected coproducts as its stages

First assemble coordinate diagrams using the displayed colimit cocones only. Continuity
is checked on Hom sets: a cocone on the earlier sums restricts to a cocone on each
coordinate, and the resulting coordinate descents determine a unique map on the sum at
the limit. No ambient pushouts or general chain colimits are needed.
-/

@[expose] public section
open CategoryTheory Limits
universe w z v u
namespace LeanFormalizations.CoproductSwitch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] {I : Type w} {K : Type z}

section Assembly
variable [Category* K] (F : K ⥤ Discrete I ⥤ C) (c : ∀ k, Cocone (F.obj k)) (hc : ∀ k, IsColimit (c k))

/-- Assemble independent choices of coproducts by their universal property. -/
def assemble : K ⥤ C where
  obj k := (c k).pt
  map {k l} g := (hc k).desc ⟨(c l).pt, F.map g ≫ (c l).ι⟩
  map_id k := by
    apply (hc k).hom_ext; intro i
    rw [(hc k).fac, NatTrans.comp_app, F.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  map_comp {k l m} f g := by
    apply (hc k).hom_ext; intro i
    rw [(hc k).fac, (hc k).fac_assoc, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
      (hc l).fac, NatTrans.comp_app, F.map_comp, NatTrans.comp_app, Category.assoc]
    exact Category.assoc ..

@[reassoc] theorem leg_assemble {k l : K} (f : k ⟶ l) (i : Discrete I) :
    (c k).ι.app i ≫ (assemble F c hc).map f = (F.map f).app i ≫ (c l).ι.app i := (hc k).fac _ i

/-- A whole column maps naturally into the assembled stages. -/
def column (i : Discrete I) : F ⋙ (evaluation _ _).obj i ⟶ assemble F c hc where
  app k := (c k).ι.app i
  naturality _ _ f := (leg_assemble F c hc f i).symm

end Assembly

section Continuous
variable [PartialOrder K] (F : K ⥤ Discrete I ⥤ C) (c : ∀ k, Cocone (F.obj k)) (hc : ∀ k, IsColimit (c k))
    [∀ i : Discrete I, (F ⋙ (evaluation _ _).obj i).IsWellOrderContinuous]

/-- Each coordinate stabilizing (or just continuous) at a limit suffices for that sum.
Only the displayed coproducts are used. -/
instance assembleContinuous : (assemble F c hc).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    let e := Set.principalSegIio m
    let h (i : Discrete I) := (F ⋙ (evaluation _ _).obj i).isColimitOfIsWellOrderContinuous m hm
    let test (s : Cocone (e.monotone.functor ⋙ assemble F c hc)) (i : Discrete I) :
        Cocone (e.monotone.functor ⋙ (F ⋙ (evaluation _ _).obj i)) :=
      ⟨s.pt, Functor.whiskerLeft e.monotone.functor (column F c hc i) ≫ s.ι⟩
    let ends (s : Cocone (e.monotone.functor ⋙ assemble F c hc)) : Cocone (F.obj m) :=
      ⟨s.pt, Discrete.natTrans fun i ↦ (h i).desc (test s i)⟩
    refine ⟨{ desc := fun s ↦ (hc m).desc (ends s), fac := ?_, uniq := ?_ }⟩
    · intro s a
      apply (hc a.val).hom_ext; intro i
      change (c a.val).ι.app i ≫ (assemble F c hc).map (homOfLE a.property.le) ≫ _ = _
      rw [leg_assemble_assoc, (hc m).fac]
      exact (h i).fac (test s i) a
    · intro s d hd
      apply (hc m).hom_ext; intro i
      rw [(hc m).fac]
      apply (h i).hom_ext; intro a
      change _ = _ ≫ (h i).desc (test s i)
      rw [(h i).fac]
      change (F.map (homOfLE a.property.le)).app i ≫ (c m).ι.app i ≫ d = (c a.val).ι.app i ≫ s.ι.app a
      rw [← Category.assoc, ← leg_assemble, Category.assoc]
      exact congrArg ((c a.val).ι.app i ≫ ·) (hd a)

end Continuous
end
end LeanFormalizations.CoproductSwitch
