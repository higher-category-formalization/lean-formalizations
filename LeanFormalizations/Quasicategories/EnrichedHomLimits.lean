module

public import LeanFormalizations.Quasicategories.EnrichedHomDiagrams

/-!
# Original Hom cones of limits of simplicial categories

The strict limit step of [HTT A.3.2.27](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=887).
A cone with parameter `T` on the mapping spaces gives a cone with vertex `[1]_T`
on the enriched diagram. Its unique lift has the prescribed endpoints: this
follows from the enriched limit property tested on the point, not a choice of
a particular construction of limits. No fibrancy assumption is needed here.
-/

public section

open CategoryTheory Limits EnrichedCategory SSet

universe u v w

namespace LeanFormalizations.Quasicategories.EnrichedHomDiagrams

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J : Type w} [Category.{v} J] {D : J ⥤ SCat.{u}} (c : Cone D)

/-- Apply all the original projections to an object in the cone vertex. -/
@[expose] def coneLabel (x : c.pt) : Label D where
  obj j := (c.π.app j).obj x
  naturality {_ k} f := congrArg (fun F : c.pt ⟶ D.obj k ↦ F.obj x) (c.w f)

/-- The projection legs are the actual maps on the specified Hom in the cone vertex. -/
@[expose] def homCone (x y : c.pt) : Cone (homDiagram (coneLabel c x) (coneLabel c y)) where
  pt := x ⟶[SSet] y
  π := { app := fun j ↦ (c.π.app j).map x y
         naturality := fun j k f ↦ by
           have h := homMap_comp (F := c.π.app j) (G := D.map f) (H := c.π.app k)
             (c.w f) (a := x) (b := y) rfl rfl ((coneLabel c x).naturality f) ((coneLabel c y).naturality f) rfl rfl
           change 𝟙 (x ⟶[SSet] y) ≫ (c.π.app k).map x y = (c.π.app j).map x y ≫
             homMap (D.map f) ((coneLabel c x).naturality f) ((coneLabel c y).naturality f)
           rw [Category.id_comp]
           have leg (q : J) : homMap (c.π.app q) (a := x) (b := y) rfl rfl = (c.π.app q).map x y := Category.comp_id _
           rw [leg j, leg k] at h
           exact h.symm }

/-- Limit projections jointly detect equality of objects, including for an empty index. -/
theorem obj_ext (hc : IsLimit c) {a b : c.pt} (e : ∀ j, (c.π.app j).obj a = (c.π.app j).obj b) : a = b := by
  have eq : atObject a = atObject b := hc.hom_ext fun j ↦ (pointFunctorEquiv _).injective (e j)
  exact congrArg (pointFunctorEquiv c.pt) eq

variable {x y : c.pt}

private abbrev HomTest := Cone (homDiagram (coneLabel c x) (coneLabel c y))

private abbrev walkFamily (s : HomTest c (x := x) (y := y)) := assemble s.π

private def walkCone (s : HomTest c (x := x) (y := y)) : Cone D where
  pt := asSCat s.pt
  π := { app := (walkFamily c s).val.app
         naturality := fun j k f ↦ by
           have h := (walkFamily c s).val.naturality f
           change walkingSimplicialArrow.map (𝟙 s.pt) ≫ _ = _ at h
           rw [walkingSimplicialArrow.map_id s.pt] at h
           exact h }

private def walkLift (hc : IsLimit c) (s : HomTest c (x := x) (y := y)) :
    MarkedEnrichedFunctor (A := asSCat s.pt) .source .target x y := by
  let l := hc.lift (walkCone c s)
  have e j := hc.fac (walkCone c s) j
  exact ⟨l, obj_ext c hc (fun j ↦ (congrArg (fun F ↦ F.obj .source) (e j)).trans ((walkFamily c s).property j).1),
    obj_ext c hc (fun j ↦ (congrArg (fun F ↦ F.obj .target) (e j)).trans ((walkFamily c s).property j).2)⟩

private def projectMarked {T : SSet.{u}} (m : MarkedEnrichedFunctor (A := asSCat T) .source .target x y) (j : J) :
    MarkedEnrichedFunctor (A := asSCat T) .source .target ((c.π.app j).obj x) ((c.π.app j).obj y) :=
  post m (c.π.app j) rfl rfl

private theorem read_project {T : SSet.{u}} (m : marked (K := T) x y) (j : J) :
    markedFunctorEquiv T _ _ (projectMarked c m j) = markedFunctorEquiv T x y m ≫ (c.π.app j).map x y := by
  have h := read_post m (c.π.app j) rfl rfl
  rw [show homMap (c.π.app j) (a := x) (b := y) rfl rfl = (c.π.app j).map x y from Category.comp_id _] at h
  exact h

private def stage (s : HomTest c (x := x) (y := y)) (j : J) :
    MarkedEnrichedFunctor (A := asSCat s.pt) .source .target ((c.π.app j).obj x) ((c.π.app j).obj y) :=
  ⟨(walkFamily c s).val.app j, (walkFamily c s).property j⟩

private theorem read_stage (s : HomTest c (x := x) (y := y)) (j : J) :
    markedFunctorEquiv s.pt _ _ (stage c s j) = s.π.app j :=
  NatTrans.congr_app ((familyEquiv _ _ _).apply_symm_apply s.π) j

/-- Any actual limit cone on simplicial categories induces a limit cone on each
specified Hom, with its original maps. The two object labels can coincide. -/
def homIsLimit (hc : IsLimit c) (x y : c.pt) : IsLimit (homCone c x y) where
  lift s := markedFunctorEquiv s.pt x y (walkLift c hc s)
  fac s j := by
    have e : projectMarked c (walkLift c hc s) j = stage c s j := Subtype.ext (hc.fac (walkCone c s) j)
    exact (read_project c _ j).symm.trans ((congrArg (markedFunctorEquiv _ _ _) e).trans (read_stage c s j))
  uniq s m hm := by
    let a := (markedFunctorEquiv s.pt x y).symm m
    have ha : markedFunctorEquiv s.pt x y a = m := Equiv.apply_symm_apply ..
    have he : a.val = (walkLift c hc s).val := by
      apply hc.uniq (walkCone c s) a.val
      intro j
      apply congrArg Subtype.val (show projectMarked c a j = stage c s j from ?_)
      apply (markedFunctorEquiv _ _ _).injective
      rw [read_project, ha, read_stage]; exact hm j
    exact ha.symm.trans (congrArg (markedFunctorEquiv _ _ _) (Subtype.ext he))

end
end LeanFormalizations.Quasicategories.EnrichedHomDiagrams
