module

public import LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# Prescribed extensions in ordinary simplicial diagram spaces

When a restriction sees every vertex of the larger shape, any family
restricting into the equivalence core is already in the core. This
identifies the prescribed extensions with the actual pullback of
restriction between internal homs for arbitrary parameter spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe v

namespace LeanFormalizations.Quasicategories

noncomputable section

section Conservative

variable {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
  [(mapHomotopyCategory f).ReflectsIsomorphisms]

private theorem detect {n : SimplexCategoryᵒᵖ} (a : X.obj n)
    (h : f.app n a ∈ (equivalenceCore Y).obj n) :
    a ∈ (equivalenceCore X).obj n := by
  intro θ
  let e := Edge.mk' (X.map θ.op a)
  have he : (e.map f).edge ∈ (equivalenceCore Y).obj (op ⦋1⦌) := by
    change f.app _ (X.map θ.op a) ∈ _
    rw [NatTrans.naturality_apply]
    exact (equivalenceCore Y).map θ.op h
  have : IsIso ((mapHomotopyCategory f).map (HomotopyCategory.homMk e)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact (edge_mem_equivalenceCore_iff_isIso_homMk _).mp he
  have hi := isIso_of_reflects_iso (HomotopyCategory.homMk e) (mapHomotopyCategory f)
  exact edge_mem_equivalenceCore_iff.mp ((edge_mem_equivalenceCore_iff_isIso_homMk e).mpr hi)

/-- A map reflecting isomorphisms on homotopy categories pulls back
the whole equivalence core, without a fibration assumption. -/
theorem isPullback_core_of_reflectsIsomorphisms :
    IsPullback (equivalenceCore X).ι (equivalenceCoreMap f) f (equivalenceCore Y).ι := by
  let d (s : PullbackCone f (equivalenceCore Y).ι) :
      s.pt ⟶ (equivalenceCore X : SSet) := Subcomplex.lift s.fst (by
    rintro n _ ⟨a, rfl⟩
    apply detect f
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) a
    change f.app n (s.fst.app n a) = (s.snd.app n a).val at h
    rw [h]
    exact (s.snd.app n a).property)
  have hd (s : PullbackCone f (equivalenceCore Y).ι) :
      d s ≫ (equivalenceCore X).ι = s.fst := Subcomplex.lift_ι _ _
  have e := (equivalenceCoreMap_ι f).symm
  refine IsPullback.of_isLimit' ⟨e⟩ (PullbackCone.IsLimit.mk e d hd ?_ ?_)
  · intro s
    rw [← cancel_mono (equivalenceCore Y).ι, Category.assoc, equivalenceCoreMap_ι,
      ← Category.assoc, hd, s.condition]
  · intro s m h _
    exact (cancel_mono (equivalenceCore X).ι).mp (h.trans (hd s).symm)

end Conservative

namespace PrescribedTriangle

variable {A B Q T : SSet.{v}} (i : A ⟶ B)
    (b : T ⟶ extensionCore A Q) [Q.Quasicategory]

/-- Forget the core condition on a family of diagrams. -/
abbrev underlying (B Q : SSet.{v}) := (equivalenceCore ((ihom B).obj Q)).ι

/-- No new vertex means that a prescribed family in the core already
forces every extension to be in the core in every parameter degree. -/
theorem core_square (hi : Function.Surjective (i.app (op ⦋0⦌))) (Q : SSet.{v})
    [Q.Quasicategory] :
    IsPullback (underlying B Q) (extensionCoreRestriction i Q)
      ((pre i).app Q) (underlying A Q) := by
  let := PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_pre_of_surjective_vertices
    (X := Q) i hi
  exact isPullback_core_of_reflectsIsomorphisms _

theorem prescribed_square (hi : Function.Surjective (i.app (op ⦋0⦌))) :
    IsPullback (pullback.fst (extensionCoreRestriction i Q) b ≫ underlying B Q)
      (pullback.snd (extensionCoreRestriction i Q) b)
      ((pre i).app Q) (b ≫ underlying A Q) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (core_square i hi Q)

/-- The comparison preserves both the underlying diagram and its prescribed parameter. -/
def ordinaryIso (hi : Function.Surjective (i.app (op ⦋0⦌))) :
    prescribedExtensions i b ≅ pullback ((pre i).app Q) (b ≫ underlying A Q) :=
  (prescribed_square i b hi).isoPullback

variable (hi : Function.Surjective (i.app (op ⦋0⦌)))

@[reassoc] theorem ordinaryIso_fst :
    (ordinaryIso i b hi).hom ≫ pullback.fst _ _ =
      pullback.fst (extensionCoreRestriction i Q) b ≫ underlying B Q :=
  (prescribed_square i b hi).isoPullback_hom_fst

@[reassoc] theorem ordinaryIso_snd :
    (ordinaryIso i b hi).hom ≫ pullback.snd _ _ =
      pullback.snd (extensionCoreRestriction i Q) b :=
  (prescribed_square i b hi).isoPullback_hom_snd

/-- In particular the space of possible common faces is the ordinary
restriction fiber at the specified boundary point. -/
theorem triangle_square {x y z : Q _⦋0⦌}
    (e : Q.Edge x y) (d : Q.Edge y z) (c : Q.Edge x z) :
    IsPullback (forget e d c ≫ underlying Δ[2] Q)
      (stdSimplex.isTerminalObj₀.from (space e d c)) ((pre (boundary 2).ι).app Q)
      (yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (rim e d c))) := by
  let := PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_boundary_pre (X := Q) 1
  have h := (isPullback_forget e d c).paste_horiz
    (isPullback_core_of_reflectsIsomorphisms ((pre (boundary 2).ι).app Q))
  rw [point_ι] at h
  exact h

end PrescribedTriangle

end

end LeanFormalizations.Quasicategories
