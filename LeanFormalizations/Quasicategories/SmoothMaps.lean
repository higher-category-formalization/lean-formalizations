module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Smooth maps of simplicial sets

Pullback along a smooth map preserves right anodyne maps in the slice.
This is the first criterion of
[HTT Proposition 4.1.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L378-L418).
-/

open CategoryTheory Limits MorphismProperty

@[expose] public section

universe u

namespace LeanFormalizations.Quasicategories

/-- A simplicial map is smooth if pullback along it preserves right anodyne maps. -/
def smoothMaps : MorphismProperty SSet.{u} := fun _ Y p ↦
  ∀ ⦃A B : Over Y⦄ (i : A ⟶ B), rightAnodyneExtensions i.left →
    rightAnodyneExtensions ((Over.pullback p).map i).left

/-- Every isomorphism of simplicial sets is smooth. -/
theorem smoothMaps_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] : smoothMaps p := by
  intro A B i hi
  let e : Arrow.mk ((Over.pullback p).map i).left ≅ Arrow.mk i.left :=
    Arrow.isoMk (asIso (pullback.fst A.hom p)) (asIso (pullback.fst B.hom p)) (by
      change pullback.fst A.hom p ≫ i.left =
        ((Over.pullback p).map i).left ≫ pullback.fst B.hom p
      exact (pullback.lift_fst (pullback.fst A.hom p ≫ i.left) (pullback.snd A.hom p) _).symm)
  exact (rightFibrations.llp.arrow_mk_iso_iff e).2 hi

/-- The composite of smooth maps is smooth. -/
theorem smoothMaps_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : smoothMaps f) (hg : smoothMaps g) : smoothMaps (f ≫ g) := by
  intro A B i hi
  let comparison := Over.pullbackComp f g
  let e : Arrow.mk ((Over.pullback (f ≫ g)).map i).left ≅
      Arrow.mk ((Over.pullback f).map ((Over.pullback g).map i)).left :=
    Arrow.isoMk ((Over.forget X).mapIso (comparison.app A))
      ((Over.forget X).mapIso (comparison.app B)) (by
        exact (congrArg Over.Hom.left (comparison.hom.naturality i)).symm)
  exact (rightFibrations.llp.arrow_mk_iso_iff e).2
    (hf ((Over.pullback g).map i) (hg i hi))

instance : smoothMaps.{u}.IsMultiplicative where
  id_mem X := smoothMaps_of_isIso (𝟙 X)
  comp_mem f g hf hg := smoothMaps_comp f g hf hg

/-- Pulling back a smooth map along any simplicial map gives a smooth map. -/
theorem smoothMaps_of_isPullback {X Y X' Y' : SSet.{u}} {a : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback a p' p g) (hp : smoothMaps p) :
    smoothMaps p' := by
  intro A B i hi
  let sqA := (IsPullback.of_hasPullback A.hom p').paste_vert sq.flip
  let sqB := (IsPullback.of_hasPullback B.hom p').paste_vert sq.flip
  let e : Arrow.mk ((Over.pullback p').map i).left ≅
      Arrow.mk ((Over.pullback p).map ((Over.map g).map i)).left :=
    Arrow.isoMk sqA.isoPullback sqB.isoPullback (by
      change sqA.isoPullback.hom ≫ ((Over.pullback p).map ((Over.map g).map i)).left =
        ((Over.pullback p').map i).left ≫ sqB.isoPullback.hom
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst,
          Over.map_map_left, Over.map_obj_hom, IsPullback.isoPullback_hom_fst,
          IsPullback.isoPullback_hom_fst_assoc]
      · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd,
          Over.map_obj_hom, IsPullback.isoPullback_hom_snd, pullback.lift_snd_assoc])
  exact (rightFibrations.llp.arrow_mk_iso_iff e).2 (hp ((Over.map g).map i) hi)

instance : smoothMaps.{u}.IsStableUnderBaseChange where
  of_isPullback := smoothMaps_of_isPullback

end LeanFormalizations.Quasicategories
