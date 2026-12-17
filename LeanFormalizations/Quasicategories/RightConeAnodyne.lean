module

public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison

import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.OvercategoryRelativeLeftFibration
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Anodyne maps of simplicial right cones

For a right fibration, the induced map on overcategories of a vertex and its
image lifts against every simplicial monomorphism. Under the join adjunction,
a boundary lift is a last outer horn lift. The zero-dimensional boundary uses
the target vertex of the walking edge. This is the appended-point argument
checked by Yonoha in the [Hub #1938 handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1938#issuecomment-7768832507).

Joining a monomorphism with a point on the right is therefore right anodyne.
A Kan-anodyne vertex also makes the base inclusion into the right cone left
anodyne. These give the lifting-property versions of the cone comparisons in
[Jardine, *Simplicial approximation*, Lemmas 6.3–6.4](https://www2.math.ethz.ch/EMIS/journals/TAC/volumes/12/2/12-02.pdf#page=27).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem rightAnodyneExtensions_joinBoundary_point (n : ℕ) :
    rightAnodyneExtensions (simplicialJoinBifunctor.map
      ((boundary.{u} n).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  let P := (Δ[0] : SSet.{u})
  cases n with
  | zero =>
    let A := (∂Δ[0] : SSet.{u})
    have hA : IsInitial A := by
      change IsInitial (∂Δ[0] : SSet.{u})
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    let e := simplicialJoinBifunctor.mapIso ((hA.uniqueUpToIso initialIsInitial).prod (Iso.refl P))
    have he : simplicialJoinInr A P ≫ e.hom = simplicialJoinInr (⊥_ SSet.{u}) P := by
      change simplicialJoinInr A P ≫
        simplicialJoinBifunctor.map ((hA.uniqueUpToIso initialIsInitial).hom ×ₘ 𝟙 P) = _
      rw [simplicialJoinInr_naturality, Category.id_comp]
    let : IsIso (simplicialJoinInr A P ≫ e.hom) :=
      he.symm ▸ isIso_simplicialJoinInr_initial P
    let : IsIso (simplicialJoinInr A P) := IsIso.of_isIso_comp_right _ e.hom
    let j := simplicialJoinBifunctor.map ((boundary.{u} 0).ι ×ₘ 𝟙 P)
    have w : simplicialJoinInr A P ≫ j = simplicialJoinInr P P := by
      dsimp only [j]
      rw [simplicialJoinInr_naturality, Category.id_comp]
    exact (rightFibrations.llp.arrow_mk_iso_iff
      (Arrow.isoMk' (simplicialJoinInr P P) j (asIso (simplicialJoinInr A P)) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact w))).1
      (rightAnodyneExtensions_simplicialJoinInr_point P)
  | succ n =>
    let j := simplicialJoinBifunctor.map ((boundary.{u} (n + 1)).ι ×ₘ 𝟙 P)
    let h := (horn.{u} (n + 2) (Fin.last (n + 2))).ι
    have hh : rightAnodyneExtensions h := by
      intro X Y q hq
      exact hq h (rightHornInclusions.intro _ Fin.last_pos)
    exact (rightFibrations.llp.arrow_mk_iso_iff
      (Arrow.isoMk' j h (suffixPointJoinBoundaryIso n) (simplicialJoinStdIso (n + 1) 0)
        (suffixPointJoinBoundaryIso_hom_ι n))).2 hh

/-- Postcomposition on point overcategories induced by a right fibration
lifts against all simplicial monomorphisms. -/
theorem rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : rightFibrations p) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsPostcomp x p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let P := (Δ[0] : SSet.{u})
  let i := (boundary.{u} n).ι
  let L := simplicialJoinUnderRight P
  let φ : Under.mk x ⟶ Under.mk (x ≫ p) := Under.homMk p rfl
  change HasLiftingProperty i ((leftJoinExtensionsArrow P ⋙ Arrow.leftFunc).map φ)
  apply ((simplicialJoinUnderRightAdjunction P).hasLiftingProperty_iff i φ).mp
  refine ⟨fun {a b} sq ↦ ?_⟩
  have joinSq : CommSq a.right (L.map i).right p b.right := ⟨congrArg Under.Hom.right sq.w⟩
  obtain ⟨lift⟩ :=
    ((rightAnodyneExtensions_joinBoundary_point n) p hp).sq_hasLift joinSq |>.exists_lift
  have hx : (L.obj (Δ[n] : SSet.{u})).hom ≫ lift.l = x := calc
    _ = ((L.obj (∂Δ[n] : SSet.{u})).hom ≫ (L.map i).right) ≫ lift.l :=
      congrArg (fun k ↦ k ≫ lift.l) (Under.w (L.map i)).symm
    _ = (L.obj (∂Δ[n] : SSet.{u})).hom ≫ ((L.map i).right ≫ lift.l) :=
      Category.assoc _ _ _
    _ = (L.obj (∂Δ[n] : SSet.{u})).hom ≫ a.right :=
      congrArg (fun k ↦ (L.obj (∂Δ[n] : SSet.{u})).hom ≫ k) lift.fac_left
    _ = x := Under.w a
  exact CommSq.HasLift.mk' ⟨Under.homMk lift.l hx,
    Under.UnderMorphism.ext lift.fac_left, Under.UnderMorphism.ext lift.fac_right⟩

/-- Joining a monomorphism with the right cone point gives a right-anodyne map. -/
theorem rightAnodyneExtensions_simplicialJoin_map_point {A B : SSet.{u}}
    (f : A ⟶ B) [Mono f] :
    rightAnodyneExtensions (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  intro X Y q hq
  refine ⟨fun {a b} sq ↦ ?_⟩
  let P := (Δ[0] : SSet.{u})
  let L := simplicialJoinUnderRight P
  let x : P ⟶ X := simplicialJoinInr A P ≫ a
  let φ : Under.mk x ⟶ Under.mk (x ≫ q) := Under.homMk q rfl
  let a' : L.obj A ⟶ Under.mk x := Under.homMk a rfl
  have hb : (L.obj B).hom ≫ b = x ≫ q := calc
    _ = ((L.obj A).hom ≫ (L.map f).right) ≫ b :=
      congrArg (· ≫ b) (Under.w (L.map f)).symm
    _ = x ≫ q := by
      change (simplicialJoinInr A P ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 P)) ≫ b =
        (simplicialJoinInr A P ≫ a) ≫ q
      rw [Category.assoc, Category.assoc, sq.w]
  let b' : L.obj B ⟶ Under.mk (x ≫ q) := Under.homMk b hb
  have sq' : CommSq a' (L.map f) φ b' := ⟨Under.UnderMorphism.ext sq.w⟩
  have h : HasLiftingProperty (L.map f) φ :=
    ((simplicialJoinUnderRightAdjunction P).hasLiftingProperty_iff f φ).mpr
      (rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hq x f
        (show (monomorphisms SSet.{u}) f from inferInstance))
  obtain ⟨lift⟩ := (h.sq_hasLift sq').exists_lift
  exact CommSq.HasLift.mk' ⟨lift.l.right, congrArg Under.Hom.right lift.fac_left,
    congrArg Under.Hom.right lift.fac_right⟩

/-- If a vertex is Kan anodyne, the inclusion of its simplicial set into
the right cone is left anodyne. -/
theorem leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex {K : SSet.{u}}
    (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : SSet.anodyneExtensions b) :
    leftAnodyneExtensions (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
  let P := (Δ[0] : SSet.{u})
  let E := (⊥_ SSet.{u})
  let k : E ⟶ P := initial.to P
  let : Mono k := by
    let i := (⊥ : P.Subcomplex).ι
    let e := initialIsInitial.uniqueUpToIso (Subcomplex.isInitialBot (X := P))
    have hk : k = e.hom ≫ i := initialIsInitial.hom_ext _ _
    rw [hk]
    infer_instance
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) b k
  have hv : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_of_isPushout_join_of_anodyne b hb k
      sq.isPushout.flip sq.inr_ι sq.inl_ι
  let f := simplicialJoinBifunctor.map (𝟙 P ×ₘ k)
  let : IsIso (simplicialJoinInl P E) := isIso_simplicialJoinInl_initial P
  have hP : simplicialJoinInl P E ≫ f = simplicialJoinInl P P :=
    (simplicialJoinInl_naturality (𝟙 P) k).trans (Category.id_comp _)
  have hf : leftAnodyneExtensions f :=
    (leftFibrations.llp.arrow_mk_iso_iff
      (Arrow.isoMk' (simplicialJoinInl P P) f (asIso (simplicialJoinInl P E)) (Iso.refl _)
        (by simpa only [asIso_hom, Iso.refl_hom, Category.comp_id] using hP))).1
      (leftAnodyneExtensions_simplicialJoinInl_point P)
  have hi : leftAnodyneExtensions sq.inl :=
    leftFibrations.llp.of_isPushout sq.isPushout hf
  let : IsIso (simplicialJoinInl K E) := isIso_simplicialJoinInl_initial K
  have h : leftAnodyneExtensions ((simplicialJoinInl K E ≫ sq.inl) ≫ sq.ι) :=
    leftFibrations.llp.comp_mem _ _
      (leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) hi) hv
  have he : (simplicialJoinInl K E ≫ sq.inl) ≫ sq.ι = simplicialJoinInl K P := by
    rw [Category.assoc, sq.inl_ι]
    exact (simplicialJoinInl_naturality (𝟙 K) k).trans (Category.id_comp _)
  exact he ▸ h

/-- The map of right cones induced by a monomorphism is Kan anodyne. -/
theorem anodyneExtensions_simplicialJoin_map_point {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    SSet.anodyneExtensions (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
  rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_simplicialJoin_map_point f)

/-- The base inclusion into a right cone on a simplicial set with a
Kan-anodyne vertex is Kan anodyne. -/
theorem anodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex {K : SSet.{u}}
    (b : (Δ[0] : SSet.{u}) ⟶ K) (hb : SSet.anodyneExtensions b) :
    SSet.anodyneExtensions (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
  leftAnodyneExtensions_le_anodyneExtensions _
    (leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex b hb)

end LeanFormalizations.Quasicategories
