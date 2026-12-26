module

public import LeanFormalizations.Quasicategories.RightFibrationComponentQuotient
public import LeanFormalizations.Quasicategories.RightFibrationPullbackFunctor
public import Mathlib.CategoryTheory.Localization.Predicate
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.VertexFiberMapCriterion

/-!
# The ordinary localization of right fibrations

Over an arbitrary simplicial base, the strict triangles inducing homotopy equivalences
on all vertex fibers are exactly the arrows inverted by the projection to components.
This compares (a) and (b) of [HTT 2.2.3.6](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L535-L547).

The projection exhibits the ordinary localization at these triangles. The key descent
step replaces the interval cylinder by a right fibration before applying an arbitrary
functor out of the category of right fibrations. Pullback acts on the localized
categories by the component functor of the given enriched pullback.

This supplies an ordinary comparison for Cisinski 4.1.16 and 4.4.8. The comparison
with contravariant model weak equivalences and the derived adjunctions remain open.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial MonoidalClosed

universe u v w

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

variable {S : SSet.{u}}

private theorem component_eq_of_unitPoints_with_same_image {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {x y : 𝟙_ SSet.{u} ⟶ X} (h : x ≫ p = y ≫ p) :
    π₀.mk (X.unitHomEquiv x) = π₀.mk (X.unitHomEquiv y) := by
  obtain ⟨H, hx, hy, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hp h rfl
  let γ := (λ_ coherentIso.{u}).inv ≫ H
  have endpoint (z : coherentIso.{u} _⦋0⦌) :
      γ.app _ z = ((lift (𝟙 (𝟙_ SSet.{u})) (SSet.const z) ≫ H).app _ PUnit.unit) := by
    change H.app _ (PUnit.unit, z) =
      H.app _ (PUnit.unit, (SSet.const (X := 𝟙_ SSet.{u}) z).app _ PUnit.unit)
    simp [SSet.const]
  have hx' : γ.app _ coherentIso.x₀ = X.unitHomEquiv x := by
    rw [endpoint, hx]
    rfl
  have hy' : γ.app _ coherentIso.x₁ = X.unitHomEquiv y := by
    rw [endpoint, hy]
    rfl
  rw [← hx', ← hy']
  exact π₀.sound (coherentIso.hom.map γ)

private theorem precomposition_point {A B C : RightFibrationCategory S}
    (i : A ⟶ B) (g : B ⟶ C) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet i C = eHomEquiv SSet (i ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]

private theorem isIso_projection_map_of_rightAnodyne {A B : RightFibrationCategory S}
    (i : A ⟶ B) (hi : rightAnodyneExtensions i.hom.left) :
    IsIso ((projection _).map i) := by
  let sq : CommSq (𝟙 A.obj.left) i.hom.left A.obj.hom B.obj.hom :=
    ⟨(Category.id_comp _).trans i.hom.w.symm⟩
  obtain ⟨l⟩ := ((hi A.obj.hom A.property).sq_hasLift sq).exists_lift
  let r : B ⟶ A := ⟨Over.homMk l.l l.fac_right⟩
  have hir : i ≫ r = 𝟙 A := InducedCategory.hom_ext (Over.OverMorphism.ext l.fac_left)
  let P := projection (RightFibrationCategory S)
  -- The two endomorphisms of B agree after restriction to A. A coherent
  -- path between them in the strict restriction fiber gives the second identity.
  have hrlp : (monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet i B) := by
    let q := Functor.PullbackObjObj.ofHasPullback internalHom i.hom.left B.obj.hom
    obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction i.hom.left B.obj.hom B.obj.hom q
    rw [whiskerRight]
    change (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction i.hom.left B.obj.hom B.obj.hom ≫
        eqToHom (congrArg (sectionSpace B.obj.hom) i.hom.w))
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback h
        (rlp_monomorphisms_internalHomComparison_of_rightAnodyne hi B.property q))
      (rlp_of_isIso _ _)
  change IsIso (P.map i)
  refine ⟨⟨P.map r, ?_, ?_⟩⟩
  · rw [← P.map_comp, hir, P.map_id]
  · rw [← P.map_comp, ← P.map_id]
    change π₀.mk ((B ⟶[SSet] B).unitHomEquiv (eHomEquiv SSet (r ≫ i))) =
      π₀.mk ((B ⟶[SSet] B).unitHomEquiv (eHomEquiv SSet (𝟙 B)))
    apply component_eq_of_unitPoints_with_same_image hrlp
    rw [precomposition_point, precomposition_point, ← Category.assoc, hir, Category.id_comp,
      Category.comp_id]

private theorem isIso_vertexPullback_map_iff {A B : RightFibrationCategory S}
    (f : A ⟶ B) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback v).map f.hom).left) ↔
      HasSimplicialHomotopyInverse (vertexFiberMap A.obj.hom B.obj.hom f.hom.left f.hom.w v) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback A.obj.hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations A.obj.hom A.property v
  let : (pullback B.obj.hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations B.obj.hom B.property v
  exact isIso_toKanHomotopyCategory_map_iff_of_kan
    (vertexFiberMap A.obj.hom B.obj.hom f.hom.left f.hom.w v)

private theorem pointwiseEquivalences_of_comp_right {A B C : RightFibrationCategory S}
    (i : A ⟶ B) (p : B ⟶ C) (hp : pointwiseEquivalences S p)
    (hi : pointwiseEquivalences S (i ≫ p)) : pointwiseEquivalences S i := by
  intro v
  let F := Over.pullback v ⋙ Over.forget (Δ[0] : SSet.{u}) ⋙ toKanHomotopyCategory
  have : IsIso (F.map p.hom) := (isIso_vertexPullback_map_iff p v).2 (hp v)
  have : IsIso (F.map i.hom ≫ F.map p.hom) := by
    rw [← F.map_comp]
    exact (isIso_vertexPullback_map_iff (i ≫ p) v).2 (hi v)
  exact (isIso_vertexPullback_map_iff i v).1
    (IsIso.of_isIso_comp_right (F.map i.hom) (F.map p.hom))

private theorem isIso_projection_map_of_mono_of_pointwiseEquivalences
    {A B : RightFibrationCategory S} (i : A ⟶ B) [Mono i.hom.left]
    (hi : pointwiseEquivalences S i) : IsIso ((projection _).map i) :=
  isIso_projection_map_of_rightAnodyne i
    (rightAnodyne_of_mono_of_rightFibrations_of_vertexFibers i.hom A.property B.property
      (fun v ↦ (isIso_vertexPullback_map_iff i v).2 (hi v)))

/-- A strict triangle of right fibrations that is a homotopy equivalence on every
vertex fiber becomes invertible in the component category. -/
theorem isIso_projection_map_of_pointwiseEquivalences {A B : RightFibrationCategory S}
    (f : A ⟶ B) (hf : pointwiseEquivalences S f) : IsIso ((projection _).map f) := by
  -- Both the first factor and a section of the second factor are monic.
  -- On vertex fibers we can cancel the trivial fibration in both composites.
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f.hom.left
  have hd : rightFibrations d.p := antitone_rlp
    (show rightHornInclusions.{u} ≤ monomorphisms SSet.{u} from fun _ _ _ h ↦
      by cases h; exact monomorphisms.infer_property _) _ d.hp
  let M : RightFibrationCategory S :=
    ⟨Over.mk (d.p ≫ B.obj.hom), rightFibrations.comp_mem _ _ hd B.property⟩
  let i : A ⟶ M := ⟨Over.homMk d.i (by
    change d.i ≫ d.p ≫ B.obj.hom = A.obj.hom
    rw [← Category.assoc, d.fac, f.hom.w])⟩
  let p : M ⟶ B := ⟨Over.homMk d.p rfl⟩
  have fac : i ≫ p = f := InducedCategory.hom_ext (Over.OverMorphism.ext d.fac)
  have hp : pointwiseEquivalences S p := fun v ↦
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{u}).rlp.of_isPullback
        (isPullback_vertexFiberMap M.obj.hom B.obj.hom p.hom.left p.hom.w v) d.hp)
  have hi := pointwiseEquivalences_of_comp_right i p hp (fac.symm ▸ hf)
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms d.hp
  let r : B ⟶ M := ⟨Over.homMk s (by
    change s ≫ d.p ≫ B.obj.hom = B.obj.hom
    rw [← Category.assoc, hs, Category.id_comp])⟩
  have hrp : r ≫ p = 𝟙 B := InducedCategory.hom_ext (Over.OverMorphism.ext hs)
  have hr : pointwiseEquivalences S r := by
    apply pointwiseEquivalences_of_comp_right r p hp
    rw [hrp]
    intro v
    let F := Over.pullback v ⋙ Over.forget (Δ[0] : SSet.{u}) ⋙ toKanHomotopyCategory
    exact (isIso_vertexPullback_map_iff (𝟙 B) v).1 (Functor.map_isIso F (𝟙 B.obj))
  let P := projection (RightFibrationCategory S)
  let : Mono i.hom.left := d.hi
  let : Mono r.hom.left := mono_of_mono_fac hs
  have : IsIso (P.map i) := isIso_projection_map_of_mono_of_pointwiseEquivalences i hi
  have : IsIso (P.map r) := isIso_projection_map_of_mono_of_pointwiseEquivalences r hr
  have : IsIso (P.map r ≫ P.map p) := by
    rw [← P.map_comp, hrp]
    infer_instance
  have : IsIso (P.map p) := IsIso.of_isIso_comp_left (P.map r) (P.map p)
  change IsIso (P.map f)
  rw [← fac, P.map_comp]
  infer_instance

/-- Base change on components sends the class of a strict triangle to the class of its pullback. -/
theorem pullbackComponents_map_projection {T : SSet.{u}} {A B : RightFibrationCategory S}
    (f : A ⟶ B) (t : T ⟶ S) :
    (componentFunctor (pullbackFunctor t)).map ((projection _).map f) =
      (projection _).map ((pullbackOrdinary t).map f) := by
  change (componentFunctor (pullbackFunctor t)).map
      (homMk (SimplicialCategory.homEquiv' A B f)) =
    homMk (SimplicialCategory.homEquiv' _ _ ((pullbackOrdinary t).map f))
  rw [componentFunctor_map_homMk]
  apply congrArg homMk
  exact congrArg (fun p ↦ p.app (op ⦋0⦌) PUnit.unit) (pullbackFunctor_point f t)

/-- A triangle invertible on components induces a simplicial homotopy equivalence on each
strict vertex fiber. -/
theorem pointwiseEquivalences_of_isIso_projection_map
    {A B : RightFibrationCategory S} (f : A ⟶ B)
    (hf : IsIso ((projection _).map f)) : pointwiseEquivalences S f := by
  intro v
  let g := (pullbackOrdinary v).map f
  have hg := (componentFunctor (pullbackFunctor v)).map_isIso ((projection _).map f)
  rw [pullbackComponents_map_projection f v] at hg
  obtain ⟨r, ⟨H, _⟩, ⟨K, _⟩⟩ := (isIso_projection_map_iff g).1 hg
  change HasSimplicialHomotopyInverse g.hom.left
  exact ⟨r.hom.left, ⟨H⟩, ⟨K⟩⟩

/-- The projection detects exactly the strict vertex-fiber equivalences. -/
theorem pointwiseEquivalences_iff_isIso_projection_map {A B : RightFibrationCategory S}
    (f : A ⟶ B) : pointwiseEquivalences S f ↔ IsIso ((projection _).map f) :=
  ⟨isIso_projection_map_of_pointwiseEquivalences f, pointwiseEquivalences_of_isIso_projection_map f⟩

variable {A B : RightFibrationCategory S}

private theorem pointwise_of_rightAnodyne (i : A ⟶ B)
    (hi : rightAnodyneExtensions i.hom.left) : pointwiseEquivalences S i := by
  intro v
  exact (isIso_vertexPullback_map_iff i v).1
    (kanIso_pullback_of_rightAnodyne_of_rightFibrations i.hom A.property B.property hi v)

/-- Every functor inverting strict fiber equivalences identifies homotopic triangles.
Factor the cylinder projection so that its middle object is itself a right fibration.
Only the terminal inclusion into the original cylinder needs to be right anodyne. -/
theorem map_eq_of_homotopicOver {D : Type v} [Category.{w} D]
    (F : RightFibrationCategory S ⥤ D) (hF : (pointwiseEquivalences S).IsInvertedBy F)
    {f g : A ⟶ B} (h : SectionEnrichedSlice.HomotopicOver f.hom g.hom) :
    F.map f = F.map g := by
  obtain ⟨H, hS⟩ := h
  let d := factorizationData rightAnodyneExtensions rightFibrations (fst A.obj.left Δ[1])
  let M : RightFibrationCategory S :=
    ⟨Over.mk (d.p ≫ A.obj.hom), rightFibrations.comp_mem _ _ d.hp A.property⟩
  let r : M ⟶ A := ⟨Over.homMk d.p rfl⟩
  have h₀ : (ι₀ ≫ d.i) ≫ d.p = 𝟙 A.obj.left := by
    rw [Category.assoc, d.fac, ι₀_fst]
  have h₁ : (ι₁ ≫ d.i) ≫ d.p = 𝟙 A.obj.left := by
    rw [Category.assoc, d.fac, ι₁_fst]
  let i₀ : A ⟶ M := ⟨Over.homMk (ι₀ ≫ d.i) (by
    change (ι₀ ≫ d.i) ≫ d.p ≫ A.obj.hom = A.obj.hom
    rw [← Category.assoc, h₀, Category.id_comp])⟩
  let i₁ : A ⟶ M := ⟨Over.homMk (ι₁ ≫ d.i) (by
    change (ι₁ ≫ d.i) ≫ d.p ≫ A.obj.hom = A.obj.hom
    rw [← Category.assoc, h₁, Category.id_comp])⟩
  have e₀ : i₀ ≫ r = 𝟙 A := InducedCategory.hom_ext (Over.OverMorphism.ext h₀)
  have e₁ : i₁ ≫ r = 𝟙 A := InducedCategory.hom_ext (Over.OverMorphism.ext h₁)
  have hi : rightAnodyneExtensions (ι₁ ≫ d.i) :=
    rightFibrations.llp.comp_mem _ _ (rightAnodyneExtensions_terminalCylinderEndpoint _) d.hi
  have : IsIso (F.map i₁) := hF i₁ (pointwise_of_rightAnodyne i₁ hi)
  have hr : F.map i₁ ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, e₁, F.map_id]
  have : IsIso (F.map r) := IsIso.of_isIso_fac_left hr
  have ends : F.map i₀ = F.map i₁ := by
    rw [← cancel_mono (F.map r), ← F.map_comp, ← F.map_comp, e₀, e₁]
  have sq : CommSq H.h d.i B.obj.hom (d.p ≫ A.obj.hom) :=
    ⟨by rw [hS, ← Category.assoc, d.fac]⟩
  obtain ⟨l⟩ := ((d.hi _ B.property).sq_hasLift sq).exists_lift
  let k : M ⟶ B := ⟨Over.homMk l.l l.fac_right⟩
  have a : i₀ ≫ k = f := by
    apply InducedCategory.hom_ext
    apply Over.OverMorphism.ext
    change (ι₀ ≫ d.i) ≫ l.l = f.hom.left
    rw [Category.assoc, l.fac_left, H.h₀]
  have b : i₁ ≫ k = g := by
    apply InducedCategory.hom_ext
    apply Over.OverMorphism.ext
    change (ι₁ ≫ d.i) ≫ l.l = g.hom.left
    rw [Category.assoc, l.fac_left, H.h₁]
  rw [← a, ← b, F.map_comp, F.map_comp, ends]

private noncomputable def quotientUniversalProperty (S : SSet.{u})
    (hinv : (pointwiseEquivalences S).IsInvertedBy (projection (RightFibrationCategory S)))
    (D : Type v) [Category.{w} D] :
    Localization.StrictUniversalPropertyFixedTarget
      (CategoryTheory.Quotient.functor (cylinderRelation S)) (pointwiseEquivalences S) D where
  inverts := by
    intro A B f hf
    have : IsIso ((quotientToComponents S).map
        ((CategoryTheory.Quotient.functor (cylinderRelation S)).map f)) := by
      rw [quotientToComponents_map]
      exact hinv f hf
    exact isIso_of_reflects_iso _ (quotientToComponents S)
  lift F hF := CategoryTheory.Quotient.lift _ F fun _ _ _ _ h ↦ map_eq_of_homotopicOver F hF h
  fac _ _ := CategoryTheory.Quotient.lift_spec ..
  uniq := CategoryTheory.Quotient.lift_unique' _

/-- The ordinary component category of right fibrations is the localization of strict
triangles at pointwise simplicial homotopy equivalences. -/
theorem projection_isLocalization (S : SSet.{u}) :
    (projection (RightFibrationCategory S)).IsLocalization (pointwiseEquivalences S) := by
  have hinv : (pointwiseEquivalences S).IsInvertedBy (projection (RightFibrationCategory S)) :=
    fun _ _ f ↦ isIso_projection_map_of_pointwiseEquivalences f
  let Q := CategoryTheory.Quotient.functor (cylinderRelation S)
  let : Q.IsLocalization (pointwiseEquivalences S) :=
    Functor.IsLocalization.mk' _ _ (quotientUniversalProperty S hinv _)
      (quotientUniversalProperty S hinv _)
  exact Functor.IsLocalization.of_equivalence_target Q (pointwiseEquivalences S) _
    (quotientToComponents S).asEquivalence (eqToIso (quotientToComponents_spec S))

end LeanFormalizations.Quasicategories.RightFibrationCategory
