module

public import LeanFormalizations.Quasicategories.CartesianEdges
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

import LeanFormalizations.Quasicategories.RelativeOvercategoryParameterChange
import LeanFormalizations.Quasicategories.TriangleOvercategoryVertices
import LeanFormalizations.Quasicategories.TriangleLongEdgeAnodyne
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.Quasicategories.RightFibrationBaseChangeReflection

/-!
# Cartesian triangle cancellation over a quasicategory

When the last edge of a triangle is Cartesian, the first edge is Cartesian
exactly when the long edge is. The base quasicategory supplies the vertex
extensions for the first and long edges. The arbitrary-base formulation
in the pinned transcription has a checked counterexample.

[HTT Proposition 2.4.1.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L105-L132)
[Counterexample](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/625)
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

section FixedParameter

variable {T X Y : SSet.{u}} (σ : T ⟶ X) (p : X ⟶ Y)

private noncomputable abbrev parameter {A : SSet.{u}} (a : A ⟶ T) :=
  leftJoinExtensionsRestrictTo a (Category.assoc a σ p).symm

private noncomputable abbrev relativeSlice {A : SSet.{u}} (a : A ⟶ T) :=
  pullback (leftJoinExtensionsPostcomp (a ≫ σ) p) (parameter σ p a)

variable {A B : SSet.{u}} {a : A ⟶ T} {b : B ⟶ T}

private theorem restrictedDiagram (i : A ⟶ B) (h : i ≫ b = a) :
    i ≫ (b ≫ σ) = a ≫ σ :=
  (Category.assoc i b σ).symm.trans (congrArg (· ≫ σ) h)

private theorem restrictedBaseDiagram (i : A ⟶ B) (h : i ≫ b = a) :
    i ≫ ((b ≫ σ) ≫ p) = (a ≫ σ) ≫ p :=
  (Category.assoc i (b ≫ σ) p).symm.trans (congrArg (· ≫ p) (restrictedDiagram σ i h))

private theorem parameter_comp (i : A ⟶ B) (h : i ≫ b = a) :
    parameter σ p b ≫ leftJoinExtensionsRestrictTo i (restrictedBaseDiagram σ p i h) =
      parameter σ p a := by
  subst a
  exact leftJoinExtensionsRestrictTo_comp _ _ _ _

private noncomputable def restrict (i : A ⟶ B) (h : i ≫ b = a) :
    relativeSlice σ p b ⟶ relativeSlice σ p a :=
  pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo i (restrictedDiagram σ i h))
    (leftJoinExtensionsRestrictTo i (restrictedBaseDiagram σ p i h))
    (leftJoinExtensionsRestrictTo_postcomp i (restrictedDiagram σ i h) p)
    (parameter_comp σ p i h)

private theorem restrict_comp {C : SSet.{u}} {c : C ⟶ T}
    (i : A ⟶ B) (j : B ⟶ C) (hi : i ≫ b = a) (hj : j ≫ c = b) :
    restrict σ p j hj ≫ restrict σ p i hi =
      restrict σ p (i ≫ j)
        ((Category.assoc i j c).trans ((congrArg (i ≫ ·) hj).trans hi)) := by
  apply pullback.hom_ext
  · simp only [restrict, Category.assoc, pullbackMapOverCommonParameter_fst,
      pullbackMapOverCommonParameter_fst_assoc]
    simpa only [Category.assoc] using congrArg
      (pullback.fst (leftJoinExtensionsPostcomp (c ≫ σ) p) (parameter σ p c) ≫ ·)
      (leftJoinExtensionsRestrictTo_comp i j (restrictedDiagram σ j hj) (restrictedDiagram σ i hi))
  · simp only [restrict, Category.assoc, pullbackMapOverCommonParameter_snd]

private theorem restrict_congr {i j : A ⟶ B} (h : i = j) (hi : i ≫ b = a) (hj : j ≫ b = a) :
    restrict σ p i hi = restrict σ p j hj := by
  subst j
  rfl

end FixedParameter

private theorem reindexedRestriction_property
    (P : MorphismProperty SSet.{u}) {A B X Y U : SSet.{u}}
    (i : A ⟶ B) {a : A ⟶ X} {b : B ⟶ X} (h : i ≫ b = a) (p : X ⟶ Y)
    (tA : U ⟶ leftJoinExtensions (a ≫ p)) (tB : U ⟶ leftJoinExtensions (b ≫ p))
    (ht : tB ≫ leftJoinExtensionsRestrictTo i
      ((Category.assoc i b p).symm.trans (congrArg (· ≫ p) h)) = tA) :
    P (pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo i h)
      (leftJoinExtensionsRestrictTo i ((Category.assoc i b p).symm.trans (congrArg (· ≫ p) h)))
      (leftJoinExtensionsRestrictTo_postcomp i h p) ht) ↔
    P (relativeOvercategoryRestrictionWithParameter i b p tB) := by
  subst a
  subst tA
  rfl

private theorem restrict_property {T X Y A B : SSet.{u}}
    {a : A ⟶ T} {b : B ⟶ T} (P : MorphismProperty SSet.{u})
    (σ : T ⟶ X) (p : X ⟶ Y) (i : A ⟶ B) (h : i ≫ b = a) :
    P (restrict σ p i h) ↔ P (relativeOvercategoryRestrictionWithParameter i (b ≫ σ) p
      (parameter σ p b)) :=
  reindexedRestriction_property P i (restrictedDiagram σ i h) p _ _
    (parameter_comp σ p i h)

private theorem restrict_right {T X Y A B : SSet.{u}} {a : A ⟶ T} {b : B ⟶ T}
    (σ : T ⟶ X) (p : X ⟶ Y) [SSet.InnerFibration p] (i : A ⟶ B) [Mono i] (h : i ≫ b = a) :
    rightFibrations (restrict σ p i h) :=
  (restrict_property rightFibrations σ p i h).2
    (rightFibrations_relativeOvercategoryRestrictionWithParameter i (b ≫ σ) p (parameter σ p b))

private theorem restrict_trivial {T X Y A B : SSet.{u}} {a : A ⟶ T} {b : B ⟶ T}
    (σ : T ⟶ X) (p : X ⟶ Y) [SSet.InnerFibration p] (i : A ⟶ B) (hi : leftAnodyneExtensions i)
    (h : i ≫ b = a) : (monomorphisms SSet.{u}).rlp (restrict σ p i h) :=
  (restrict_property (monomorphisms SSet.{u}).rlp σ p i h).2
    (rlp_monomorphisms_relativeOvercategoryRestrictionWithParameter_of_leftAnodyne
      i hi (b ≫ σ) p (parameter σ p b))

private theorem surjective_vertices_of_trivial {A B : SSet.{u}} (f : A ⟶ B)
    (hf : (monomorphisms SSet.{u}).rlp f) : Function.Surjective (f.app (op ⦋0⦌)) := by
  intro x
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let i : (⊥_ SSet.{u}) ⟶ Δ[0] := initial.to _
  let sq : CommSq (initial.to A) i f v := ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hf i inferInstance).sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv l.l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]

private theorem parameter_vertex_surjective {T X Y A : SSet.{u}}
    (σ : T ⟶ X) (p : X ⟶ Y) (a : A ⟶ T)
    (h : Function.Surjective ((leftJoinExtensionsRestrict a (σ ≫ p)).app (op ⦋0⦌))) :
    Function.Surjective ((parameter σ p a).app (op ⦋0⦌)) := by
  let e := leftJoinExtensionsAssocIso a σ p
  have w : parameter σ p a ≫ e.hom = leftJoinExtensionsRestrict a (σ ≫ p) := by
    simp [parameter, e, leftJoinExtensionsRestrictTo, leftJoinExtensionsAssocIso_hom_eqToHom]
  have inj := (CategoryTheory.mono_iff_injective (e.hom.app (op ⦋0⦌))).1 inferInstance
  intro x
  obtain ⟨y, hy⟩ := h (e.hom.app (op ⦋0⦌) x)
  refine ⟨y, inj ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) y).trans hy

private abbrev firstEdgeInTriangle : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)
private abbrev lastEdgeInTriangle : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
private abbrev longEdgeInTriangle : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
private abbrev firstEndpoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private abbrev lastEndpoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private abbrev innerHornInTriangle : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Δ[2] :=
  (horn 2 (1 : Fin 3)).ι

private theorem hornFirst : horn₂₁.ι₀₁ ≫ innerHornInTriangle.{u} = firstEdgeInTriangle :=
  horn.ι_ι (1 : Fin 3) 2 (by decide)

private theorem hornLast : horn₂₁.ι₁₂ ≫ innerHornInTriangle.{u} = lastEdgeInTriangle :=
  horn.ι_ι (1 : Fin 3) 0 (by decide)

private theorem sharedMiddle : firstEndpoint.{u} ≫ lastEdgeInTriangle =
    lastEndpoint ≫ firstEdgeInTriangle := by
  rw [← hornFirst, ← hornLast, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ innerHornInTriangle) horn₂₁.isPushout.w.symm

private theorem sharedEnd : lastEndpoint.{u} ≫ longEdgeInTriangle =
    lastEndpoint ≫ lastEdgeInTriangle := by
  simpa only [CosimplicialObject.δ, Functor.map_comp] using
    congrArg stdSimplex.{u}.map (by decide :
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))

private theorem hornRelativePullback {X Y : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    IsPullback (restrict σ p horn₂₁.ι₀₁ hornFirst) (restrict σ p horn₂₁.ι₁₂ hornLast)
      (restrict σ p lastEndpoint (b := firstEdgeInTriangle) rfl)
      (restrict σ p firstEndpoint sharedMiddle) :=
  isPullback_relativeOvercategoryRestrictions_of_isPushout horn₂₁.isPushout
    (restrictedDiagram σ horn₂₁.ι₀₁ hornFirst)
    (restrictedDiagram σ horn₂₁.ι₁₂ hornLast)
    (restrictedDiagram σ lastEndpoint (b := firstEdgeInTriangle) rfl)
    (restrictedDiagram σ firstEndpoint sharedMiddle)
    p (parameter σ p innerHornInTriangle) (parameter σ p firstEdgeInTriangle)
    (parameter σ p lastEdgeInTriangle) (parameter σ p (lastEndpoint ≫ firstEdgeInTriangle))
    (parameter_comp σ p horn₂₁.ι₀₁ hornFirst) (parameter_comp σ p horn₂₁.ι₁₂ hornLast)
    (parameter_comp σ p lastEndpoint (b := firstEdgeInTriangle) rfl)
    (parameter_comp σ p firstEndpoint sharedMiddle)

private theorem triangleRestrictionRoutes {X Y : SSet.{u}}
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    restrict σ p longEdgeInTriangle (Category.comp_id _) ≫ restrict σ p lastEndpoint sharedEnd =
      restrict σ p innerHornInTriangle (Category.comp_id _) ≫ restrict σ p horn₂₁.ι₁₂ hornLast ≫
        restrict σ p lastEndpoint (b := lastEdgeInTriangle) rfl := by
  rw [restrict_comp, ← Category.assoc (restrict σ p innerHornInTriangle (Category.comp_id _))
    (restrict σ p horn₂₁.ι₁₂ hornLast) (restrict σ p lastEndpoint (b := lastEdgeInTriangle) rfl),
    restrict_comp, restrict_comp]
  apply restrict_congr
  rw [hornLast]
  exact sharedEnd

private theorem cartesian_iff_relativeRestriction {X Y : SSet.{u}}
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (p : X ⟶ Y) [SSet.InnerFibration p]
    (edge : (Δ[1] : SSet.{u}) ⟶ Δ[2]) {endpoint : (Δ[0] : SSet.{u}) ⟶ Δ[2]}
    (he : lastEndpoint ≫ edge = endpoint)
    (h : Function.Surjective ((leftJoinExtensionsRestrict edge (σ ≫ p)).app (op ⦋0⦌))) :
    IsCartesianEdge p (edge ≫ σ) ↔
      (monomorphisms SSet.{u}).rlp (restrict σ p lastEndpoint he) :=
  (rlp_monomorphisms_relativeOvercategoryRestrictionWithParameter_iff
    lastEndpoint (edge ≫ σ) p (parameter σ p edge) (parameter_vertex_surjective σ p edge h)).symm.trans
    (restrict_property (monomorphisms SSet.{u}).rlp σ p lastEndpoint he).symm

/-- Over a quasicategory, if the last edge of a triangle is Cartesian for
an inner fibration, then its first edge is Cartesian exactly when its
long edge is Cartesian. -/
theorem isCartesianEdge_first_iff_long_of_isCartesianEdge_last {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [SSet.InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let lifting := (monomorphisms SSet.{u}).rlp
  let triangleToLong := restrict σ p longEdgeInTriangle (Category.comp_id _)
  let triangleToHorn := restrict σ p innerHornInTriangle (Category.comp_id _)
  let hornToLast := restrict σ p horn₂₁.ι₁₂ hornLast
  let lastToEnd := restrict σ p lastEndpoint (b := lastEdgeInTriangle) rfl
  let longToEnd := restrict σ p lastEndpoint sharedEnd
  let firstToMiddle := restrict σ p lastEndpoint (b := firstEdgeInTriangle) rfl
  let lastToMiddle := restrict σ p firstEndpoint sharedMiddle
  have firstMark : IsCartesianEdge p (firstEdgeInTriangle ≫ σ) ↔ lifting firstToMiddle :=
    cartesian_iff_relativeRestriction σ p firstEdgeInTriangle rfl
      (by simpa [leftJoinExtensionsRestrictTo] using
        surjective_vertices_triangle_overcategory_restrict_first (σ ≫ p))
  have longMark : IsCartesianEdge p (longEdgeInTriangle ≫ σ) ↔ lifting longToEnd :=
    cartesian_iff_relativeRestriction σ p longEdgeInTriangle sharedEnd
      (by simpa [leftJoinExtensionsRestrictTo] using
        surjective_vertices_triangle_overcategory_restrict_long (σ ≫ p))
  have lastLift : lifting lastToEnd :=
    (restrict_property lifting σ p lastEndpoint (b := lastEdgeInTriangle) rfl).2
      (lifting.of_isPullback
        (isPullback_relativeOvercategoryRestrictionWithParameter lastEndpoint
          (lastEdgeInTriangle ≫ σ) p (parameter σ p lastEdgeInTriangle)) hg)
  have longLift : lifting triangleToLong :=
    restrict_trivial σ p longEdgeInTriangle leftAnodyneExtensions_longEdgeTwoSimplex
      (Category.comp_id _)
  have hornLeft : leftAnodyneExtensions innerHornInTriangle := by
    intro _ _ f hf
    exact hf _ (leftHornInclusions.intro 1 (by decide))
  have hornLift : lifting triangleToHorn :=
    restrict_trivial σ p innerHornInTriangle hornLeft (Category.comp_id _)
  have middleLift : lifting lastToMiddle :=
    restrict_trivial σ p firstEndpoint leftAnodyneExtensions_initialEndpoint sharedMiddle
  have rightHornLast : rightFibrations hornToLast := by
    let : Mono horn₂₁.ι₁₂ := mono_of_mono_fac hornLast
    exact restrict_right σ p horn₂₁.ι₁₂ hornLast
  have gluing : lifting hornToLast ↔ lifting firstToMiddle :=
    ⟨rlp_monomorphisms_of_rightFibrations_of_surjective_vertex_base_change
      (hornRelativePullback σ p) (restrict_right σ p lastEndpoint (b := firstEdgeInTriangle) rfl)
      (surjective_vertices_of_trivial lastToMiddle middleLift),
      lifting.of_isPullback (hornRelativePullback σ p)⟩
  have routes : triangleToLong ≫ longToEnd = triangleToHorn ≫ hornToLast ≫ lastToEnd :=
    triangleRestrictionRoutes σ p
  have compare : lifting longToEnd ↔ lifting hornToLast := by
    constructor
    · intro h
      have composite : lifting (triangleToHorn ≫ hornToLast ≫ lastToEnd) := by
        rw [← routes]
        exact lifting.comp_mem _ _ longLift h
      exact rlp_monomorphisms_of_rightFibrations_of_rlp_comp hornToLast lastToEnd
        rightHornLast lastLift
        (rlp_monomorphisms_of_rlp_precomp triangleToHorn _ hornLift composite)
    · intro h
      have composite : lifting (triangleToLong ≫ longToEnd) := by
        rw [routes]
        exact lifting.comp_mem _ _ hornLift (lifting.comp_mem _ _ h lastLift)
      exact rlp_monomorphisms_of_rlp_precomp triangleToLong longToEnd longLift composite
  exact firstMark.trans (gluing.symm.trans (compare.symm.trans longMark.symm))

end LeanFormalizations.Quasicategories
