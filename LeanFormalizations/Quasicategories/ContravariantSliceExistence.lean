module

public import LeanFormalizations.Quasicategories.ContravariantBoundaryDetection
import LeanFormalizations.CategoryTheory.PresentableExtensionSolutionSet
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# The contravariant model on simplicial slices

The boundary detector for the component equivalences preserves filtered
colimits. The extension tests by the countable family of boundaries therefore
admit a small solution set. This supplies the last factorization for
[Cisinski 4.1.5](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154),
30 July 2026, over every simplicial base.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem finiteOver {S X : SSet.{u}} (f : X ⟶ S) [IsFinitelyPresentable.{u} X] :
    IsFinitelyPresentable.{u} (Over.mk f) := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  let d := (Over.forget S).mapCocone c
  have hd : IsColimit d := isColimitOfPreserves (Over.forget S) hc
  have : IsFinitelyPresentable.{u} (Over.mk f).left := by
    change IsFinitelyPresentable.{u} X
    infer_instance
  constructor
  · intro q
    obtain ⟨j, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hd q.left
    refine ⟨j, Over.homMk a ?_, ?_⟩
    · have hι := (c.ι.app j).w
      change a ≫ (F.obj j).hom = f
      rw [← hι, ← Category.assoc]
      change (a ≫ (d.ι.app j)) ≫ c.pt.hom = f
      rw [ha]
      exact q.w
    · exact Over.OverMorphism.ext ha
  · intro j h k eq
    have he : h.left ≫ d.ι.app j = k.left ≫ d.ι.app j :=
      congrArg (fun q ↦ Over.Hom.left q) eq
    obtain ⟨l, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hd
      h.left k.left he
    exact ⟨l, a, Over.OverMorphism.ext ha⟩

private theorem finiteArrow {C : Type*} [Category* C] [HasCardinalFilteredColimits.{u} C
      Cardinal.aleph0.{u}] {A B : C} (f : A ⟶ B)
    [IsFinitelyPresentable.{u} A] [IsFinitelyPresentable.{u} B] :
    IsFinitelyPresentable.{u} (CategoryTheory.Arrow.mk f) :=
  Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) (κ := Cardinal.aleph0) f

private abbrev boundaryTest (n : ℕ) : Arrow SSet.{u} :=
  CategoryTheory.Arrow.mk (∂Δ[n]).ι

private abbrev simplexIdentity (n : ℕ) : Arrow SSet.{u} :=
  CategoryTheory.Arrow.mk (𝟙 (Δ[n] : SSet.{u}))

private def toIdentity (n : ℕ) : boundaryTest.{u} n ⟶ simplexIdentity.{u} n :=
  Arrow.homMk (∂Δ[n]).ι (𝟙 _) rfl

private theorem hasLift_iff_extension (n : ℕ) (f : Arrow SSet.{u}) :
    HasLiftingProperty (∂Δ[n]).ι f.hom ↔
      ∀ a : boundaryTest n ⟶ f, ∃ b : simplexIdentity n ⟶ f, toIdentity n ≫ b = a := by
  constructor
  · intro h a
    have sq : CommSq a.left (∂Δ[n]).ι f.hom a.right := ⟨a.w⟩
    refine ⟨Arrow.homMk sq.lift a.right (sq.fac_right.trans (Category.id_comp _).symm), ?_⟩
    exact Arrow.hom_ext _ _ sq.fac_left (Category.id_comp _)
  · intro h
    constructor
    intro top bot sq
    obtain ⟨b, hb⟩ := h (Arrow.homMk top bot sq.w)
    have ht : (∂Δ[n]).ι ≫ b.left = top := congrArg Arrow.Hom.left hb
    have hr : 𝟙 _ ≫ b.right = bot := congrArg CommaMorphism.right hb
    exact ⟨⟨b.left, ht, b.w.trans hr⟩⟩

variable (S : SSet.{u})

private abbrev detectedUnderlyingArrow : Arrow (Over S) ⥤ Arrow SSet.{u} :=
  boundaryDetector S ⋙ (Over.forget S).mapArrow

private theorem equivalences_iff_extensionTests (f : Arrow (Over S)) :
    equivalences S f.hom ↔
      ∀ n (a : boundaryTest n ⟶ (detectedUnderlyingArrow S).obj f),
        ∃ b : simplexIdentity n ⟶ (detectedUnderlyingArrow S).obj f, toIdentity n ≫ b = a := by
  rw [equivalences_iff_boundary_lifts]
  exact ⟨fun h n ↦ (hasLift_iff_extension n _).1 (h n),
    fun h n ↦ (hasLift_iff_extension n _).2 (h n)⟩

/-- All boundary squares into component equivalences factor through a small
family of component equivalences, over the given arbitrary simplicial base. -/
theorem boundarySolutionSet : BoundarySolutionSet S := by
  have := isAccessible_over S
  have : IsAccessibleCategory.{u} (Arrow (Over S)) := inferInstance
  have : PreservesFilteredColimitsOfSize.{u, u} (detectedUnderlyingArrow S) :=
    ⟨fun J _ _ ↦ by
      have := preservesColimitsOfShape_boundaryDetector (J := J) S
      have := preservesColimitsOfShape_forgetMapArrow (J := J) S
      exact comp_preservesColimitsOfShape _ _⟩
  have (n : ℕ) : IsFinitelyPresentable.{u} (boundaryTest.{u} n) := finiteArrow _
  have (n : ℕ) : IsFinitelyPresentable.{u} (simplexIdentity.{u} n) := finiteArrow _
  obtain ⟨ι, W, hW, hfac⟩ :=
    LeanFormalizations.CategoryTheory.exists_smallFamily_of_extensionTests
      (detectedUnderlyingArrow S) toIdentity
  refine ⟨ι, W, fun i ↦ (equivalences_iff_extensionTests S (W i)).2 (hW i), ?_⟩
  intro n σ X Y f hf a
  have hA : IsFinitelyPresentable.{u} (Over.mk ((∂Δ[n]).ι ≫ σ)) := finiteOver _
  have hB : IsFinitelyPresentable.{u} (Over.mk σ) := finiteOver _
  have : IsFinitelyPresentable.{u} (CategoryTheory.Arrow.mk (boundaryOver σ)) := finiteArrow _
  exact hfac ((equivalences_iff_extensionTests S (CategoryTheory.Arrow.mk f)).1 hf) a

/-- The trivial cofibrations in the simplicial slice are generated by a small
family. This is the slice specialization of the generation step in 2.4.39. -/
theorem small_generation :
    ∃ J : MorphismProperty (Over S), IsSmall.{u} J ∧ J ≤ trivialCofs S ∧
      trivialCofs S = J.rlp.llp :=
  small_generation_of_solutionSet (boundarySolutionSet S)

/-- The factorization required for the contravariant model exists for every
triangle over an arbitrary simplicial base. -/
theorem factors : Factors S := factors_of_solutionSet (boundarySolutionSet S)

/-- Cisinski's contravariant model structure over an arbitrary simplicial base. -/
abbrev sliceModel : ModelCategory (Over S) := model (factors S)

/-- All three characterizing clauses of Cisinski 4.1.5 hold in the slice. -/
theorem sliceModel_spec : @IsContravariantModel S (sliceModel S) :=
  model_spec (factors S)

/-- The existence and uniqueness assertion of Cisinski 4.1.5. -/
theorem existsUnique_model : ∃! M : ModelCategory (Over S), @IsContravariantModel S M :=
  (existsUnique_iff S).2 (factors S)

/-- Cisinski 4.1.17. Weak equivalences in the contravariant model over an
arbitrary base are closed under small filtered colimits. -/
theorem sliceModel_weakEquivalences_stableUnderColimitsOfShape
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    letI := sliceModel S
    (weakEquivalences (Over S)).IsStableUnderColimitsOfShape J := by
  let := sliceModel S
  exact weakEquivalences_stableUnderColimitsOfShape S (sliceModel_spec S)

/-- The specified model specializes to the induced Kan–Quillen structure
when the base is Kan. -/
theorem sliceModel_eq_kan [S.KanComplex] : sliceModel S = KanQuillen.sliceModel S := by
  let := KanQuillen.sliceModel S
  exact (unique (factors S) (KanQuillen.sliceModel S) (KanQuillen.kanBase S).classes.1
    (KanQuillen.kanBase S).fibrant).symm

section Finality

variable {X Y Z : SSet.{u}}

/-- The universal test in Cisinski 4.1.8, using the constructed model over
each target base and actual postcomposition triangles. -/
abbrev IsFinalInContravariantModels (f : X ⟶ Y) : Prop :=
  ∀ (T : SSet.{u}) (p : Y ⟶ T),
    letI := sliceModel T
    WeakEquivalence (finalityTriangle f p)

/-- The finality test by the constructed models is equivalent to the
section-space criterion. -/
theorem isRightCofinal_iff_isFinalInContravariantModels (f : X ⟶ Y) :
    IsRightCofinal f ↔ IsFinalInContravariantModels f := by
  let (T : SSet.{u}) := sliceModel T
  exact isRightCofinal_iff_forall_weakEquivalence sliceModel_spec f

/-- Cisinski 4.1.9, the monomorphism criterion. -/
theorem rightAnodyne_iff_isFinalInContravariantModels (f : X ⟶ Y) [Mono f] :
    rightAnodyneExtensions f ↔ IsFinalInContravariantModels f :=
  (rightAnodyne_iff_isRightCofinal f).trans (isRightCofinal_iff_isFinalInContravariantModels f)

/-- Cisinski 4.1.9, with an actual right-anodyne and trivial Kan fibration
factorization. -/
theorem isFinalInContravariantModels_iff_exists_factorization (f : X ⟶ Y) :
    letI := KanQuillen.model.{u}
    IsFinalInContravariantModels f ↔ ∃ (T : SSet.{u}) (i : X ⟶ T) (p : T ⟶ Y),
      i ≫ p = f ∧ rightAnodyneExtensions i ∧ trivialFibrations _ p := by
  let := KanQuillen.model.{u}
  have htf : (monomorphisms SSet.{u}).rlp = trivialFibrations _ := by
    rw [← SSet.modelCategoryQuillen.cofibrations_eq]
    exact rlp_eq_of_wfs (cofibrations SSet) (trivialFibrations SSet)
  rw [← isRightCofinal_iff_isFinalInContravariantModels, isRightCofinal_iff_exists_factorization, htf]

/-- Cisinski 4.1.9, leastness under composition, left cancellation and
containment of the right-anodyne extensions. -/
theorem isLeast_isFinalInContravariantModels :
    IsLeast {W : MorphismProperty SSet.{u} | W.IsStableUnderComposition ∧
      W.HasOfPrecompProperty W ∧ rightAnodyneExtensions ≤ W}
      (fun _ _ f ↦ IsFinalInContravariantModels f) := by
  have e : (fun _ _ f ↦ IsFinalInContravariantModels f : MorphismProperty SSet.{u}) =
      (fun _ _ f ↦ IsRightCofinal f) := by
    funext A B f
    exact propext (isRightCofinal_iff_isFinalInContravariantModels f).symm
  rw [e]
  exact isLeast_isRightCofinal

/-- Cisinski 4.1.11. A right-fibration target detects the universal test
using the constructed models. -/
theorem isFinalInContravariantModels_iff_weakEquivalence_of_rightFibration
    (f : X ⟶ Y) (p : Y ⟶ Z) (hp : rightFibrations p) :
    letI := sliceModel Z
    IsFinalInContravariantModels f ↔ WeakEquivalence (finalityTriangle f p) := by
  let (T : SSet.{u}) := sliceModel T
  exact forall_weakEquivalence_iff_of_rightFibration sliceModel_spec f p hp

end Finality

end

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
