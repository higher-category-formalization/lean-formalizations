module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpaces

import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# The categorical equivalence criterion for isofibrations

We prove the isofibration case of [Cisinski, *Higher Categories and
Homotopical Algebra*, Theorem 3.9.7](https://cisinski.app.uni-regensburg.de/CatLR.pdf)
by lifting boundaries. Essential surjectivity and coherent-isomorphism
lifting give the vertex case. Lifting on right mapping spaces handles an
edge with prescribed endpoints. For higher boundaries, append the last
vertex to the prefix and use the trivial relative overcategory projection.

The relative slice comparison and boundary argument were checked in the
[Hub #1864 proof audit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1864#issuecomment-7767505524).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

universe u

/-- Lifts in the point-relative overcategories give ambient boundary lifts in
all dimensions at least two. The proof uses the suffix-point pushout from the
absolute argument in `RightMappingSpaceFinal.lean`. -/
private theorem hasLiftingProperty_higherBoundary {X Y : SSet.{u}} (f : X ⟶ Y)
    (hSlice : ∀ v : (Δ[0] : SSet.{u}) ⟶ X,
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection v f))
    (n : ℕ) : HasLiftingProperty (boundary (n + 2)).ι f := by
  refine ⟨fun {a g} sq ↦ ?_⟩
  let P := (Δ[0] : SSet.{u})
  let A := (∂Δ[n + 1] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let i := (boundary (n + 1)).ι
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  let L := simplicialJoinUnderRight P
  let adj := simplicialJoinUnderRightAdjunction P
  let po := suffixPointJoinBoundary_isPushout.{u} n
  let j := suffixPointJoinBoundaryToBoundary.{u} n
  let k := suffixPointJoinBaseToBoundary.{u} n
  let v := simplicialJoinInr A P ≫ j ≫ a
  let b := k ≫ a
  let s := leftJoinExtensionsProjection v
  let t := leftJoinExtensionsProjection (v ≫ f)
  let R := leftJoinExtensionsRelativeProjection v f
  let d : L.obj A ⟶ Under.mk v := Under.homMk (j ≫ a) rfl
  have hApex : simplicialJoinInr A P ≫ j ≫ (boundary (n + 2)).ι =
      simplicialJoinInr D P ≫ e.hom := by
    rw [suffixPointJoinBoundaryToBoundary_ι, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  have hCorner : simplicialJoinInr D P ≫ e.hom ≫ g = v ≫ f := by
    calc
      _ = (simplicialJoinInr D P ≫ e.hom) ≫ g := (Category.assoc _ _ _).symm
      _ = (simplicialJoinInr A P ≫ j ≫ (boundary (n + 2)).ι) ≫ g := congrArg (· ≫ g) hApex.symm
      _ = v ≫ f := by simp only [v, Category.assoc, sq.w]
  let h : L.obj D ⟶ Under.mk (v ≫ f) := Under.homMk (e.hom ≫ g) hCorner
  let dX : A ⟶ leftJoinExtensions v := (adj.homEquiv A (Under.mk v)) d
  let dY : D ⟶ leftJoinExtensions (v ≫ f) := (adj.homEquiv D (Under.mk (v ≫ f))) h
  have dX_base : dX ≫ s = i ≫ b :=
    (simplicialJoinUnderRight_homEquiv_projection d).trans (po.w_assoc a)
  have dY_base : dY ≫ t = b ≫ f := by
    rw [show dY ≫ t = simplicialJoinInl D P ≫ h.right from
      simplicialJoinUnderRight_homEquiv_projection h]
    change simplicialJoinInl D P ≫ e.hom ≫ g = (k ≫ a) ≫ f
    rw [← Category.assoc, suffixPointJoinStdIso_base, ← suffixPointJoinBaseToBoundary_ι,
      Category.assoc, ← sq.w, ← Category.assoc]
  have hJoin : d ≫ Under.homMk (V := Under.mk (v ≫ f)) f rfl = L.map i ≫ h := by
    apply Under.UnderMorphism.ext
    change (j ≫ a) ≫ f = simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ e.hom ≫ g
    rw [Category.assoc, sq.w, ← Category.assoc, suffixPointJoinBoundaryToBoundary_ι,
      Category.assoc]
  have dX_postcomp : dX ≫ leftJoinExtensionsPostcomp v f = i ≫ dY :=
    (leftJoinExtensionsPostcomp_homEquiv v f d).trans
      ((congrArg (adj.homEquiv A (Under.mk (v ≫ f))) hJoin).trans
        (adj.homEquiv_naturality_left i h))
  let B : D ⟶ pullback f t := pullback.lift b dY dY_base.symm
  have R₁ : R ≫ pullback.fst f t = s := leftJoinExtensionsRelativeProjection_fst v f
  have R₂ : R ≫ pullback.snd f t = leftJoinExtensionsPostcomp v f :=
    leftJoinExtensionsRelativeProjection_snd v f
  have B₁ : B ≫ pullback.fst f t = b := pullback.lift_fst _ _ _
  have B₂ : B ≫ pullback.snd f t = dY := pullback.lift_snd _ _ _
  have liftSq : CommSq dX i R B := ⟨by
    apply pullback.hom_ext
    · change (dX ≫ R) ≫ pullback.fst f t = (i ≫ B) ≫ pullback.fst f t
      rw [Category.assoc, R₁, Category.assoc, B₁]
      exact dX_base
    · change (dX ≫ R) ≫ pullback.snd f t = (i ≫ B) ≫ pullback.snd f t
      calc
        _ = dX ≫ leftJoinExtensionsPostcomp v f :=
          (Category.assoc _ _ _).trans (congrArg (dX ≫ ·) R₂)
        _ = i ≫ dY := dX_postcomp
        _ = (i ≫ B) ≫ pullback.snd f t :=
          (congrArg (i ≫ ·) B₂.symm).trans (Category.assoc _ _ _).symm⟩
  obtain ⟨l⟩ := ((hSlice v i inferInstance).sq_hasLift liftSq).exists_lift
  let c := (adj.homEquiv D (Under.mk v)).symm l.l
  have hc : (adj.homEquiv D (Under.mk v)) c = l.l := Equiv.apply_symm_apply _ _
  have hc_left : L.map i ≫ c = d := by
    apply (adj.homEquiv A (Under.mk v)).injective
    rw [adj.homEquiv_naturality_left i c, hc]
    exact l.fac_left
  have hc_base : simplicialJoinInl D P ≫ c.right = b := by
    rw [← simplicialJoinUnderRight_homEquiv_projection c, hc]
    have h₁ := congrArg (· ≫ pullback.fst f t) l.fac_right
    rw [Category.assoc, R₁, B₁] at h₁
    exact h₁
  have hc_right : c ≫ Under.homMk (V := Under.mk (v ≫ f)) f rfl = h := by
    apply (adj.homEquiv D (Under.mk (v ≫ f))).injective
    rw [← leftJoinExtensionsPostcomp_homEquiv v f c, hc]
    calc
      l.l ≫ leftJoinExtensionsPostcomp v f = (l.l ≫ R) ≫ pullback.snd f t :=
        (congrArg (l.l ≫ ·) R₂.symm).trans (Category.assoc _ _ _).symm
      _ = B ≫ pullback.snd f t := congrArg (· ≫ pullback.snd f t) l.fac_right
      _ = dY := B₂
  let m : simplicialJoin D P ⟶ X := c.right
  have hDown : m ≫ f = e.hom ≫ g := congrArg Under.Hom.right hc_right
  refine CommSq.HasLift.mk' ⟨e.inv ≫ m, po.hom_ext ?_ ?_, ?_⟩
  · rw [← Category.assoc, suffixPointJoinBoundaryToBoundary_ι]
    change (simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ e.hom) ≫ (e.inv ≫ m) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg Under.Hom.right hc_left
  · rw [← Category.assoc, suffixPointJoinBaseToBoundary_ι, ← suffixPointJoinStdIso_base]
    change (simplicialJoinInl D P ≫ e.hom) ≫ (e.inv ≫ m) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hc_base
  · rw [Category.assoc, hDown, Iso.inv_hom_id_assoc]

/-- Surjectivity on vertices of right mapping spaces gives the edge lift. -/
private theorem hasLiftingProperty_edgeBoundary {X Y : SSet.{u}} (f : X ⟶ Y)
    (hMap : ∀ x y, (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap f x y)) :
    HasLiftingProperty (boundary 1).ι f := by
  refine ⟨fun {a g} sq ↦ ?_⟩
  let P := (Δ[0] : SSet.{u})
  let x := yonedaEquiv (boundary.ι (1 : Fin 2) ≫ a)
  let y := yonedaEquiv (boundary.ι (0 : Fin 2) ≫ a)
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let e := simplicialJoinStdIso.{u} 0 0
  have hx : boundary.ι (1 : Fin 2) ≫ a = SSet.const x := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hy : boundary.ι (0 : Fin 2) ≫ a = SSet.const y := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hX : simplicialJoinInl P P ≫ e.hom ≫ g = SSet.const x' := by
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inl, ← boundary.ι_ι, Category.assoc,
      ← sq.w, ← Category.assoc, hx, SSet.const_comp]
  have hY : simplicialJoinInr P P ≫ e.hom ≫ g = SSet.const y' := by
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inr, ← boundary.ι_ι, Category.assoc,
      ← sq.w, ← Category.assoc, hy, SSet.const_comp]
  let G := (rightMappingSpaceHomEquiv P x' y').symm ⟨e.hom ≫ g, hX, hY⟩
  have hEmpty : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let fR := rightMappingSpaceMap f x y
  have liftSq : CommSq (hEmpty.to _) (boundary 0).ι fR G := ⟨hEmpty.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hMap x y _ inferInstance).sq_hasLift liftSq).exists_lift
  let F := rightMappingSpaceHomEquiv P x y l.l
  have hF : F.val ≫ f = e.hom ≫ g := by
    rw [← rightMappingSpaceMap_homEquiv f x y l.l, l.fac_right]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (rightMappingSpaceHomEquiv P x' y') _)
  refine CommSq.HasLift.mk' ⟨e.inv ≫ F.val, ?_, ?_⟩
  · apply boundary.hom_ext
    intro i
    fin_cases i
    · change boundary.ι (0 : Fin 2) ≫ (boundary 1).ι ≫ (e.inv ≫ F.val) = _
      rw [← Category.assoc, boundary.ι_ι, ← simplicialJoinStdIso_zero_zero_inr, Category.assoc,
        Iso.hom_inv_id_assoc]
      exact F.property.2.trans hy.symm
    · change boundary.ι (1 : Fin 2) ≫ (boundary 1).ι ≫ (e.inv ≫ F.val) = _
      rw [← Category.assoc, boundary.ι_ι, ← simplicialJoinStdIso_zero_zero_inl, Category.assoc,
        Iso.hom_inv_id_assoc]
      exact F.property.1.trans hx.symm
  · rw [Category.assoc, hF, Iso.inv_hom_id_assoc]

/-- Coherent-isomorphism lifting converts essential surjectivity to actual
surjectivity on vertices. -/
private theorem vertexSurjective {X Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y)
    (hf : quasicategoryIsofibrations f) (h : (hoFunctor.map f).toFunctor.EssSurj) :
    Function.Surjective (fun x : X _⦋0⦌ ↦ f.app (op ⦋0⦌) x) := by
  intro y
  let : (mapHomotopyCategory f).EssSurj := h
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk y)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  obtain ⟨b, hb₀, hb₁⟩ := exists_coherentIso_of_isomorphic_vertices (x := f.app (op ⦋0⦌) x) (y := y) e
  let a₀ : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have liftSq : CommSq a₀ coherentIso.sourceInclusion f b := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hb₀]⟩
  obtain ⟨l⟩ := (((quasicategoryIsofibrations_iff f).1 hf).2.sq_hasLift liftSq).exists_lift
  refine ⟨l.l.app (op ⦋0⦌) coherentIso.x₁, ?_⟩
  exact (congrArg (fun k : coherentIso.{u} ⟶ Y ↦ k.app (op ⦋0⦌) coherentIso.x₁)
    l.fac_right).trans hb₁

/-- Vertex surjectivity gives the remaining boundary lift. -/
private theorem hasLiftingProperty_pointBoundary {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : Function.Surjective (fun x : X _⦋0⦌ ↦ f.app (op ⦋0⦌) x)) :
    HasLiftingProperty (boundary 0).ι f := by
  refine ⟨fun {a g} _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := h (yonedaEquiv g)
  have hEmpty : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  refine CommSq.HasLift.mk' ⟨SSet.const x, hEmpty.hom_ext _ _, ?_⟩
  change f.app (op ⦋0⦌) x = yonedaEquiv g at hx
  rw [SSet.const_comp, hx, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

open HomotopicalAlgebra in
/-- An inner fibration surjective on vertices and inducing simplicial homotopy
equivalences on right mapping spaces lifts against every monomorphism. -/
theorem rlp_monomorphisms_of_innerFibration_of_fullyFaithful_of_surjective {X Y : SSet.{u}}
    [Y.Quasicategory] (f : X ⟶ Y) [InnerFibration f]
    (hSurjective : Function.Surjective (fun x : X _⦋0⦌ ↦ f.app (op ⦋0⦌) x))
    (hFull : ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y)) :
    (monomorphisms SSet.{u}).rlp f := by
  let : X.Quasicategory := quasicategory_of_innerFibration f
  have hMap (x y : X _⦋0⦌) : (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap f x y) := by
    let : KanComplex (rightMappingSpace x y) := rightMappingSpace_kanComplex x y
    let : Fibration (rightMappingSpaceMap f x y) := fibration_rightMappingSpaceMap f x y
    obtain ⟨u, ⟨h₀⟩, ⟨h₁⟩⟩ := hFull x y
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse (rightMappingSpaceMap f x y) u h₀ h₁
  have hSlice (v : (Δ[0] : SSet.{u}) ⟶ X) :
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection v f) := by
    have hv : v = SSet.const (yonedaEquiv v) := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hv]
    exact rlp_monomorphisms_leftJoinExtensionsRelativeProjection_of_rightMappingSpaceMap
      f hMap (yonedaEquiv v)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero => exact hasLiftingProperty_pointBoundary f hSurjective
  | succ n =>
    cases n with
    | zero => exact hasLiftingProperty_edgeBoundary f hMap
    | succ n => exact hasLiftingProperty_higherBoundary f hSlice n

/-- A quasicategory isofibration with essentially surjective homotopy-category map and
homotopy equivalences on right mapping spaces lifts against every monomorphism. -/
theorem rlp_monomorphisms_of_isofibration_of_fullyFaithful_of_essSurj {X Y : SSet.{u}}
    [Y.Quasicategory] (f : X ⟶ Y) (hf : quasicategoryIsofibrations f)
    (hEss : (hoFunctor.map f).toFunctor.EssSurj)
    (hFull : ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y)) :
    (monomorphisms SSet.{u}).rlp f := by
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1 hf).1
  exact rlp_monomorphisms_of_innerFibration_of_fullyFaithful_of_surjective f
    (vertexSurjective f hf hEss) hFull

/-- A fully faithful and essentially surjective isofibration is a categorical equivalence. -/
theorem categoricalEquivalence_of_isofibration_of_fullyFaithful_of_essSurj {X Y : SSet.{u}}
    [Y.Quasicategory] (f : X ⟶ Y) (hf : quasicategoryIsofibrations f)
    (hEss : (hoFunctor.map f).toFunctor.EssSurj)
    (hFull : ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y)) :
    categoricalEquivalences f :=
  categoricalEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_of_isofibration_of_fullyFaithful_of_essSurj f hf hEss hFull)

end LeanFormalizations.Quasicategories
