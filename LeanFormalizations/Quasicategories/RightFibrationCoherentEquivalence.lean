module

public import LeanFormalizations.Quasicategories.ContravariantSliceExistence
public import LeanFormalizations.Quasicategories.CartesianFibrationEquivalence
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Equivalences between right fibrations

[Cisinski, Remark 4.1.18, p. 144](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=160)
compares strict fiberwise equivalence, categorical equivalence of the total map,
and homotopy equivalence over the base using the walking-isomorphism interval J′.
The cylinder below puts J′ on the right, using the Cartesian symmetry of the
left cylinder in §4.1.6.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

namespace SectionEnrichedSlice

/-- A homotopy with the two endpoints of J′ and the original base map
constant in the interval direction. -/
@[expose] def CoherentlyHomotopicOver {S : SSet.{u}} {A B : Over S} (f g : A ⟶ B) : Prop :=
  ∃ H : A.left ⊗ coherentIso.{u} ⟶ B.left,
    lift (𝟙 A.left) (SSet.const coherentIso.x₀) ≫ H = f.left ∧
    lift (𝟙 A.left) (SSet.const coherentIso.x₁) ≫ H = g.left ∧
    H ≫ B.hom = fst A.left coherentIso ≫ A.hom

private theorem CoherentlyHomotopicOver.whisker {S : SSet.{u}} {A B C D : Over S}
    {f g : B ⟶ C} (h : CoherentlyHomotopicOver f g) (a : A ⟶ B) (b : C ⟶ D) :
    CoherentlyHomotopicOver (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  obtain ⟨H, h₀, h₁, hS⟩ := h
  have endpoint (v : coherentIso.{u} _⦋0⦌) :
      lift (𝟙 A.left) (SSet.const v) ≫ (a.left ▷ coherentIso) =
        a.left ≫ lift (𝟙 B.left) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine ⟨(a.left ▷ coherentIso) ≫ H ≫ b.left, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, endpoint]
    simp only [Category.assoc, reassoc_of% h₀]
    rfl
  · rw [← Category.assoc, ← Category.assoc, endpoint]
    simp only [Category.assoc, reassoc_of% h₁]
    rfl
  · simp only [Category.assoc, b.w]
    rw [hS, CartesianMonoidalCategory.whiskerRight_fst_assoc, a.w]

private theorem coherentlyHomotopicOver_of_comp_eq {S : SSet.{u}} {A B C : Over S}
    (p : B ⟶ C) (hp : (monomorphisms SSet.{u}).rlp p.left)
    {f g : A ⟶ B} (h : f ≫ p = g ≫ p) : CoherentlyHomotopicOver f g := by
  obtain ⟨H, h₀, h₁, hC⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hp
    (congrArg Over.Hom.left h) rfl
  refine ⟨H, h₀, h₁, ?_⟩
  rw [← p.w, ← Category.assoc, hC, Category.assoc]
  exact congrArg (fst A.left coherentIso ≫ ·) (g ≫ p).w

private theorem CoherentlyHomotopicOver.homotopicOver {S : SSet.{u}} {A B : Over S}
    {f g : A ⟶ B} (h : CoherentlyHomotopicOver f g) : HomotopicOver f g := by
  obtain ⟨H, h₀, h₁, hS⟩ := h
  let edge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  let K : A.left ⊗ Δ[1] ⟶ B.left := (A.left ◁ edge) ≫ H
  refine ⟨{ h := K, h₀ := ?_, h₁ := ?_, rel := ?_ }, ?_⟩
  · simp only [K]
    rw [← h₀, ← Category.assoc]
    congr 1
  · simp only [K]
    rw [← h₁, ← Category.assoc]
    congr 1
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim
  · simp only [K]
    rw [Category.assoc, hS, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

end SectionEnrichedSlice

namespace RightFibrationCategory

open SectionEnrichedSlice LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

variable {S : SSet.{u}}

/-- One strict reverse triangle, with coherent homotopies over the base
from both composites to the respective identities. -/
@[expose] def HasCoherentInverseOver {X Y : RightFibrationCategory S} (f : X ⟶ Y) : Prop :=
  ∃ r : Y ⟶ X, CoherentlyHomotopicOver (f ≫ r).hom (𝟙 X.obj) ∧
    CoherentlyHomotopicOver (r ≫ f).hom (𝟙 Y.obj)

private theorem hasCoherentInverseOver_of_weakEquivalence
    {X Y : RightFibrationCategory S} (f : X ⟶ Y)
    (hf : letI := sliceModel S; WeakEquivalence f.hom) : HasCoherentInverseOver f := by
  let := sliceModel S
  let spec := sliceModel_spec S
  have : IsFibrant X.obj := (spec.fibrant X.obj).2 X.property
  have : IsFibrant Y.obj := (spec.fibrant Y.obj).2 Y.property
  let d : FibrantBrownFactorization f.hom := Classical.arbitrary _
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have hp := (spec.trivialFibration_iff d.p).1
    ((mem_trivialFibrations_iff _).2 ⟨‹Fibration d.p›, inferInstance⟩)
  have hr := (spec.trivialFibration_iff d.r).1
    ((mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩)
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  let t : Y.obj ⟶ d.Z := Over.homMk s (by
    rw [← d.p.w, ← Category.assoc, hs, Category.id_comp])
  have htp : t ≫ d.p = 𝟙 Y.obj := Over.OverMorphism.ext hs
  refine ⟨⟨t ≫ d.r⟩, ?_, ?_⟩
  · have h := coherentlyHomotopicOver_of_comp_eq d.p hp
      (f := d.p ≫ t) (g := 𝟙 d.Z) (by rw [Category.assoc, htp, Category.comp_id, Category.id_comp])
    change CoherentlyHomotopicOver (f.hom ≫ t ≫ d.r) (𝟙 X.obj)
    simpa only [← Category.assoc, Category.id_comp, Category.comp_id, d.fac, d.i_r] using
      h.whisker d.i d.r
  · have h := coherentlyHomotopicOver_of_comp_eq d.r hr
      (f := d.r ≫ d.i) (g := 𝟙 d.Z) (by rw [Category.assoc, d.i_r, Category.comp_id, Category.id_comp])
    change CoherentlyHomotopicOver ((t ≫ d.r) ≫ f.hom) (𝟙 Y.obj)
    simpa only [Category.assoc, Category.id_comp, d.fac, htp] using h.whisker t d.p

/-- The actual strict vertex-fiber maps are homotopy equivalences exactly
when the original map has a J′-homotopy inverse over the base. -/
theorem pointwiseEquivalences_iff_hasCoherentInverseOver
    {X Y : RightFibrationCategory S} (f : X ⟶ Y) :
    pointwiseEquivalences S f ↔ HasCoherentInverseOver f := by
  let := sliceModel S
  constructor
  · intro hf
    exact hasCoherentInverseOver_of_weakEquivalence f
      (((sliceModel_spec S).weakEquivalence_iff_pointwise f).2 hf)
  · rintro ⟨r, hx, hy⟩
    exact (pointwiseEquivalences_iff_isIso_projection_map f).2
      ((isIso_projection_map_iff f).2 ⟨r, hx.homotopicOver, hy.homotopicOver⟩)

private theorem categoricalEquivalences_of_pointwise [S.Quasicategory]
    {X Y : RightFibrationCategory S} (f : X ⟶ Y) (hf : pointwiseEquivalences S f) :
    categoricalEquivalences f.hom.left := by
  have innerX : InnerFibration X.obj.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ X.property)
  have innerY : InnerFibration Y.obj.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ Y.property)
  let : X.obj.left.Quasicategory := quasicategory_of_innerFibration X.obj.hom
  let : Y.obj.left.Quasicategory := quasicategory_of_innerFibration Y.obj.hom
  obtain ⟨r, ⟨HX, hx₀, hx₁, _⟩, ⟨HY, hy₀, hy₁, _⟩⟩ :=
    (pointwiseEquivalences_iff_hasCoherentInverseOver f).1 hf
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨r.hom.left, functionSpaceIsoClass_eq_of_coherentCylinder HX hx₀ hx₁,
      functionSpaceIsoClass_eq_of_coherentCylinder HY hy₀ hy₁⟩

/-- Over a quasicategory, a map of right fibrations is a categorical
equivalence of total spaces exactly when it is fiberwise an equivalence. -/
theorem pointwiseEquivalences_iff_categoricalEquivalences [S.Quasicategory]
    {X Y : RightFibrationCategory S} (f : X ⟶ Y) :
    pointwiseEquivalences S f ↔ categoricalEquivalences f.hom.left := by
  refine ⟨categoricalEquivalences_of_pointwise f, fun hf ↦ ?_⟩
  let := sliceModel S
  let spec := sliceModel_spec S
  let d := factorizationData rightAnodyneExtensions rightFibrations f.hom.left
  let Z : RightFibrationCategory S :=
    ⟨Over.mk (d.p ≫ Y.obj.hom), rightFibrations.comp_mem _ _ d.hp Y.property⟩
  let i : X ⟶ Z := ⟨Over.homMk d.i (by
    change d.i ≫ d.p ≫ Y.obj.hom = X.obj.hom
    rw [← Category.assoc, d.fac, f.hom.w])⟩
  let p : Z ⟶ Y := ⟨Over.homMk d.p rfl⟩
  have hi : weakEquivalences (Over S) i.hom := spec.rightAnodyne_le i.hom d.hi
  have hi' := categoricalEquivalences_of_pointwise i
    ((spec.weakEquivalence_iff_pointwise i).1 ((weakEquivalence_iff _).2 hi))
  have he : categoricalEquivalences d.p :=
    categoricalEquivalences.of_precomp d.i d.p hi' (d.fac.symm ▸ hf)
  let : InnerFibration Y.obj.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ Y.property)
  let : Y.obj.left.Quasicategory := quasicategory_of_innerFibration Y.obj.hom
  have hr := (categoricalEquivalences_iff_rlp_monomorphisms_of_cartesianFibrations d.p
    (cartesianFibrations_of_rightFibrations d.p d.hp)).1 he
  have hp := (spec.trivialFibration_iff p.hom).2 hr
  have hfac : i.hom ≫ p.hom = f.hom := Over.OverMorphism.ext d.fac
  apply (spec.weakEquivalence_iff_pointwise f).1
  apply (weakEquivalence_iff _).2
  rw [← hfac]
  exact (weakEquivalences _).comp_mem _ _ hi ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 hp).2)

end RightFibrationCategory
end LeanFormalizations.Quasicategories
