module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import LeanFormalizations.Quasicategories.PathsToFiber
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

/-!
# Paths between eligible representatives

In [Adjunction lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
the path space is taken inside the eligible components. Inclusion into the
ambient mapping fiber induces an isomorphism on these entire path spaces.
The general mechanism is unique lifting of paths through a monomorphism
which is a Kan fibration. Apply it to paths obtained by projecting lifts
from a contractible space of choices, retaining the prescribed endpoint.
-/

public section

open CategoryTheory SimplicialCategory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.Quasicategories

noncomputable section

section Inclusion

variable {C M T : SSet.{v}} (i : C ⟶ M) [Mono i] [Fibration i] (x y : C _⦋0⦌)

/-- A whole cylinder in M between selected endpoints restricts uniquely to C. -/
theorem unique_path_lift (b : Δ[1] ⊗ T ⟶ M)
    (h₀ : leftCylinderEndpoint 0 T ≫ b = SSet.const (i.app _ x))
    (h₁ : leftCylinderEndpoint 1 T ≫ b = SSet.const (i.app _ y)) :
    ∃! a : T ⟶ cylinderMappingFiber x y, (cylinderMappingFiberHomEquiv _ _ a).val ≫ i = b := by
  have sq : CommSq (SSet.const x) SSet.ι₀ i ((β_ T Δ[1]).hom ≫ b) :=
    ⟨by rw [SSet.const_comp, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, h₀]⟩
  have hi := anodyneExtensions_initialCylinder T i
    ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  obtain ⟨a⟩ := (hi.sq_hasLift sq).exists_lift
  let d := (β_ Δ[1] T).hom ≫ a.l
  have h : d ≫ i = b := by
    rw [show d = (β_ Δ[1] T).hom ≫ a.l from rfl, Category.assoc, a.fac_right,
      SymmetricCategory.symmetry_assoc]
  have s : leftCylinderEndpoint 0 T ≫ d = SSet.const x := by
    rw [← cancel_mono i, Category.assoc, h, h₀, SSet.const_comp]
  have t : leftCylinderEndpoint 1 T ≫ d = SSet.const y := by
    rw [← cancel_mono i, Category.assoc, h, h₁, SSet.const_comp]
  refine ⟨(cylinderMappingFiberHomEquiv _ _).symm ⟨d, s, t⟩, ?_, ?_⟩
  · dsimp only
    rw [Equiv.apply_symm_apply]
    exact h
  · intro k hk
    apply (cylinderMappingFiberHomEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((cancel_mono i).mp (hk.trans h.symm))

/-- Full faithfulness on actual mapping spaces, before taking components. -/
theorem isIso_paths_of_mono_fibration : IsIso (cylinderMappingFiberMap i x y) := by
  let f := cylinderMappingFiberMap i x y
  let b := cylinderMappingFiberHomEquiv (i.app _ x) (i.app _ y) (𝟙 _)
  obtain ⟨r, h, _⟩ := unique_path_lift i x y b.val b.property.1 b.property.2
  have hr : r ≫ f = 𝟙 _ := by
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    unfold f
    rw [cylinderMappingFiberMap_homEquiv]
    exact h
  have hf : Mono f := by
    constructor
    intro T a c e
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    apply (cancel_mono i).mp
    rw [← cylinderMappingFiberMap_homEquiv, ← cylinderMappingFiberMap_homEquiv, e]
  exact ⟨r, (cancel_mono f).mp (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp]), hr⟩

end Inclusion

section Paths

open PathsToFiber ContractibleLegPaths

variable {A C M D : SSet.{v}} (i : C ⟶ M) [Mono i] [Fibration i]
  (p : A ⟶ M) [Fibration p] (a : A _⦋0⦌) (x y : C _⦋0⦌)

/-- Read a strict fiber over i(y) as paths from x to y in C.
The same family of lifts computes both legs. Evaluation retains the chosen
endpoint diagram, and inclusion recovers the whole projected cylinder.
Only p(a) needs to be identified with i(x). -/
theorem fiber_selected_paths [M.KanComplex] (h : p.app _ a = i.app _ x)
    (ha : HasSimplicialHomotopyInverse (terminal.from A))
    (j : D ⟶ A) (sq : IsPullback j (stdSimplex.isTerminalObj₀.from _) p (pt (i.app _ y))) :
    ∃ (e : PathsToFiber.obj p (i.app _ y) a ⟶ D)
      (r : PathsToFiber.obj p (i.app _ y) a ⟶ cylinderMappingFiber x y),
      HasSimplicialHomotopyInverse e ∧ (monomorphisms SSet.{v}).rlp r ∧
      e ≫ j = path p (i.app _ y) a ≫ fixedSourceArrowsTarget a ∧
      ∀ {T : SSet.{v}} (u : T ⟶ PathsToFiber.obj p (i.app _ y) a),
        (cylinderMappingFiberHomEquiv _ _ (u ≫ r)).val ≫ i =
          (fixedSourceArrowsHomEquiv a (u ≫ path p (i.app _ y) a)).val ≫ p := by
  let := isFibrant_of_fibration p
  let := PathsToFiber.kan p (i.app _ y) a
  let := kan_fiber p (i.app _ y)
  let := isFibrant_of_fibration sq.isoPullback.hom
  let e := PathsToFiber.eval p (i.app _ y) a ≫ sq.isoPullback.inv
  have he : HasSimplicialHomotopyInverse e :=
    hasSimplicialHomotopyInverse_of_iso_square _ e (𝟙 _) sq.isoPullback.inv
      (Category.id_comp _).symm (inverse_eval p _ a ha)
  have k : ∃ m : cylinderMappingFiber x y ⟶ cylinderMappingFiber (p.app _ a) (i.app _ y),
      IsIso m ∧ ∀ {T : SSet.{v}} (u : T ⟶ cylinderMappingFiber x y),
        (cylinderMappingFiberHomEquiv _ _ (u ≫ m)).val =
          (cylinderMappingFiberHomEquiv _ _ u).val ≫ i := by
    generalize p.app _ a = z at h ⊢
    subst z
    exact ⟨_, isIso_paths_of_mono_fibration i x y, fun u ↦ cylinderMappingFiberMap_homEquiv i x y u⟩
  obtain ⟨m, hm, hval⟩ := k
  refine ⟨e, project p _ a ≫ inv m, he,
    (monomorphisms SSet.{v}).rlp.comp_mem _ _ (trivial_project p _ a) (rlp_of_isIso _ _),
    ?_, ?_⟩
  · unfold e
    rw [Category.assoc, sq.isoPullback_inv_fst]
    exact eval_incl _ _ _
  · intro T u
    rw [← hval, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      project_val]

end Paths

section Product

variable {X Y : SSet.{v}} (x y : (X ⊗ Y) _⦋0⦌)

/-- A pair of paths with common parameter is exactly a path of pairs. -/
theorem isIso_pair_paths : IsIso (lift (cylinderMappingFiberMap (fst X Y) x y)
    (cylinderMappingFiberMap (snd X Y) x y)) := by
  let A := cylinderMappingFiber ((fst X Y).app _ x) ((fst X Y).app _ y)
  let B := cylinderMappingFiber ((snd X Y).app _ x) ((snd X Y).app _ y)
  let p := cylinderMappingFiberMap (fst X Y) x y
  let q := cylinderMappingFiberMap (snd X Y) x y
  let a := cylinderMappingFiberHomEquiv ((fst X Y).app _ x) ((fst X Y).app _ y) (fst A B)
  let b := cylinderMappingFiberHomEquiv ((snd X Y).app _ x) ((snd X Y).app _ y) (snd A B)
  have h₀ : leftCylinderEndpoint 0 (A ⊗ B) ≫ lift a.val b.val = SSet.const x := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, a.property.1, SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, b.property.1, SSet.const_comp]
  have h₁ : leftCylinderEndpoint 1 (A ⊗ B) ≫ lift a.val b.val = SSet.const y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, a.property.2, SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, b.property.2, SSet.const_comp]
  let r := (cylinderMappingFiberHomEquiv x y).symm ⟨lift a.val b.val, h₀, h₁⟩
  have hr : r ≫ lift p q = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      apply (cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberMap_homEquiv]
      simp only [r, Equiv.apply_symm_apply]
      exact CartesianMonoidalCategory.lift_fst _ _
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      apply (cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberMap_homEquiv]
      simp only [r, Equiv.apply_symm_apply]
      exact CartesianMonoidalCategory.lift_snd _ _
  have hm : Mono (lift p q) := by
    constructor
    intro T k l e
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    apply CartesianMonoidalCategory.hom_ext
    · have h := congrArg (· ≫ fst _ _) e
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
      rw [← cylinderMappingFiberMap_homEquiv, ← cylinderMappingFiberMap_homEquiv, h]
    · have h := congrArg (· ≫ snd _ _) e
      simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
      rw [← cylinderMappingFiberMap_homEquiv, ← cylinderMappingFiberMap_homEquiv, h]
  exact ⟨r, (cancel_mono (lift p q)).mp
    (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp]), hr⟩

end Product

end

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)
local notation "J" => (jointAdjunctionRepresentatives f g : SSet)

omit [Quasicategory (sHom Y Y)] in
theorem eligibleUnitPaths (x y : U _⦋0⦌) :
    IsIso (cylinderMappingFiberMap (eligibleUnitRepresentatives f g).ι x y) := by
  let := eligibleUnitRepresentatives_fibration f g
  exact isIso_paths_of_mono_fibration _ x y

omit [Quasicategory (sHom X X)] in
theorem eligibleCounitPaths (x y : V _⦋0⦌) :
    IsIso (cylinderMappingFiberMap (eligibleCounitRepresentatives f g).ι x y) := by
  let := eligibleCounitRepresentatives_fibration f g
  exact isIso_paths_of_mono_fibration _ x y

/-- Once both endpoint pairs are jointly eligible, a path between them
consists of a unit path and a counit path with no further compatibility. -/
theorem jointRepresentativePaths (x y : J _⦋0⦌) :
    IsIso (cylinderMappingFiberMap (jointAdjunctionRepresentatives f g).ι x y ≫
      lift (cylinderMappingFiberMap (fst U V) x.val y.val)
        (cylinderMappingFiberMap (snd U V) x.val y.val)) := by
  let := jointAdjunctionRepresentatives_fibration f g
  let := isIso_paths_of_mono_fibration (jointAdjunctionRepresentatives f g).ι x y
  let := isIso_pair_paths ((jointAdjunctionRepresentatives f g).ι.app _ x)
    ((jointAdjunctionRepresentatives f g).ι.app _ y)
  change IsIso (cylinderMappingFiberMap (jointAdjunctionRepresentatives f g).ι x y ≫
    lift (cylinderMappingFiberMap (fst U V) _ _) (cylinderMappingFiberMap (snd U V) _ _))
  infer_instance

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g
local notation "k" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "l" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "m" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY

/-- Compare all three types of representative paths by the actual enriched
images. The endpoints may lie in different components. -/
theorem compareRepresentativePaths :
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap k x y)) ∧
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap l x y)) ∧
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap m x y)) := by
  let := eligibleUnitRepresentatives_kanComplex f g
  let := eligibleUnitRepresentatives_kanComplex Ff Fg
  let := eligibleCounitRepresentatives_kanComplex f g
  let := eligibleCounitRepresentatives_kanComplex Ff Fg
  let := jointAdjunctionRepresentatives_kanComplex f g
  let := jointAdjunctionRepresentatives_kanComplex Ff Fg
  refine ⟨hasSimplicialHomotopyInverse_cylinderMappingFiberMap k ?_,
    hasSimplicialHomotopyInverse_cylinderMappingFiberMap l ?_,
    hasSimplicialHomotopyInverse_cylinderMappingFiberMap m ?_⟩
  · exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY)
  · exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (hasSimplicialHomotopyInverse_eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY)
  · exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY)

end

end LeanFormalizations.InfinityCosmos
