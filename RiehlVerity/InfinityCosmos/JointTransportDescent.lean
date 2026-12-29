module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import LeanFormalizations.Quasicategories.KanInverseChoices
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Comparing transports of joint adjunction representatives

For [Elements 2.1.1](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=54), fix a
transport on the source joint spaces. The target transport varies together
with a simplicial homotopy witnessing commutation. The resulting space
is contractible. This says nothing about a separately prescribed target
map or higher triangle fillers.

The mapping path construction and its family and point proofs generalize
[KanInverseChoices](https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/KanInverseChoices.lean#L54-L224).
The argument on components comes from
[SimplicialCategoryGeneratingLifts](https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/SimplicialCategoryGeneratingLifts.lean).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet MorphismProperty
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.JointTransportDescent

open Quasicategories Quasicategories.SimplicialMappingPath

noncomputable section

variable {K L M T : SSet.{v}} (φ : K ⟶ L) (y : K ⟶ M)

section MappingPath

local notation "F" => NatTrans.app (pre φ) M
local notation "I" => functionSpaceDiagramPoint y
local notation "A" => Functor.obj (ihom K) M

/-- Maps from L into M, with a path from their restriction to y. -/
abbrev choices := Limits.pullback (target F) I
abbrev projection := pullback.snd (target F) I
abbrev candidate := pullback.fst (target F) I ≫ source F
abbrev witness := pullback.fst (target F) I ≫ path F

local notation "P" => choices φ y
local notation "b" => candidate φ y
local notation "h" => witness φ y

theorem endpoints :
    h ≫ arrowEndpoint A 0 = b ≫ F ∧ h ≫ arrowEndpoint A 1 = projection φ y ≫ I := by
  constructor
  · rw [witness, candidate, Category.assoc, path_initial, Category.assoc]
  · rw [witness, Category.assoc]
    exact pullback.condition

theorem trivial [K.KanComplex] [L.KanComplex] [M.KanComplex]
    (hφ : HasSimplicialHomotopyInverse φ) :
    (monomorphisms SSet.{v}).rlp (projection φ y) := by
  have hf := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr hφ
  have hs := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan F).mp
    ((categoricalEquivalences_iff_pre φ).mp hf M)
  exact (monomorphisms SSet.{v}).rlp.pullback_snd _ _ (KanInverseChoices.trivial_target F hs)


/-- A family of candidate maps and a path in the mapping space with both
endpoints fixed by that family. -/
abbrev Data (T : SSet.{v}) :=
  {u : (T ⟶ (ihom L).obj M) × (T ⟶ paths A) //
    u.2 ≫ arrowEndpoint A 0 = u.1 ≫ F ∧
    u.2 ≫ arrowEndpoint A 1 = stdSimplex.isTerminalObj₀.from T ≫ I}

def assemble (z : Data φ y T) : T ⟶ P :=
  pullback.lift (pullback.lift z.val.2 z.val.1 z.property.1) (stdSimplex.isTerminalObj₀.from T)
    (by rw [target, path, pullback.lift_fst_assoc, z.property.2])

theorem assemble_spec (z : Data φ y T) :
    assemble φ y z ≫ b = z.val.1 ∧ assemble φ y z ≫ h = z.val.2 := by
  simp only [assemble, candidate, source, witness, path,
    pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc, and_self]

theorem ext {u v' : T ⟶ P} (hc : u ≫ b = v' ≫ b) (hw : u ≫ h = v' ≫ h) : u = v' := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, Category.assoc]
    exact hw
  · rw [Category.assoc, Category.assoc]
    exact hc

@[expose] def families (T : SSet.{v}) : (T ⟶ P) ≃ Data φ y T where
  toFun z := ⟨(z ≫ b, z ≫ h), by
    dsimp only
    rw [Category.assoc z h, Category.assoc z h, Category.assoc z b, (endpoints φ y).1, (endpoints φ y).2,
      ← Category.assoc z (projection φ y), stdSimplex.isTerminalObj₀.hom_ext (z ≫ projection φ y)
        (stdSimplex.isTerminalObj₀.from T)]
    exact ⟨rfl, rfl⟩⟩
  invFun := assemble φ y
  left_inv z := by
    exact ext φ y (assemble_spec φ y _).1 (assemble_spec φ y _).2
  right_inv z := by
    exact Subtype.ext (Prod.ext (assemble_spec φ y z).1 (assemble_spec φ y z).2)

theorem families_pre {U : SSet.{v}} (z : T ⟶ P) (i : U ⟶ T) :
    (families φ y U (i ≫ z)).val =
      (i ≫ (families φ y T z).val.1, i ≫ (families φ y T z).val.2) :=
  Prod.ext (Category.assoc i z b) (Category.assoc i z h)

private def pt (X Y : SSet.{v}) : (X ⟶ Y) ≃ (Δ[0] ⟶ (ihom X).obj Y) :=
  (functionSpaceVertexEquiv X Y).trans SSet.yonedaEquiv.symm

private theorem start (t : K ⊗ Δ[1] ⟶ M) :
    functionSpaceDiagramPoint (curry t) ≫ arrowEndpoint A 0 =
      functionSpaceDiagramPoint (ι₀ ≫ t) := by
  rw [← curry_fst, curry_arrowEndpoint, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, ← stdSimplex.δ_one_eq_const, ← curry_natural_left,
    whiskerLeft_δ_source, Category.assoc, curry_fst]

private theorem finish (t : K ⊗ Δ[1] ⟶ M) :
    functionSpaceDiagramPoint (curry t) ≫ arrowEndpoint A 1 =
      functionSpaceDiagramPoint (ι₁ ≫ t) := by
  rw [← curry_fst, curry_arrowEndpoint, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, ← stdSimplex.δ_zero_eq_const, ← curry_natural_left,
    whiskerLeft_δ_target, Category.assoc, curry_fst]


/-- Package a specific map and the entire homotopy cylinder. -/
def realize (d : Σ m : L ⟶ M, SSet.Homotopy (φ ≫ m) y) : Δ[0] ⟶ P :=
  assemble φ y ⟨(functionSpaceDiagramPoint d.1, functionSpaceDiagramPoint (curry d.2.h)),
    by dsimp only; rw [start, d.2.h₀, functionSpaceDiagramPoint_pre],
    by dsimp only; rw [finish, d.2.h₁, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]⟩

theorem realize_spec (d : Σ m : L ⟶ M, SSet.Homotopy (φ ≫ m) y) :
    realize φ y d ≫ b = functionSpaceDiagramPoint d.1 ∧
    realize φ y d ≫ h = functionSpaceDiagramPoint (curry d.2.h) := by
  unfold realize
  exact assemble_spec _ _ _

private theorem bijective : Function.Bijective (realize φ y) := by
  constructor
  · rintro ⟨m, σ⟩ ⟨n, τ⟩ eq
    obtain ⟨e, e'⟩ := realize_spec φ y ⟨m, σ⟩
    rw [eq, (realize_spec φ y _).1] at e
    have em : n = m := (pt L M).injective e
    subst n
    rw [eq, (realize_spec φ y _).2] at e'
    have ew : τ = σ := RelativeMorphism.Homotopy.ext
      (curry_injective ((pt Δ[1] A).injective e'))
    rw [ew]
  · intro z
    obtain ⟨m, hm⟩ := (pt L M).surjective (z ≫ b)
    obtain ⟨t, ht⟩ := (pt Δ[1] A).surjective (z ≫ h)
    change functionSpaceDiagramPoint m = _ at hm
    change functionSpaceDiagramPoint t = _ at ht
    have eq₀ := congrArg (z ≫ ·) (endpoints φ y).1
    have eq₁ := congrArg (z ≫ ·) (endpoints φ y).2
    rw [← Category.assoc z h, ← Category.assoc z b, ← hm, ← ht, ← curry_uncurry t,
      start, functionSpaceDiagramPoint_pre] at eq₀
    rw [← Category.assoc z h, ← ht, ← curry_uncurry t, finish,
      ← Category.assoc z (projection φ y), stdSimplex.isTerminalObj₀.hom_ext
        (z ≫ projection φ y) (𝟙 _), Category.id_comp] at eq₁
    let σ := simplicialHomotopyOfCylinder (uncurry t)
      ((pt K M).injective eq₀) ((pt K M).injective eq₁)
    refine ⟨⟨m, σ⟩, ext φ y ((realize_spec _ _ _).1.trans hm)
      ((realize_spec _ _ _).2.trans ?_)⟩
    change functionSpaceDiagramPoint (curry (uncurry t)) = _
    rwa [curry_uncurry]

/-- Points remember the specified comparison homotopy. -/
def points : (Δ[0] ⟶ P) ≃ Σ m : L ⟶ M, SSet.Homotopy (φ ≫ m) y :=
  (Equiv.ofBijective _ (bijective φ y)).symm

theorem points_realize (d : Σ m : L ⟶ M, SSet.Homotopy (φ ≫ m) y) :
    points φ y (realize φ y d) = d :=
  (points φ y).apply_symm_apply d



section Kan

variable [K.KanComplex] [L.KanComplex] [M.KanComplex]

theorem contractible (hφ : HasSimplicialHomotopyInverse φ) :
    HasSimplicialHomotopyInverse (projection φ y) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial φ y hφ)

theorem descended (hφ : HasSimplicialHomotopyInverse φ)
    (hy : HasSimplicialHomotopyInverse y) (m : L ⟶ M) (σ : SSet.Homotopy (φ ≫ m) y) :
    HasSimplicialHomotopyInverse m := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hφ hy ⊢
  have eq := map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) σ
  rw [Functor.map_comp] at eq
  rw [← eq] at hy
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map φ) _

end Kan

end MappingPath

private theorem homotopy_mapπ₀ {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  induction c using π₀.rec with
  | mk z =>
    have hz : π₀.mk ((ι₀ (X := X)).app _ z) = π₀.mk ((ι₁ (X := X)).app _ z) := by
      apply (SimplicialComponents.π₀ProdEquiv X Δ[1]).injective
      rw [SimplicialComponents.π₀ProdEquiv_mk, SimplicialComponents.π₀ProdEquiv_mk]
      refine Prod.ext rfl (π₀.sound (Edge.mk (stdSimplex.edge 1 0 1 (by decide)) ?_ ?_))
      · exact stdSimplex.obj₀Equiv.injective rfl
      · exact stdSimplex.obj₀Equiv.injective rfl
    have he : mapπ₀ (ι₀ ≫ H.h) (π₀.mk z) = mapπ₀ (ι₁ ≫ H.h) (π₀.mk z) :=
      congrArg (mapπ₀ H.h) hz
    simpa only [H.h₀, H.h₁] using he

open SimplicialCategory HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f f' : of X ⟶ of Y) (g g' : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (E : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (E.obj X) (E.obj X))] [Quasicategory (sHom (E.obj X) (E.obj Y))]
  [Quasicategory (sHom (E.obj Y) (E.obj X))] [Quasicategory (sHom (E.obj Y) (E.obj Y))]
  (hXX : categoricalEquivalences (E.map X X))
  (hXY : categoricalEquivalences (E.map X Y))
  (hYX : categoricalEquivalences (E.map Y X))
  (hYY : categoricalEquivalences (E.map Y Y))
  (a : (jointAdjunctionRepresentatives f g : SSet.{v}) ⟶
    (jointAdjunctionRepresentatives f' g' : SSet.{v}))

local notation "r" => jointAdjunctionRepresentativesMap f g E hXX hXY hYX hYY
local notation "s" => jointAdjunctionRepresentativesMap f' g' E hXX hXY hYX hYY
local notation "Ef" => CategoryTheory.Functor.obj (mapHom E X Y)
local notation "Eg" => CategoryTheory.Functor.obj (mapHom E Y X)

/-- The space of joint transports equipped with a comparison homotopy
lifts against every monomorphism, even for noninvertible source maps. -/
theorem joint :
    (monomorphisms SSet.{v}).rlp (projection r (a ≫ s)) ∧
    HasSimplicialHomotopyInverse (projection r (a ≫ s)) := by
  let := jointAdjunctionRepresentatives_kanComplex f g
  let := jointAdjunctionRepresentatives_kanComplex (Ef f) (Eg g)
  let := jointAdjunctionRepresentatives_kanComplex (Ef f') (Eg g')
  have hr := hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap
    f g E hXX hXY hYX hYY
  exact ⟨trivial _ _ hr, contractible _ _ hr⟩

theorem joint_equivalence
    (m : (jointAdjunctionRepresentatives (Ef f) (Eg g) : SSet.{v}) ⟶
      (jointAdjunctionRepresentatives (Ef f') (Eg g') : SSet.{v}))
    (σ : SSet.Homotopy (r ≫ m) (a ≫ s)) (ha : HasSimplicialHomotopyInverse a) :
    HasSimplicialHomotopyInverse m := by
  let := jointAdjunctionRepresentatives_kanComplex f g
  let := jointAdjunctionRepresentatives_kanComplex f' g'
  let := jointAdjunctionRepresentatives_kanComplex (Ef f) (Eg g)
  let := jointAdjunctionRepresentatives_kanComplex (Ef f') (Eg g')
  have hs := hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap
    f' g' E hXX hXY hYX hYY
  apply descended r (a ≫ s) (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap
    f g E hXX hXY hYX hYY) _ m σ
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at ha hs ⊢
  rw [Functor.map_comp]
  infer_instance

theorem joint_components
    (m : (jointAdjunctionRepresentatives (Ef f) (Eg g) : SSet.{v}) ⟶
      (jointAdjunctionRepresentatives (Ef f') (Eg g') : SSet.{v}))
    (σ : SSet.Homotopy (r ≫ m) (a ≫ s)) (c : π₀ (jointAdjunctionRepresentatives f g : SSet.{v})) :
    jointAdjunctionComponentsEquiv (Ef f') (Eg g') (mapπ₀ m (mapπ₀ r c)) =
      (mapEnriched E).mapAdjunction (jointAdjunctionComponentsEquiv f' g' (mapπ₀ a c)) := by
  rw [← mapπ₀_comp_apply, homotopy_mapπ₀ σ, mapπ₀_comp_apply,
    jointAdjunctionRepresentativesMap_components]

end

end LeanFormalizations.InfinityCosmos.JointTransportDescent
