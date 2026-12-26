module

public import LeanFormalizations.InfinityCosmos.AdjunctionHornFamilies
public import LeanFormalizations.InfinityCosmos.RelativeJointTetrahedra
import all LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# The finite adjunction space over fixed unit and counit

For [A2 lifts §§1–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
let both triangles of *Elements* Definition 2.1.1 vary independently.
Attach the two [A2 §1 tetrahedra](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
with their actual common 013 face. The fiber over a particular pair can be empty.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift lift_snd lift_fst tensorHom_fst tensorHom_snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories
open JointTetrahedron PrescribedTriangle HornFamilies JointTetrahedron.Relative

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "B" => leftSpace f g η ε ⊗ rightSpace f g η ε
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "O" => snd L R ≫ omegaFamily f g η ε
local notation "T" => fst L R ≫ tauFamily f g η ε

theorem common :
    O ≫ extensionCoreRestriction rimInHorn (sHom Y Y) =
      T ≫ extensionCoreRestriction rimInHorn (sHom Y Y) := by
  rw [Category.assoc, Category.assoc, (omega_spec f g η ε).boundary,
    (tau_spec f g η ε).boundary, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

abbrev omegaInput : Horn ((O) ≫ extensionCoreRestriction rimInHorn (sHom Y Y)) := ⟨O, rfl⟩
abbrev tauInput : Horn ((O) ≫ extensionCoreRestriction rimInHorn (sHom Y Y)) :=
  ⟨T, (common f g η ε).symm⟩
abbrev spaceOverTriangles := solutions (omegaInput f g η ε) (tauInput f g η ε)

local notation "o₁" => omegaInput f g η ε
local notation "o₂" => tauInput f g η ε

abbrev projection := base o₁ o₂
abbrev firstDiagram := left o₁ o₂ ≫ wholeMap o₁
abbrev secondDiagram := right o₁ o₂ ≫ wholeMap o₂

theorem fibration [Quasicategory (sHom Y Y)] : Fibration (projection f g η ε) :=
  fibration_base _ _

theorem kan [Quasicategory (sHom Y Y)] : (spaceOverTriangles f g η ε).KanComplex := by
  let := kanComplex_pair f g η ε
  exact kan_solutions _ _

section Fiber

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

abbrev pair : Δ[0] ⟶ (B) :=
  lift (SSet.yonedaEquiv.symm (leftVertexEquiv f g η ε β))
    (SSet.yonedaEquiv.symm (rightVertexEquiv f g η ε α))

local notation "s₀" => omega f g η ε α
local notation "t₀" => tau f g η ε β

/-- Recover the actual joint space, with both original tetrahedra,
as the strict fiber at an ordered (left, right) pair. -/
theorem fiber :
    ∃ a : tetrahedra f g η ε α β ⟶ spaceOverTriangles f g η ε,
      IsPullback a (stdSimplex.isTerminalObj₀.from _) (projection f g η ε)
        (pair f g η ε α β) ∧
      a ≫ firstDiagram f g η ε = first s₀ t₀ ≫ full s₀ ∧
      a ≫ secondDiagram f g η ε = second s₀ t₀ ≫ full t₀ := by
  obtain ⟨a, h, l, r⟩ := base_change o₁ o₂ (constantHorn s₀) (constantHorn t₀)
    (pair f g η ε α β)
    (by change point _ _ _ = pair f g η ε α β ≫ snd _ _ ≫ omegaFamily f g η ε
        rw [pair, ← Category.assoc, lift_snd, omega_vertex])
    (by change point _ _ _ = pair f g η ε α β ≫ fst _ _ ≫ tauFamily f g η ε
        rw [pair, ← Category.assoc, lift_fst, tau_vertex])
  rw [stdSimplex.isTerminalObj₀.hom_ext (base (constantHorn s₀) (constantHorn t₀))
    (stdSimplex.isTerminalObj₀.from _)] at h
  exact ⟨a, h, l, r⟩

end Fiber

variable {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))]

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "M" => leftMap f g η ε F ⊗ₘ rightMap f g η ε F
local notation "m" => F.map Y Y
local notation "o₁'" => omegaInput Ff Fg η' ε'
local notation "o₂'" => tauInput Ff Fg η' ε'

omit [Quasicategory (sHom X Y)] [Quasicategory (sHom (F.obj X) (F.obj Y))] in
private theorem omega_post :
    O ≫ extensionCorePostcomp _ m = M ≫ snd _ _ ≫ omegaFamily Ff Fg η' ε' := by
  rw [Category.assoc, omega_natural f g η ε F, ← Category.assoc (M),
    tensorHom_snd, Category.assoc]

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom (F.obj Y) (F.obj X))] in
private theorem tau_post :
    T ≫ extensionCorePostcomp _ m = M ≫ fst _ _ ≫ tauFamily Ff Fg η' ε' := by
  rw [Category.assoc, tau_natural f g η ε F, ← Category.assoc (M),
    tensorHom_fst, Category.assoc]

/-- Simultaneous postcomposition of triangles and tetrahedra. -/
def image : spaceOverTriangles f g η ε ⟶ spaceOverTriangles Ff Fg η' ε' :=
  Relative.compare o₁ o₂ o₁' o₂' (M) m (omega_post f g η ε F) (tau_post f g η ε F)

local notation "N" => image f g η ε F

theorem image_projection :
    N ≫ projection Ff Fg η' ε' = projection f g η ε ≫ (M) :=
  compare_base _ _ _ _ _ _ _ _

theorem image_first :
    N ≫ firstDiagram Ff Fg η' ε' = firstDiagram f g η ε ≫ extensionCorePostcomp Δ[3] m := by
  unfold firstDiagram image
  exact (compare_left _ _ _ _ _ _ _ _).trans (Category.assoc _ _ _).symm

theorem image_second :
    N ≫ secondDiagram Ff Fg η' ε' = secondDiagram f g η ε ≫ extensionCorePostcomp Δ[3] m := by
  unfold secondDiagram image
  exact (compare_right _ _ _ _ _ _ _ _).trans (Category.assoc _ _ _).symm

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

theorem image_inverse (h : categoricalEquivalences (F.map X Y))
    (k : categoricalEquivalences (F.map Y X)) (l : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse N := by
  let := kanComplex_pair f g η ε
  let := kanComplex_pair Ff Fg η' ε'
  exact compare_inverse o₁ o₂ o₁' o₂' (M) m (omega_post f g η ε F) (tau_post f g η ε F)
    (hasSimplicialHomotopyInverse_pairMap f g η ε F h k) l


private theorem fixed_post {Q S : SSet.{v}} [S.Quasicategory] (p : Q ⟶ S)
    {d : (∂Δ[2] : SSet) ⟶ Q} {d' : (∂Δ[2] : SSet) ⟶ S}
    (s t : Side d) (s' t' : Side d')
    (hs : s.diagram ≫ p = s'.diagram) (ht : t.diagram ≫ p = t'.diagram)
    (k : joint s t ⟶ joint s' t')
    (hk : (unpack s' t' k).val =
      ((unpack s t (𝟙 _)).val.1 ≫ p, (unpack s t (𝟙 _)).val.2 ≫ p)) :
    k ≫ first s' t' ≫ full s' = first s t ≫ full s ≫ extensionCorePostcomp Δ[3] p ∧
    k ≫ second s' t' ≫ full t' = second s t ≫ full t ≫ extensionCorePostcomp Δ[3] p := by
  have hd : d' = d ≫ p := by rw [← s'.fixed, ← hs, ← Category.assoc, s.fixed]
  subst d'
  have es : s' = s.post p := by cases s'; cases hs; rfl
  have et : t' = t.post p := by cases t'; cases ht; rfl
  subst s' t'
  rw [← unpack_post s t (𝟙 _) p, Category.id_comp] at hk
  have eq := (unpack_bijective _ _).injective (Subtype.ext hk)
  rw [eq]
  exact ⟨jointMap_first s t p, jointMap_second s t p⟩

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "α'" => imageRight f g η ε α F
local notation "β'" => imageLeft f g η ε β F
local notation "W" => imageTetrahedraMap f g η ε α β F

omit [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
    [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
    [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))] in
theorem pair_image :
    pair f g η ε α β ≫ (M) = pair Ff Fg η' ε' α' β' := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [pair, pair, Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, lift_fst,
      SSet.yonedaEquiv_symm_comp, imageLeft, Equiv.apply_symm_apply]
  · rw [pair, pair, Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, lift_snd,
      SSet.yonedaEquiv_symm_comp, imageRight, Equiv.apply_symm_apply]

/-- The map on the identified strict fibers is the original comparison
of prescribed joint tetrahedra. -/
theorem fiber_image :
    (fiber f g η ε α β).choose ≫ N = W ≫ (fiber Ff Fg η' ε' α' β').choose := by
  obtain ⟨hs, ls, rs⟩ := (fiber f g η ε α β).choose_spec
  obtain ⟨ht, lt, rt⟩ := (fiber Ff Fg η' ε' α' β').choose_spec
  have diag := imageTetrahedraMap_diagrams f g η ε α β F (𝟙 _)
  rw [Category.id_comp] at diag
  obtain ⟨a, b⟩ := fixed_post m _ _ _ _ (omega_image f g η ε α F)
    (tau_image f g η ε β F) W diag
  apply Relative.ext o₁' o₂'
  · change _ ≫ projection Ff Fg η' ε' = _ ≫ projection Ff Fg η' ε'
    rw [Category.assoc, Category.assoc W, image_projection, ht.w, ← Category.assoc, hs.w,
      Category.assoc, pair_image, ← Category.assoc W]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · change _ ≫ firstDiagram Ff Fg η' ε' = _ ≫ firstDiagram Ff Fg η' ε'
    rw [Category.assoc, Category.assoc W, image_first, lt, ← Category.assoc, ls, a, Category.assoc]
  · change _ ≫ secondDiagram Ff Fg η' ε' = _ ≫ secondDiagram Ff Fg η' ε'
    rw [Category.assoc, Category.assoc W, image_second, rt, ← Category.assoc, rs, b, Category.assoc]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
