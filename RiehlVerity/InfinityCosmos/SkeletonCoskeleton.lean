module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The comparison from the skeleton to the coskeleton

[Elements C.5.2 and C.5.3](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=486).
Use Mathlib's adjoint triple and its canonical comparison, first for an
arbitrary fully faithful inclusion and then for truncated simplicial sets.

Mathlib [adjoint triples](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Triple.lean)
by Dagur Asgeirsson and Ben Eltschig (copyright 2024 Dagur Asgeirsson),
[Kan extensions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean)
by Joël Riou (copyright 2024),
[monads from adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monad/Adjunction.lean)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison),
[simplicial sets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright 2021 Kim Morrison),
[coskeleta](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialObject/Coskeletal.lean)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright 2024 Emily Riehl).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v w u t s r

namespace LeanFormalizations.SkeletonCoskeleton

noncomputable section

section

variable {B : Type u} [Category.{v} B] {A : Type t} [Category.{w} A]
    (j : B ⥤ A) [j.Full] [j.Faithful] (M : Type s) [Category.{r} M]
    [HasColimitsOfSize.{v, max u w} M] [HasLimitsOfSize.{v, max u w} M]

/-- The triple over a fully faithful inclusion. The size bounds are exactly
those for the two comma categories computing pointwise extensions. -/
def extensions : Adjunction.Triple (j.lan (H := M))
    ((CategoryTheory.Functor.whiskeringLeft B A M).obj j) (j.ran (H := M)) :=
  ⟨j.lanAdjunction M, j.ranAdjunction M⟩

def left : (j.lan (H := M)).FullyFaithful :=
  (j.lanAdjunction M).fullyFaithfulLOfIsIsoUnit

def right : (j.ran (H := M)).FullyFaithful :=
  (j.ranAdjunction M).fullyFaithfulROfIsIsoCounit

/-- The natural transformation on all diagrams on B. -/
def comparison : j.lan (H := M) ⟶ j.ran (H := M) :=
  let _ := (left j M).full
  let _ := (left j M).faithful
  (extensions j M).leftToRight

theorem invertible :
    IsIso (j.lanAdjunction M).unit ∧ IsIso (j.ranAdjunction M).counit :=
  ⟨inferInstance, inferInstance⟩

/-- The two routes around the square in C.5.3(ii). -/
theorem square (X : B ⥤ M) :
  (comparison j M).app X =
    (j.ranAdjunction M).unit.app (j.lan.obj X) ≫ inv (j.ran.map ((j.lanAdjunction M).unit.app X)) ∧
  (comparison j M).app X =
    inv (j.lan.map ((j.ranAdjunction M).counit.app X)) ≫ (j.lanAdjunction M).counit.app (j.ran.obj X) := by
  let _ := (left j M).full
  let _ := (left j M).faithful
  refine ⟨(extensions j M).leftToRight_app, ?_⟩
  rw [IsIso.eq_inv_comp]
  exact (extensions j M).map_adj₂_counit_app_leftToRight_app X

theorem restricted (X : A ⥤ M) :
    (comparison j M).app (j ⋙ X) =
      (j.lanAdjunction M).counit.app X ≫ (j.ranAdjunction M).unit.app X := by
  let _ := (left j M).full
  let _ := (left j M).faithful
  exact (extensions j M).leftToRight_app_obj (X := X)

end

open SSet

variable (n : ℕ)

/-- The skeletal condition expressed by the universal property. -/
def Skeletal (X : SSet.{u}) : Prop :=
  X.IsLeftKanExtension (𝟙 ((SimplexCategory.Truncated.inclusion n).op ⋙ X))


def simplicialTriple : Adjunction.Triple (SSet.Truncated.sk n)
    (SSet.truncation.{u} n) (SSet.Truncated.cosk n) :=
  ⟨skAdj n, coskAdj n⟩

def adjunction : SSet.sk.{u} n ⊣ SSet.cosk n :=
  (coskAdj n).comp (skAdj n)

theorem comonad :
    (skAdj.{u} n).toComonad.toFunctor = SSet.sk n ∧
    (skAdj.{u} n).toComonad.ε = (skAdj n).counit ∧
    IsIso (skAdj.{u} n).toComonad.δ :=
  ⟨rfl, rfl, inferInstanceAs (IsIso
    (Functor.whiskerRight (Functor.whiskerLeft (SSet.truncation n)
      (skAdj.{u} n).unit) (SSet.Truncated.sk n)))⟩

theorem monad :
    (coskAdj.{u} n).toMonad.toFunctor = SSet.cosk n ∧
    (coskAdj.{u} n).toMonad.η = (coskAdj n).unit ∧
    IsIso (coskAdj.{u} n).toMonad.μ :=
  ⟨rfl, rfl, inferInstanceAs (IsIso
    (Functor.whiskerRight (Functor.whiskerLeft (SSet.truncation n)
      (coskAdj.{u} n).counit) (SSet.Truncated.cosk n)))⟩

theorem skeletal_iff (X : SSet.{u}) : Skeletal n X ↔ IsIso ((skAdj n).counit.app X) :=
  (Functor.isIso_lanAdjunction_counit_app_iff (SimplexCategory.Truncated.inclusion n).op X).symm

theorem coskeletal_iff (X : SSet.{u}) :
    SimplicialObject.IsCoskeletal X n ↔ IsIso ((coskAdj n).unit.app X) :=
  SimplicialObject.isCoskeletal_iff_isIso _ _

theorem via_original (X : SSet.{u}) :
    (comparison (SimplexCategory.Truncated.inclusion n).op (Type u)).app
      ((SSet.truncation n).obj X) = (skAdj n).counit.app X ≫ (coskAdj n).unit.app X :=
  restricted _ _ X

end

end LeanFormalizations.SkeletonCoskeleton
