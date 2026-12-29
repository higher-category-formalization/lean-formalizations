module

public import RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty
public import Mathlib.CategoryTheory.Functor.OfSequence
import all RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty
import all RiehlVerity.Quasicategories.TowerHomotopyComparison

/-!
# The weak universal property of an inverse tower

[Riehl–Verity, *Elements*, Exercise 3.3.ii, p.76](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=90).
As in Proposition 3.3.1, a 1-cell into the limit is specified uniquely.
A compatible family of 2-cells lifts with prescribed endpoints. We only need
existence of this lift and joint detection of invertibility by all projections.

Mathlib [inverse sequences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/OfSequence.lean#L171-L185)
by Joël Riou (copyright 2024), [limit cones](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/IsLimit.lean#L46-L56)
by Reid Barton, Mario Carneiro, Kim Morrison and Floris van Doorn (copyright 2018 Kim Morrison),
[arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L143)
by Markus Himmel (copyright 2020),
[enriched representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
by Joël Riou (copyright 2024),
[conical limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L58)
by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright 2025 Jon Eugster),
[reflection of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L42-L45)
by Bhavik Mehta (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched Limits Opposite SimplicialCategory SSet
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TowerWeakUniversalProperty

open HomotopyTwoCategory Quasicategories.TowerHomotopyComparison

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {F : ℕᵒᵖ ⥤ C}
    (h : ∀ n, K.isofibrations (F.map (homOfLE (Nat.le_succ n)).op))
    {c : Cone F} (hc : IsLimit c) {X : C}

local notation "p" n:max => F.map (Quiver.Hom.op (homOfLE (Nat.le_succ n)))
local notation "q" n:max => c.π.app (op n)

include hc in
/-- A strictly compatible sequence of 1-cells has a unique lift. -/
theorem oneCellInduction (a : ∀ n : ℕ, of X ⟶ of (F.obj (op n)))
    (w : ∀ n, a (n + 1) ≫ ofHom (p n) = a n) :
    ∃! x : of X ⟶ of c.pt, ∀ n : ℕ, x ≫ ofHom (q n) = a n := by
  let d : Cone F := ⟨X, NatTrans.ofOpSequence (fun n ↦ a n)
    (fun n ↦ (Category.id_comp (obj := C) (a n)).trans (w n).symm)⟩
  exact ⟨ofHom (hc.lift d), fun n ↦ hc.fac d (op n), fun x hx ↦
    hc.uniq d x (fun j ↦ hx j.unop)⟩

variable {x y : of X ⟶ of c.pt}

include hc h in
/-- The projections jointly detect invertible 2-cells. -/
theorem twoCellConservativity (τ : x ⟶ y)
    (w : ∀ n : ℕ, IsIso (τ ▷ ofHom (q n))) : IsIso τ := by
  let : HasConicalLimit SSet.{v} F := K.tower F h
  let : Quasicategory (sHom X c.pt) := K.functorSpaceQuasicategory X c.pt
  let G := eCoyoneda SSet.{v} X
  have H : IsIso ((homFunctor X c.pt).map τ) := by
    apply (isIso_iff (c := G.mapCone c) (isLimitOfPreserves G hc)
      (fun n ↦ K.functorSpaceQuasicategory X _) (fun n ↦ K.representable_isofibration X (h n))
      ((homFunctor X c.pt).map τ)).mpr
    intro n
    change IsIso ((postcomposition X (show c.pt ⟶ F.obj (op n) from q n)).map τ)
    rw [← postcomp_comp_homFunctor]
    let := w n
    exact (homFunctor X (F.obj (op n))).map_isIso (τ ▷ ofHom (q n))
  exact isIso_of_reflects_iso τ (homFunctor X c.pt)

private theorem arrow_square {D : Type v} [Category.{v} D] {a b d e : D}
    {f : a ⟶ b} {g : d ⟶ e} (h : Arrow.mk f = Arrow.mk g) :
    ∃ (s : a = d) (t : b = e), f ≫ eqToHom t = eqToHom s ≫ g := by
  obtain ⟨s, t, k⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  refine ⟨s, t, ?_⟩
  rw [k]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

include hc h in
/-- A compatible family lifts between the given endpoints. Equality in the
arrow category accounts for the endpoint identifications along the tower. -/
theorem twoCellInduction (a : ∀ n : ℕ, x ≫ ofHom (q n) ⟶ y ≫ ofHom (q n))
    (w : ∀ n, Arrow.mk (a (n + 1) ▷ ofHom (p n)) = Arrow.mk (a n)) :
    ∃ τ : x ⟶ y, ∀ n : ℕ, τ ▷ ofHom (q n) = a n := by
  let : HasConicalLimit SSet.{v} F := K.tower F h
  let : Quasicategory (sHom X c.pt) := K.functorSpaceQuasicategory X c.pt
  let G := eCoyoneda SSet.{v} X
  let r (n : ℕ) : c.pt ⟶ F.obj (op n) := q n
  let b (n : ℕ) := eqToHom (postcomposition_obj X (r n) x) ≫
    (homFunctor X (F.obj (op n))).map (a n) ≫ eqToHom (postcomposition_obj X (r n) y).symm
  have hb (n : ℕ) : Arrow.mk (b n) = Arrow.mk ((homFunctor X (F.obj (op n))).map (a n)) :=
    (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨postcomposition_obj X (r n) x, postcomposition_obj X (r n) y, rfl⟩
  have hw (n : ℕ) : Arrow.mk ((mapHomotopyCategory (G.map (p n))).map (b (n + 1))) =
      Arrow.mk (b n) := by
    let : Quasicategory (sHom X (F.obj (op (n + 1)))) := K.functorSpaceQuasicategory X _
    exact (congrArg (mapHomotopyCategory (G.map (p n))).mapArrow.obj (hb (n + 1))).trans <|
      (postcomp_arrow X (p n) (a (n + 1))).symm.trans <|
        (congrArg (homFunctor X (F.obj (op n))).mapArrow.obj (w n)).trans (hb n).symm
  have e (n : ℕ) := arrow_square (hw n)
  obtain ⟨t, ht⟩ := lift_family (c := G.mapCone c) (isLimitOfPreserves G hc)
    (fun n ↦ K.functorSpaceQuasicategory X _) (fun n ↦ K.representable_isofibration X (h n))
    (x := (homFunctor X c.pt).obj x) (y := (homFunctor X c.pt).obj y) b
    (fun n ↦ (e n).choose) (fun n ↦ (e n).choose_spec.choose) (fun n ↦ (e n).choose_spec.choose_spec)
  let τ : x ⟶ y := twoCellEquiv.symm t
  have H : (homFunctor X c.pt).map τ = t := twoCellEquiv.apply_symm_apply t
  refine ⟨τ, fun n ↦ ?_⟩
  apply (homFunctor X (F.obj (op n))).map_injective
  apply (Arrow.mk_inj _ _).mp
  refine (postcomp_arrow X (r n) τ).trans ?_
  change Arrow.mk ((mapHomotopyCategory (G.map (r n))).map ((homFunctor X c.pt).map τ)) = _
  rw [H]
  exact (congrArg Arrow.mk (ht n)).trans (hb n)

end LeanFormalizations.InfinityCosmos.TowerWeakUniversalProperty
