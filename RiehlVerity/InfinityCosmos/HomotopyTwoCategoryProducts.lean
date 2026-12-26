module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import RiehlVerity.Quasicategories.HomotopyCategoryProducts

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Small products and terminal objects in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.4.5(i).
A conical product in an ∞-cosmos gives a product of the simplicial homs.
The homotopy category of this product has the strict product comparison.
The native comparison has the given projections on 1-cells and right
whiskering by those projections on 2-cells. In the empty case, each hom
into an ordinary terminal object has exactly one 1-cell and one 2-cell.

The calculations use Mathlib's
[dependent product of functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Pi/Basic.lean#L181-L193)
by Simon Hudon and Kim Morrison (copyright (c) 2020 Kim Morrison),
[transport of a limiting fan](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L463-L470)
by Kim Morrison and Bhavik Mehta (copyright (c) 2018 Kim Morrison), and
[transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched SimplicialCategory
open scoped Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

open LeanFormalizations.Quasicategories.HomotopyCategoryProducts

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {ι : Type v} {A : ι → C}

section

variable (c : Fan A) (X : C)

/-- The native hom-category functor given by the projections of an ordinary fan. -/
def productProjectionFunctor : (of X ⟶ of c.pt) ⥤ ((i : ι) → (of X ⟶ of (A i))) :=
  Functor.pi' (fun i ↦ Bicategory.postcomp (of X) (ofHom (c.proj i)))

/-- On 1-cells, the functor composes with the given projection. -/
theorem productProjectionFunctor_obj_apply (f : of X ⟶ of c.pt) (i : ι) :
    (productProjectionFunctor c X).obj f i = f ≫ ofHom (c.proj i) := rfl

/-- On 2-cells, the functor right-whiskers with the given projection. -/
theorem productProjectionFunctor_map_apply {f g : of X ⟶ of c.pt} (α : f ⟶ g) (i : ι) :
    (productProjectionFunctor c X).map α i = α ▷ ofHom (c.proj i) := rfl

/-- The ordinary product property uniquely assembles the components of a 1-cell. -/
theorem productProjectionFunctor_obj_bijective (hc : IsLimit c) :
    Function.Bijective (productProjectionFunctor c X).obj := by
  constructor
  · intro f g h
    exact Fan.IsLimit.hom_ext hc f g (congrFun h)
  · intro f
    exact ⟨Fan.IsLimit.lift hc f, funext (Fan.IsLimit.fac hc f)⟩

end

/-- Elements 1.4.5(i). The given projections uniquely assemble a family of
parallel 2-cell components between the specified 1-cells. -/
theorem productProjectionFunctor_map_bijective (K : InfinityCosmos C) (c : Fan A) (X : C)
    (hc : IsLimit c)
    (f g : of X ⟶ of c.pt) :
    Function.Bijective ((productProjectionFunctor c X).map (X := f) (Y := g)) := by
  let : HasConicalLimitsOfShape (Discrete ι) SSet.{v} C := K.products ι
  let : SSet.Quasicategory (sHom X c.pt) := K.functorSpaceQuasicategory X c.pt
  let functorSpaces : Fan (fun i ↦ sHom X (A i)) :=
    Fan.mk (sHom X c.pt) (fun i ↦ (eCoyoneda SSet.{v} X).map (c.proj i))
  let E_X := eCoyoneda SSet.{v} X
  have hlimit : IsLimit functorSpaces :=
    Fan.isLimitMapConeEquiv E_X A c (isLimitOfPreserves E_X hc)
  let F := projectionFunctor functorSpaces
  let H := homFunctor X c.pt
  let G := productProjectionFunctor c X
  -- Identify the native and simplicial projection endpoints in each coordinate.
  let E : (G.obj f ⟶ G.obj g) ≃ (F.obj (H.obj f) ⟶ F.obj (H.obj g)) :=
    Equiv.piCongrRight (fun i ↦ twoCellEquiv.trans
      ((eqToIso (postcomposition_obj X (c.proj i) f).symm).homCongr
        (eqToIso (postcomposition_obj X (c.proj i) g).symm)))
  have hcomp : E ∘ G.map (X := f) (Y := g) =
      F.map (X := H.obj f) (Y := H.obj g) ∘ twoCellEquiv := by
    funext α i
    change eqToHom (postcomposition_obj X (c.proj i) f) ≫
        (homFunctor X (A i)).map (α ▷ ofHom (c.proj i)) ≫
          eqToHom (postcomposition_obj X (c.proj i) g).symm = (postcomposition X (c.proj i)).map α
    rw [postcomposition_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hbij := projectionFunctor_map_bijective functorSpaces hlimit
    (fun i ↦ K.functorSpaceQuasicategory X (A i)) (H.obj f) (H.obj g)
  exact (Function.Bijective.of_comp_iff' E.bijective _).mp
    (hcomp.symm ▸ hbij.comp (twoCellEquiv (f := f) (g := g)).bijective)

/-- There is exactly one 1-cell into an ordinary terminal object. -/
@[instance_reducible]
def terminalHomUnique {T : C} (hT : IsTerminal T) (X : C) : Unique (of X ⟶ of T) :=
  ⟨⟨ofHom (hT.from X)⟩, fun f ↦ hT.hom_ext f (hT.from X)⟩

/-- The empty product property gives exactly one 2-cell between any two
1-cells into an ordinary terminal object. Its default is the equality cell. -/
@[instance_reducible]
def terminalTwoCellUnique (K : InfinityCosmos C) {T : C} (hT : IsTerminal T) (X : C)
    (f g : of X ⟶ of T) : Unique (f ⟶ g) := by
  let empty := Fan.mk T (fun _ : PEmpty.{v + 1} ↦ 𝟙 T)
  have hlim : IsLimit empty := Fan.IsLimit.mk empty (fun s ↦ hT.from s.pt)
    (fun _ i ↦ PEmpty.elim i) (fun _ f _ ↦ hT.hom_ext f _)
  refine ⟨⟨eqToHom (hT.hom_ext f g)⟩, fun α ↦ ?_⟩
  apply (productProjectionFunctor_map_bijective K empty X hlim f g).injective
  exact funext fun i ↦ PEmpty.elim i

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
