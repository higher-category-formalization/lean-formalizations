module

import LeanFormalizations.Quasicategories.HornRestrictionAndSeparateInverse
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

open CategoryTheory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.HornRestrictionAndSeparateInverseTests

noncomputable section

-- An actual nonidentity edge of the coherent walking isomorphism has
-- supplied inverse triangles, and the construction retains both the input
-- inverse edge and the entire first supplied two-simplex.
example : hasSeparateInverseTriangles coherentIso.hom.{0} :=
  ⟨coherentIso.inv, coherentIso.inv, ⟨coherentIso.homInvId⟩, ⟨coherentIso.invHomId⟩⟩

example :
    (invStructOfSeparateTriangles coherentIso.homInvId.{0} coherentIso.invHomId).inv =
      coherentIso.inv :=
  invStructOfSeparateTriangles_inv _ _

example :
    (invStructOfSeparateTriangles coherentIso.homInvId.{0} coherentIso.invHomId).homInvId =
      coherentIso.homInvId :=
  invStructOfSeparateTriangles_homInvId _ _

-- A generic supplied pair of genuinely distinct backward edges is not
-- collapsed to raw equality. The output keeps g rather than h and has a
-- second triangle on that very g; no choice of a new inverse is allowed.
example {X : SSet} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} {g h : Edge y x}
    (a : Edge.CompStruct e g (Edge.id x))
    (b : Edge.CompStruct h e (Edge.id y)) (hne : g ≠ h) :
    (invStructOfSeparateTriangles a b).inv ≠ h := by
  rw [invStructOfSeparateTriangles_inv]
  exact hne

example {X : SSet} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} {g h : Edge y x}
    (a : Edge.CompStruct e g (Edge.id x))
    (b : Edge.CompStruct h e (Edge.id y)) :
    Nonempty (Edge.CompStruct g e (Edge.id y)) :=
  ⟨(invStructOfSeparateTriangles a b).invHomId⟩

-- A genuine nonidentity ordinary arrow in the walking arrow nerve has
-- no backward edge, so the printed invertibility condition fails.
example {x y : Fin 2} (h : x < y) :
    ¬ hasSeparateInverseTriangles (nerve.edgeMk (homOfLE h.le)) := by
  rintro ⟨g, _, _, _⟩
  exact (not_le_of_gt h) (leOfHom (nerve.homEquiv g))

-- Both actual natural restriction maps at the bottom positive dimensions.
example {X : SSet} [X.Quasicategory] (t : (Λ[2, 1] : SSet) ⟶ X) :
    ∃ f : (Δ[2] : SSet) ⟶ X, (horn 2 1).ι ≫ f = t :=
  (quasicategory_iff_innerHornRestrictionSurjective X).mp inferInstance
    0 1 (by decide) (by decide) t

example {X : SSet} [X.KanComplex] (t : (Λ[1, 0] : SSet) ⟶ X) :
    ∃ f : (Δ[1] : SSet) ⟶ X, (horn 1 0).ι ≫ f = t :=
  (kanComplex_iff_allHornRestrictionSurjective X).mp inferInstance 0 0 t

end

end LeanFormalizations.Quasicategories.HornRestrictionAndSeparateInverseTests
