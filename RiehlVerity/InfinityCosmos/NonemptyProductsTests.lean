module

import RiehlVerity.InfinityCosmos.NonemptyProducts
import RiehlVerity.InfinityCosmos.InitialUniversalDiagrams
import RiehlVerity.InfinityCosmos.CotensorRestrictionIsofibration

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.NonemptyProductsTests
open DiagramLimits DiscreteDiagramProducts HomotopyTwoCategory NonemptyProducts

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (A X : C)

/-- No pre-existing binary adjunction required for the terminal object. -/
theorem point (h : Limits.IsTerminal A) :
    HasLimitsOfShape K (weight (ULift.{v} (Fin 1))) A ∧
    HasLimitsOfShape K (weight (ULift.{v} (Fin 5))) A := by
  let t := isTerminal_cotensor K h (weight Two)
  let i := h.uniqueUpToIso t
  have e : ofHom i.hom = constant K (weight Two) A := t.hom_ext _ _
  have a := InitialUniversalDiagrams.isoAdj i
  rw [e] at a
  exact ⟨NonemptyProducts.finite a _, NonemptyProducts.finite a _⟩

theorem projections (x y : of X ⟶ of A) :
    (NonemptyProducts.pair K A x y ≫ ofHom (proj K Two A ⟨false⟩) = x) ∧
    (NonemptyProducts.pair K A x y ≫ ofHom (proj K Two A ⟨true⟩) = y) :=
  ⟨pair_proj K A x y ⟨false⟩, pair_proj K A x y ⟨true⟩⟩

variable {K A X} {r : diagrams K (weight Two) A ⟶ of A}
    (a : Bicategory.Adjunction (constant K (weight Two) A) r)
local notation "x" => ofHom (proj K Three A none)
local notation "y" => ofHom (proj K Three A (some (ULift.up false)))
local notation "z" => ofHom (proj K Three A (some (ULift.up true)))
local notation "l" => mul r (mul r x y) z
local notation "q" => mul r x (mul r y z)

include a in
theorem family (d : of X ⟶ diagrams K (weight Three) A) :
    (∃ c, IsLimit K (weight Three) A d (d ≫ l) c) ∧
    (∃ c, IsLimit K (weight Three) A d (d ≫ q) c) ∧ Nonempty (d ≫ l ≅ d ≫ q) :=
  ⟨⟨_, isLimit_of_adjunction (left a).some d⟩, ⟨_, isLimit_of_adjunction (right a).some d⟩,
   ⟨whiskerLeftIso d (comparison a)⟩⟩

end
end LeanFormalizations.InfinityCosmos.NonemptyProductsTests
