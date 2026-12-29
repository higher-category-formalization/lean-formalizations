module

public import LeanFormalizations.CategoryTheory.RelativeIntervalRectification
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# The homotopy in the factorization category

The two endpoints of a relative cylinder agree after localization *under the old
source and over the prescribed base*. For the model structure created on underlying
arrows this supplies both left and right homotopy relations on cofibrant-to-fibrant
maps in that very category. The model structure is selected locally, not globally.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe v u

namespace LeanFormalizations.RelativeInterval

variable {M : Type u} [Category.{v} M] [ModelCategory M]
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The undercategory model, transported from the opposite slice; all three morphism
classes are tested on `f.right`. No new global instance. -/
@[instance_reducible] def underModel (A : M) : ModelCategory (Under A) := by
  let : CategoryWithCofibrations (Under A) := ⟨(cofibrations M).under⟩
  let : CategoryWithFibrations (Under A) := ⟨(fibrations M).under⟩
  let : CategoryWithWeakEquivalences (Under A) := ⟨(weakEquivalences M).under⟩
  exact ModelCategory.transport ((opOpEquivalence (Under A)).symm.trans (Over.opEquivOpUnder A).op.symm) rfl rfl rfl

/-- Under the transported coslice model (Cisinski 2.2.6(c)), each of the three
classes is created by the actual forgetful functor. -/
theorem under_classes {A : M} {U V : Under A} (r : U ⟶ V) :
    letI := underModel A
    (Cofibration r ↔ Cofibration r.right) ∧ (Fibration r ↔ Fibration r.right) ∧
      (WeakEquivalence r ↔ WeakEquivalence r.right) := by
  let := underModel A
  exact ⟨⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩, ⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩,
    ⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩⟩

/-- Select the undercategory of the marked object in the slice. -/
@[instance_reducible] def factorModel {A D : M} (s : A ⟶ D) : ModelCategory (Factors s) := underModel (Over.mk s)

variable {A D : M} {s : A ⟶ D}
local instance : ModelCategory (Factors s) := factorModel s

/-- These are the classes on the actual underlying morphisms, not separately assumed
lifting properties in the under–over category. -/
theorem factor_classes {U V : Factors s} (r : U ⟶ V) :
    (Cofibration r ↔ Cofibration r.right.left) ∧ (Fibration r ↔ Fibration r.right.left) ∧
      (WeakEquivalence r ↔ WeakEquivalence r.right.left) := by
  refine ⟨⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩, ⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩, ⟨fun h ↦ ⟨h.mem⟩, fun h ↦ ⟨h.mem⟩⟩⟩

/-- Cofibrancy means that the *old inclusion* is a cofibration. -/
theorem factor_cofibrant (U : Factors s) : IsCofibrant U ↔ Cofibration U.hom.left := by
  let I : Factors s := Under.mk (𝟙 (Over.mk s))
  let a : I ⟶ U := Under.homMk U.hom (Category.id_comp _)
  exact (isCofibrant_iff_of_isInitial a Under.mkIdInitial).trans (factor_classes a).1

/-- Fibrancy means that the map to the *prescribed base* is a fibration. -/
theorem factor_fibrant (V : Factors s) : IsFibrant V ↔ Fibration V.right.hom := by
  let T : Factors s := Under.mk (Over.homMk (U := Over.mk s) (V := Over.mk (𝟙 D)) s (Category.comp_id _))
  let t (Y : Factors s) : Y ⟶ T := Under.homMk (Over.homMk Y.right.hom (Category.comp_id _))
    (Over.OverMorphism.ext (Over.w Y.hom))
  have ht : IsTerminal T := IsTerminal.ofUniqueHom t (fun Y f ↦ Under.UnderMorphism.ext
    (Over.OverMorphism.ext (by
      have h := Over.w f.right
      change f.right.left ≫ 𝟙 D = Y.right.hom at h
      exact (Category.comp_id f.right.left).symm.trans h)))
  exact (isFibrant_iff_of_isTerminal (t V) ht).trans (factor_classes (t V)).2.1

/-- For the ordinary cofibration/fibration inputs the relative homotopy certifies the
left and right homotopy relations in the actual factorization category. -/
theorem RelativeHomotopy.factor_homotopies {U V : Factors s} {f g : U ⟶ V} [Cofibration U.hom.left]
    [Fibration V.right.hom] (H : RelativeHomotopy U.hom.left V.right.hom U.right.hom f.right.left g.right.left) :
    LeftHomotopyRel f g ∧ RightHomotopyRel f g := by
  let : IsCofibrant U := (factor_cofibrant U).2 inferInstance
  let : IsFibrant V := (factor_fibrant V).2 inferInstance
  let W := weakEquivalences (Factors s)
  have e := H.map_eq W.Q (fun r hr ↦ W.Q_inverts r (((factor_classes r).2.2.mpr hr).mem))
  exact ⟨(LeftHomotopyRel.iff_map_eq W.Q U V).2 e, (RightHomotopyRel.iff_map_eq W.Q U V).2 e⟩

end
end LeanFormalizations.RelativeInterval
