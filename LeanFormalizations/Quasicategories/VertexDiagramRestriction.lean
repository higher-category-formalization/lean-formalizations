module

public import LeanFormalizations.Quasicategories.DiscreteDiagrams
public import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Restriction to the constant vertex diagram

Cisinski §3.5.7 uses the inclusion of the constant diagram on all vertices.
Internal-Hom restriction along this inclusion is an inner fibration and its
coordinate at a vertex is evaluation at that vertex.
-/

@[expose] public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The constant simplicial diagram on the set of vertices of `A`. -/
abbrev vertexDiagram (A : SSet.{u}) : SSet.{u} :=
  (SimplicialObject.const (Type u)).obj (A _⦋0⦌)

/-- The inclusion of the constant vertex diagram, given by the identity vertex assignment. -/
def vertexDiagramInclusion (A : SSet.{u}) : vertexDiagram A ⟶ A :=
  (constHomEquiv (A _⦋0⦌) A).symm id

@[simp]
theorem vertexDiagramInclusion_app_zero (A : SSet.{u}) (a : A _⦋0⦌) :
    (vertexDiagramInclusion A).app (op ⦋0⦌) a = a :=
  congrFun ((constHomEquiv (A _⦋0⦌) A).apply_symm_apply id) a

/-- A map from the constant vertex diagram that fixes vertices is the canonical inclusion. -/
theorem vertexDiagramInclusion_unique {A : SSet.{u}} (f : vertexDiagram A ⟶ A)
    (h : ∀ a : A _⦋0⦌, f.app (op ⦋0⦌) a = a) :
    f = vertexDiagramInclusion A :=
  (constHomEquiv (A _⦋0⦌) A).injective (funext fun a ↦
    (h a).trans (vertexDiagramInclusion_app_zero A a).symm)

instance mono_vertexDiagramInclusion (A : SSet.{u}) : Mono (vertexDiagramInclusion A) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  apply (CategoryTheory.mono_iff_injective _).2
  let d : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop 0
  have hvertex (a : A _⦋0⦌) : A.map d.op ((vertexDiagramInclusion A).app n a) = a :=
    (NatTrans.naturality_apply (vertexDiagramInclusion A) d.op a).symm.trans
      (vertexDiagramInclusion_app_zero A a)
  intro a b h
  exact (hvertex a).symm.trans ((congrArg (fun x ↦ A.map d.op x) h).trans (hvertex b))

/-- The actual restriction of the internal Hom to the constant vertex diagram. -/
noncomputable def vertexRestriction (A X : SSet.{u}) :
    (ihom A).obj X ⟶ (ihom (vertexDiagram A)).obj X :=
  (pre (vertexDiagramInclusion A)).app X

/-- Restriction to vertices is an inner fibration when the target is a quasicategory. -/
theorem innerFibration_vertexRestriction (A X : SSet.{u}) [X.Quasicategory] :
    SSet.InnerFibration (vertexRestriction A X) :=
  inferInstanceAs (SSet.InnerFibration ((pre (vertexDiagramInclusion A)).app X))

/-- The coordinate of restriction corresponding to a vertex is evaluation at that same vertex. -/
theorem vertexRestriction_comp_evaluation (A X : SSet.{u}) (a : A _⦋0⦌) :
    vertexRestriction A X ≫ PointwiseIsomorphisms.evaluation (vertexDiagram A) X a =
      PointwiseIsomorphisms.evaluation A X a :=
  (PointwiseIsomorphisms.evaluation_precomposition X (vertexDiagramInclusion A) a).trans
    (congrArg (PointwiseIsomorphisms.evaluation A X) (vertexDiagramInclusion_app_zero A a))

end LeanFormalizations.Quasicategories
