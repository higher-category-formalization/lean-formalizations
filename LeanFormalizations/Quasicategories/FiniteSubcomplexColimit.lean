module

public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The filtered diagram of finite simplicial subcomplexes

Every simplicial set is the colimit of its finite subcomplexes, with the
actual inclusions as the legs. Finite simplicial domains then factor through
one stage after applying a functor that preserves this colimit. This is the
finite-support step in a simplicial approach to HTT Lemma 5.3.1.20.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace SSet

/-- The poset of finite subcomplexes of a simplicial set. -/
abbrev FiniteSubcomplex (X : SSet.{u}) := { A : X.Subcomplex // SSet.Finite (A : SSet.{u}) }

instance {X : SSet.{u}} (A : X.FiniteSubcomplex) : SSet.Finite (A.val : SSet.{u}) := A.property

instance (X : SSet.{u}) : IsFiltered X.FiniteSubcomplex where
  nonempty := ⟨⟨⊥, finite_of_hasDimensionLT _ 0 (fun n hn ↦ (Nat.not_lt_zero n hn).elim)⟩⟩
  cocone_objs A B := by
    have finiteUnion : SSet.Finite (↑(A.val ⊔ B.val) : SSet.{u}) := by
      let U : Bool → X.Subcomplex := fun b ↦ if b then A.val else B.val
      have h : (⨆ b, U b) = A.val ⊔ B.val := by simp [U, iSup_bool_eq]
      rw [← h, finite_iSup_iff]
      intro b
      cases b
      · exact B.property
      · exact A.property
    let Z : X.FiniteSubcomplex := ⟨A.val ⊔ B.val, finiteUnion⟩
    exact ⟨Z, CategoryTheory.homOfLE (show A.val ≤ Z.val from le_sup_left),
      CategoryTheory.homOfLE (show B.val ≤ Z.val from le_sup_right), trivial⟩
  cocone_maps _ B _ _ := ⟨B, 𝟙 _, Subsingleton.elim _ _⟩

/-- The diagram of finite subcomplexes and their actual inclusions. -/
def finiteSubcomplexDiagram (X : SSet.{u}) : X.FiniteSubcomplex ⥤ SSet.{u} :=
  (show Monotone (Subtype.val : X.FiniteSubcomplex → X.Subcomplex) from fun _ _ h ↦ h).functor ⋙
    Subcomplex.toSSetFunctor

/-- The inclusions of finite subcomplexes form a cocone with vertex `X`. -/
def finiteSubcomplexCocone (X : SSet.{u}) : Cocone (finiteSubcomplexDiagram X) where
  pt := X
  ι :=
    { app := fun A ↦ A.val.ι
      naturality := fun _ _ _ ↦ rfl }

/-- The inclusion cocone exhibits `X` as the filtered colimit of its finite subcomplexes. -/
noncomputable def isColimit_finiteSubcomplexCocone (X : SSet.{u}) :
    IsColimit (finiteSubcomplexCocone X) :=
  evaluationJointlyReflectsColimits _ (fun n ↦ by
    apply Types.FilteredColimit.isColimitOf'
    · obtain ⟨n⟩ := n
      induction n using SimplexCategory.rec with | _ n =>
        intro x
        change X _⦋n⦌ at x
        let A : X.FiniteSubcomplex := ⟨Subcomplex.ofSimplex x, inferInstance⟩
        exact ⟨A, ⟨x, Subcomplex.mem_ofSimplex_obj x⟩, rfl⟩
    · intro A x y h
      have hxy : x = y := Subtype.ext h
      subst y
      exact ⟨A, 𝟙 _, rfl⟩)

/-- A finitely presentable test object factors through the image of a finite
subcomplex when the functor preserves the colimit of the inclusion diagram. -/
theorem exists_factor_finiteSubcomplex {C : Type v} [Category.{w} C]
    (F : SSet.{u} ⥤ C) {X : SSet.{u}} [PreservesColimit (finiteSubcomplexDiagram X) F]
    {A : C} [IsFinitelyPresentable.{u} A] (f : A ⟶ F.obj X) :
    ∃ (B : X.FiniteSubcomplex) (g : A ⟶ F.obj (B.val : SSet.{u})), g ≫ F.map B.val.ι = f :=
  IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves F (isColimit_finiteSubcomplexCocone X)) f

end SSet
