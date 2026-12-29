module

public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Edge homotopy classes and the fundamental category

For a quasicategory the comparison from the fundamental category to the category
of edge homotopy classes is a strict isomorphism.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}} [X.Quasicategory]

/-- The inverse comparison takes the class of an edge to its image in the
fundamental category. A triangular homotopy makes those images equal. -/
noncomputable def fromEdgeHomotopyCategory (X : SSet.{u}) [X.Quasicategory] :
    ((truncation 2).obj X).HomotopyCategory₂ ⥤ X.HomotopyCategory where
  obj x := SSet.HomotopyCategory.mk x.pt
  map {x y} := Quotient.lift (fun e ↦ Truncated.HomotopyCategory.homMk e) (by
    intro e e' he
    obtain ⟨t⟩ : Truncated.HomotopicL e e' := he
    have h := Truncated.HomotopyCategory.homMk_comp_homMk t
    rwa [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at h)
  map_id x := Truncated.HomotopyCategory.homMk_id x.pt
  map_comp := by
    rintro x y z ⟨e⟩ ⟨f⟩
    exact (Truncated.HomotopyCategory.homMk_comp_homMk (e.compStruct f)).symm

@[simp]
theorem fromEdgeHomotopyCategory_map_homMk {x y : X _⦋0⦌} (e : X.Edge x y) :
    (fromEdgeHomotopyCategory X).map (Truncated.HomotopyCategory₂.homMk e.toTruncated) =
      SSet.HomotopyCategory.homMk e := rfl

@[simp]
theorem toEdgeHomotopyCategory_map_homMk {x y : X _⦋0⦌} (e : X.Edge x y) :
    (toEdgeHomotopyCategory X).map (SSet.HomotopyCategory.homMk e) =
      Truncated.HomotopyCategory₂.homMk e.toTruncated :=
  Truncated.HomotopyCategory.lift_map_homMk _ _
    (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x)) (fun t ↦ t.homotopyCategory₂_fac)
    e.toTruncated

theorem toEdgeHomotopyCategory_comp_fromEdgeHomotopyCategory :
    toEdgeHomotopyCategory X ⋙ fromEdgeHomotopyCategory X = 𝟭 X.HomotopyCategory := by
  refine Truncated.HomotopyCategory.functor_ext (V := (truncation 2).obj X)
    (F := toEdgeHomotopyCategory X ⋙ fromEdgeHomotopyCategory X)
    (G := 𝟭 X.HomotopyCategory) (fun _ ↦ rfl) ?_
  intro x y e
  change (fromEdgeHomotopyCategory X).map
    ((toEdgeHomotopyCategory X).map (SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated e))) =
      𝟙 _ ≫ SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated e) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp, toEdgeHomotopyCategory_map_homMk]
  exact fromEdgeHomotopyCategory_map_homMk (SSet.Edge.ofTruncated e)

theorem fromEdgeHomotopyCategory_comp_toEdgeHomotopyCategory :
    fromEdgeHomotopyCategory X ⋙ toEdgeHomotopyCategory X =
      𝟭 ((truncation 2).obj X).HomotopyCategory₂ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  rintro x y ⟨e⟩
  change (toEdgeHomotopyCategory X).map (SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated e)) =
    𝟙 _ ≫ Truncated.HomotopyCategory₂.homMk e ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp, toEdgeHomotopyCategory_map_homMk]
  rfl

/-- The comparison to edge homotopy classes induces an isomorphism in `Cat`. -/
theorem isIso_toEdgeHomotopyCategory :
    IsIso (toEdgeHomotopyCategory X).toCatHom :=
  ⟨⟨(fromEdgeHomotopyCategory X).toCatHom,
    congrArg Functor.toCatHom toEdgeHomotopyCategory_comp_fromEdgeHomotopyCategory,
    congrArg Functor.toCatHom fromEdgeHomotopyCategory_comp_toEdgeHomotopyCategory⟩⟩

/-- Mathlib's edge classes identify precisely the edges related by the
source-degenerate triangles used in Cisinski's definition of `ho(X)`. -/
theorem edgeHomotopyClass_eq_iff {x y : X _⦋0⦌}
    (e e' : X.Edge x y) :
    Truncated.HomotopyCategory₂.homMk e.toTruncated =
      Truncated.HomotopyCategory₂.homMk e'.toTruncated ↔
        Nonempty (SSet.Edge.CompStruct (SSet.Edge.id x) e e') := by
  change (Quotient.mk _ e.toTruncated = Quotient.mk _ e'.toTruncated) ↔
    Truncated.HomotopicR e.toTruncated e'.toTruncated
  exact Quotient.eq_iff_equiv.trans Truncated.homotopicL_iff_homotopicR

/-- Any composition triangle computes the composite in the category of edge classes. -/
theorem edgeHomotopyClass_comp {x y z : X _⦋0⦌}
    {e : X.Edge x y} {f : X.Edge y z} {g : X.Edge x z} (t : SSet.Edge.CompStruct e f g) :
    Truncated.HomotopyCategory₂.homMk e.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk f.toTruncated =
        Truncated.HomotopyCategory₂.homMk g.toTruncated :=
  t.toTruncated.homotopyCategory₂_fac

/-- The actual adjoint of the comparison to edge homotopy classes. -/
noncomputable def edgeHomotopyNerveMap (X : SSet.{u}) [X.Quasicategory] :
    X ⟶ nerve ((truncation 2).obj X).HomotopyCategory₂ :=
  nerveAdjunction.homEquiv X _ (toEdgeHomotopyCategory X).toCatHom

/-- Under the fundamental-category/nerve adjunction the simplicial map induces
the strict comparison to edge homotopy classes. -/
theorem edgeHomotopyNerveMap_adjunct :
    (nerveAdjunction.homEquiv X (Cat.of ((truncation 2).obj X).HomotopyCategory₂)).symm
      (edgeHomotopyNerveMap X) = (toEdgeHomotopyCategory X).toCatHom :=
  (nerveAdjunction.homEquiv X (Cat.of ((truncation 2).obj X).HomotopyCategory₂)).symm_apply_apply _

private theorem truncation_nerveAdjunction_homEquiv {Y : SSet.{u}}
    {C : Type u} [SmallCategory C] (F : Y.HomotopyCategory ⥤ C) :
    (truncation 2).map (nerveAdjunction.homEquiv Y (Cat.of C) F.toCatHom) =
      Truncated.HomotopyCategory.homToNerveMk F := by
  let A := SSet.coskAdj.{u} 2
  let f := Truncated.HomotopyCategory.homToNerveMk F
  let I : nerve C ≅ (Truncated.cosk 2).obj ((truncation 2).obj (nerve C)) :=
    CategoryTheory.Nerve.cosk₂Iso.app (Cat.of C)
  have hI : I.hom = A.unit.app (nerve C) := rfl
  have h : nerveAdjunction.homEquiv Y (Cat.of C) F.toCatHom =
      A.homEquiv Y _ f ≫ I.inv := by
    refine (Adjunction.homEquiv_ofNatIsoRight_apply (A.comp Truncated.nerve₂Adj)
      CategoryTheory.Nerve.cosk₂Iso.symm (X := Y) (Y := Cat.of C) F.toCatHom).trans ?_
    change ((A.comp Truncated.nerve₂Adj).homEquiv Y (Cat.of C)) F.toCatHom ≫ I.inv = _
    refine (congrArg (fun E ↦ E F.toCatHom ≫ I.inv)
      (congrFun (congrFun (Adjunction.comp_homEquiv A Truncated.nerve₂Adj) Y) (Cat.of C))).trans ?_
    have hf : Truncated.nerve₂Adj.homEquiv ((truncation 2).obj Y) (Cat.of C) F.toCatHom = f := by
      rw [Truncated.nerve₂Adj, Adjunction.mkOfHomEquiv_homEquiv]
      rfl
    exact congrArg (fun φ ↦ A.homEquiv Y _ φ ≫ I.inv) hf
  rw [h]
  calc
    (truncation 2).map (A.homEquiv Y _ f ≫ I.inv) =
        (A.homEquiv Y _).symm ((A.homEquiv Y _ f ≫ I.inv) ≫ I.hom) := by
          simp only [Adjunction.homEquiv_counit, hI, CategoryTheory.Functor.map_comp,
            Category.assoc]
          rw [A.left_triangle_components, Category.comp_id]
    _ = f := by simp

/-- The adjoint comparison sends a vertex to that same vertex in the quotient category. -/
theorem edgeHomotopyNerveMap_app_zero (x : X _⦋0⦌) :
    (edgeHomotopyNerveMap X).app _ x = nerveEquiv.symm (.mk x) :=
  congrArg (fun φ ↦ φ.app (Opposite.op (⟨⦋0⦌, by decide⟩ :
    SimplexCategory.Truncated 2)) x)
    (truncation_nerveAdjunction_homEquiv (toEdgeHomotopyCategory X))

/-- The adjoint comparison sends an edge, with its endpoints, to its morphism class. -/
theorem edgeHomotopyNerveMap_app_edge {x y : X _⦋0⦌} (e : X.Edge x y) :
    (edgeHomotopyNerveMap X).app _ e.edge =
      ComposableArrows.mk₁ (Truncated.HomotopyCategory₂.homMk e.toTruncated) := by
  have h := congrArg (fun φ ↦ φ.app (Opposite.op (⟨⦋1⦌, by decide⟩ :
    SimplexCategory.Truncated 2)) e.edge)
    (truncation_nerveAdjunction_homEquiv (toEdgeHomotopyCategory X))
  exact h.trans ((Truncated.HomotopyCategory.homToNerveMk_app_edge
    (toEdgeHomotopyCategory X) e.toTruncated).trans
      (congrArg ComposableArrows.mk₁ (toEdgeHomotopyCategory_map_homMk e)))

/-- A simplicial map to this nerve is determined by the classes it assigns to
the actual edges. In particular this determines the map on vertices as well. -/
theorem edgeHomotopyNerveMap_unique
    (g : X ⟶ nerve ((truncation 2).obj X).HomotopyCategory₂)
    (hg : ∀ {x y : X _⦋0⦌} (e : X.Edge x y),
      g.app _ e.edge = ComposableArrows.mk₁ (Truncated.HomotopyCategory₂.homMk e.toTruncated)) :
    g = edgeHomotopyNerveMap X := by
  have h : (truncation 2).map g = (truncation 2).map (edgeHomotopyNerveMap X) := by
    apply Truncated.IsStrictSegal.hom_ext
    intro s
    let e := SSet.Edge.mk' s
    exact (hg e).trans (edgeHomotopyNerveMap_app_edge e).symm
  let C := ((truncation 2).obj X).HomotopyCategory₂
  let I : nerve C ≅ (Truncated.cosk 2).obj ((truncation 2).obj (nerve C)) :=
    CategoryTheory.Nerve.cosk₂Iso.app (Cat.of C)
  let A := SSet.coskAdj.{u} 2
  apply (cancel_mono I.hom).mp
  apply (A.homEquiv X _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h]

end LeanFormalizations.Quasicategories
