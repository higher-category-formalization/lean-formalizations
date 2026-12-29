module

public import LeanFormalizations.Quasicategories.RightFibrationCategory
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import Mathlib.CategoryTheory.Quotient
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Strict triangles modulo homotopy over a simplicial base

[HTT 2.2.3.6(b)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L531-L550)
uses one inverse triangle and two homotopies in the simplicial slice. Here these witnesses
characterize isomorphisms in the ordinary component category of right fibrations. For an
arbitrary shape and a right-fibrant coefficient, the components of the section space are
exactly the over-base homotopy classes (Cisinski 4.1.16, proof, printed pp. 142–143).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial MonoidalClosed

universe u v

namespace LeanFormalizations.Quasicategories

noncomputable section

namespace SimplicialComponents

variable (C : Type v) [Category.{u} C] [SimplicialCategory C]

/-- Send a strict map to the component of its enriched unit point. -/
def projection : C ⥤ ComponentCategory.{u} C where
  obj := of
  map {A B} f := homMk (SimplicialCategory.homEquiv' A B f)
  map_id A := by
    change homMk ((eHomEquiv SSet (𝟙 A)).app _ PUnit.unit) = _
    rw [eHomEquiv_id, homMk_id]
  map_comp {A B D} f g := by
    rw [homMk_comp]
    apply congrArg homMk
    change (eHomEquiv SSet (f ≫ g)).app _ PUnit.unit = _
    rw [eHomEquiv_comp]
    rfl

instance projection_full : (projection C).Full where
  map_surjective {A B} h := by
    obtain ⟨x, rfl⟩ := homMk_surjective A B h
    exact ⟨(SimplicialCategory.homEquiv' A B).symm x,
      congrArg homMk ((SimplicialCategory.homEquiv' A B).apply_symm_apply x)⟩

instance projection_essSurj : (projection C).EssSurj := ⟨fun x ↦ ⟨x, ⟨Iso.refl _⟩⟩⟩

end SimplicialComponents

open scoped SectionEnrichedSlice

namespace SectionEnrichedSlice

variable {S : SSet.{u}} {A B : Over S}

/-- A homotopy of strict triangles has the original base map throughout the cylinder. -/
def HomotopicOver (f g : A ⟶ B) : Prop :=
  ∃ H : SSet.Homotopy f.left g.left, H.h ≫ B.hom = fst A.left Δ[1] ≫ A.hom

/-- The vertex of the actual section space represented by a strict slice map. -/
abbrev mapVertex (f : A ⟶ B) : (sectionSpace B.hom A.hom) _⦋0⦌ :=
  SimplicialCategory.homEquiv' A B f

private abbrev pin (i : Fin 2) : 𝟙_ SSet.{u} ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm i)

private theorem src_pin {Y : SSet.{u}} (a : (Δ[1] : SSet) ⟶ Y) :
    Y.δ 1 (yonedaEquiv a) = Y.unitHomEquiv (pin 0 ≫ a) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  rw [stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  rfl

private theorem tgt_pin {Y : SSet.{u}} (a : (Δ[1] : SSet) ⟶ Y) :
    Y.δ 0 (yonedaEquiv a) = Y.unitHomEquiv (pin 1 ≫ a) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  rfl

private theorem point_val (f : A ⟶ B) :
    (sectionSpaceHomEquiv B.hom A.hom _ (eHomEquiv SSet f)).val = (ρ_ A.left).hom ≫ f.left := by
  let F := sectionSpaceFibers S
  change uncurry (F.point f ≫ F.ι A B) = _
  rw [F.point_ι, enrichedOrdinaryCategorySelf_homEquiv, curry', uncurry_curry]

private theorem endpoint_iff (a : (Δ[1] : SSet) ⟶ sectionSpace B.hom A.hom) (f : A ⟶ B)
    (i : Fin 2) (endpt : A.left ⟶ A.left ⊗ Δ[1])
    (w : A.left ◁ pin i = (ρ_ A.left).hom ≫ endpt) :
    (sectionSpace B.hom A.hom).unitHomEquiv (pin i ≫ a) = mapVertex f ↔
      endpt ≫ (sectionSpaceHomEquiv B.hom A.hom _ a).val = f.left := by
  change _ = (sectionSpace B.hom A.hom).unitHomEquiv (eHomEquiv SSet f) ↔ _
  erw [Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    have eq := congrArg (fun k ↦ (sectionSpaceHomEquiv B.hom A.hom _ k).val) h
    rw [sectionSpaceHomEquiv_comp_parameter, point_val, w, Category.assoc] at eq
    exact (cancel_epi (ρ_ A.left).hom).mp eq
  · intro h
    apply (sectionSpaceHomEquiv B.hom A.hom _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, point_val, w, Category.assoc, h]

private theorem pin₀ (X : SSet.{u}) : X ◁ pin 0 = (ρ_ X).hom ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pin, CartesianMonoidalCategory.rightUnitor_hom]

private theorem pin₁ (X : SSet.{u}) : X ◁ pin 1 = (ρ_ X).hom ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [pin, CartesianMonoidalCategory.rightUnitor_hom]

/-- An oriented edge of the section space is precisely an over-base cylinder with the
specified endpoints. No fibrancy is needed to translate a single edge. -/
theorem nonempty_edge_iff_homotopicOver (f g : A ⟶ B) :
    Nonempty (Edge (mapVertex f) (mapVertex g)) ↔ HomotopicOver f g := by
  constructor
  · rintro ⟨e⟩
    let a := yonedaEquiv.symm e.edge
    have h₀ : (sectionSpace B.hom A.hom).unitHomEquiv (pin 0 ≫ a) = mapVertex f := by
      rw [← src_pin]; simpa only [a, Equiv.apply_symm_apply] using e.src_eq
    have h₁ : (sectionSpace B.hom A.hom).unitHomEquiv (pin 1 ≫ a) = mapVertex g := by
      rw [← tgt_pin]; simpa only [a, Equiv.apply_symm_apply] using e.tgt_eq
    let H := sectionSpaceHomEquiv B.hom A.hom _ a
    exact ⟨{ h := H.val, h₀ := (endpoint_iff a f 0 ι₀ (pin₀ _)).1 h₀,
             h₁ := (endpoint_iff a g 1 ι₁ (pin₁ _)).1 h₁,
             rel := by ext n x; exact x.1.property.elim }, H.property⟩
  · rintro ⟨H, hH⟩
    let a := (sectionSpaceHomEquiv B.hom A.hom Δ[1]).symm ⟨H.h, hH⟩
    have ha : (sectionSpaceHomEquiv B.hom A.hom _ a).val = H.h := by
      simp only [a, Equiv.apply_symm_apply]
    refine ⟨Edge.mk (yonedaEquiv a) ((src_pin a).trans ((endpoint_iff a f 0 ι₀ (pin₀ _)).2 ?_))
      ((tgt_pin a).trans ((endpoint_iff a g 1 ι₁ (pin₁ _)).2 ?_))⟩
    · rw [ha]; exact H.h₀
    · rw [ha]; exact H.h₁

private theorem edge_of_eq_components {Y : SSet.{u}} [Y.KanComplex] {x y : Y _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (Edge x y) := by
  have : IsGroupoid Y.HomotopyCategory := ((kanComplex_iff_quasicategory_and_isGroupoid Y).1 inferInstance).2
  have path : Nonempty (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
    have chain := (π₀.mk_eq_mk_iff x y).1 h
    clear h
    induction chain with
    | rel _ _ e => exact ⟨HomotopyCategory.homMk e.some⟩
    | refl => exact ⟨𝟙 _⟩
    | symm _ _ _ ih => exact ⟨inv ih.some⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom path.some
  exact ⟨e⟩

/-- With right-fibrant coefficient and arbitrary shape, equality of components is witnessed
by a single cylinder in the requested direction, not merely a zigzag of cylinders. -/
theorem component_eq_iff_homotopicOver (f g : A ⟶ B) (hb : rightFibrations B.hom) :
    π₀.mk (mapVertex f) = π₀.mk (mapVertex g) ↔ HomotopicOver f g := by
  let : (sectionSpace B.hom A.hom).KanComplex := kanComplex_sectionSpace_right hb _
  exact ⟨fun h ↦ (nonempty_edge_iff_homotopicOver f g).1 (edge_of_eq_components h),
    fun h ↦ π₀.sound ((nonempty_edge_iff_homotopicOver f g).2 h).some⟩

end SectionEnrichedSlice

namespace RightFibrationCategory

open SimplicialComponents
variable {S : SSet.{u}}

/-- The kernel of the component projection on actual strict RFib triangles. -/
theorem projection_map_eq_iff {A B : RightFibrationCategory S} (f g : A ⟶ B) :
    (projection (RightFibrationCategory S)).map f = (projection _).map g ↔
      SectionEnrichedSlice.HomotopicOver f.hom g.hom :=
  SectionEnrichedSlice.component_eq_iff_homotopicOver f.hom g.hom B.property

/-- The relation used to form the ordinary category quotient. -/
def cylinderRelation (S : SSet.{u}) : HomRel (RightFibrationCategory S) :=
  fun _ _ f g ↦ SectionEnrichedSlice.HomotopicOver f.hom g.hom

private theorem cylinderRelation_eq (S : SSet.{u}) :
    cylinderRelation S = (projection (RightFibrationCategory S)).homRel := by
  funext A B f g
  exact propext (projection_map_eq_iff f g).symm

variable (S) in
/-- The comparison out of the Mathlib category quotient by actual over-base cylinders. -/
def quotientToComponents : CategoryTheory.Quotient (cylinderRelation S) ⥤
    ComponentCategory.{u} (RightFibrationCategory S) :=
  CategoryTheory.Quotient.lift _ (projection _) (fun _ _ f g ↦ (projection_map_eq_iff f g).2)

instance quotientToComponents_isEquivalence : (quotientToComponents S).IsEquivalence := by
  unfold quotientToComponents
  generalize_proofs h
  revert h
  rw [cylinderRelation_eq]
  intro h
  infer_instance

/-- The canonical projection factors through the comparison, on objects as well as maps. -/
theorem quotientToComponents_spec (S : SSet.{u}) :
    CategoryTheory.Quotient.functor (cylinderRelation S) ⋙ quotientToComponents S =
      projection (RightFibrationCategory S) := CategoryTheory.Quotient.lift_spec ..

/-- On representatives the quotient equivalence is the original component projection. -/
theorem quotientToComponents_map {A B : RightFibrationCategory S} (f : A ⟶ B) :
    (quotientToComponents S).map ((CategoryTheory.Quotient.functor (cylinderRelation S)).map f) =
      (projection _).map f := rfl

/-- A component is invertible exactly when one strict reverse triangle admits both relative
homotopies to the respective identities (HTT 2.2.3.6(b)). -/
theorem isIso_projection_map_iff {A B : RightFibrationCategory S} (f : A ⟶ B) :
    IsIso ((projection _).map f) ↔ ∃ r : B ⟶ A,
      SectionEnrichedSlice.HomotopicOver (f ≫ r).hom (𝟙 A.obj) ∧
      SectionEnrichedSlice.HomotopicOver (r ≫ f).hom (𝟙 B.obj) := by
  let P := projection (RightFibrationCategory S)
  constructor
  · intro h
    let r := P.preimage (inv (P.map f))
    refine ⟨r, (projection_map_eq_iff _ _).1 ?_, (projection_map_eq_iff _ _).1 ?_⟩
    · change P.map (f ≫ r) = P.map (𝟙 A)
      rw [P.map_comp, P.map_id, show P.map r = _ from P.map_preimage _, IsIso.hom_inv_id]
    · change P.map (r ≫ f) = P.map (𝟙 B)
      rw [P.map_comp, P.map_id, show P.map r = _ from P.map_preimage _, IsIso.inv_hom_id]
  · rintro ⟨r, h, k⟩
    refine ⟨⟨P.map r, ?_, ?_⟩⟩
    · rw [← P.map_comp, (projection_map_eq_iff (f ≫ r) (𝟙 A)).2 h]
      exact P.map_id A
    · rw [← P.map_comp, (projection_map_eq_iff (r ≫ f) (𝟙 B)).2 k]
      exact P.map_id B

end RightFibrationCategory
end
end LeanFormalizations.Quasicategories
