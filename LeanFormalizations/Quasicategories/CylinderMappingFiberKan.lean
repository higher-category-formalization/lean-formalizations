module

public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

import LeanFormalizations.Quasicategories.FirstOuterHornPrism
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# The fixed-endpoint cylinder fiber is Kan

The first outer horn lifts by the relative prism theorem. Its specified
corner edge maps to a degenerate edge because the cylinder's endpoints
are held fixed. The left horn criterion then gives all Kan fillers.
See HTT Remark 1.2.2.5 and Proposition 1.2.5.1.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet CartesianMonoidalCategory

noncomputable section

private theorem boundaryOne_vertex_eq {d : SimplexCategoryᵒᵖ}
    (s : (∂Δ[1] : SSet.{u}).obj d) (j : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 j = stdSimplex.asOrderHom s.1 0 := by
  rcases d with ⟨⟨n⟩⟩
  change s.1 j = s.1 0
  obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range s.1).1 s.property
  have hj : s.1 j ≠ i := fun h ↦ hi ⟨j, h⟩
  have h₀ : s.1 0 ≠ i := fun h ↦ hi ⟨0, h⟩
  fin_cases i <;> omega

private def boundaryOneValues {X : SSet.{u}} (x y : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X where
  app d := ↾fun s ↦ if (stdSimplex.asOrderHom s.1) 0 = 0 then
    (SSet.const (X := (∂Δ[1] : SSet.{u})) x).app d s
  else (SSet.const (X := (∂Δ[1] : SSet.{u})) y).app d s
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro s
    have hs : (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map f s).1)) 0 = (stdSimplex.asOrderHom s.1) 0 := by
      change (stdSimplex.asOrderHom s.1) (f.unop.toOrderHom 0) = (stdSimplex.asOrderHom s.1) 0
      exact boundaryOne_vertex_eq s _
    change (if (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map f s).1)) 0 = 0 then _ else _) =
      X.map f (if (stdSimplex.asOrderHom s.1) 0 = 0 then _ else _)
    rw [hs]
    split
    · exact ConcreteCategory.congr_hom ((SSet.const (X := (∂Δ[1] : SSet.{u})) x).naturality f) s
    · exact ConcreteCategory.congr_hom ((SSet.const (X := (∂Δ[1] : SSet.{u})) y).naturality f) s

private def boundaryEndpointSimplex {d : SimplexCategoryᵒᵖ} (i : Fin 2) : (∂Δ[1] : SSet.{u}).obj d :=
  ⟨(SSet.const (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i)).app d
      (stdSimplex.objMk (OrderHom.const _ i)), by
    rcases d with ⟨⟨n⟩⟩
    exact (mem_boundary_iff_notMem_range _).2
      ⟨if i = 0 then 1 else 0, by
        rintro ⟨j, hj⟩
        change i = (if i = 0 then 1 else 0) at hj
        fin_cases i <;> contradiction⟩⟩

private theorem boundaryOne_is_endpoint {d : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj d) :
    s = boundaryEndpointSimplex ((stdSimplex.asOrderHom s.1) 0) := by
  rcases d with ⟨⟨n⟩⟩
  apply Subtype.ext
  apply stdSimplex.ext
  intro j
  exact boundaryOne_vertex_eq s j

private theorem boundaryOneValues_app_endpoint {X : SSet.{u}} (x y : X _⦋0⦌)
    (i : Fin 2) (T : SSet.{u}) {d : SimplexCategoryᵒᵖ} (a : T.obj d) :
    (boundaryOneValues x y).app d (boundaryEndpointSimplex i) =
      (SSet.const (X := T) (if i = 0 then x else y)).app d a := by
  fin_cases i <;> rfl

private theorem first_horn_cylinderMappingFiber {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) (n : ℕ)
    (a : (Λ[n + 1, 0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    ∃ b : (Δ[n + 1] : SSet.{u}) ⟶ cylinderMappingFiber x y,
      (horn (n + 1) 0).ι ≫ b = a := by
  let H : SSet.{u} := Λ[n + 1, 0]
  let D : SSet.{u} := Δ[n + 1]
  let E : SSet.{u} := Δ[1]
  let B : SSet.{u} := ∂Δ[1]
  let i : H ⟶ D := (horn (n + 1) 0).ι
  let j : B ⟶ E := (boundary 1).ι
  let square := Subcomplex.unionProd.pushoutObjObj (horn.{u} (n + 1) 0) (boundary 1)
  let given := cylinderMappingFiberHomEquiv x y a
  let h : H ⊗ E ⟶ X := (β_ H E).hom ≫ given.val
  let bnd : D ⊗ B ⟶ X := snd D B ≫ boundaryOneValues x y
  have compat : i ▷ B ≫ bnd = H ◁ j ≫ h := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a₀, s⟩
    let v : Fin 2 := (stdSimplex.asOrderHom s.1) 0
    have hs : s = boundaryEndpointSimplex v := boundaryOne_is_endpoint s
    change (boundaryOneValues x y).app d s = given.val.app d (s.1, a₀)
    rw [hs, boundaryOneValues_app_endpoint x y v H a₀]
    by_cases h₀ : v = 0
    · rw [h₀]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app given.property.1 d) a₀).symm
    · have h₁ : v = 1 := by omega
      rw [h₁]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app given.property.2 d) a₀).symm
  let glued := square.isPushout.desc bnd h compat
  let corner := firstOuterHornPrismCorner.{u} n 0
  let s₀ : B _⦋1⦌ := boundaryEndpointSimplex 0
  let p₀ : (D ⊗ B) _⦋1⦌ := (corner.1.1, s₀)
  have corner_eq : square.inl.app (op ⦋1⦌) p₀ = corner := by
    apply Subtype.ext
    change (corner.1.1, s₀.1) = corner.1
    exact Prod.ext rfl (congrArg Prod.snd (firstOuterHornPrismCorner_val n 0)).symm
  have corner_degenerate : glued.app (op ⦋1⦌) corner = (Edge.id x).edge := by
    rw [← corner_eq]
    have hg := ConcreteCategory.congr_hom
      (NatTrans.congr_app (square.isPushout.inl_desc bnd h compat) (op ⦋1⦌)) p₀
    change glued.app (op ⦋1⦌) (square.inl.app (op ⦋1⦌) p₀) = bnd.app (op ⦋1⦌) p₀ at hg
    apply hg.trans
    change (boundaryOneValues x y).app _ (boundaryEndpointSimplex 0) = _
    rw [boundaryOneValues_app_endpoint x y 0 D p₀.1, ite_eq_left rfl, Edge.id_edge]
    change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
    rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  let : (⊤_ SSet.{u}).Quasicategory := by
    let : IsIso (terminal.from (⊤_ SSet.{u})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (quasicategory_iff_innerFibration _).2
      ((innerFibration_iff _).2 (innerFibrations.of_isIso _))
  let q := terminal.from X
  have sq : CommSq glued square.ι q (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hLift : sq.HasLift := hasLift_firstOuterHornPrism_of_invStruct q n 0 sq
    ⟨(Edge.InvStruct.invStructId x).ofEq corner_degenerate.symm⟩
  obtain ⟨filler⟩ := hLift.exists_lift
  let fill : D ⊗ E ⟶ X := filler.l
  have hfill : square.ι ≫ fill = glued := filler.fac_left
  have hface : (D ◁ j) ≫ fill = bnd := by
    change ((curriedTensor SSet.{u}).obj D).map j ≫ fill = bnd
    rw [← square.inl_ι, Category.assoc, hfill, square.isPushout.inl_desc]
  have hhorn : (i ▷ E) ≫ fill = h := by
    change ((curriedTensor SSet.{u}).map i).app E ≫ fill = h
    rw [← square.inr_ι, Category.assoc, hfill, square.isPushout.inr_desc]
  let cylinder : E ⊗ D ⟶ X := (β_ E D).hom ≫ fill
  have endpoints (v : Fin 2) : leftCylinderEndpoint v D ≫ cylinder =
      SSet.const (if v = 0 then x else y) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    let bv := boundaryEndpointSimplex (d := d) v
    let w : (D ⊗ B).obj d := (s, bv)
    have hface' := ConcreteCategory.congr_hom (NatTrans.congr_app hface d) w
    change fill.app d (s, bv.1) = (boundaryOneValues x y).app d bv at hface'
    change fill.app d (s, bv.1) = _
    rw [hface']
    exact boundaryOneValues_app_endpoint x y v D s
  let lift := (cylinderMappingFiberHomEquiv x y).symm
    ⟨cylinder, endpoints 0, endpoints 1⟩
  refine ⟨lift, ?_⟩
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality]
  have hl : (cylinderMappingFiberHomEquiv x y lift).val = cylinder :=
    congrArg Subtype.val (Equiv.apply_symm_apply (cylinderMappingFiberHomEquiv x y) _)
  rw [hl]
  change E ◁ i ≫ (β_ E D).hom ≫ fill = given.val
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hhorn]
  simp [h]

/-- The actual strict mapping fiber at two fixed vertices of a quasicategory is Kan. -/
theorem cylinderMappingFiber_kanComplex {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (cylinderMappingFiber x y).KanComplex := by
  apply (leftFibrations_terminal_iff_kanComplex _).1
  let : (cylinderMappingFiber x y).Quasicategory := cylinderMappingFiber_quasicategory x y
  rintro _ _ _ @⟨n, i, hi⟩
  by_cases hZero : i = 0
  · subst i
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain ⟨lift, hlift⟩ := first_horn_cylinderMappingFiber x y n a
    exact ⟨⟨{ l := lift, fac_left := hlift, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩
  · exact mem_innerFibrations (terminal.from (cylinderMappingFiber x y)) _
      (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hZero) hi)

end

end LeanFormalizations.Quasicategories
