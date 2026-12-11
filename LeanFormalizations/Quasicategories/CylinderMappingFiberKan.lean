module

public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.Quasicategories.FirstOuterHornPrism
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The fixed-endpoint cylinder fiber is Kan

The first outer horn lifts by the relative prism theorem when the source
endpoint is fixed and the target endpoint is prescribed on the whole base.
Its specified corner edge maps to a degenerate edge at the fixed source.
The left horn criterion then gives all Kan fillers.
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

private def boundaryOneFamily {T X : SSet.{u}} (f g : T ⟶ X) : T ⊗ (∂Δ[1] : SSet.{u}) ⟶ X where
  app d := ↾fun z ↦ if (stdSimplex.asOrderHom z.2.1) 0 = 0 then f.app d z.1 else g.app d z.1
  naturality {d e} k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, s⟩
    have hs : (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1)) 0 =
        (stdSimplex.asOrderHom s.1) 0 := boundaryOne_vertex_eq s _
    change (if (stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map k s).1)) 0 = 0 then _ else _) =
      X.map k (if (stdSimplex.asOrderHom s.1) 0 = 0 then _ else _)
    rw [hs]
    split
    · exact ConcreteCategory.congr_hom (f.naturality k) a
    · exact ConcreteCategory.congr_hom (g.naturality k) a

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

private theorem boundaryOneFamily_app_endpoint {T X : SSet.{u}} (f g : T ⟶ X)
    (i : Fin 2) {d : SimplexCategoryᵒᵖ} (a : T.obj d) :
    (boundaryOneFamily f g).app d (a, boundaryEndpointSimplex i) =
      (if i = 0 then f else g).app d a := by
  fin_cases i <;> rfl

section AnodyneCylinder

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- A cylinder on the source of an anodyne map extends into a Kan complex with
the two prescribed endpoint maps on the whole target. -/
theorem exists_cylinderExtension_of_anodyne {A B Q : SSet.{u}} [Q.KanComplex]
    (i : A ⟶ B) (hi : anodyneExtensions i) (f g : B ⟶ Q)
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ Q)
    (hf : SSet.ι₀ ≫ H = i ≫ f) (hg : SSet.ι₁ ≫ H = i ≫ g) :
    ∃ K : B ⊗ (Δ[1] : SSet.{u}) ⟶ Q,
      (i ▷ (Δ[1] : SSet.{u})) ≫ K = H ∧ SSet.ι₀ ≫ K = f ∧ SSet.ι₁ ≫ K = g := by
  let j : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (boundary 1).ι
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let bnd := boundaryOneFamily f g
  have compat : (i ▷ (∂Δ[1] : SSet.{u})) ≫ bnd = (A ◁ j) ≫ H := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, s⟩
    let v : Fin 2 := (stdSimplex.asOrderHom s.1) 0
    have hs : s = boundaryEndpointSimplex v := boundaryOne_is_endpoint s
    change (boundaryOneFamily f g).app d (i.app d a, s) = H.app d (a, s.1)
    rw [hs, boundaryOneFamily_app_endpoint]
    by_cases h₀ : v = 0
    · rw [h₀]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) a).symm
    · have h₁ : v = 1 := by omega
      rw [h₁]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) a).symm
  let b := pp.isPushout.desc bnd H compat
  have hb : CommSq b pp.ι (terminal.from Q) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have lifting := anodyneExtensions_pushoutObjObjι' pp hi (terminal.from Q) (mem_fibrations _)
  obtain ⟨fill⟩ := (lifting.sq_hasLift hb).exists_lift
  let K := fill.l
  have hbnd : (B ◁ j) ≫ K = bnd := by
    change ((curriedTensor SSet.{u}).obj B).map j ≫ K = bnd
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hrel : (i ▷ (Δ[1] : SSet.{u})) ≫ K = H := by
    change ((curriedTensor SSet.{u}).map i).app (Δ[1] : SSet.{u}) ≫ K = H
    rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  have endpoint (v : Fin 2) :
      lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm v)) ≫ K = if v = 0 then f else g := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    let bv : (∂Δ[1] : SSet.{u}).obj d := boundaryEndpointSimplex v
    let pair : (B ⊗ (∂Δ[1] : SSet.{u})).obj d := (a, bv)
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hbnd d) pair
    change K.app d (a, bv.1) = (boundaryOneFamily f g).app d (a, bv) at he
    change K.app d (a, bv.1) = _
    exact he.trans (boundaryOneFamily_app_endpoint f g v a)
  exact ⟨K, hrel, endpoint 0, endpoint 1⟩

/-- An anodyne map between Kan complexes admits a strict retraction and a
simplicial homotopy of its section composite to the identity fixing the source. -/
theorem exists_relativeDeformationRetraction_of_anodyne {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i) :
    ∃ r : B ⟶ A, i ≫ r = 𝟙 A ∧
      ∃ K : B ⊗ (Δ[1] : SSet.{u}) ⟶ B,
        SSet.ι₀ ≫ K = r ≫ i ∧ SSet.ι₁ ≫ K = 𝟙 B ∧
          (i ▷ (Δ[1] : SSet.{u})) ≫ K = fst A (Δ[1] : SSet.{u}) ≫ i := by
  have sq : CommSq (𝟙 A) i (terminal.from A) (terminal.from B) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hi (terminal.from A) (mem_fibrations _)).sq_hasLift sq).exists_lift
  let r := fill.l
  have hr : i ≫ r = 𝟙 A := fill.fac_left
  obtain ⟨K, hrel, h₀, h₁⟩ :=
    exists_cylinderExtension_of_anodyne i hi (r ≫ i) (𝟙 B)
      (fst A (Δ[1] : SSet.{u}) ≫ i)
      (by rw [SSet.ι₀_fst_assoc, ← Category.assoc, hr, Category.id_comp])
      (by rw [SSet.ι₁_fst_assoc, Category.comp_id])
  exact ⟨r, hr, K, h₀, h₁, hrel⟩

end AnodyneCylinder

/-- A first outer horn of cylinders with constant source extends over the simplex
with the prescribed variable target, while keeping the source fixed. -/
theorem exists_cylinder_firstHornExtension_fixedSource {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) (n : ℕ) (target : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (c : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 1, 0] : SSet.{u}) ⟶ X)
    (hx : leftCylinderEndpoint 0 _ ≫ c = SSet.const x)
    (hy : leftCylinderEndpoint 1 _ ≫ c = (horn (n + 1) 0).ι ≫ target) :
    ∃ d : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ X,
      ((Δ[1] : SSet.{u}) ◁ (horn (n + 1) 0).ι) ≫ d = c ∧
      leftCylinderEndpoint 0 _ ≫ d = SSet.const x ∧ leftCylinderEndpoint 1 _ ≫ d = target := by
  let H : SSet.{u} := Λ[n + 1, 0]
  let D : SSet.{u} := Δ[n + 1]
  let E : SSet.{u} := Δ[1]
  let B : SSet.{u} := ∂Δ[1]
  let i : H ⟶ D := (horn (n + 1) 0).ι
  let j : B ⟶ E := (boundary 1).ι
  let square := Subcomplex.unionProd.pushoutObjObj (horn.{u} (n + 1) 0) (boundary 1)
  let h : H ⊗ E ⟶ X := (β_ H E).hom ≫ c
  let src : D ⟶ X := SSet.const x
  let bnd := boundaryOneFamily src target
  have compat : i ▷ B ≫ bnd = H ◁ j ≫ h := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a₀, s⟩
    let v : Fin 2 := (stdSimplex.asOrderHom s.1) 0
    have hs : s = boundaryEndpointSimplex v := boundaryOne_is_endpoint s
    change (boundaryOneFamily src target).app d (i.app d a₀, s) = c.app d (s.1, a₀)
    rw [hs, boundaryOneFamily_app_endpoint src target v (i.app d a₀)]
    by_cases h₀ : v = 0
    · rw [h₀]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hx d) a₀).symm
    · have h₁ : v = 1 := by omega
      rw [h₁]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hy d) a₀).symm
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
    change (boundaryOneFamily src target).app _ (p₀.1, boundaryEndpointSimplex 0) = _
    rw [boundaryOneFamily_app_endpoint src target 0 p₀.1, ite_eq_left rfl, Edge.id_edge]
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
      (if v = 0 then src else target) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    let bv := boundaryEndpointSimplex (d := d) v
    let w : (D ⊗ B).obj d := (s, bv)
    have hface' := ConcreteCategory.congr_hom (NatTrans.congr_app hface d) w
    change fill.app d (s, bv.1) = (boundaryOneFamily src target).app d (s, bv) at hface'
    change fill.app d (s, bv.1) = _
    rw [hface']
    exact boundaryOneFamily_app_endpoint src target v s
  refine ⟨cylinder, ?_, endpoints 0, endpoints 1⟩
  change E ◁ i ≫ (β_ E D).hom ≫ fill = c
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hhorn]
  simp [h]

private theorem first_horn_cylinderMappingFiber {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) (n : ℕ)
    (a : (Λ[n + 1, 0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    ∃ b : (Δ[n + 1] : SSet.{u}) ⟶ cylinderMappingFiber x y,
      (horn (n + 1) 0).ι ≫ b = a := by
  let given := cylinderMappingFiberHomEquiv x y a
  obtain ⟨c, hc, hx, hy⟩ := exists_cylinder_firstHornExtension_fixedSource x n
    (SSet.const y) given.val given.property.1 (by rw [SSet.comp_const]; exact given.property.2)
  let lift := (cylinderMappingFiberHomEquiv x y).symm ⟨c, hx, hy⟩
  refine ⟨lift, ?_⟩
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality]
  have hl : (cylinderMappingFiberHomEquiv x y lift).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply (cylinderMappingFiberHomEquiv x y) _)
  rw [hl]
  exact hc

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
