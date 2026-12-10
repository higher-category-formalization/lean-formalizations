import test.WalkingIsoFiltration

/-!
# The subcomplex of homotopy-invertible edges

For a quasicategory, this is the usual core at the level of simplices.
The factorization of an invertible edge is independent of the Kan
property of the core.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory Opposite
open scoped Simplicial

universe u

/-- A simplex belongs to this subcomplex when every one of its edges
represents an isomorphism in the homotopy category. -/
def homotopyIsoCore (X : SSet.{u}) : X.Subcomplex where
  obj d := { t | ∀ (a : ⦋1⦌ ⟶ d.unop) {x y : X _⦋0⦌} (e : SSet.Edge x y),
    e.edge = X.map a.op t → IsIso (SSet.HomotopyCategory.homMk e) }
  map f := by
    intro t ht a x y e he
    apply ht (a ≫ f.unop) e
    rw [op_comp, Functor.map_comp]
    exact he

private theorem isIso_homMk_of_edge_eq {X : SSet.{u}} {w x y z : X _⦋0⦌}
    (e : SSet.Edge w x) (f : SSet.Edge y z) (h : e.edge = f.edge)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk f) := by
  have h₁ : w = y := by rw [← e.src_eq, h, f.src_eq]
  have h₂ : x = z := by rw [← e.tgt_eq, h, f.tgt_eq]
  subst y
  subst z
  rwa [← SSet.Edge.ext h]

/-- A 1-simplex is in the core exactly when its class is invertible.
The constant endomorphisms of the indexing 1-simplex give identities. -/
theorem edge_mem_homotopyIsoCore_iff {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    e.edge ∈ (homotopyIsoCore X).obj (op ⦋1⦌) ↔
      IsIso (SSet.HomotopyCategory.homMk e) := by
  constructor
  · intro h
    exact h (𝟙 _) e (by simp)
  · intro he a w z f hf
    rcases SimplexCategory.eq_of_one_to_one a with ⟨i, rfl⟩ | rfl
    · let v := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e.edge
      have hv : SimplexCategory.const ⦋1⦌ ⦋1⦌ i =
          SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
        apply SimplexCategory.Hom.ext_one_left <;> rfl
      refine isIso_homMk_of_edge_eq (SSet.Edge.id v) f ?_ ?_
      · rw [hf, hv, op_comp, Functor.map_comp]
        rfl
      · rw [SSet.HomotopyCategory.homMk_id]
        infer_instance
    · exact isIso_homMk_of_edge_eq e f (by simpa using hf.symm) he

/-- The simplex representing an invertible edge factors through the core. -/
theorem invertibleEdge_factorsThrough_homotopyIsoCore {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.Edge x y) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ (homotopyIsoCore X).toSSet,
      f ≫ (homotopyIsoCore X).ι = SSet.yonedaEquiv.symm e.edge := by
  let f := SSet.yonedaEquiv.symm e.edge
  have hf : SSet.Subcomplex.range f ≤ homotopyIsoCore X := by
    rw [SSet.Subcomplex.range_eq_ofSimplex]
    apply (SSet.Subcomplex.ofSimplex_le_iff _ _).2
    simpa only [f, Equiv.apply_symm_apply] using (edge_mem_homotopyIsoCore_iff e).2 he
  exact ⟨SSet.Subcomplex.lift f hf, SSet.Subcomplex.lift_ι f hf⟩

/-- With Kan fibrancy of the core as input, the forward direction of
Rezk 38.8 follows from the walking-isomorphism attachment. -/
theorem invertibleEdge_extends_of_kanHomotopyIsoCore {X : SSet.{u}}
    [SSet.KanComplex (homotopyIsoCore X).toSSet] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    ∃ g : SSet.coherentIso ⟶ X, walkingIsoEdge ≫ g = SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨f, hf⟩ := invertibleEdge_factorsThrough_homotopyIsoCore e he
  rw [← hf]
  exact walkingIsoEdge_extends_of_kanFactor f (homotopyIsoCore X).ι

theorem homotopyIsoCore_eq_top_iff {X : SSet.{u}} :
    homotopyIsoCore X = ⊤ ↔
      ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), IsIso (SSet.HomotopyCategory.homMk e) := by
  constructor
  · intro h x y e
    apply (edge_mem_homotopyIsoCore_iff e).1
    rw [h]
    trivial
  · intro h
    apply top_unique
    intro d t _ a x y e he
    exact h e

/-- For relative sections of a one-sided fibration the subcomplex of
homotopy-invertible edges is the entire relative section space. -/
theorem homotopyIsoCore_relativeSections_eq_top_of_oneSided {A D E : SSet.{u}}
    (p : E ⟶ D) (hp : LeftFibrationLifting p ∨ RightFibrationLifting p) (a : A ⟶ D) :
    homotopyIsoCore (relativeSections p a) = ⊤ :=
  homotopyIsoCore_eq_top_iff.2 fun e =>
    (relativeSectionsOneSidedQuasicategoryAndHomotopyIsos p hp a).2
      (SSet.HomotopyCategory.homMk e)

/-- The exact equivalence of Rezk 38.8 given Kan fibrancy of the core. -/
theorem invertibleEdge_iff_coherentExtension_of_kanHomotopyIsoCore {X : SSet.{u}}
    [SSet.KanComplex (homotopyIsoCore X).toSSet] {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔
      ∃ g : SSet.coherentIso ⟶ X, walkingIsoEdge ≫ g = SSet.yonedaEquiv.symm e.edge := by
  refine ⟨invertibleEdge_extends_of_kanHomotopyIsoCore e, ?_⟩
  rintro ⟨g, hg⟩
  apply edgeIsIsoOfCoherentExtension e g
  have he := congrArg SSet.yonedaEquiv hg
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, walkingIsoEdge] using he

#print axioms homotopyIsoCore_relativeSections_eq_top_of_oneSided
#print axioms invertibleEdge_iff_coherentExtension_of_kanHomotopyIsoCore
#print axioms edge_mem_homotopyIsoCore_iff
#print axioms invertibleEdge_factorsThrough_homotopyIsoCore
#print axioms invertibleEdge_extends_of_kanHomotopyIsoCore

end HCF.RelativeSectionRestriction
