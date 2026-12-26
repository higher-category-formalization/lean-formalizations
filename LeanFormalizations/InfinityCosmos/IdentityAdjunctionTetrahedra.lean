module

public import LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra

/-!
# Two arbitrary triangle witnesses on the identity

In the [identity test](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1600#issuecomment-7981541957)
both 1-cells and both 2-cells are identities. The two triangles can still
be different. Repeating their last vertex gives the two individual fillers.
Their common-face obstruction is exactly equality of the components of
the original triangles relative to their constant boundary.
-/

public section

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Identity

open HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

private theorem repeatLast {Q : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q} (s : Side b)
    (x : Q _⦋2⦌)
    (h₃ : horn₃₂.ι₃ ≫ s.diagram = yonedaEquiv.symm x)
    (h₀ : horn₃₂.ι₀ ≫ s.diagram = yonedaEquiv.symm (Q.σ 1 (Q.δ 0 x)))
    (h₁ : horn₃₂.ι₁ ≫ s.diagram = yonedaEquiv.symm (Q.σ 1 (Q.δ 1 x))) :
    ∃ a : (extensions s) _⦋0⦌, yonedaEquiv.symm ((missing s).app _ a) ≫ triangle b =
      point _ _ (yonedaEquiv.symm x) := by
  let u : Δ[3] ⟶ Q := yonedaEquiv.symm (Q.σ 2 x)
  have face (i : Fin 4) : yonedaEquiv (stdSimplex.δ i ≫ u) = Q.δ i (Q.σ 2 x) := by
    rw [stdSimplex.yonedaEquiv_δ_comp, show yonedaEquiv u = _ from Equiv.apply_symm_apply _ _]
  have h : (horn 3 2).ι ≫ u = s.diagram := by
    apply horn.hom_ext
    intro i hi
    rw [← horn.yonedaEquiv_ι _ _ hi, ← yonedaEquiv_comp, ← yonedaEquiv_comp,
      ← Category.assoc, horn.ι_ι, face]
    obtain (rfl | rfl | rfl) : i = 0 ∨ i = 1 ∨ i = 3 := by revert i; decide
    · rw [show horn.ι _ _ _ ≫ s.diagram = _ from h₀, Equiv.apply_symm_apply]
      exact δ_comp_σ_of_le_apply (show (0 : Fin 3) ≤ (1 : Fin 2).castSucc by decide) x
    · rw [show horn.ι _ _ _ ≫ s.diagram = _ from h₁, Equiv.apply_symm_apply]
      exact δ_comp_σ_of_le_apply (show (1 : Fin 3) ≤ (1 : Fin 2).castSucc by decide) x
    · rw [show horn.ι _ _ _ ≫ s.diagram = _ from h₃, Equiv.apply_symm_apply]
      exact δ_comp_σ_succ_apply (2 : Fin 3) x
  have hd : stdSimplex.δ 2 ≫ u = yonedaEquiv.symm x := by
    apply yonedaEquiv.injective
    rw [face, Equiv.apply_symm_apply]
    exact δ_comp_σ_self_apply (2 : Fin 3) x
  rw [← hd]
  exact missing_vertex s u h

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (X : C)

local notation "i" => 𝟙 (of X)
local notation "x₀" => homEquiv' X X (𝟙 (of X))
local notation "Q" => sHom X X

@[expose] def unit : (Q).Edge x₀ (homEquiv' X X (i ≫ i)) :=
  (Edge.id x₀).ofEq rfl (congrArg (homEquiv' X X) (Category.id_comp i).symm)

@[expose] def counit : (Q).Edge (homEquiv' X X (i ≫ i)) x₀ :=
  (Edge.id x₀).ofEq (congrArg (homEquiv' X X) (Category.id_comp i).symm) rfl

private theorem degenerate (n : Fin 2) :
    (Q).σ n (Edge.id x₀).edge = (eId SSet X).app (Opposite.op ⦋2⦌) PUnit.unit := by
  change (Q).σ n ((Q).σ 0 ((eHomEquiv SSet (𝟙 X)).app _ PUnit.unit)) = _
  rw [eHomEquiv_id, ← σ_naturality_apply, ← σ_naturality_apply]
  rfl

private theorem comp :
    (sHomComp X X X).app _ ((Edge.id x₀).edge, (Edge.id x₀).edge) = (Edge.id x₀).edge := by
  have h : (Edge.id x₀).edge = (eId SSet X).app (Opposite.op ⦋1⦌) PUnit.unit := by
    change (Q).σ 0 ((eHomEquiv SSet (𝟙 X)).app _ PUnit.unit) = _
    rw [eHomEquiv_id]
    exact (σ_naturality_apply _ _ _).symm
  exact (congrArg (fun a ↦ (sHomComp X X X).app _ (a, (Edge.id x₀).edge)) h).trans
    (congrArg (fun k ↦ k.app _ (Edge.id x₀).edge) (e_id_comp SSet X X))

private theorem square (m n : Fin 2) :
    (sHomComp X X X).app _ ((Q).σ m (counit X).edge, (Q).σ n (counit X).edge) =
      (Q).σ 1 (Edge.id x₀).edge := by
  change (sHomComp X X X).app _ ((Q).σ m (Edge.id x₀).edge, (Q).σ n (Edge.id x₀).edge) = _
  rw [degenerate, degenerate, degenerate]
  exact congrArg (fun k ↦ k.app _ ((eId SSet X).app (Opposite.op ⦋2⦌) PUnit.unit))
    (e_id_comp SSet X X)

variable (α : RightFiller (𝟙 (of X)) (𝟙 (of X)) (unit X) (counit X))
  (β : LeftFiller (𝟙 (of X)) (𝟙 (of X)) (unit X) (counit X))
local notation "O" => omega i i (unit X) (counit X) α
local notation "T" => tau i i (unit X) (counit X) β
local notation "B" => rim (doubleWhisker i i (unit X)) (counitDiagonal i i (counit X)) (counit X)

private theorem rightVertex :
    ∃ a : (extensions O) _⦋0⦌, yonedaEquiv.symm ((missing O).app _ a) ≫ triangle B =
      point _ _ (yonedaEquiv.symm α.simplex) := by
  obtain ⟨h₃, h₀, h₁⟩ := omega_faces i i (unit X) (counit X) α
  apply repeatLast
  · rw [h₃, Edge.CompStruct.idCompId_simplex]
    apply congrArg yonedaEquiv.symm
    change (sHomComp X X X).app _ (α.simplex, (Q).σ 0 (Edge.id x₀).edge) = _
    rw [degenerate]
    exact congrArg (fun k ↦ k.app _ α.simplex) (e_comp_id SSet X X)
  · have h : (Q).δ 0 α.simplex = (Edge.id x₀).edge :=
      α.d₀.trans ((horizontal_edge (counit X) (Edge.id x₀)).trans (comp X))
    rw [h₀, square, h]
  · rw [h₁, α.d₁]
    exact congrArg yonedaEquiv.symm ((degenerate X 0).trans (degenerate X 1).symm)

private theorem leftVertex :
    ∃ a : (extensions T) _⦋0⦌, yonedaEquiv.symm ((missing T).app _ a) ≫ triangle B =
      point _ _ (yonedaEquiv.symm β.simplex) := by
  obtain ⟨h₃, h₀, h₁⟩ := tau_faces i i (unit X) (counit X) β
  apply repeatLast
  · rw [h₃, Edge.CompStruct.idCompId_simplex]
    apply congrArg yonedaEquiv.symm
    change (sHomComp X X X).app _ ((Q).σ 0 (Edge.id x₀).edge, β.simplex) = _
    rw [degenerate]
    exact congrArg (fun k ↦ k.app _ β.simplex) (e_id_comp SSet X X)
  · have h : (Q).δ 0 β.simplex = (Edge.id x₀).edge :=
      β.d₀.trans ((horizontal_edge (Edge.id x₀) (counit X)).trans (comp X))
    rw [h₀, square, h]
  · rw [h₁, β.d₁]
    exact congrArg yonedaEquiv.symm ((degenerate X 0).trans (degenerate X 1).symm)

/-- The same unit and counit do not remove the component test on α and β.
Here the two vertices are identified by their actual underlying simplices. -/
theorem criterion [Quasicategory (Q)] :
    ∃ a b : (middle B) _⦋0⦌,
      yonedaEquiv.symm a ≫ triangle B = point _ _ (yonedaEquiv.symm α.simplex) ∧
      yonedaEquiv.symm b ≫ triangle B = point _ _ (yonedaEquiv.symm β.simplex) ∧
      (Nonempty ((tetrahedra i i (unit X) (counit X) α β) _⦋0⦌) ↔ π₀.mk a = π₀.mk b) := by
  obtain ⟨x, hx⟩ := rightVertex X α
  obtain ⟨y, hy⟩ := leftVertex X β
  exact ⟨_, _, hx, hy, joint_iff O T x y⟩

/-- Any common based 2-simplex, even a nondegenerate one, passes the test. -/
theorem diagonal [Quasicategory (Q)]
    (a : Edge.CompStruct (Edge.id x₀) (Edge.id x₀) (Edge.id x₀)) :
    ∃ (r : RightFiller i i (unit X) (counit X)) (l : LeftFiller i i (unit X) (counit X)),
      r.simplex = a.simplex ∧ l.simplex = a.simplex ∧
      Nonempty ((tetrahedra i i (unit X) (counit X) r l) _⦋0⦌) := by
  let r : RightFiller i i (unit X) (counit X) :=
    Edge.CompStruct.mk a.simplex
      (a.d₂.trans ((horizontal_edge (Edge.id x₀) (unit X)).trans (comp X)).symm)
      (a.d₀.trans ((horizontal_edge (counit X) (Edge.id x₀)).trans (comp X)).symm) a.d₁
  let l : LeftFiller i i (unit X) (counit X) :=
    Edge.CompStruct.mk a.simplex
      (a.d₂.trans ((horizontal_edge (unit X) (Edge.id x₀)).trans (comp X)).symm)
      (a.d₀.trans ((horizontal_edge (Edge.id x₀) (counit X)).trans (comp X)).symm) a.d₁
  obtain ⟨u, v, hu, hv, h⟩ := criterion X r l
  refine ⟨r, l, rfl, rfl, h.mpr (congrArg π₀.mk ?_)⟩
  apply yonedaEquiv.symm.injective
  exact Limits.pullback.hom_ext (hu.trans hv.symm) (stdSimplex.isTerminalObj₀.hom_ext _ _)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Identity
