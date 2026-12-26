module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces

/-!
# The common-face obstruction for two chosen adjunction triangles

The finite external version of [A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#1-statement-and-conventions)
uses the two tetrahedra in the endomorphism quasicategory of the counit.
We take the right triangle for α and the left one for β. The two horns
have a common rim on face 013. Neither a choice of that face nor a
continuation to the full walking adjunction is assumed.

We use the Mathlib APIs for [horn gluing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L427)
by Joël Riou and Nick Ward and for [triangles](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L161-L251)
by Joël Riou and Arnoud van der Leer (Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

section Horn

variable {Q : SSet.{v}} {p q z : Q _⦋0⦌}
  {a : Q.Edge p q} {k : Q.Edge q p} {d : Q.Edge q z} {e : Q.Edge p z}
  (A : Edge.CompStruct a k (Edge.id p)) (B : Edge.CompStruct k e d)

private theorem side_eq {x : Q _⦋2⦌} {i : Fin 3} {y : Q _⦋1⦌} (h : Q.δ i x = y) :
    stdSimplex.δ i ≫ yonedaEquiv.symm x = yonedaEquiv.symm y := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

private theorem edge01 :
    boundary.ι 2 ≫ rimInHorn.{v} = stdSimplex.δ 2 ≫ horn₃₂.ι₃ := by
  rw [← cancel_mono (horn 3 2).ι, Category.assoc, rimInHorn_ι,
    ← Category.assoc, boundary.ι_ι, Category.assoc, horn₃₂.ι₃, horn.ι_ι]
  exact (stdSimplex.δ_comp_δ (show (2 : Fin 3) ≤ 2 by decide)).symm

private theorem edge13 :
    boundary.ι 0 ≫ rimInHorn.{v} = stdSimplex.δ 1 ≫ horn₃₂.ι₀ := by
  rw [← cancel_mono (horn 3 2).ι, Category.assoc, rimInHorn_ι,
    ← Category.assoc, boundary.ι_ι, Category.assoc, horn₃₂.ι₀, horn.ι_ι]
  have h := stdSimplex.{v}.δ_comp_δ (show (0 : Fin 3) ≤ 1 by decide)
  rw [show (1 : Fin 3).succ = 2 by decide, show (0 : Fin 3).castSucc = 0 by decide] at h
  exact h

private theorem edge03 :
    boundary.ι 1 ≫ rimInHorn.{v} = stdSimplex.δ 1 ≫ horn₃₂.ι₁ := by
  rw [← cancel_mono (horn 3 2).ι, Category.assoc, rimInHorn_ι,
    ← Category.assoc, boundary.ι_ι, Category.assoc, horn₃₂.ι₁, horn.ι_ι]
  have h := stdSimplex.{v}.δ_comp_δ (show (1 : Fin 3) ≤ 1 by decide)
  rw [show (1 : Fin 3).succ = 2 by decide, show (1 : Fin 3).castSucc = 1 by decide] at h
  exact h

/-- Face 012 has a degenerate long edge. Face 023 repeats the source of e. -/
def prescribedSide : Side (rim a d e) where
  diagram := horn₃₂.desc (yonedaEquiv.symm B.simplex)
    (yonedaEquiv.symm (Edge.CompStruct.idComp e).simplex) (yonedaEquiv.symm A.simplex)
    ((side_eq (Edge.CompStruct.idComp e).d₂).trans (side_eq A.d₁).symm)
    ((side_eq B.d₂).trans (side_eq A.d₀).symm)
    ((side_eq B.d₀).trans (side_eq (Edge.CompStruct.idComp e).d₀).symm)
  fixed := by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc]
    obtain (rfl | rfl | rfl) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · rw [edge13, Category.assoc, horn₃₂.ι₀_desc, rim₀, side_eq B.d₁]
    · rw [edge03, Category.assoc, horn₃₂.ι₁_desc, rim₁, side_eq (Edge.CompStruct.idComp e).d₁]
    · rw [edge01, Category.assoc, horn₃₂.ι₃_desc, rim₂, side_eq A.d₂]

end Horn

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {W X Y Z : C}

local notation "V" => SimplicialCategory.homEquiv'
private abbrev deg (x y : C) (a : of x ⟶ of y) := (Edge.id (V x y a)).edge

private abbrev prodOne (a : (sHom X Y) _⦋1⦌) (b : (sHom Y Z) _⦋1⦌) :=
  (sHomComp X Y Z).app _ (a, b)

private theorem assocOne (a : (sHom W X) _⦋1⦌) (b : (sHom X Y) _⦋1⦌) (c : (sHom Y Z) _⦋1⦌) :
    prodOne (prodOne a b) c = prodOne a (prodOne b c) :=
  congrArg (fun k ↦ k.app _ (a, b, c)) (e_assoc SSet W X Y Z)

private theorem compOne (a : of X ⟶ of Y) (b : of Y ⟶ of Z) :
    prodOne (deg X Y a) (deg Y Z b) = deg X Z (a ≫ b) := by
  have h : (sHomComp X Y Z).app _ (V X Y a, V Y Z b) = V X Z (a ≫ b) :=
    congrArg (HomotopyCategory.objEquiv (X := sHom X Z))
      (CatEnrichedOrdinary.homEquiv_comp a b).symm
  exact (σ_naturality_apply (sHomComp X Y Z) 0 (V X Y a, V Y Z b)).trans
    (congrArg ((sHom X Z).σ 0) h)

private theorem idOne (x : C) :
    deg x x (𝟙 (of x)) = (eId SSet x).app (Opposite.op ⦋1⦌) PUnit.unit := by
  change (sHom x x).σ 0 ((eHomEquiv SSet (𝟙 x)).app _ PUnit.unit) = _
  rw [eHomEquiv_id]
  exact (σ_naturality_apply (eId SSet x) 0 PUnit.unit).symm

private theorem prod_id (a : (sHom X Y) _⦋1⦌) :
    prodOne a (deg Y Y (𝟙 (of Y))) = a := by
  rw [idOne]
  exact congrArg (fun k ↦ k.app _ a) (e_comp_id SSet X Y)

private theorem id_prod (a : (sHom X Y) _⦋1⦌) :
    prodOne (deg X X (𝟙 (of X))) a = a := by
  rw [idOne]
  exact congrArg (fun k ↦ k.app _ a) (e_id_comp SSet X Y)

private def pairTriangle {x₀ x₁ x₂ : (sHom X Y) _⦋0⦌}
    {y₀ y₁ y₂ : (sHom Y Z) _⦋0⦌} {z₀ z₁ z₂ : (sHom X Z) _⦋0⦌}
    {a : Edge x₀ x₁} {b : Edge x₁ x₂} {c : Edge x₀ x₂}
    {d : Edge y₀ y₁} {e : Edge y₁ y₂} {k : Edge y₀ y₂}
    {r : Edge z₀ z₁} {s : Edge z₁ z₂} {t : Edge z₀ z₂}
    (A : Edge.CompStruct a b c) (B : Edge.CompStruct d e k)
    (h₂ : prodOne a.edge d.edge = r.edge)
    (h₀ : prodOne b.edge e.edge = s.edge)
    (h₁ : prodOne c.edge k.edge = t.edge) : Edge.CompStruct r s t := by
  refine Edge.CompStruct.mk ((sHomComp X Y Z).app _ (A.simplex, B.simplex)) ?_ ?_ ?_
  · exact (δ_naturality_apply _ 2 _).symm.trans ((congrArg₂ prodOne A.d₂ B.d₂).trans h₂)
  · exact (δ_naturality_apply _ 0 _).symm.trans ((congrArg₂ prodOne A.d₀ B.d₀).trans h₀)
  · exact (δ_naturality_apply _ 1 _).symm.trans ((congrArg₂ prodOne A.d₁ B.d₁).trans h₁)

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "P" => V Y Y (g ≫ f)
local notation "P₂" => V Y Y ((g ≫ f) ≫ g ≫ f)
local notation "U" => V Y Y (𝟙 (of Y))

/-- The first consecutive edge, obtained by whiskering the unit on both sides. -/
def doubleWhisker : (sHom Y Y).Edge P P₂ :=
  (horizontal (rightFirst f g η) (Edge.id (V X Y f))).ofEq rfl
    (congrArg (V Y Y) (Category.assoc (g ≫ f) g f))

/-- The diagonal of the actual horizontal square of the counit. -/
def counitDiagonal : (sHom Y Y).Edge P₂ U :=
  (horizontal ε ε).ofEq rfl (congrArg (V Y Y) (Category.id_comp _))

private def omegaMiddle : (sHom Y Y).Edge P₂ P :=
  (horizontal ε (Edge.id P)).ofEq rfl (congrArg (V Y Y) (Category.id_comp _))

private def tauMiddle : (sHom Y Y).Edge P₂ P :=
  (horizontal (Edge.id P) ε).ofEq rfl (congrArg (V Y Y) (Category.comp_id _))

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

private theorem reindex {Q : SSet.{v}} {x y x' y' : Q _⦋0⦌}
    (a : Q.Edge x y) (hx : x = x') (hy : y = y') :
    (a.ofEq hx hy).edge = a.edge := rfl

private def omegaBase :
    Edge.CompStruct (doubleWhisker f g η) (omegaMiddle f g ε) (Edge.id P) := by
  refine pairTriangle α (Edge.CompStruct.idCompId (V X Y f)) ?_ ?_ (compOne g f)
  · exact (horizontal_edge (rightFirst f g η) (Edge.id (V X Y f))).symm
  · simp only [omegaMiddle, rightSecond, reindex]
    erw [horizontal_edge, horizontal_edge]
    exact (assocOne ε.edge (deg Y X g) (deg X Y f)).trans
      (congrArg (prodOne ε.edge) (compOne g f))

private def tauBase :
    Edge.CompStruct (doubleWhisker f g η) (tauMiddle f g ε) (Edge.id P) := by
  refine pairTriangle (Edge.CompStruct.idCompId (V Y X g)) β ?_ ?_ (compOne g f)
  · simp only [doubleWhisker, leftFirst, rightFirst, reindex]
    erw [horizontal_edge, horizontal_edge, horizontal_edge]
    exact (assocOne (deg Y X g) η.edge (deg X Y f)).symm
  · simp only [tauMiddle, leftSecond, reindex]
    erw [horizontal_edge, horizontal_edge]
    exact (assocOne (deg Y X g) (deg X Y f) ε.edge).symm.trans
      (congrArg (prodOne · ε.edge) (compOne g f))

private def omegaSquare :
    Edge.CompStruct (omegaMiddle f g ε) ε (counitDiagonal f g ε) :=
  pairTriangle (Edge.CompStruct.compId ε) (Edge.CompStruct.idComp ε)
    (horizontal_edge ε (Edge.id P)).symm (id_prod ε.edge) (horizontal_edge ε ε).symm

private def tauSquare :
    Edge.CompStruct (tauMiddle f g ε) ε (counitDiagonal f g ε) :=
  pairTriangle (Edge.CompStruct.idComp ε) (Edge.CompStruct.compId ε)
    (horizontal_edge (Edge.id P) ε).symm (prod_id ε.edge) (horizontal_edge ε ε).symm

/-- Fix all faces of ω except the common face μ. -/
def omega : Side (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε) :=
  prescribedSide (omegaBase f g η ε α) (omegaSquare f g ε)

/-- Fix all faces of τ except the common face μ. -/
def tau : Side (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε) :=
  prescribedSide (tauBase f g η ε β) (tauSquare f g ε)

/-- The three edges of the actual 012 face of τ, for use in a family
where the counit in the first factor of the square varies. -/
theorem tau_base_edges :
    stdSimplex.δ 2 ≫ horn₃₂.ι₃ ≫ (tau f g η ε β).diagram =
      yonedaEquiv.symm (doubleWhisker f g η).edge ∧
    stdSimplex.δ 0 ≫ horn₃₂.ι₃ ≫ (tau f g η ε β).diagram =
      yonedaEquiv.symm (horizontal (Edge.id P) ε).edge ∧
    stdSimplex.δ 1 ≫ horn₃₂.ι₃ ≫ (tau f g η ε β).diagram =
      yonedaEquiv.symm (Edge.id P).edge := by
  simp only [tau, prescribedSide, horn₃₂.ι₃_desc]
  exact ⟨side_eq (tauBase f g η ε β).d₂, side_eq (tauBase f g η ε β).d₀,
    side_eq (tauBase f g η ε β).d₁⟩

theorem diagonal_edge :
    (counitDiagonal f g ε).edge = (sHomComp Y Y Y).app _ (ε.edge, ε.edge) :=
  horizontal_edge ε ε

theorem doubleWhisker_edge :
    (doubleWhisker f g η).edge = (horizontal (rightFirst f g η) (Edge.id (V X Y f))).edge := by
  unfold doubleWhisker
  exact reindex _ _ _

theorem first_edge :
    (doubleWhisker f g η).edge =
      (sHomComp Y X Y).app _
        ((sHomComp Y X X).app _ ((sHom Y X).σ 0 (V Y X g), η.edge), (sHom X Y).σ 0 (V X Y f)) := by
  simp only [doubleWhisker, rightFirst, reindex]
  erw [horizontal_edge, horizontal_edge]
  rfl

private theorem faces {Q : SSet.{v}} {p q z : Q _⦋0⦌}
    {a : Q.Edge p q} {k : Q.Edge q p} {d : Q.Edge q z} {e : Q.Edge p z}
    (A : Edge.CompStruct a k (Edge.id p)) (B : Edge.CompStruct k e d) :
    horn₃₂.ι₃ ≫ (prescribedSide A B).diagram = yonedaEquiv.symm A.simplex ∧
    horn₃₂.ι₀ ≫ (prescribedSide A B).diagram = yonedaEquiv.symm B.simplex ∧
    horn₃₂.ι₁ ≫ (prescribedSide A B).diagram = yonedaEquiv.symm (Q.σ 0 e.edge) := by
  simp only [prescribedSide, horn₃₂.ι₃_desc, horn₃₂.ι₀_desc, horn₃₂.ι₁_desc,
    Edge.CompStruct.idComp_simplex, and_self]

/-- The actual 012, 123 and 023 faces of the first horn. -/
theorem omega_faces :
    horn₃₂.ι₃ ≫ (omega f g η ε α).diagram = yonedaEquiv.symm
      ((sHomComp Y X Y).app _ (α.simplex, (Edge.CompStruct.idCompId (V X Y f)).simplex)) ∧
    horn₃₂.ι₀ ≫ (omega f g η ε α).diagram = yonedaEquiv.symm
      ((sHomComp Y Y Y).app _ ((sHom Y Y).σ 1 ε.edge, (sHom Y Y).σ 0 ε.edge)) ∧
    horn₃₂.ι₁ ≫ (omega f g η ε α).diagram = yonedaEquiv.symm ((sHom Y Y).σ 0 ε.edge) :=
  faces (omegaBase f g η ε α) (omegaSquare f g ε)

/-- The other whiskered triangle and the other half of the counit square. -/
theorem tau_faces :
    horn₃₂.ι₃ ≫ (tau f g η ε β).diagram = yonedaEquiv.symm
      ((sHomComp Y X Y).app _ ((Edge.CompStruct.idCompId (V Y X g)).simplex, β.simplex)) ∧
    horn₃₂.ι₀ ≫ (tau f g η ε β).diagram = yonedaEquiv.symm
      ((sHomComp Y Y Y).app _ ((sHom Y Y).σ 0 ε.edge, (sHom Y Y).σ 1 ε.edge)) ∧
    horn₃₂.ι₁ ≫ (tau f g η ε β).diagram = yonedaEquiv.symm ((sHom Y Y).σ 0 ε.edge) :=
  faces (tauBase f g η ε β) (tauSquare f g ε)

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β

/-- The first higher choices above two prescribed triangles, with μ variable. -/
abbrev tetrahedra := joint O T

theorem kan_tetrahedra [Quasicategory (sHom Y Y)] :
    (tetrahedra f g η ε α β).KanComplex := kan_joint O T

/-- We can always fill the individual horns. Their components in the space
of triangles on (fηg, d, ε) detect whether they can share a face. -/
theorem tetrahedra_criterion [Quasicategory (sHom Y Y)] :
    Nonempty ((extensions O) _⦋0⦌) ∧ Nonempty ((extensions T) _⦋0⦌) ∧
    ∀ (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌),
      (∃ u v : Δ[3] ⟶ sHom Y Y, (horn 3 2).ι ≫ u = (O).diagram ∧
        (horn 3 2).ι ≫ v = (T).diagram ∧ stdSimplex.δ 2 ≫ u = stdSimplex.δ 2 ≫ v) ↔
      π₀.mk ((missing O).app _ x) = π₀.mk ((missing T).app _ y) :=
  ⟨nonempty_extensions O, nonempty_extensions T,
    fun x y ↦ (joint_iff_diagrams O T).symm.trans (joint_iff O T x y)⟩

/-- Only the endomorphism quasicategory on the counit side is needed once
the whiskered triangles and the square have been fixed. -/
theorem compare_tetrahedra [Quasicategory (sHom Y Y)] {R : SSet.{v}} [R.Quasicategory]
    (m : sHom Y Y ⟶ R) (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (JointTetrahedron.jointMap O T m) :=
  hasSimplicialHomotopyInverse_jointMap O T m hm

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
