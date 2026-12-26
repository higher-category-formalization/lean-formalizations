module

public import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Both transpose paths as diagonals of prisms on the missing faces

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
evaluate at the counit. One prism is already part of the given K-side
homotopy. For the other, vary the defining 012 face along the α prism
and then vary 023 along the right-unit prism. Extend the two horns
relative to their initial tetrahedra. The resulting 013 prisms have
the same spine and compose there. Their long edges give the triangle
used for the endpoint comparison.

We use Mathlib’s [horn diagrams](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L427)
by Joël Riou and Nick Ward (Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories TransposePathTransport

noncomputable section

section Prism

variable {Q T : SSet.{v}} {x y z : Q _⦋0⦌}

private theorem extendTetrahedron [Q.Quasicategory] (i : Δ[0] ⟶ T)
    (a b c : Δ[2] ⊗ T ⟶ Q)
    (h₀₂ : stdSimplex.δ 2 ▷ T ≫ b = stdSimplex.δ 1 ▷ T ≫ c)
    (h₁₂ : stdSimplex.δ 2 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ c)
    (h₂₃ : stdSimplex.δ 0 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ b)
    (d : Δ[3] ⟶ Q)
    (e₀ : stdSimplex.δ 0 ≫ d = atVertex i a)
    (e₁ : stdSimplex.δ 1 ≫ d = atVertex i b)
    (e₃ : stdSimplex.δ 3 ≫ d = atVertex i c) :
    ∃ D : Δ[3] ⊗ T ⟶ Q, stdSimplex.δ 0 ▷ T ≫ D = a ∧
      stdSimplex.δ 1 ▷ T ≫ D = b ∧ stdSimplex.δ 3 ▷ T ≫ D = c ∧ atVertex i D = d := by
  obtain ⟨h, ha, hb, hc⟩ := horn₃₂.exists_desc (transpose a) (transpose b) (transpose c)
    (by rw [transpose_pre, transpose_pre, h₀₂]) (by rw [transpose_pre, transpose_pre, h₁₂])
    (by rw [transpose_pre, transpose_pre, h₂₃])
  let q := (β_ Λ[3, 2].toSSet T).hom ≫ uncurry h
  have side {j : Fin 4} {hj : j ≠ 2} {t : Δ[2] ⊗ T ⟶ Q}
      (e : horn.ι 2 j hj ≫ h = transpose t) : horn.ι 2 j hj ▷ T ≫ q = t := by
    unfold q
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, e,
      transpose, uncurry_curry, SymmetricCategory.symmetry_assoc]
  have eq : atVertex i q = (horn 3 2).ι ≫ d := by
    apply horn.hom_ext'
    intro j hj
    rw [atVertex_pre, ← Category.assoc (horn.ι 2 j hj) (horn 3 2).ι, horn.ι_ι]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
    · rw [side ha, e₀]
    · rw [side hb, e₁]
    · rw [side hc, e₃]
  obtain ⟨D, hd, hi⟩ := extendAt
    (innerAnodyneExtensions.horn_ι (n := 3) (i := 2) (by decide) (by decide)) i q d eq
  have face {j : Fin 4} {hj : j ≠ 2} {t : Δ[2] ⊗ T ⟶ Q}
      (e : horn.ι 2 j hj ≫ h = transpose t) : stdSimplex.δ j ▷ T ≫ D = t := by
    rw [← side e, ← hd, ← Category.assoc, ← comp_whiskerRight, horn.ι_ι]
  exact ⟨D, face ha, face hb, face hc, hi⟩

/-- A path of triangles with fixed short edges, retaining its actual
diagonal as a path in the mapping fiber. -/
structure FacePrism (a : Q.Edge x y) (b : Q.Edge y z) (s t : Δ[2] ⟶ Q)
    (l : Δ[1] ⟶ cylinderMappingFiber x z) where
  diagram : Δ[2] ⊗ Δ[1] ⟶ Q
  start : Δ[2] ◁ stdSimplex.δ 1 ≫ diagram = fst _ _ ≫ s
  finish : Δ[2] ◁ stdSimplex.δ 0 ≫ diagram = fst _ _ ≫ t
  first : stdSimplex.δ 2 ▷ _ ≫ diagram = fixed _ a
  second : stdSimplex.δ 0 ▷ _ ≫ diagram = fixed _ b
  diagonal : stdSimplex.δ 1 ▷ _ ≫ diagram = run l

theorem composeFaces [Q.Quasicategory] {a : Q.Edge x y} {b : Q.Edge y z}
    {s t u : Δ[2] ⟶ Q} {l r : Δ[1] ⟶ cylinderMappingFiber x z}
    (A : FacePrism a b s t l) (B : FacePrism a b t u r) :
    ∃ c : Δ[2] ⟶ cylinderMappingFiber x z,
      stdSimplex.δ 2 ≫ c = l ∧ stdSimplex.δ 0 ≫ c = r ∧
      Nonempty (FacePrism a b s u (stdSimplex.δ 1 ≫ c)) := by
  obtain ⟨J, c, hs, hu, h₂, h₀, h₁, hl, hr⟩ := composePrisms a b A.diagram B.diagram l r
    A.first A.second B.first B.second A.diagonal B.diagonal (A.finish.trans B.start.symm)
  exact ⟨c, hl, hr, ⟨⟨J, hs.trans A.start, hu.trans B.finish, h₂, h₀, h₁⟩⟩⟩

private theorem restrictFace (a : Q.Edge x y) (b : Q.Edge y z)
    (D : Δ[3] ⊗ Δ[1] ⟶ Q) (l : Δ[1] ⟶ cylinderMappingFiber x z)
    (h₂ : stdSimplex.δ 2 ▷ _ ≫ stdSimplex.δ 3 ▷ _ ≫ D = fixed _ a)
    (h₀ : stdSimplex.δ 1 ▷ _ ≫ stdSimplex.δ 0 ▷ _ ≫ D = fixed _ b)
    (h₁ : stdSimplex.δ 1 ▷ _ ≫ stdSimplex.δ 1 ▷ _ ≫ D = run l) :
    Nonempty (FacePrism a b
      (stdSimplex.δ 2 ≫ atVertex (stdSimplex.δ 1) D)
      (stdSimplex.δ 2 ≫ atVertex (stdSimplex.δ 0) D) l) := by
  obtain ⟨ha, hb, hc⟩ := rim_edges D
  refine ⟨⟨stdSimplex.δ 2 ▷ _ ≫ D, ?_, ?_, ha.trans h₂, hb.trans h₀, hc.trans h₁⟩⟩
  · rw [atVertex_pre, evalSide]
  · rw [atVertex_pre, evalSide]

/-- Restrict a homotopy to the parameter vertex i. -/
def along (i : Δ[0] ⟶ T) : Δ[1] ⟶ T ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ i) (𝟙 _)

theorem along_point {f g : T ⟶ Q} (i : Δ[0] ⟶ T) (h : SSet.Homotopy f g) :
    point (along i ≫ h.h) = i ≫ family h := by
  rw [point, family, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    ← Category.assoc, ← Category.assoc (β_ _ _).hom]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp [along, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (fst Δ[1] Δ[0] ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (snd Δ[1] Δ[0])]
    simp
  · simp [along]

private theorem along_sides (i : Δ[0] ⟶ T) :
    stdSimplex.δ 1 ≫ along i = i ≫ SSet.ι₀ ∧ stdSimplex.δ 0 ≫ along i = i ≫ SSet.ι₁ := by
  constructor
  · apply CartesianMonoidalCategory.hom_ext
    · simp [along, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)]
      simp
    · simp [along, stdSimplex.δ_one_eq_const]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [along, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)]
      simp
    · simp [along, stdSimplex.δ_zero_eq_const]

theorem along_endpoints {f g : T ⟶ Q} (i : Δ[0] ⟶ T) (h : SSet.Homotopy f g) :
    stdSimplex.δ 1 ≫ along i ≫ h.h = i ≫ f ∧ stdSimplex.δ 0 ≫ along i ≫ h.h = i ≫ g := by
  obtain ⟨s, t⟩ := along_sides i
  rw [← Category.assoc, s, Category.assoc, h.h₀, ← Category.assoc (stdSimplex.δ 0),
    t, Category.assoc, h.h₁]
  exact ⟨rfl, rfl⟩

private theorem comparisonFace {a : Q.Edge x y} {b : Q.Edge y z}
    {d e : Δ[2] ⊗ T ⟶ Q} {f g : T ⟶ cylinderMappingFiber x z}
    (c : Comparison d e f g) (i : Δ[0] ⟶ T)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ e = fixed _ a)
    (h₀ : stdSimplex.δ 0 ≫ atVertex i e = SSet.yonedaEquiv.symm b.edge) :
    Nonempty (FacePrism a b (atVertex i d) (atVertex i e) (along i ≫ c.homotopy.h)) := by
  obtain ⟨s, t⟩ := along_sides i
  refine ⟨⟨Δ[2] ◁ along i ≫ c.prism, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, s,
      MonoidalCategory.whiskerLeft_comp_assoc, c.start, evalSide]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, t,
      MonoidalCategory.whiskerLeft_comp_assoc, c.finish, evalSide]
  · rw [← whisker_exchange_assoc, c.first, h₂, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, c.second, ← MonoidalCategory.whiskerLeft_comp_assoc,
      along, CartesianMonoidalCategory.lift_fst, MonoidalCategory.whiskerLeft_comp_assoc,
      ← evalSide, ← atVertex_pre, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, c.diagonal, run_naturality]

end Prism

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable {f : of X ⟶ of Y} {g : of Y ⟶ of X}
  {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
  {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
  {α : RightFiller f g η ε} {β : LeftFiller f g η ε}
  {m : UnitChoice f g η} {n : CounitChoice f g ε}

local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "I" => vertex (Edge.id (V Y X g))
local notation "a₁" => doubleWhisker f g η
local notation "a₂" => counitDiagonal f g ε
local notation "S" => atVertex (vertex ε) (squarePart f g ε 1 0)

private theorem squareDiagonal (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))) (i j : Fin 2) :
    stdSimplex.δ 1 ≫ atVertex (vertex ε) (squarePart f g ε i j) =
      SSet.yonedaEquiv.symm (counitDiagonal f g ε).edge := by
  rw [atVertex_pre, squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁,
    atVertex, CartesianMonoidalCategory.comp_lift_assoc]
  change lift (atVertex (vertex ε) _) (atVertex (vertex ε) _) ≫ _ = _
  rw [evaluate_run, fixed, evalConst, paired, diagonal_edge]
  erw [SSet.yonedaEquiv_symm_comp]

variable (D : CounitPasting f g η ε β m n)

theorem startingDiagonal :
    stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left =
      atVertex (vertex ε) (run (m.map ≫ n.map)) := by
  rw [atVertex_pre, atVertex_pre, (rim_edges D.left).2.2, D.left₁,
    ← whisker_exchange_assoc, n.diagonal, run_naturality]

theorem tauPrism :
    Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
      (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.right)
      (along (vertex ε) ≫ D.trace.homotopy.h)) := by
  rw [atVertex_pre, atVertex_pre]
  apply comparisonFace D.trace
  · rw [(rim_edges D.right).1, D.right₃, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      (tau_base_edges f g η ε β).1]
  · rw [atVertex_pre, (rim_edges D.right).2.1, D.right₀, ← atVertex_pre, squareDiagonal]

variable (p : Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α)
  (r : Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
    (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε))

private theorem squareFirst (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))) :
    stdSimplex.δ 2 ≫ atVertex (vertex ε) (squarePart f g ε 1 0) =
      SSet.yonedaEquiv.symm (rightSecond f g ε).edge ≫
        eHomWhiskerLeft SSet Y (f : X ⟶ Y) := by
  rw [atVertex_pre, (square_edges f g ε).1]
  apply (atVertex_eq _ _ _).mpr
  rw [← Category.assoc _ _ (eHomWhiskerLeft SSet Y (f : X ⟶ Y)), ← Category.assoc,
    atCounit, fixed, Category.assoc]
private theorem alphaFill [Quasicategory (sHom Y Y)] :
    ∃ W : Δ[3] ⊗ Δ[1] ⟶ sHom Y Y,
      stdSimplex.δ 0 ▷ _ ≫ W = fst _ _ ≫ S ∧
      stdSimplex.δ 1 ▷ _ ≫ W = Δ[2] ◁ p.path ≫ n.triangle ∧
      stdSimplex.δ 3 ▷ _ ≫ W = p.diagram ≫ F ∧
      atVertex (stdSimplex.δ 1) W = atVertex (vertex ε) D.left := by
  apply extendTetrahedron
  · rw [← whisker_exchange_assoc, n.first, ← Category.assoc, ← run_naturality,
      Category.comp_id, ← Category.assoc, p.diagonal]
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, squareFirst,
      ← Category.assoc (stdSimplex.δ 0 ▷ _), p.second]
    exact (Category.assoc _ _ _).symm
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, atVertex_pre,
      (square_edges f g ε).2.1, fixed, evalConst, ← whisker_exchange_assoc, n.second,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [atVertex_pre, D.left₀, evalConst]
  · rw [atVertex_pre, D.left₁, evalNat, evalNat, p.start]
  · rw [atVertex_pre, D.left₃]
    apply (atVertex_eq _ _ _).mpr
    rw [evalSide, ← Category.assoc _ p.diagram, p.bottom]
    exact (Category.assoc _ _ _).symm

private theorem unitFill [Quasicategory (sHom Y Y)]
    (W : Δ[3] ⊗ Δ[1] ⟶ sHom Y Y)
    (w₀ : stdSimplex.δ 0 ▷ _ ≫ W = fst _ _ ≫ S)
    (w₁ : stdSimplex.δ 1 ▷ _ ≫ W = Δ[2] ◁ p.path ≫ n.triangle)
    (w₃ : stdSimplex.δ 3 ▷ _ ≫ W = p.diagram ≫ F) :
    ∃ Z : Δ[3] ⊗ Δ[1] ⟶ sHom Y Y,
      stdSimplex.δ 0 ▷ _ ≫ Z = fst _ _ ≫ S ∧
      stdSimplex.δ 1 ▷ _ ≫ Z = r.diagram ∧
      stdSimplex.δ 3 ▷ _ ≫ Z = fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ≫ F ∧
      atVertex (stdSimplex.δ 1) Z = atVertex (stdSimplex.δ 0) W := by
  apply extendTetrahedron
  · rw [r.first, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc (stdSimplex.δ 1), stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁,
      fixed, SSet.yonedaEquiv_symm_comp, Edge.id_edge, Edge.id_edge,
      σ_naturality_apply, post_vertex g f]
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, squareFirst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc (stdSimplex.δ 0),
      stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀]
    rfl
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, atVertex_pre,
      (square_edges f g ε).2.1, fixed, evalConst, r.second]
  · rw [atVertex_pre, w₀, evalConst, evalConst]
  · rw [atVertex_pre, w₁, evalNat, p.finish]
    exact ((atVertex_eq _ _ _).mpr (r.bottom.trans (evalSide _ _).symm)).symm
  · rw [atVertex_pre, w₃, evalConst]
    apply (atVertex_eq _ _ _).mpr
    rw [← Category.assoc, p.top, Category.assoc]

private theorem postAlpha (α : RightFiller f g η ε) :
    SSet.yonedaEquiv.symm α.simplex ≫ F = horn₃₂.ι₃ ≫ (omega f g η ε α).diagram := by
  rw [(omega_faces f g η ε α).1, SSet.yonedaEquiv_symm_comp, Edge.CompStruct.idCompId_simplex]
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from f))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  have k := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from f))
    (SimplexCategory.σ (0 : Fin 2)).op PUnit.unit
  exact congrArg (fun t ↦ SSet.yonedaEquiv.symm ((sHomComp Y X Y).app _ (α.simplex, t)))
    (k.trans (congrArg ((sHom X Y).σ 0) h))

private theorem whiskerFirst (T : SSet.{v}) (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))) :
    fixed T (rightFirst f g η) ≫ eHomWhiskerLeft SSet Y (f : X ⟶ Y) =
      fixed T (doubleWhisker f g η) := by
  rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp, post_edge, doubleWhisker_edge]

/-- The two successive relative extensions give an actual extension of ω.
The prism joining the 013 faces lies above the composite selected by
composing the prisms, including the specific triangle in K. -/
theorem omegaPrism [Quasicategory (sHom Y Y)] :
    ∃ (O : Δ[3] ⟶ sHom Y Y) (b : Δ[2] ⟶ K f g),
      (horn 3 2).ι ≫ O = (omega f g η ε α).diagram ∧
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path ∧
      Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
        (stdSimplex.δ 2 ≫ O) (stdSimplex.δ 1 ≫ b)) := by
  obtain ⟨W, w₀, w₁, w₃, wi⟩ := alphaFill D p
  obtain ⟨Z, z₀, z₁, z₃, zi⟩ := unitFill p r W w₀ w₁ w₃
  have h : (horn 3 2).ι ≫ atVertex (stdSimplex.δ 0) Z = (omega f g η ε α).diagram := by
    obtain ⟨_, a, b⟩ := omega_faces f g η ε α
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.ι_ι, atVertex_pre]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
    · rw [z₀, evalConst, evaluate_square]
      exact a.symm
    · rw [z₁]
      exact ((atVertex_eq _ _ _).mpr r.top).trans b.symm
    · rw [z₃, evalConst, postAlpha]
  have A := restrictFace a₁ a₂ W (p.path ≫ n.map)
    (by rw [w₃, ← Category.assoc, p.first, whiskerFirst])
    (by rw [w₀, CartesianMonoidalCategory.whiskerRight_fst_assoc, squareDiagonal])
    (by rw [w₁, ← whisker_exchange_assoc, n.diagonal, run_naturality])
  have B := restrictFace a₁ a₂ Z r.path
    (by rw [z₃, CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc (stdSimplex.δ 2),
          stdSimplex.δ_comp_yonedaEquiv_symm, α.d₂]
        exact (Category.assoc _ _ _).symm.trans (whiskerFirst _ f g η))
    (by rw [z₀, CartesianMonoidalCategory.whiskerRight_fst_assoc, squareDiagonal])
    (by rw [z₁, r.diagonal])
  rw [wi] at A
  rw [zi] at B
  obtain ⟨b, hs, ht, prism⟩ := composeFaces A.some B.some
  exact ⟨_, b, h, hs, ht, prism⟩

/-- Compare the two endpoint path spaces using the very same triangles
whose diagonals arise on the fixed 013 spine. Here D may be any pasting
for the two transpose families with the given left triangle. -/
theorem transport_with_faces [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    ∃ (O : Δ[3] ⟶ sHom Y Y) (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 (L g)))
      (a : Δ[2] ⟶ L g) (b : Δ[2] ⟶ K f g) (z w : Δ[0] ⟶ overUnit m.map n.map r.path),
      (horn 3 2).ι ≫ atVertex (vertex ε) D.right = (tau f g η ε β).diagram ∧
      (horn 3 2).ι ≫ O = (omega f g η ε α).diagram ∧
      Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
        (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.right)
        (along (vertex ε) ≫ D.trace.homotopy.h)) ∧
      Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
        (stdSimplex.δ 2 ≫ O) (stdSimplex.δ 1 ≫ b)) ∧
      stdSimplex.δ 2 ≫ a = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ a = p.path ∧
      point (stdSimplex.δ 1 ≫ a) = I ≫ family ρ ∧
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path ∧
      value m.map n.map r.path z 1 = I ≫ n.map ≫ family D.trace.homotopy ∧
      value m.map n.map r.path w 1 = I ≫ family ρ ≫ (ihom Δ[1]).map n.map ∧
      value m.map n.map r.path z 0 = point (along (vertex ε) ≫ D.trace.homotopy.h) ∧
      value m.map n.map r.path w 0 = point (stdSimplex.δ 1 ≫ b) ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints (K f g))
          (endpoints m.map n.map r.path) i) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  let : (K f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  obtain ⟨ρ, a, ha₂, ha₀, ha₁⟩ := prescribed_homotopy r p
  obtain ⟨O, b, ho, hb₂, hb₀, prism⟩ := omegaPrism D p r
  obtain ⟨z, w, h, k, j, l, i⟩ := transport m.map n.map r.path D.trace.homotopy ρ _ r.start
    p.path a b ha₂ ha₀ ha₁ hb₂ hb₀
  rw [← Category.assoc, r.finish, ← along_point] at j
  exact ⟨O, ρ, a, b, z, w, at_counit_tau _ _ _ _ _ _ _ D, ho, tauPrism D, prism,
    ha₂, ha₀, ha₁, hb₂, hb₀, h, k, j, l, i⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
