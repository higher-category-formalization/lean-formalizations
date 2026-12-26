module

public import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.TransposeFacePrisms
import all LeanFormalizations.Quasicategories.TrianglePrismGluing
import LeanFormalizations.InfinityCosmos.CosmologicalRepresentability

/-!
# The two horns over the full triangle spaces

Fix f, g and representatives η, ε. The 012 faces of ω and τ in
[A2 §§1, 3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
vary by whiskering the respective triangle. The other two faces stay fixed.
The families are constructed without a choice of joint extension.

The [horn gluing API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L427)
is by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory MonoidalClosed
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.HornFamilies

open HomotopyTwoCategory Quasicategories JointTetrahedron PrescribedTriangle TrianglePrism

noncomputable section

section Gluing

variable {A B T Q : SSet.{v}} [T.KanComplex]

private def flipCore : (T ⟶ extensionCore A Q) ≃ (A ⟶ (ihom T).obj Q) :=
  (equivalenceCoreLiftEquiv _ _).trans (((ihom.adjunction A).homEquiv T Q).symm.trans transpose)

private theorem flip_pre (i : A ⟶ B) (a : T ⟶ extensionCore B Q) :
    flipCore (a ≫ extensionCoreRestriction i Q) = i ≫ flipCore a := by
  change transpose (uncurry ((a ≫ extensionCoreRestriction i Q) ≫ underlying A Q)) =
    i ≫ transpose (uncurry (a ≫ underlying B Q))
  rw [Category.assoc, underlying, extensionCoreRestriction, equivalenceCoreMap_ι,
    ← Category.assoc, uncurry_pre_app, transpose_pre]

local notation "R" i:max => extensionCoreRestriction i Q

private theorem horn_ext {x y : T ⟶ extensionCore Λ[3, 2] Q}
    (a : x ≫ R horn₃₂.ι₀ = y ≫ R horn₃₂.ι₀)
    (b : x ≫ R horn₃₂.ι₁ = y ≫ R horn₃₂.ι₁)
    (c : x ≫ R horn₃₂.ι₃ = y ≫ R horn₃₂.ι₃) : x = y := by
  apply flipCore.injective
  apply horn.hom_ext'
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · rw [← flip_pre, ← flip_pre, a]
  · rw [← flip_pre, ← flip_pre, b]
  · rw [← flip_pre, ← flip_pre, c]

private theorem replace012 (x : T ⟶ extensionCore Λ[3, 2] Q)
    (d : T ⟶ extensionCore Δ[2] Q)
    (hd : d ≫ R (boundary 2).ι = (x ≫ R horn₃₂.ι₃) ≫ R (boundary 2).ι) :
    ∃ y : T ⟶ extensionCore Λ[3, 2] Q,
      y ≫ R horn₃₂.ι₀ = x ≫ R horn₃₂.ι₀ ∧
      y ≫ R horn₃₂.ι₁ = x ≫ R horn₃₂.ι₁ ∧
      y ≫ R horn₃₂.ι₃ = d ∧ y ≫ R rimInHorn = x ≫ R rimInHorn := by
  have edge (i : Fin 3) :
      stdSimplex.δ i ≫ flipCore d = stdSimplex.δ i ≫ horn₃₂.ι₃ ≫ flipCore x := by
    have w := congrArg (fun z ↦ boundary.ι i ≫ flipCore z) hd
    simpa only [flip_pre, ← Category.assoc, boundary.ι_ι] using w
  have face (i j : Fin 3) (a b : Fin 4) (ha : a ≠ 2) (hb : b ≠ 2)
      (e : stdSimplex.δ i ≫ stdSimplex.δ a = stdSimplex.δ j ≫ stdSimplex.δ (n := 2) b) :
      stdSimplex.δ i ≫ horn.ι 2 a ha = stdSimplex.δ j ≫ horn.ι 2 b hb := by
    rw [← cancel_mono (horn 3 2).ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    exact e
  obtain ⟨h, h₀, h₁, h₃⟩ := horn₃₂.exists_desc
    (horn₃₂.ι₀ ≫ flipCore x) (horn₃₂.ι₁ ≫ flipCore x) (flipCore d)
    (by rw [edge, ← Category.assoc, ← Category.assoc,
          face 2 1 1 3 (by decide) (by decide) (by decide)])
    (by rw [edge, ← Category.assoc, ← Category.assoc,
          face 2 0 0 3 (by decide) (by decide) (by decide)])
    (by rw [← Category.assoc, ← Category.assoc,
          face 0 0 0 1 (by decide) (by decide) (by decide)])
  refine ⟨flipCore.symm h, ?_, ?_, ?_, ?_⟩ <;> apply flipCore.injective <;>
    simp only [flip_pre, Equiv.apply_symm_apply]
  · exact h₀
  · exact h₁
  · exact h₃
  · apply boundary.hom_ext
    intro i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · rw [← Category.assoc, ← Category.assoc, edge13, Category.assoc, Category.assoc, h₀]
    · rw [← Category.assoc, ← Category.assoc, edge03, Category.assoc, Category.assoc, h₁]
    · rw [← Category.assoc, ← Category.assoc, edge01, Category.assoc, Category.assoc, h₃, edge]

/-- On the full parameter, 012 varies, 123 and 023 are prescribed,
and restriction to the common rim is constant. -/
structure Faces (d : T ⟶ extensionCore Δ[2] Q) (a b : Δ[2] ⟶ Q)
    (r : (∂Δ[2] : SSet) ⟶ Q) (h : T ⟶ extensionCore Λ[3, 2] Q) : Prop where
  lower : h ≫ extensionCoreRestriction horn₃₂.ι₃ Q = d
  square : h ≫ extensionCoreRestriction horn₃₂.ι₀ Q = stdSimplex.isTerminalObj₀.from T ≫ point _ _ a
  unitSide : h ≫ extensionCoreRestriction horn₃₂.ι₁ Q = stdSimplex.isTerminalObj₀.from T ≫ point _ _ b
  boundary : h ≫ extensionCoreRestriction rimInHorn Q = stdSimplex.isTerminalObj₀.from T ≫ point _ _ r

private theorem assemble (d : T ⟶ extensionCore Δ[2] Q) (a b : Δ[2] ⟶ Q)
    (r : (∂Δ[2] : SSet) ⟶ Q)
    (fixed : ∃ c, d ≫ R (boundary 2).ι = stdSimplex.isTerminalObj₀.from T ≫ c)
    (pts : ∀ z : Δ[0] ⟶ T, ∃ s : Side r, z ≫ d = point _ _ (horn₃₂.ι₃ ≫ s.diagram) ∧
      horn₃₂.ι₀ ≫ s.diagram = a ∧ horn₃₂.ι₁ ≫ s.diagram = b) :
    ∃ h, Faces d a b r h := by
  by_cases hn : Nonempty (Δ[0] ⟶ T)
  · obtain ⟨z⟩ := hn
    obtain ⟨s, h₃, h₀, h₁⟩ := pts z
    obtain ⟨c, hc⟩ := fixed
    let x := stdSimplex.isTerminalObj₀.from T ≫ point _ _ s.diagram
    have he : d ≫ R (boundary 2).ι = (x ≫ R horn₃₂.ι₃) ≫ R (boundary 2).ι := by
      unfold x
      rw [Category.assoc _ _ (R horn₃₂.ι₃), point_pre, ← h₃, Category.assoc,
        Category.assoc, hc, ← Category.assoc z, ← Category.assoc]
      exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨h, k₀, k₁, k₃, k⟩ := replace012 x d he
    refine ⟨h, k₃, ?_, ?_, ?_⟩
    · simp only [k₀, x, Category.assoc, point_pre, h₀]
    · simp only [k₁, x, Category.assoc, point_pre, h₁]
    · simp only [k, x, Category.assoc, point_pre, s.fixed]
  · have all {W : SSet.{v}} (x y : T ⟶ W) : x = y := by
      ext n t
      exact (hn ⟨yonedaEquiv.symm (T.map (SimplexCategory.const ⦋0⦌ _ 0).op t)⟩).elim
    let h : (Λ[3, 2] : SSet) ⟶ Q := SSet.const (a.app _ (stdSimplex.obj₀Equiv.symm 0))
    exact ⟨stdSimplex.isTerminalObj₀.from T ≫ point _ _ h, all _ _, all _ _, all _ _, all _ _⟩

omit [T.KanComplex] in
private theorem recover {d : T ⟶ extensionCore Δ[2] Q} {a b : Δ[2] ⟶ Q}
    {r : (∂Δ[2] : SSet) ⟶ Q} {h : T ⟶ extensionCore Λ[3, 2] Q} (e : Faces d a b r h)
    (z : Δ[0] ⟶ T) (s : Side r) (h₃ : z ≫ d = point _ _ (horn₃₂.ι₃ ≫ s.diagram))
    (h₀ : horn₃₂.ι₀ ≫ s.diagram = a) (h₁ : horn₃₂.ι₁ ≫ s.diagram = b) :
    z ≫ h = point _ _ s.diagram := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have hz := stdSimplex.isTerminalObj₀.hom_ext (z ≫ stdSimplex.isTerminalObj₀.from T) (𝟙 _)
  apply horn_ext
  · rw [Category.assoc, e.square, point_pre, h₀, ← Category.assoc, hz, Category.id_comp]
  · rw [Category.assoc, e.unitSide, point_pre, h₁, ← Category.assoc, hz, Category.id_comp]
  · rw [Category.assoc, e.lower, h₃, point_pre]

end Gluing

section Triangles

variable {X Q : SSet.{v}} {i j k : X _⦋0⦌} {a : X.Edge i j} {b : X.Edge j k}
    {c : X.Edge i k} (m : X ⟶ Q)

private theorem diagram (x : a.CompStruct b c) :
    SSet.yonedaEquiv.symm (vertexEquiv a b c x) ≫ PrescribedTriangle.forget a b c ≫
      extensionCorePostcomp _ m = point _ _ (SSet.yonedaEquiv.symm x.simplex ≫ m) := by
  have e : SSet.yonedaEquiv.symm (vertexEquiv a b c x) ≫ PrescribedTriangle.forget a b c =
      point _ _ (SSet.yonedaEquiv.symm x.simplex) := by
    rw [← cancel_mono (underlying _ _), underlying, point_ι, Category.assoc, SSet.yonedaEquiv_symm_comp,
      vertexEquiv_forget]
  rw [← Category.assoc, e, point_post]

private theorem from_triangle [X.Quasicategory] (u v : Δ[2] ⟶ Q)
    {r : (∂Δ[2] : SSet) ⟶ Q} (s : a.CompStruct b c → Side r)
    (he : ∀ x : a.CompStruct b c, SSet.yonedaEquiv.symm x.simplex ≫ m = horn₃₂.ι₃ ≫ (s x).diagram)
    (hf : ∀ x, horn₃₂.ι₀ ≫ (s x).diagram = u ∧ horn₃₂.ι₁ ≫ (s x).diagram = v) :
    ∃ h, Faces (PrescribedTriangle.forget a b c ≫ extensionCorePostcomp _ m) u v r h := by
  let := kanComplex_space a b c
  apply assemble
  · refine ⟨point _ _ (rim a b c) ≫ extensionCorePostcomp _ m, ?_⟩
    rw [Category.assoc, ← extensionCoreRestriction_naturality, ← Category.assoc,
      (isPullback_forget a b c).w, Category.assoc]
  · intro z
    obtain ⟨x, hx⟩ := (vertexEquiv a b c).surjective (SSet.yonedaEquiv z)
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv z, ← hx]
    exact ⟨s x, (diagram m x).trans (congrArg (point _ _) (he x)), hf x⟩

end Triangles

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))

local notation "Q" => sHom Y Y
local notation "P" => eHomWhiskerLeft (C := C) SSet Y (f : X ⟶ Y)
local notation "U" => eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) Y
local notation "D" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε

private theorem preBeta (β : LeftFiller f g η ε) :
    SSet.yonedaEquiv.symm β.simplex ≫ U = horn₃₂.ι₃ ≫ (tau f g η ε β).diagram := by
  rw [(tau_faces f g η ε β).1, SSet.yonedaEquiv_symm_comp, Edge.CompStruct.idCompId_simplex]
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ X from g))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  have k := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ X from g))
    (SimplexCategory.σ (0 : Fin 2)).op PUnit.unit
  exact congrArg (fun t ↦ SSet.yonedaEquiv.symm ((sHomComp Y X Y).app _ (t, β.simplex)))
    (k.trans (congrArg ((sHom Y X).σ 0) h))

/-- The 123 face of ω uses the first half of the horizontal counit square. -/
abbrev firstSquare : Δ[2] ⟶ Q :=
  SSet.yonedaEquiv.symm ((sHomComp Y Y Y).app _ ((Q).σ 1 ε.edge, (Q).σ 0 ε.edge))

/-- The 123 face of τ uses the second half. -/
abbrev secondSquare : Δ[2] ⟶ Q :=
  SSet.yonedaEquiv.symm ((sHomComp Y Y Y).app _ ((Q).σ 0 ε.edge, (Q).σ 1 ε.edge))

abbrev repeatedSource : Δ[2] ⟶ Q := SSet.yonedaEquiv.symm ((Q).σ 0 ε.edge)

section Right

variable [Quasicategory (sHom Y X)]

private theorem omega_exists :
    ∃ h, Faces (rightDiagram f g η ε ≫ extensionCorePostcomp _ P)
      (firstSquare f g ε) (repeatedSource f g ε) D h :=
  from_triangle P _ _ (omega f g η ε) Transpose.postAlpha (fun α ↦ (omega_faces f g η ε α).2)

/-- Both fixed faces together with the varying postwhiskered right triangle. -/
def omegaFamily : rightSpace f g η ε ⟶ extensionCore Λ[3, 2] (Q) :=
  (omega_exists f g η ε).choose

theorem omega_spec :
    Faces (rightDiagram f g η ε ≫ extensionCorePostcomp _ P)
      (firstSquare f g ε) (repeatedSource f g ε) D (omegaFamily f g η ε) :=
  (omega_exists f g η ε).choose_spec

theorem omega_vertex (α : RightFiller f g η ε) :
    SSet.yonedaEquiv.symm (rightVertexEquiv f g η ε α) ≫ omegaFamily f g η ε =
      point _ _ (omega f g η ε α).diagram := by
  obtain ⟨a, b⟩ := (omega_faces f g η ε α).2
  exact recover (omega_spec f g η ε) _ _ ((diagram P α).trans
    (congrArg (point _ _) (Transpose.postAlpha α))) a b

end Right

section Left

variable [Quasicategory (sHom X Y)]

private theorem tau_exists :
    ∃ h, Faces (leftDiagram f g η ε ≫ extensionCorePostcomp _ U)
      (secondSquare f g ε) (repeatedSource f g ε) D h :=
  from_triangle U _ _ (tau f g η ε) (preBeta f g η ε) (fun β ↦ (tau_faces f g η ε β).2)

/-- Both fixed faces together with the varying prewhiskered left triangle. -/
def tauFamily : leftSpace f g η ε ⟶ extensionCore Λ[3, 2] (Q) :=
  (tau_exists f g η ε).choose

theorem tau_spec :
    Faces (leftDiagram f g η ε ≫ extensionCorePostcomp _ U)
      (secondSquare f g ε) (repeatedSource f g ε) D (tauFamily f g η ε) :=
  (tau_exists f g η ε).choose_spec

theorem tau_vertex (β : LeftFiller f g η ε) :
    SSet.yonedaEquiv.symm (leftVertexEquiv f g η ε β) ≫ tauFamily f g η ε =
      point _ _ (tau f g η ε β).diagram := by
  obtain ⟨a, b⟩ := (tau_faces f g η ε β).2
  exact recover (tau_spec f g η ε) _ _ ((diagram U β).trans
    (congrArg (point _ _) (preBeta f g η ε β))) a b

end Left

section Transport

private theorem transport {T T' R R' : SSet.{v}} [T.KanComplex]
    {d : T ⟶ extensionCore Δ[2] R} {d' : T' ⟶ extensionCore Δ[2] R'}
    {a b : Δ[2] ⟶ R} {a' b' : Δ[2] ⟶ R'} {r : (∂Δ[2] : SSet) ⟶ R}
    {r' : (∂Δ[2] : SSet) ⟶ R'} {h : T ⟶ extensionCore Λ[3, 2] R}
    {h' : T' ⟶ extensionCore Λ[3, 2] R'} (e : Faces d a b r h) (e' : Faces d' a' b' r' h')
    (k : T ⟶ T') (m : R ⟶ R') (ha : a ≫ m = a') (hb : b ≫ m = b')
    (hd : d ≫ extensionCorePostcomp _ m = k ≫ d') :
    h ≫ extensionCorePostcomp _ m = k ≫ h' := by
  have ht := stdSimplex.isTerminalObj₀.hom_ext (k ≫ stdSimplex.isTerminalObj₀.from T')
    (stdSimplex.isTerminalObj₀.from T)
  apply horn_ext
  · rw [Category.assoc, ← extensionCoreRestriction_naturality, ← Category.assoc, e.square,
      Category.assoc, point_post, ha, Category.assoc, e'.square, ← Category.assoc, ht]
  · rw [Category.assoc, ← extensionCoreRestriction_naturality, ← Category.assoc, e.unitSide,
      Category.assoc, point_post, hb, Category.assoc, e'.unitSide, ← Category.assoc, ht]
  · rw [Category.assoc, ← extensionCoreRestriction_naturality, ← Category.assoc, e.lower,
      Category.assoc, e'.lower, hd]

private theorem post_square {R S R' S' : SSet.{v}} (a : R ⟶ S) (b : R' ⟶ S')
    (i : R ⟶ R') (j : S ⟶ S') (e : a ≫ j = i ≫ b) :
    extensionCorePostcomp Δ[2] a ≫ extensionCorePostcomp Δ[2] j =
      extensionCorePostcomp Δ[2] i ≫ extensionCorePostcomp Δ[2] b := by
  change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
    equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, e]

variable {C' : Type w} [Category.{v} C'] [SimplicialCategory C']
  (F : EnrichedFunctor SSet.{v} C C')

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F

private theorem post_natural :
    P ≫ F.map Y Y =
      F.map Y X ≫ eHomWhiskerLeft SSet (F.obj Y) (show F.obj X ⟶ F.obj Y from Ff) :=
  eCoyoneda_map_naturality F Y (show X ⟶ Y from f)

private theorem pre_natural :
    U ≫ F.map Y Y =
      F.map X Y ≫ eHomWhiskerRight SSet (show F.obj Y ⟶ F.obj X from Fg) (F.obj Y) := by
  have hv : eHomEquiv SSet.{v} (show F.obj Y ⟶ F.obj X from Fg) =
      eHomEquiv SSet.{v} (show Y ⟶ X from g) ≫ F.map Y X := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
    exact Equiv.apply_symm_apply _ _
  unfold eHomWhiskerRight
  rw [Category.assoc, Category.assoc, F.map_comp, whiskerRight_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc, ← hv]

/-- The entire ω horn, including the varying triangle, commutes with F. -/
theorem omega_natural [Quasicategory (sHom Y X)]
    [Quasicategory (sHom (F.obj Y) (F.obj X))] :
    omegaFamily f g η ε ≫ extensionCorePostcomp _ (F.map Y Y) =
      rightMap f g η ε F ≫ omegaFamily Ff Fg η' ε' := by
  let := kanComplex_rightSpace f g η ε
  refine transport (omega_spec f g η ε) (omega_spec Ff Fg η' ε') _ _ ?_ ?_ ?_
  · unfold firstSquare
    erw [SSet.yonedaEquiv_symm_comp, mapPair, σ_naturality_apply, σ_naturality_apply,
      imageCounit_edge]
  · unfold repeatedSource
    erw [SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge]
  · rw [Category.assoc, post_square _ _ _ _ (post_natural f F),
      ← Category.assoc (rightMap f g η ε F), rightMap_diagram, Category.assoc]

/-- The corresponding comparison for τ uses precomposition with g. -/
theorem tau_natural [Quasicategory (sHom X Y)]
    [Quasicategory (sHom (F.obj X) (F.obj Y))] :
    tauFamily f g η ε ≫ extensionCorePostcomp _ (F.map Y Y) =
      leftMap f g η ε F ≫ tauFamily Ff Fg η' ε' := by
  let := kanComplex_leftSpace f g η ε
  refine transport (tau_spec f g η ε) (tau_spec Ff Fg η' ε') _ _ ?_ ?_ ?_
  · unfold secondSquare
    erw [SSet.yonedaEquiv_symm_comp, mapPair, σ_naturality_apply, σ_naturality_apply,
      imageCounit_edge]
  · unfold repeatedSource
    erw [SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge]
  · rw [Category.assoc, post_square _ _ _ _ (pre_natural g F),
      ← Category.assoc (leftMap f g η ε F), leftMap_diagram, Category.assoc]

end Transport

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.HornFamilies
