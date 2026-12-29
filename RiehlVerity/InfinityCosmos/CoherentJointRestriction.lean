module

public import RiehlVerity.InfinityCosmos.WalkingTriangleComparison
public import RiehlVerity.InfinityCosmos.VaryingAdjunctionTriangles
import all LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Joint restriction of coherent adjunctions at fixed arrows

Riehl–Verity, *Homotopy coherent adjunctions*,
[Example 3.1.11](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=21),
[Definition 4.4.5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=50)
and [Definition 4.4.10](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=52).
Use the four original mapping objects in the hom universe. The two
labels may coincide in the target. Both generating intervals vary over
the same parameter. At every vertex, the marked triangles give joint
eligibility. The strict fiber test does not assert that arbitrary
triangle witnesses extend or that the restriction is a fibration.

Mathlib [simplicial Yoneda](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L154-L199)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021
Kim Morrison), [presheaf internal hom](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/FunctorToTypes.lean)
by Jack McKoen (copyright (c) 2024), and
[ordinary enrichment](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L235)
by Joël Riou (copyright (c) 2024). All rights reserved. Mathlib is licensed
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory SimplicialCategory SSet Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.CoherentRestriction

open HomotopyTwoCategory WalkingAdjunction CoherentTriangles
open Quasicategories Quasicategories.FixedFunctionMappingSpace

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (φ : Adj.{v} → C)
local notation "L" => onLabels φ
local notation "W" => space (C := Adj) (D := L) (fun x ↦ x)
local notation "V" => SimplicialCategory.homEquiv'

variable {K : SSet.{v}} {x y : Adj.{v}}

/-- Evaluate a marked arrow at each parameter simplex of an enriched family. -/
def arrow (a : (x ⟶[SSet] y) _⦋0⦌) : W ⟶ sHom (φ x) (φ y) :=
  lift (SSet.const a) (𝟙 _) ≫ MonoidalClosed.uncurry
    (onHom (C := Adj.{v}) (D := L) (fun z ↦ z) x y)

/-- Evaluate the full marked 1-simplex, with the walking interval first. -/
def cylinder (e : (x ⟶[SSet] y) _⦋1⦌) : Δ[1] ⊗ W ⟶ sHom (φ x) (φ y) :=
  (SSet.yonedaEquiv.symm e ⊗ₘ 𝟙 _) ≫ MonoidalClosed.uncurry
    (onHom (C := Adj.{v}) (D := L) (fun z ↦ z) x y)

theorem cylinder_app (e : (x ⟶[SSet] y) _⦋1⦌) {d : SimplexCategoryᵒᵖ}
    (q : (Δ[1] : SSet.{v}).obj d) (k : (W).obj d) :
    (cylinder φ e).app d (q, k) =
      (k.hom x y).app d (𝟙 d) ((SSet.yonedaEquiv.symm e).app d q) := rfl

private theorem src {p q : (x ⟶[SSet] y) _⦋0⦌} (e : (x ⟶[SSet] y).Edge p q) :
    leftCylinderEndpoint 0 W ≫ cylinder φ e.edge = arrow φ p := by
  rw [cylinder, ← Category.assoc, leftCylinderEndpoint, CartesianMonoidalCategory.lift_map,
    SSet.const_comp, Category.comp_id]
  congr 3
  rw [SSet.yonedaEquiv_symm_app, show stdSimplex.objEquiv
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = SimplexCategory.δ 1 by ext j; fin_cases j; rfl]
  exact e.src_eq

private theorem tgt {p q : (x ⟶[SSet] y) _⦋0⦌} (e : (x ⟶[SSet] y).Edge p q) :
    leftCylinderEndpoint 1 W ≫ cylinder φ e.edge = arrow φ q := by
  rw [cylinder, ← Category.assoc, leftCylinderEndpoint, CartesianMonoidalCategory.lift_map,
    SSet.const_comp, Category.comp_id]
  congr 3
  rw [SSet.yonedaEquiv_symm_app, show stdSimplex.objEquiv
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = SimplexCategory.δ 0 by ext j; fin_cases j; rfl]
  exact e.tgt_eq


/-- Read both generating arrows of the walking adjunction. -/
def arrowPair : W ⟶ sHom (φ high) (φ low) ⊗ sHom (φ low) (φ high) :=
  lift (arrow φ generators.left) (arrow φ generators.right)

variable (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))

local notation "a₀" => V (φ high) (φ low) f
local notation "a₁" => V (φ low) (φ high) g
local notation "i₀" => V (φ high) (φ high) (𝟙 (of (φ high)))
local notation "i₁" => V (φ low) (φ low) (𝟙 (of (φ low)))
local notation "fg" => V (φ high) (φ high) (f ≫ g)
local notation "gf" => V (φ low) (φ low) (g ≫ f)

/-- The strict fiber fixing both arrows in all degrees. No cells are fixed here. -/
abbrev fixedArrows :=
  Limits.pullback (arrowPair φ) (SSet.const (a₀, a₁) : (Δ[0] : SSet.{v}) ⟶ _)

abbrev forget : fixedArrows φ f g ⟶ W := pullback.fst _ _

theorem forget_pair : forget φ f g ≫ arrowPair φ = SSet.const (a₀, a₁) := by
  rw [forget, pullback.condition]
  rfl

private theorem id_eval (x : Adj.{v}) :
    arrow φ ((eId SSet x).app (op ⦋0⦌) PUnit.unit) =
      SSet.const (V (φ x) (φ x) (𝟙 (of (φ x)))) := by
  change _ = SSet.const ((eHomEquiv SSet (𝟙 (φ x))).app (op ⦋0⦌) PUnit.unit)
  rw [eHomEquiv_id]
  ext d k
  let i := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  change (k.hom x x).app d (𝟙 d)
      ((x ⟶[SSet] x).map i ((eId SSet x).app _ PUnit.unit)) =
    (sHom (φ x) (φ x)).map i ((eId SSet (φ x)).app _ PUnit.unit)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact k.unit x d (𝟙 d)


private theorem composite {a b : Adj.{v}} (l : (a ⟶[SSet] b) _⦋0⦌)
    (r : (b ⟶[SSet] a) _⦋0⦌) (p : of (φ a) ⟶ of (φ b)) (q : of (φ b) ⟶ of (φ a))
    (hl : forget φ f g ≫ arrow φ l = SSet.const (V (φ a) (φ b) p))
    (hr : forget φ f g ≫ arrow φ r = SSet.const (V (φ b) (φ a) q)) :
    forget φ f g ≫ arrow φ ((eComp SSet a b a).app _ (l, r)) =
      SSet.const (V (φ a) (φ a) (p ≫ q)) := by
  have h : V (φ a) (φ a) (p ≫ q) =
      (sHomComp (φ a) (φ b) (φ a)).app _ (V (φ a) (φ b) p, V (φ b) (φ a) q) :=
    congrArg (HomotopyCategory.objEquiv (X := sHom (φ a) (φ a)))
      (CatEnrichedOrdinary.homEquiv_comp p q)
  rw [h]
  ext d k
  let u := (forget φ f g).app d k
  let i := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  change (u.hom a a).app d (𝟙 d) ((a ⟶[SSet] a).map i
      ((eComp SSet a b a).app _ (l, r))) =
    (sHom (φ a) (φ a)).map i ((sHomComp (φ a) (φ b) (φ a)).app _
      (V (φ a) (φ b) p, V (φ b) (φ a) q))
  let ls : ((a ⟶[SSet] b) ⊗ (b ⟶[SSet] a)) _⦋0⦌ := (l, r)
  let ps : (sHom (φ a) (φ b) ⊗ sHom (φ b) (φ a)) _⦋0⦌ :=
    (V (φ a) (φ b) p, V (φ b) (φ a) q)
  erw [← NatTrans.naturality_apply (eComp SSet a b a) i ls,
    ← NatTrans.naturality_apply (sHomComp (φ a) (φ b) (φ a)) i ps, u.comp]
  exact congrArg ((sHomComp (φ a) (φ b) (φ a)).app d)
    (Prod.ext (congrArg (fun m ↦ m.app d k) hl) (congrArg (fun m ↦ m.app d k) hr))

private theorem fix_left :
    forget φ f g ≫ arrow φ generators.left = SSet.const a₀ :=
  congrArg (fun m ↦ m ≫ fst _ _) (forget_pair φ f g)

private theorem fix_right :
    forget φ f g ≫ arrow φ generators.right = SSet.const a₁ :=
  congrArg (fun m ↦ m ≫ snd _ _) (forget_pair φ f g)

private theorem endpoint (i : Fin 2) (e : (x ⟶[SSet] y) _⦋1⦌) :
    leftCylinderEndpoint i _ ≫ ((Δ[1] : SSet.{v}) ◁ forget φ f g) ≫ cylinder φ e =
      forget φ f g ≫ leftCylinderEndpoint i _ ≫ cylinder φ e := rfl

/-- The unit as an actual family of edges from the identity to the composite. -/
def units : fixedArrows φ f g ⟶ unitMappingFiber f g :=
  (cylinderMappingFiberHomEquiv i₀ fg).symm
    ⟨(Δ[1] : SSet.{v}) ◁ forget φ f g ≫ cylinder φ generators.η.edge, by
      rw [endpoint, src φ generators.η, id_eval]
      rfl, by
      rw [endpoint, tgt φ generators.η]
      exact composite φ f g _ _ f g (fix_left φ f g) (fix_right φ f g)⟩

/-- The counit on the very same coherent family. -/
def counits : fixedArrows φ f g ⟶ counitMappingFiber f g :=
  (cylinderMappingFiberHomEquiv gf i₁).symm
    ⟨(Δ[1] : SSet.{v}) ◁ forget φ f g ≫ cylinder φ generators.ε.edge, by
      rw [endpoint, src φ generators.ε]
      exact composite φ f g _ _ g f (fix_right φ f g) (fix_left φ f g), by
      rw [endpoint, tgt φ generators.ε, id_eval]
      rfl⟩


/-- Read an ordinary enriched functor at a vertex without changing its four homs. -/
def atVertex (k : (W) _⦋0⦌) : EnrichedFunctor SSet.{v} Adj.{v} L where
  obj a := a
  map a b :=
    { app d := (k.hom a b).app d (d.unop.const ⦋0⦌ 0).op
      naturality := fun {m n} j ↦ by
        have h := (k.hom a b).naturality j (m.unop.const ⦋0⦌ 0).op
        exact h }
  map_id a := by
    ext d t
    exact k.unit a d _
  map_comp a b c := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨l, r⟩
    exact k.comp a b c d _ l r

private theorem arrow_vertex (p : (x ⟶[SSet] y) _⦋0⦌) (k : (W) _⦋0⦌) :
    ((atVertex φ k).map x y).app _ p = (arrow φ p).app _ k := by
  have h : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
  change (k.hom x y).app _ (⦋0⦌.const ⦋0⦌ 0).op p =
    (k.hom x y).app _ (𝟙 _) ((x ⟶[SSet] y).map (⦋0⦌.const ⦋0⦌ 0).op p)
  rw [h, (x ⟶[SSet] y).map_id]
  rfl

private theorem read_edge {P Q : SSet.{v}} {a b : Q _⦋0⦌}
    (m : P ⟶ cylinderMappingFiber a b) (t : P _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv a b (m.app _ t)).edge =
      (cylinderMappingFiberHomEquiv a b m).val.app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})), P.σ 0 t) := by
  rw [cylinderMappingFiberHomEquiv_uncurry]
  change (ArrowHomotopyComparison.evaluatedEdge
    ((m ≫ cylinderMappingFiberInclusion a b).app _ t)).edge = _
  rw [ArrowHomotopyComparison.evaluatedEdge_edge]
  have h := NatTrans.naturality_apply (m ≫ cylinderMappingFiberInclusion a b)
    (SimplexCategory.σ (0 : Fin 1)).op t
  exact congrArg (fun w ↦ ((ihom.ev (Δ[1] : SSet.{v})).app Q).app _
    (ArrowHomotopyComparison.intervalEdge.edge, w)) h.symm


private theorem cylinder_vertex (e : (x ⟶[SSet] y) _⦋1⦌) (k : (W) _⦋0⦌) :
    (cylinder φ e).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})), (W).σ 0 k) =
      ((atVertex φ k).map x y).app _ e := by
  rw [cylinder_app, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  change (k.hom x y).app _ ((SimplexCategory.σ (0 : Fin 1)).op ≫ 𝟙 _) e =
    (k.hom x y).app _ (⦋1⦌.const ⦋0⦌ 0).op e
  rw [Subsingleton.elim ((SimplexCategory.σ (0 : Fin 1)).op ≫ 𝟙 _)
    (⦋1⦌.const ⦋0⦌ 0).op]

local notation "P" => fixedArrows φ f g

theorem units_cylinder :
    (cylinderMappingFiberHomEquiv i₀ fg (units φ f g)).val =
      (Δ[1] : SSet.{v}) ◁ forget φ f g ≫ cylinder φ generators.η.edge := by
  rw [units, Equiv.apply_symm_apply]

theorem counits_cylinder :
    (cylinderMappingFiberHomEquiv gf i₁ (counits φ f g)).val =
      (Δ[1] : SSet.{v}) ◁ forget φ f g ≫ cylinder φ generators.ε.edge := by
  rw [counits, Equiv.apply_symm_apply]

private theorem edge_vertex {Q : SSet.{v}} {a b : Q _⦋0⦌} (m : P ⟶ cylinderMappingFiber a b)
    (r : Δ[1] ⊗ W ⟶ Q)
    (h : (cylinderMappingFiberHomEquiv a b m).val = (Δ[1] : SSet.{v}) ◁ forget φ f g ≫ r)
    (t : (P) _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv a b (m.app _ t)).edge =
      r.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})),
        (W).σ 0 ((forget φ f g).app _ t)) := by
  rw [read_edge, h]
  exact congrArg (fun w ↦ r.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})), w))
    (NatTrans.naturality_apply (forget φ f g) (SimplexCategory.σ (0 : Fin 1)).op t)

private theorem boundary_ext {b c : Boundary (D := L) high low}
    (l : b.left = c.left) (r : b.right = c.right) (h : b.η.edge = c.η.edge)
    (k : b.ε.edge = c.ε.edge) : b = c := by
  cases b
  cases c
  dsimp only at *
  subst_vars
  congr 1 <;> apply Edge.ext <;> assumption

private theorem at_zero {X Y : SSet.{v}} (v : X _⦋0⦌) (w : Y _⦋0⦌) :
    (SSet.const w).app (op ⦋0⦌) v = w := by
  change Y.map (⦋0⦌.const ⦋0⦌ 0).op w = w
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0).op (𝟙 (op ⦋0⦌)), Y.map_id]
  rfl

/-- Vertex evaluation recovers precisely the prescribed boundary, including both edges. -/
theorem vertex_prescribed (t : (P) _⦋0⦌) :
    boundary (atVertex φ ((forget φ f g).app _ t)) =
    CoherentTriangles.prescribed φ f g
      (cylinderMappingFiberVertexEquiv i₀ fg ((units φ f g).app _ t))
      (cylinderMappingFiberVertexEquiv gf i₁ ((counits φ f g).app _ t)) := by
  apply boundary_ext φ
  · refine (arrow_vertex φ generators.left _).trans ?_
    have h := congrArg (fun m ↦ m.app (op ⦋0⦌) t) (fix_left φ f g)
    exact h.trans (at_zero _ _)
  · refine (arrow_vertex φ generators.right _).trans ?_
    have h := congrArg (fun m ↦ m.app (op ⦋0⦌) t) (fix_right φ f g)
    exact h.trans (at_zero _ _)
  · exact ((edge_vertex φ f g _ _ (units_cylinder φ f g) t).trans
      (cylinder_vertex φ generators.η.edge _)).symm
  · exact ((edge_vertex φ f g _ _ (counits_cylinder φ f g) t).trans
      (cylinder_vertex φ generators.ε.edge _)).symm


variable [qhl : Quasicategory (sHom (φ high) (φ low))] [qlh : Quasicategory (sHom (φ low) (φ high))]

/-- The same adjunction witnesses the two vertex restrictions. -/
theorem joint_vertex (t : (P) _⦋0⦌) :
    ∃ a : Bicategory.Adjunction f g,
      a.unit = edgeTwoCell (cylinderMappingFiberVertexEquiv i₀ fg ((units φ f g).app _ t)) ∧
      a.counit = edgeTwoCell (cylinderMappingFiberVertexEquiv gf i₁ ((counits φ f g).app _ t)) := by
  apply (CoherentTriangles.adjunction_iff φ f g _ _).mpr
  rw [← vertex_prescribed]
  exact ⟨triangles _⟩

variable [qhh : Quasicategory (sHom (φ high) (φ high))] [qll : Quasicategory (sHom (φ low) (φ low))]

local notation "J" => (jointAdjunctionRepresentatives f g : SSet)
local notation "π₁" => AdjunctionTriangles.Varying.unit f g
local notation "π₂" => AdjunctionTriangles.Varying.counit f g

/-- Both cylinders factor through the same subcomplex of eligible pairs. -/
theorem exists_restriction :
    ∃ r : P ⟶ J, r ≫ π₁ = units φ f g ∧ r ≫ π₂ = counits φ f g := by
  obtain ⟨u, hu⟩ := (factors_eligibleUnitRepresentatives_iff f g (units φ f g)).mpr
    (fun t ↦ (joint_vertex φ f g t).imp fun _ h ↦ h.1)
  obtain ⟨v, hv⟩ := (factors_eligibleCounitRepresentatives_iff f g (counits φ f g)).mpr
    (fun t ↦ (joint_vertex φ f g t).imp fun _ h ↦ h.2)
  have h : ∀ t : (P) _⦋0⦌, HasAdjunctionTriangles f g ((lift u v).app _ t) := by
    intro t
    apply (AdjunctionTriangles.exists_adjunction_iff f g _ _).mp
    have ht := joint_vertex φ f g t
    rw [← hu, ← hv] at ht
    exact ht
  obtain ⟨r, hr⟩ := (factors_jointAdjunctionRepresentatives_iff_fillers f g (lift u v)).mpr h
  refine ⟨r, ?_, ?_⟩
  · rw [AdjunctionTriangles.Varying.unit, ← Category.assoc, hr,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, hu]
  · rw [AdjunctionTriangles.Varying.counit, ← Category.assoc, hr,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd, hv]

/-- Simultaneous restriction, with both generating arrows fixed strictly. -/
def restriction : P ⟶ J := (exists_restriction φ f g).choose

theorem restriction_unit : restriction φ f g ≫ π₁ = units φ f g :=
  (exists_restriction φ f g).choose_spec.1

theorem restriction_counit : restriction φ f g ≫ π₂ = counits φ f g :=
  (exists_restriction φ f g).choose_spec.2


omit [Quasicategory (sHom (φ high) (φ low))] [Quasicategory (sHom (φ low) (φ high))] in
/-- The underlying cylinders detect equality of joint families. -/
theorem joint_ext {r s : K ⟶ J} (h : r ≫ π₁ = s ≫ π₁) (k : r ≫ π₂ = s ≫ π₂) : r = s := by
  apply (cancel_mono (jointAdjunctionRepresentatives f g).ι).mp
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono (eligibleUnitRepresentatives f g).ι).mp
    simpa only [AdjunctionTriangles.Varying.unit, Category.assoc] using h
  · apply (cancel_mono (eligibleCounitRepresentatives f g).ι).mp
    simpa only [AdjunctionTriangles.Varying.counit, Category.assoc] using k

private theorem eq_cylinders {Q : SSet.{v}} {a b : Q _⦋0⦌}
    {l r : K ⟶ cylinderMappingFiber a b} :
    l = r ↔ (cylinderMappingFiberHomEquiv a b l).val =
      (cylinderMappingFiberHomEquiv a b r).val :=
  ⟨fun e ↦ e ▸ rfl, fun e ↦ (cylinderMappingFiberHomEquiv a b).injective (Subtype.ext e)⟩

/-- A prescribed family is the restriction precisely when the two marked
intervals agree as simplicial maps on the entire parameter, not just vertices. -/
theorem restriction_eq_iff (a : K ⟶ P) (z : K ⟶ J) :
    a ≫ restriction φ f g = z ↔
      (Δ[1] : SSet.{v}) ◁ (a ≫ forget φ f g) ≫ cylinder φ generators.η.edge =
        (cylinderMappingFiberHomEquiv i₀ fg (z ≫ π₁)).val ∧
      (Δ[1] : SSet.{v}) ◁ (a ≫ forget φ f g) ≫ cylinder φ generators.ε.edge =
        (cylinderMappingFiberHomEquiv gf i₁ (z ≫ π₂)).val := by
  have h : a ≫ restriction φ f g = z ↔
      (a ≫ restriction φ f g) ≫ π₁ = z ≫ π₁ ∧
      (a ≫ restriction φ f g) ≫ π₂ = z ≫ π₂ :=
    ⟨fun e ↦ by rw [e]; exact ⟨rfl, rfl⟩, fun e ↦ joint_ext φ f g e.1 e.2⟩
  rw [h, Category.assoc, restriction_unit, Category.assoc, restriction_counit,
    eq_cylinders, eq_cylinders (l := a ≫ counits φ f g),
    cylinderMappingFiberHomEquiv_naturality, units_cylinder,
    cylinderMappingFiberHomEquiv_naturality gf i₁ a, counits_cylinder,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

/-- The strict fiber over a joint point represents exactly those two equations. -/
def strictFiberEquiv (z : (J) _⦋0⦌) :
    (K ⟶ Limits.pullback (restriction φ f g) (SSet.const z : Δ[0] ⟶ J)) ≃
      {a : K ⟶ P //
        (Δ[1] : SSet.{v}) ◁ (a ≫ forget φ f g) ≫ cylinder φ generators.η.edge =
          (cylinderMappingFiberHomEquiv i₀ fg ((SSet.const z : K ⟶ J) ≫ π₁)).val ∧
        (Δ[1] : SSet.{v}) ◁ (a ≫ forget φ f g) ≫ cylinder φ generators.ε.edge =
          (cylinderMappingFiberHomEquiv gf i₁ ((SSet.const z : K ⟶ J) ≫ π₂)).val } :=
  (homFiberAtVertexEquiv (restriction φ f g) z).trans
    (Equiv.subtypeEquivRight fun a ↦ restriction_eq_iff φ f g a _)


open AdjunctionTriangles

variable {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
local notation "ψ" => (F.obj ∘ φ)
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g

/-- Apply the enriched functor to the four homs, retaining the two labels. -/
def onFour : EnrichedFunctor SSet.{v} L (onLabels ψ) where
  obj z := z
  map x y := F.map (φ x) (φ y)
  map_id x := F.map_id (φ x)
  map_comp x y z := F.map_comp (φ x) (φ y) (φ z)

local notation "postF" => FixedFunctionMappingSpace.post (C := Adj) (D := L)
  (fun z ↦ z) (onFour φ F)

section
omit [Quasicategory (sHom (φ high) (φ low))] [Quasicategory (sHom (φ low) (φ high))]
    [Quasicategory (sHom (φ high) (φ high))] [Quasicategory (sHom (φ low) (φ low))]

theorem image_pair :
    (forget φ f g ≫ postF) ≫ arrowPair ψ =
      SSet.const (V ((ψ) high) ((ψ) low) Ff, V ((ψ) low) ((ψ) high) Fg) := by
  let M := F.map (φ high) (φ low) ⊗ₘ F.map (φ low) (φ high)
  change (forget φ f g ≫ arrowPair φ) ≫ M = _
  erw [forget_pair, SSet.const_comp]
  exact congrArg (fun v ↦ (SSet.const v : P ⟶ _))
    (Prod.ext (congrArg HomotopyCategory.objEquiv (homFunctor_obj_map F f).symm)
      (congrArg HomotopyCategory.objEquiv (homFunctor_obj_map F g).symm))

/-- Postcomposition at fixed arrows, for an arbitrary simplicial functor. -/
def push : P ⟶ fixedArrows ψ Ff Fg :=
  (homFiberAtVertexEquiv (arrowPair ψ) _).symm ⟨_, image_pair φ f g F⟩

theorem push_forget :
    push φ f g F ≫ forget ψ Ff Fg = forget φ f g ≫ postF :=
  congrArg Subtype.val ((homFiberAtVertexEquiv (arrowPair ψ) _).apply_symm_apply
    ⟨_, image_pair φ f g F⟩)

theorem units_post :
    push φ f g F ≫ units ψ Ff Fg = units φ f g ≫ unitMappingFiberMap F f g := by
  apply eq_cylinders.mpr
  erw [cylinderMappingFiberHomEquiv_naturality, units_cylinder,
    unitMappingFiberMap_homEquiv, units_cylinder, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, push_forget]
  rfl

theorem counits_post :
    push φ f g F ≫ counits ψ Ff Fg = counits φ f g ≫ counitMappingFiberMap F f g := by
  apply eq_cylinders.mpr
  erw [cylinderMappingFiberHomEquiv_naturality, counits_cylinder,
    counitMappingFiberMap_homEquiv, counits_cylinder, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, push_forget]
  rfl

end

end

open AdjunctionTriangles

/-- Under the four local equivalences, restricting coherent adjunctions
commutes strictly with the joint representative comparison. -/
theorem restriction_post {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (φ : Adj.{v} → C) (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
    {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    [Quasicategory (sHom (φ high) (φ high))] [Quasicategory (sHom (φ high) (φ low))]
    [Quasicategory (sHom (φ low) (φ high))] [Quasicategory (sHom (φ low) (φ low))]
    [Quasicategory (sHom (F.obj (φ high)) (F.obj (φ high)))]
    [Quasicategory (sHom (F.obj (φ high)) (F.obj (φ low)))]
    [Quasicategory (sHom (F.obj (φ low)) (F.obj (φ high)))]
    [Quasicategory (sHom (F.obj (φ low)) (F.obj (φ low)))]
    (hXX : categoricalEquivalences (F.map (φ high) (φ high)))
    (hXY : categoricalEquivalences (F.map (φ high) (φ low)))
    (hYX : categoricalEquivalences (F.map (φ low) (φ high)))
    (hYY : categoricalEquivalences (F.map (φ low) (φ low))) :
    push φ f g F ≫ restriction (fun i ↦ F.obj (φ i)) (imageArrow F f) (imageArrow F g) =
      restriction φ f g ≫ jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY := by
  apply joint_ext (fun i ↦ F.obj (φ i)) (imageArrow F f) (imageArrow F g)
  · exact (congrArg (push φ f g F ≫ ·)
      (restriction_unit (fun i ↦ F.obj (φ i)) (imageArrow F f) (imageArrow F g))).trans
      ((units_post φ f g F).trans ((congrArg (· ≫ unitMappingFiberMap F f g)
        (restriction_unit φ f g).symm).trans (congrArg (restriction φ f g ≫ ·)
          (Varying.unit_map f g F hXX hXY hYX hYY).symm)))
  · exact (congrArg (push φ f g F ≫ ·)
      (restriction_counit (fun i ↦ F.obj (φ i)) (imageArrow F f) (imageArrow F g))).trans
      ((counits_post φ f g F).trans ((congrArg (· ≫ counitMappingFiberMap F f g)
        (restriction_counit φ f g).symm).trans (congrArg (restriction φ f g ≫ ·)
          (Varying.counit_map f g F hXX hXY hYX hYY).symm)))

end LeanFormalizations.InfinityCosmos.CoherentRestriction
