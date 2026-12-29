module

public import RiehlVerity.InfinityCosmos.WalkingTetrahedronComparison
public import RiehlVerity.InfinityCosmos.JointTetrahedronFamilies
public import LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies
import all RiehlVerity.InfinityCosmos.JointTetrahedronFamilies
import all RiehlVerity.InfinityCosmos.WalkingTetrahedronComparison
import all RiehlVerity.InfinityCosmos.WalkingAdjunctionTetrahedra
import all LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
import all LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies

/-!
# Powered tetrahedra above fixed triangles

For the marked data of Riehl–Verity, [*Homotopy coherent adjunctions*,
§1.1](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=4) and [Example 3.1.11](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=22),
identify all parameterized choices of both 3-arrows and their common face.
The four homs and parameter have the same universe. Only the counit
endomorphism hom must be a quasicategory. No claim of extension to all of Adj.

Mathlib's [simplex operators](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L322-L330)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021 Kim Morrison).
[Currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L267-L269)
is by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison).
[Braiding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L56-L62)
is by Kim Morrison (copyright 2020 Kim Morrison).
[Cartesian projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L425)
are by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright 2019 Kim Morrison, Adam Topaz). Apache-2.0 is reproduced in
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.CoherentTriangles

open Quasicategories PrescribedTriangle JointTetrahedron FixedFunctionMappingSpace
open HomotopyTwoCategory AdjunctionTriangles WalkingAdjunction

noncomputable section

variable {Q K L : SSet.{v}}

/-- The diagram on Δ[n] × K classified by an n-simplex of the powered hom. -/
def poweredDiagram (K Q : SSet.{v}) (n : ℕ) :
    ((ihom K).obj Q) _⦋n⦌ ≃ ((Δ[n] : SSet) ⊗ K ⟶ Q) where
  toFun x := (β_ _ _).hom ≫ uncurry (yonedaEquiv.symm x)
  invFun d := yonedaEquiv (curry ((β_ _ _).inv ≫ d))
  left_inv x := by simp only [Iso.inv_hom_id_assoc, curry_uncurry, Equiv.apply_symm_apply]
  right_inv d := by simp only [Equiv.symm_apply_apply, uncurry_curry, Iso.hom_inv_id_assoc]

private theorem constant_eval (D : RightMappingComparison.SCat.{v}) (x y : D) (K : SSet.{v}) :
    uncurry ((constantPower K D).map x y) = snd K (x ⟶[SSet] y) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨k, a⟩
  change (x ⟶[SSet] y).map (𝟙 n) a = a
  simp

theorem poweredDiagram_face {n : ℕ} (x : ((ihom K).obj Q) _⦋n + 1⦌) (j : Fin (n + 2)) :
    stdSimplex.δ j ▷ K ≫ poweredDiagram K Q _ x =
      poweredDiagram K Q n (((ihom K).obj Q).δ j x) := by
  simp only [poweredDiagram, Equiv.coe_fn_mk, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

theorem poweredDiagram_pre {n : ℕ} (k : L ⟶ K) (x : ((ihom K).obj Q) _⦋n⦌) :
    Δ[n] ◁ k ≫ poweredDiagram K Q n x =
      poweredDiagram L Q n (((MonoidalClosed.pre k).app Q).app _ x) := by
  simp only [poweredDiagram, Equiv.coe_fn_mk, ← yonedaEquiv_symm_comp, uncurry_pre_app,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem poweredDiagram_const {n : ℕ} (x : Q _⦋n⦌) (K : SSet.{v}) :
    poweredDiagram K Q n ((curry (snd K Q)).app _ x) = fst _ K ≫ yonedaEquiv.symm x := by
  simp only [poweredDiagram, Equiv.coe_fn_mk, ← yonedaEquiv_symm_comp, uncurry_natural_left,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
    CartesianMonoidalCategory.braiding_hom_snd_assoc]

private theorem point_family (x : Q _⦋3⦌) (K : SSet.{v}) :
    uncurry (stdSimplex.isTerminalObj₀.from K ≫
      point Δ[3] Q (yonedaEquiv.symm x) ≫ underlying Δ[3] Q) =
    fst _ K ≫ yonedaEquiv.symm x := by
  rw [underlying, point_ι,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), uncurry_functionSpaceDiagramPoint]

private theorem face_eq {a b : ((ihom K).obj Q) _⦋3⦌} :
    stdSimplex.δ 2 ▷ K ≫ poweredDiagram K Q 3 a =
      stdSimplex.δ 2 ▷ K ≫ poweredDiagram K Q 3 b ↔
    ((ihom K).obj Q).δ 2 a = ((ihom K).obj Q).δ 2 b := by
  rw [poweredDiagram_face, poweredDiagram_face, (poweredDiagram K Q 2).injective.eq_iff]

open RightMappingComparison (SCat)

private theorem constant_map (D : SCat.{v}) (x y : D) (K : SSet.{v}) :
    (constantPower K D).map x y = curry (snd K (x ⟶[SSet] y)) :=
  uncurry_injective ((constant_eval D x y K).trans (uncurry_curry _).symm)

/-- A presentation of constantPower with the identity object map visible to consumers. -/
@[expose] def constantLabels (K : SSet.{v}) (D : SCat.{v}) :
    EnrichedFunctor SSet.{v} D (power K D) where
  obj := id
  map x y := curry (snd K (x ⟶[SSet] y))
  map_id x := by
    rw [← constant_map]
    exact (constantPower K D).map_id x
  map_comp x y z := by
    rw [← constant_map, ← constant_map, ← constant_map]
    exact (constantPower K D).map_comp x y z

theorem constantLabels_eq (K : SSet.{v}) (D : SCat.{v}) :
    constantLabels K D = constantPower K D := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact (constant_map D x y K).symm

private theorem constant_face {Q : SSet.{v}} (K : SSet.{v}) {d : (Λ[3, 2] : SSet) ⟶ Q}
    {j : Δ[2] ⟶ (Λ[3, 2] : SSet.{v})} {x : Q _⦋2⦌} (h : j ≫ d = yonedaEquiv.symm x) :
    j ≫ d ≫ curry (snd K Q) =
      yonedaEquiv.symm ((curry (snd K Q)).app (op ⦋2⦌) x) := by
  rw [← Category.assoc, h, yonedaEquiv_symm_comp]

private theorem horn_constant (K : SSet.{v}) (d : (Λ[3, 2] : SSet) ⟶ Q)
    {u v w : Q _⦋2⦌}
    (h₃ : horn₃₂.ι₃ ≫ d = yonedaEquiv.symm u)
    (h₀ : horn₃₂.ι₀ ≫ d = yonedaEquiv.symm v)
    (h₁ : horn₃₂.ι₁ ≫ d = yonedaEquiv.symm w) (a : ((ihom K).obj Q) _⦋3⦌) :
    (horn 3 2).ι ▷ K ≫ poweredDiagram K Q 3 a = fst _ K ≫ d ↔
      ((ihom K).obj Q).δ 3 a = (curry (snd K Q)).app _ u ∧
      ((ihom K).obj Q).δ 0 a = (curry (snd K Q)).app _ v ∧
      ((ihom K).obj Q).δ 1 a = (curry (snd K Q)).app _ w := by
  rw [← horn_iff _ (constant_face K h₃) (constant_face K h₀) (constant_face K h₁),
    ← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd]
  simp only [poweredDiagram, Equiv.coe_fn_mk, BraidedCategory.braiding_naturality_left_assoc]
  rw [← cancel_epi (β_ (Λ[3, 2] : SSet) K).hom, CartesianMonoidalCategory.braiding_hom_snd_assoc]

private theorem mapped_faces {A B : SCat.{v}} {x y : A} {b : Boundary x y}
    (p : Triangles b) (F : EnrichedFunctor SSet A B)
    (a c : (F.obj y ⟶[SSet] F.obj y) _⦋3⦌) :
    (∃ q : Tetrahedra (p.map F), q.ω = a ∧ q.τ = c) ↔
      ((F.obj y ⟶[SSet] F.obj y).δ 3 a = (F.map y y).app _ ((eComp SSet y x y).app (op ⦋2⦌)
        (p.right, (x ⟶[SSet] y).σ 0 ((x ⟶[SSet] y).σ 0 b.left))) ∧
       (F.obj y ⟶[SSet] F.obj y).δ 0 a = (F.map y y).app _ ((eComp SSet y y y).app (op ⦋2⦌)
        ((y ⟶[SSet] y).σ 1 b.ε.edge, (y ⟶[SSet] y).σ 0 b.ε.edge)) ∧
       (F.obj y ⟶[SSet] F.obj y).δ 1 a = (F.map y y).app _ ((y ⟶[SSet] y).σ 0 b.ε.edge)) ∧
      ((F.obj y ⟶[SSet] F.obj y).δ 3 c = (F.map y y).app _ ((eComp SSet y x y).app (op ⦋2⦌)
        ((y ⟶[SSet] x).σ 0 ((y ⟶[SSet] x).σ 0 b.right), p.left)) ∧
       (F.obj y ⟶[SSet] F.obj y).δ 0 c = (F.map y y).app _ ((eComp SSet y y y).app (op ⦋2⦌)
        ((y ⟶[SSet] y).σ 0 b.ε.edge, (y ⟶[SSet] y).σ 1 b.ε.edge)) ∧
       (F.obj y ⟶[SSet] F.obj y).δ 1 c = (F.map y y).app _ ((y ⟶[SSet] y).σ 0 b.ε.edge)) ∧
      (F.obj y ⟶[SSet] F.obj y).δ 2 a = (F.obj y ⟶[SSet] F.obj y).δ 2 c := by
  simp only [Tetrahedra.map_pair, SSet.σ_naturality_apply]
  constructor
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨⟨q.ω₃, q.ω₀, q.ω₁⟩, ⟨q.τ₃, q.τ₀, q.τ₁⟩, q.ω₂.trans q.τ₂.symm⟩
  · rintro ⟨⟨a₃, a₀, a₁⟩, ⟨c₃, c₀, c₁⟩, h⟩
    exact ⟨⟨a, c, _, a₃, rfl, a₁, a₀, c₃, h.symm, c₁, c₀⟩, rfl, rfl⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

local notation "V" => SimplicialCategory.homEquiv'

variable (φ : Adj.{v} → C)
  (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
  (η : (sHom (φ high) (φ high)).Edge
    (V (φ high) (φ high) (𝟙 (of (φ high)))) (V (φ high) (φ high) (f ≫ g)))
  (ε : (sHom (φ low) (φ low)).Edge
    (V (φ low) (φ low) (g ≫ f)) (V (φ low) (φ low) (𝟙 (of (φ low)))))
  (p : Triangles (prescribed φ f g η ε))

local notation "O" => omega f g η ε (Prod.snd (fillerEquiv φ f g η ε p))
local notation "T" => tau f g η ε (Prod.fst (fillerEquiv φ f g η ε p))

local notation "Z" => sHom (φ low) (φ low)
local notation "Labels" => onLabels φ
local notation "P" K => p.map (constantLabels K Labels)

/-- Both tetrahedron diagrams in the powered target. -/
def poweredPair (q : Tetrahedra (P K)) :
    ((Δ[3] : SSet) ⊗ K ⟶ Z) × ((Δ[3] : SSet) ⊗ K ⟶ Z) :=
  (poweredDiagram K Z 3 q.ω, poweredDiagram K Z 3 q.τ)

private theorem poweredPair_injective :
    Function.Injective (poweredPair (K := K) φ f g η ε p) := by
  rintro ⟨a, c, m, _, ha, _⟩ ⟨a', c', m', _, ha', _⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl := (poweredDiagram K Z 3).injective h₁
  obtain rfl := (poweredDiagram K Z 3).injective h₂
  cases ha.symm.trans ha'
  rfl

private theorem powered_range (a c : ((ihom K).obj Z) _⦋3⦌) :
    (poweredDiagram K Z 3 a, poweredDiagram K Z 3 c) ∈
        Set.range (poweredPair (K := K) φ f g η ε p) ↔
      (horn 3 2).ι ▷ K ≫ poweredDiagram K Z 3 a = fst _ K ≫ (O).diagram ∧
      (horn 3 2).ι ▷ K ≫ poweredDiagram K Z 3 c = fst _ K ≫ (T).diagram ∧
      stdSimplex.δ 2 ▷ K ≫ poweredDiagram K Z 3 a =
        stdSimplex.δ 2 ▷ K ≫ poweredDiagram K Z 3 c := by
  obtain ⟨o₃, o₀, o₁⟩ := omega_faces f g η ε (fillerEquiv φ f g η ε p).2
  obtain ⟨t₃, t₀, t₁⟩ := tau_faces f g η ε (fillerEquiv φ f g η ε p).1
  rw [Edge.CompStruct.idCompId_simplex] at o₃ t₃
  rw [horn_constant K _ o₃ o₀ o₁, horn_constant K _ t₃ t₀ t₁, face_eq]
  refine Iff.trans ?_ (mapped_faces p (constantLabels K Labels) a c)
  constructor
  · rintro ⟨q, h⟩
    exact ⟨q, (poweredDiagram K Z 3).injective (Prod.mk.inj h).1,
      (poweredDiagram K Z 3).injective (Prod.mk.inj h).2⟩
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨q, rfl⟩

private theorem powered_mem (z : ((Δ[3] : SSet) ⊗ K ⟶ Z) × ((Δ[3] : SSet) ⊗ K ⟶ Z)) :
    z ∈ Set.range (poweredPair (K := K) φ f g η ε p) ↔
      (horn 3 2).ι ▷ K ≫ z.1 = fst _ K ≫ (O).diagram ∧
      (horn 3 2).ι ▷ K ≫ z.2 = fst _ K ≫ (T).diagram ∧
      stdSimplex.δ 2 ▷ K ≫ z.1 = stdSimplex.δ 2 ▷ K ≫ z.2 := by
  obtain ⟨a, c⟩ := z
  obtain ⟨a, rfl⟩ := (poweredDiagram K Z 3).surjective a
  obtain ⟨c, rfl⟩ := (poweredDiagram K Z 3).surjective c
  exact powered_range φ f g η ε p a c

variable [hZ : Quasicategory (sHom (φ low) (φ low))]

/-- Every simplicial parameter, with both triangles fixed by the constant-power functor. -/
def poweredTetrahedraEquiv (K : SSet.{v}) :
    Tetrahedra (P K) ≃ (K ⟶ joint O T) :=
  (Equiv.ofInjective (poweredPair (K := K) φ f g η ε p) (poweredPair_injective (K := K) φ f g η ε p)).trans
    ((Equiv.subtypeEquivRight (powered_mem (K := K) φ f g η ε p)).trans (diagramEquiv (Q := Z) O T K).symm)

theorem unpack_poweredTetrahedraEquiv (q : Tetrahedra (P K)) :
    (unpack O T (poweredTetrahedraEquiv φ f g η ε p K q)).val =
      poweredPair φ f g η ε p q := by
  let z : diagrams O T K :=
    ⟨poweredPair φ f g η ε p q, (powered_mem φ f g η ε p _).mp ⟨q, rfl⟩⟩
  exact congrArg Subtype.val ((diagramEquiv (Q := Z) O T K).apply_symm_apply z)

/-- Both projections recover the very same parameterized middle face. -/
theorem powered_middle (q : Tetrahedra (P K)) :
    let z := unpack O T (poweredTetrahedraEquiv φ f g η ε p K q)
    stdSimplex.δ 2 ▷ K ≫ z.val.1 = poweredDiagram K Z 2 q.μ ∧
    stdSimplex.δ 2 ▷ K ≫ z.val.2 = poweredDiagram K Z 2 q.μ := by
  dsimp only
  rw [unpack_poweredTetrahedraEquiv]
  exact ⟨(poweredDiagram_face q.ω 2).trans (congrArg _ q.ω₂),
    (poweredDiagram_face q.τ 2).trans (congrArg _ q.τ₂)⟩

/-- Restriction on the joint space is restriction of all three marked simplices
by the actual enriched power functor. This includes all simplex operators. -/
theorem powered_pre (k : L ⟶ K) (q : Tetrahedra (P K)) :
    let q' := (poweredTetrahedraEquiv φ f g η ε p L).symm
      (k ≫ poweredTetrahedraEquiv φ f g η ε p K q)
    let r := q.map (restrictPower k Labels)
    q'.ω = r.ω ∧ q'.τ = r.τ ∧ q'.μ = r.μ := by
  intro q' r
  have e : poweredPair φ f g η ε p q' =
      (Δ[3] ◁ k ≫ poweredDiagram K Z 3 q.ω, Δ[3] ◁ k ≫ poweredDiagram K Z 3 q.τ) := by
    rw [← unpack_poweredTetrahedraEquiv]
    dsimp only [q']
    rw [Equiv.apply_symm_apply, unpack_pre, unpack_poweredTetrahedraEquiv]
    rfl
  erw [poweredDiagram_pre, poweredDiagram_pre] at e
  have hω : q'.ω = r.ω := (poweredDiagram L Z 3).injective (Prod.mk.inj e).1
  have hτ : q'.τ = r.τ := (poweredDiagram L Z 3).injective (Prod.mk.inj e).2
  exact ⟨hω, hτ, q'.ω₂.symm.trans ((congrArg (((ihom L).obj Z).δ 2) hω).trans r.ω₂)⟩

/-- On constant families this is the original vertex comparison, including over Δ[0]. -/
theorem powered_constant (K : SSet.{v}) (q : Tetrahedra p) :
    poweredTetrahedraEquiv φ f g η ε p K (q.map (constantLabels K Labels)) =
      stdSimplex.isTerminalObj₀.from K ≫ yonedaEquiv.symm (jointVertexEquiv φ f g η ε p q) := by
  apply (unpack_bijective O T (K := K)).injective
  apply Subtype.ext
  rw [unpack_poweredTetrahedraEquiv]
  obtain ⟨ho, ht, _⟩ := projections φ f g η ε p q
  change (poweredDiagram K Z 3 ((curry (snd K Z)).app _ q.ω),
    poweredDiagram K Z 3 ((curry (snd K Z)).app _ q.τ)) = _
  erw [poweredDiagram_const, poweredDiagram_const]
  simp only [unpack, family, Category.assoc, reassoc_of% ho, reassoc_of% ht]
  exact Prod.ext (point_family q.ω K).symm (point_family q.τ K).symm

/-- A coherent family over the specified triangles determines a joint family
whose two projections are the original marked arrows. -/
theorem joint_of_family (a : K ⟶ space (C := Adj.{v}) (D := Labels) (fun x ↦ x))
    (h : throughTriangles a = ⟨(prescribed φ f g η ε).map (constantLabels K Labels), P K⟩) :
    ∃ w : K ⟶ joint O T, (unpack O T w).val =
      (poweredDiagram K Z 3 (familyTetrahedra a).ω,
        poweredDiagram K Z 3 (familyTetrahedra a).τ) ∧
      stdSimplex.δ 2 ▷ K ≫ (unpack O T w).val.1 =
        poweredDiagram K Z 2 (familyTetrahedra a).μ := by
  let R (s : Σ b : Boundary (D := power K Labels) high low, Triangles b) :=
    ∀ q : Tetrahedra s.2, ∃ w : K ⟶ joint O T, (unpack O T w).val =
      (poweredDiagram K Z 3 q.ω, poweredDiagram K Z 3 q.τ) ∧
      stdSimplex.δ 2 ▷ K ≫ (unpack O T w).val.1 = poweredDiagram K Z 2 q.μ
  have r : R (throughTriangles a) := by
    rw [h]
    intro q
    exact ⟨poweredTetrahedraEquiv φ f g η ε p K q,
      unpack_poweredTetrahedraEquiv φ f g η ε p q, (powered_middle φ f g η ε p q).1⟩
  exact r (familyTetrahedra a)

end

end LeanFormalizations.InfinityCosmos.CoherentTriangles
