module

import RiehlVerity.InfinityCosmos.PoweredTetrahedra
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Test the representing property on the walking arrow and all simplex operators
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory Opposite
open scoped Simplicial

universe v u

namespace LeanFormalizations.PoweredTetrahedraTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CoherentTriangles WalkingAdjunction
open Quasicategories JointTetrahedron FixedFunctionMappingSpace

noncomputable section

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

variable [hZ : Quasicategory (sHom (φ low) (φ low))]

-- A general family on any simplex, with no constancy requirement on its common face.
example {m n : ℕ} (i : Δ[m] ⟶ (Δ[n] : SSet.{v})) (w : Δ[n] ⟶ joint O T) :
    let x := (poweredTetrahedraEquiv φ f g η ε p Δ[n]).symm w
    let y := (poweredTetrahedraEquiv φ f g η ε p Δ[m]).symm (i ≫ w)
    let r := x.map (restrictPower i Labels)
    y.ω = r.ω ∧ y.τ = r.τ ∧ y.μ = r.μ := by
  have h := powered_pre φ f g η ε p i ((poweredTetrahedraEquiv φ f g η ε p Δ[n]).symm w)
  simpa only [Equiv.apply_symm_apply] using h

example (w : Δ[1] ⟶ joint O T) :
    ∃ q : Tetrahedra (p.map (constantLabels Δ[1] Labels)),
      (unpack O T w).val = poweredPair φ f g η ε p q ∧
      stdSimplex.δ 2 ▷ Δ[1] ≫ (unpack O T w).val.2 =
        poweredDiagram Δ[1] Z 2 q.μ := by
  obtain ⟨q, rfl⟩ := (poweredTetrahedraEquiv φ f g η ε p _).surjective w
  exact ⟨q, unpack_poweredTetrahedraEquiv φ f g η ε p q, (powered_middle φ f g η ε p q).2⟩

example (q : Tetrahedra p) :
    SSet.yonedaEquiv (poweredTetrahedraEquiv φ f g η ε p Δ[0] (q.map (constantLabels Δ[0] Labels))) =
      jointVertexEquiv φ f g η ε p q := by
  rw [powered_constant, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp, Equiv.apply_symm_apply]

-- In the quasicategory cosmos the two labels may coincide.
private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

example :
    ∃ p : Triangles (prescribed (labels A A) i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Tetrahedra (p.map (constantLabels Δ[1] (onLabels (labels A A))))) := by
  let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  obtain ⟨r, l, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  let e := fillerEquiv (labels A A) i i (Identity.unit A) (Identity.counit A)
  let p := e.symm (l, r)
  let : Quasicategory (sHom (labels A A low) (labels A A low)) :=
    quasicategoryInfinityCosmos.functorSpaceQuasicategory _ _
  refine ⟨p, (poweredTetrahedraEquiv (labels A A) i i (Identity.unit A)
    (Identity.counit A) p Δ[1]).nonempty_congr.mpr ?_⟩
  rw [show fillerEquiv (labels A A) i i (Identity.unit A) (Identity.counit A)
    p = (l, r) from e.apply_symm_apply _]
  exact h.elim fun z ↦ ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm z⟩

end

end LeanFormalizations.PoweredTetrahedraTests
