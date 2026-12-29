module

public import RiehlVerity.InfinityCosmos.WalkingTriangleComparison
public import RiehlVerity.InfinityCosmos.WalkingAdjunctionTetrahedra
public import LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra

/-!
# Marked tetrahedra and vertices of the joint extension space

Compare Riehl–Verity, *Homotopy coherent adjunctions*, §1.1 and the last
diagram of Example 3.1.11. With both triangles fixed, the two full projections
determine the vertex, including the common face. The comparison of vertices
does not require quasicategory hypotheses.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.CoherentTriangles

open Quasicategories PrescribedTriangle JointTetrahedron
open HomotopyTwoCategory AdjunctionTriangles WalkingAdjunction

noncomputable section

section Joint

variable {Q : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q} (s t : Side b)

/-- Read the two actual 3-simplices from the two full projections. -/
def readPair (z : (joint s t) _⦋0⦌) : Q _⦋3⦌ × Q _⦋3⦌ :=
  (yonedaEquiv ((point _ _).symm (yonedaEquiv.symm z ≫ first s t ≫ full s)),
   yonedaEquiv ((point _ _).symm (yonedaEquiv.symm z ≫ second s t ≫ full t)))

theorem readPair_injective : Function.Injective (readPair s t) := by
  intro x y h
  simp only [readPair, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc]
    exact h.1
  · apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc]
    exact h.2

private theorem readPair_eq (z : (joint s t) _⦋0⦌) (a c : Q _⦋3⦌) :
    readPair s t z = (a, c) ↔
    yonedaEquiv.symm z ≫ first s t ≫ full s = point _ _ (yonedaEquiv.symm a) ∧
    yonedaEquiv.symm z ≫ second s t ≫ full t = point _ _ (yonedaEquiv.symm c) := by
  simp only [readPair, Prod.mk.injEq, ← Equiv.eq_symm_apply, Equiv.symm_symm]

private theorem pair_iff (a c : Q _⦋3⦌) :
    (a, c) ∈ Set.range (readPair s t) ↔
      (horn 3 2).ι ≫ yonedaEquiv.symm a = s.diagram ∧
      (horn 3 2).ι ≫ yonedaEquiv.symm c = t.diagram ∧ Q.δ 2 a = Q.δ 2 c := by
  have test := lift_iff s t (point _ _ (yonedaEquiv.symm a)) (point _ _ (yonedaEquiv.symm c))
  simp only [point_pre, stdSimplex.isTerminalObj₀.hom_ext
    (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp,
    EmbeddingLike.apply_eq_iff_eq] at test
  have e : stdSimplex.δ 2 ≫ yonedaEquiv.symm a = stdSimplex.δ 2 ≫ yonedaEquiv.symm c ↔
      Q.δ 2 a = Q.δ 2 c := by
    rw [← yonedaEquiv.injective.eq_iff, stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← e, ← test]
  simp only [Set.mem_range, readPair_eq]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨yonedaEquiv.symm z, h⟩
  · rintro ⟨w, h⟩
    refine ⟨yonedaEquiv w, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact h

private theorem horn_iff (d : (Λ[3, 2] : SSet) ⟶ Q)
    {u v w : Q _⦋2⦌}
    (h₃ : horn₃₂.ι₃ ≫ d = yonedaEquiv.symm u)
    (h₀ : horn₃₂.ι₀ ≫ d = yonedaEquiv.symm v)
    (h₁ : horn₃₂.ι₁ ≫ d = yonedaEquiv.symm w) (a : Q _⦋3⦌) :
    (horn 3 2).ι ≫ yonedaEquiv.symm a = d ↔ Q.δ 3 a = u ∧ Q.δ 0 a = v ∧ Q.δ 1 a = w := by
  have e (i : Fin 4) (hi : i ≠ 2) :
      horn.ι 2 i hi ≫ (horn 3 2).ι ≫ yonedaEquiv.symm a = yonedaEquiv.symm (Q.δ i a) := by
    apply yonedaEquiv.injective
    rw [← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · intro h
    rw [h] at e
    exact ⟨yonedaEquiv.symm.injective ((e 3 (by decide)).symm.trans h₃),
      yonedaEquiv.symm.injective ((e 0 (by decide)).symm.trans h₀),
      yonedaEquiv.symm.injective ((e 1 (by decide)).symm.trans h₁)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    apply horn.hom_ext'
    intro i hi
    rw [e]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 3 := by revert i; decide
    · exact h₀.symm
    · exact h₁.symm
    · exact h₃.symm

private theorem face_two {a : Q _⦋3⦌} {m : Q _⦋2⦌} (h : Q.δ 2 a = m) :
    stdSimplex.δ 2 ≫ yonedaEquiv.symm a = yonedaEquiv.symm m := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

end Joint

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

/-- Retain the two full tetrahedra as a pair of simplices. -/
def markedPair (q : Tetrahedra p) :
    (sHom (φ low) (φ low)) _⦋3⦌ × (sHom (φ low) (φ low)) _⦋3⦌ := (q.ω, q.τ)

theorem markedPair_injective : Function.Injective (markedPair φ f g η ε p) := by
  rintro ⟨a, c, m, _, ha, _⟩ ⟨a', c', m', _, ha', _⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  cases ha.symm.trans ha'
  rfl

private theorem ranges (z : (sHom (φ low) (φ low)) _⦋3⦌ × (sHom (φ low) (φ low)) _⦋3⦌) :
    z ∈ Set.range (markedPair φ f g η ε p) ↔ z ∈ Set.range (readPair O T) := by
  obtain ⟨a, c⟩ := z
  obtain ⟨o₃, o₀, o₁⟩ := omega_faces f g η ε (fillerEquiv φ f g η ε p).2
  obtain ⟨t₃, t₀, t₁⟩ := tau_faces f g η ε (fillerEquiv φ f g η ε p).1
  rw [Edge.CompStruct.idCompId_simplex] at o₃ t₃
  rw [pair_iff, horn_iff _ o₃ o₀ o₁, horn_iff _ t₃ t₀ t₁]
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨q.ω₃, q.ω₀, q.ω₁⟩, ⟨q.τ₃, q.τ₀, q.τ₁⟩, q.ω₂.trans q.τ₂.symm⟩
  · rintro ⟨⟨a₃, a₀, a₁⟩, ⟨c₃, c₀, c₁⟩, h⟩
    exact ⟨⟨a, c, _, a₃, rfl, a₁, a₀, c₃, h.symm, c₁, c₀⟩, rfl⟩

/-- Compatible marked tetrahedra are precisely vertices of the joint extension space. -/
def jointVertexEquiv : Tetrahedra p ≃ (joint O T) _⦋0⦌ :=
  (Equiv.ofInjective _ (markedPair_injective φ f g η ε p)).trans
    ((Equiv.subtypeEquivRight (ranges φ f g η ε p)).trans
      (Equiv.ofInjective _ (readPair_injective O T)).symm)

theorem readPair_jointVertexEquiv (q : Tetrahedra p) :
    readPair O T (jointVertexEquiv φ f g η ε p q) = (q.ω, q.τ) := by
  let e := Equiv.ofInjective _ (readPair_injective O T)
  let z : Set.range (readPair O T) :=
    ⟨markedPair φ f g η ε p q, (ranges φ f g η ε p _).mp ⟨q, rfl⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply z)

/-- The full projections and the middle projection recover ω, τ and μ. -/
theorem projections (q : Tetrahedra p) :
    let w := yonedaEquiv.symm (jointVertexEquiv φ f g η ε p q)
    w ≫ first O T ≫ full O = point _ _ (yonedaEquiv.symm q.ω) ∧
    w ≫ second O T ≫ full T = point _ _ (yonedaEquiv.symm q.τ) ∧
    w ≫ first O T ≫ missing O ≫ triangle _ = point _ _ (yonedaEquiv.symm q.μ) := by
  have h := (readPair_eq O T _ q.ω q.τ).mp (readPair_jointVertexEquiv φ f g η ε p q)
  refine ⟨h.1, h.2, ?_⟩
  rw [missing_triangle, ← Category.assoc, ← Category.assoc, Category.assoc _ (first _ _),
    h.1, point_pre]
  apply congrArg (point Δ[2] (sHom (φ low) (φ low)))
  exact face_two (Q := sHom (φ low) (φ low)) q.ω₂

/-- The obstruction is exactly the equality of missing-face components for this pair. -/
theorem nonempty_iff [Quasicategory (sHom (φ low) (φ low))]
    (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌) :
    Nonempty (Tetrahedra p) ↔
      π₀.mk ((missing O).app _ x) = π₀.mk ((missing T).app _ y) :=
  (jointVertexEquiv φ f g η ε p).nonempty_congr.trans (joint_iff O T x y)

/-- A coherent extension with the specified triangles forces the component test,
even for arbitrary individual fillers of the two horns. -/
theorem components_of_functor (F : EnrichedFunctor SSet.{v} Adj.{v} C)
    [Quasicategory (sHom (F.obj low) (F.obj low))]
    (f : of (F.obj high) ⟶ of (F.obj low)) (g : of (F.obj low) ⟶ of (F.obj high))
    (η : (sHom (F.obj high) (F.obj high)).Edge
      (V (F.obj high) (F.obj high) (𝟙 (of (F.obj high)))) (V (F.obj high) (F.obj high) (f ≫ g)))
    (ε : (sHom (F.obj low) (F.obj low)).Edge
      (V (F.obj low) (F.obj low) (g ≫ f)) (V (F.obj low) (F.obj low) (𝟙 (of (F.obj low)))))
    (p : Triangles (prescribed F.obj f g η ε))
    (h : (⟨boundary (reindex F), triangles (reindex F)⟩ :
      Σ b : Boundary (D := onLabels F.obj) high low, Triangles b) =
        ⟨prescribed F.obj f g η ε, p⟩)
    (x : (extensions (omega f g η ε (fillerEquiv F.obj f g η ε p).2)) _⦋0⦌)
    (y : (extensions (tau f g η ε (fillerEquiv F.obj f g η ε p).1)) _⦋0⦌) :
    π₀.mk ((missing (omega f g η ε (fillerEquiv F.obj f g η ε p).2)).app _ x) =
      π₀.mk ((missing (tau f g η ε (fillerEquiv F.obj f g η ε p).1)).app _ y) := by
  apply (nonempty_iff F.obj f g η ε p x y).mp
  exact (congrArg (fun z : Σ b : Boundary (D := onLabels F.obj) high low, Triangles b ↦
    Nonempty (Tetrahedra z.2)) h).mp
    ⟨WalkingAdjunction.tetrahedra (reindex F)⟩

end

end LeanFormalizations.InfinityCosmos.CoherentTriangles
