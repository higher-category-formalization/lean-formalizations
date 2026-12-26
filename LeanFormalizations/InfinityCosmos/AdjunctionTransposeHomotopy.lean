module

public import LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
public import LeanFormalizations.InfinityCosmos.AdjunctionTetrahedra
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The homotopy on the counit mapping space

At a = u and b = identity in [A2 §§2–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#2-the-maps-through-the-triangles)
compare ψφ with the identity. Vary k over the entire mapping space.
The two halves of the square of k with ε give two 3-horns. Use both
chosen composition triangles on one side and the original β on the other.
The missing faces agree on the spine, so a relative homotopy connects
their long edges. Identifying this choice with transport from the identity
in the varying-target family is a further question.

Mathlib’s [horn diagrams](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L427)
are by Joël Riou and Nick Ward (Apache-2.0).
-/

@[expose] public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories

noncomputable section

section Families

variable {Q T : SSet.{v}} {x z : Q _⦋0⦌}

private def transpose {D : SSet.{v}} (a : D ⊗ T ⟶ Q) : D ⟶ (ihom T).obj Q :=
  curry ((β_ T D).hom ≫ a)

private theorem transpose_pre {D E : SSet.{v}} (f : E ⟶ D) (a : D ⊗ T ⟶ Q) :
    f ≫ transpose a = transpose (f ▷ T ≫ a) := by
  rw [transpose, transpose, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

private theorem fill [Q.Quasicategory] (a b c : Δ[2] ⊗ T ⟶ Q)
    (h₀₂ : stdSimplex.δ 2 ▷ T ≫ b = stdSimplex.δ 1 ▷ T ≫ c)
    (h₁₂ : stdSimplex.δ 2 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ c)
    (h₂₃ : stdSimplex.δ 0 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ b) :
    ∃ D : Δ[3] ⊗ T ⟶ Q, stdSimplex.δ 0 ▷ T ≫ D = a ∧
      stdSimplex.δ 1 ▷ T ≫ D = b ∧ stdSimplex.δ 3 ▷ T ≫ D = c := by
  obtain ⟨h, h₀, h₁, h₃⟩ := horn₃₂.exists_desc (transpose a) (transpose b) (transpose c)
    (by rw [transpose_pre, transpose_pre, h₀₂]) (by rw [transpose_pre, transpose_pre, h₁₂])
    (by rw [transpose_pre, transpose_pre, h₂₃])
  obtain ⟨w, hw⟩ := Quasicategory.hornFilling (by decide) (by decide) h
  have side (i : Fin 4) (hi : i ≠ 2) (t : Δ[2] ⊗ T ⟶ Q)
      (e : horn.ι 2 i hi ≫ h = transpose t) :
      stdSimplex.δ i ▷ T ≫ (β_ Δ[3] T).hom ≫ uncurry w = t := by
    rw [hw, ← Category.assoc, horn.ι_ι] at e
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, e,
      transpose, uncurry_curry, SymmetricCategory.symmetry_assoc]
  exact ⟨_, side 0 (by decide) a h₀, side 1 (by decide) b h₁, side 3 (by decide) c h₃⟩

/-- Compare triangles relative to the whole spine. The homotopy in the
mapping fiber is exactly the restriction to edge 02. -/
structure Comparison (d e : Δ[2] ⊗ T ⟶ Q) (f g : T ⟶ cylinderMappingFiber x z) where
  prism : Δ[2] ⊗ (T ⊗ Δ[1]) ⟶ Q
  start : Δ[2] ◁ SSet.ι₀ ≫ prism = d
  finish : Δ[2] ◁ SSet.ι₁ ≫ prism = e
  first : stdSimplex.δ 2 ▷ _ ≫ prism = Δ[1] ◁ fst _ _ ≫ stdSimplex.δ 2 ▷ T ≫ e
  second : stdSimplex.δ 0 ▷ _ ≫ prism = Δ[1] ◁ fst _ _ ≫ stdSimplex.δ 0 ▷ T ≫ e
  homotopy : SSet.Homotopy f g
  diagonal : stdSimplex.δ 1 ▷ _ ≫ prism = run homotopy.h

/-- A prescribed prism over the common spine gives a homotopy on the diagonals. -/
theorem comparePrism (d e : Δ[2] ⊗ T ⟶ Q)
    (f g : T ⟶ cylinderMappingFiber x z)
    (hd : stdSimplex.δ 1 ▷ T ≫ d = run f) (he : stdSimplex.δ 1 ▷ T ≫ e = run g)
    (ha : leftCylinderEndpoint 0 T ≫ stdSimplex.δ 2 ▷ T ≫ e = SSet.const x)
    (hb : leftCylinderEndpoint 1 T ≫ stdSimplex.δ 0 ▷ T ≫ e = SSet.const z)
    (H : Δ[2] ⊗ (T ⊗ Δ[1]) ⟶ Q)
    (start : Δ[2] ◁ SSet.ι₀ ≫ H = d) (finish : Δ[2] ◁ SSet.ι₁ ≫ H = e)
    (spine : ∀ (j : Fin 3), j ≠ 1 →
      stdSimplex.δ j ▷ _ ≫ H = Δ[1] ◁ fst _ _ ≫ stdSimplex.δ j ▷ T ≫ e) :
    ∃ c : Comparison d e f g, c.prism = H := by
  have hA := spine 2 (by decide)
  have hB := spine 0 (by decide)
  have nat (j : Fin 2) : leftCylinderEndpoint j (T ⊗ Δ[1]) ≫ Δ[1] ◁ fst _ _ =
      fst _ _ ≫ leftCylinderEndpoint j T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  obtain ⟨p, hp⟩ := exists_diagonal (x := x) (z := z) (by
    rw [← Category.assoc, nat, Category.assoc, ha, SSet.comp_const]) (by
    rw [← Category.assoc, nat, Category.assoc, hb, SSet.comp_const]) H hA hB
  have ep (a : T ⟶ T ⊗ Δ[1]) (m : T ⟶ cylinderMappingFiber x z)
      (t : Δ[2] ⊗ T ⟶ Q) (ht : Δ[2] ◁ a ≫ H = t) (hm : stdSimplex.δ 1 ▷ T ≫ t = run m) :
      a ≫ p = m := by
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_naturality, ← hp, whisker_exchange_assoc, ht, hm]
  exact ⟨⟨H, start, finish, hA, hB, {
    h := p
    h₀ := ep _ f d start hd
    h₁ := ep _ g e finish he
    rel := by
      apply NatTrans.ext
      funext j
      apply ConcreteCategory.hom_ext
      rintro ⟨y, _⟩
      exact y.property.elim }, hp⟩, rfl⟩

theorem comparison [Q.Quasicategory] (d e : Δ[2] ⊗ T ⟶ Q)
    (f g : T ⟶ cylinderMappingFiber x z)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = stdSimplex.δ 2 ▷ T ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = stdSimplex.δ 0 ▷ T ≫ e)
    (hd : stdSimplex.δ 1 ▷ T ≫ d = run f) (he : stdSimplex.δ 1 ▷ T ≫ e = run g)
    (ha : leftCylinderEndpoint 0 T ≫ stdSimplex.δ 2 ▷ T ≫ e = SSet.const x)
    (hb : leftCylinderEndpoint 1 T ≫ stdSimplex.δ 0 ▷ T ≫ e = SSet.const z) :
    Nonempty (Comparison d e f g) := by
  obtain ⟨W, w₀, w₁, hw⟩ := relative_spine d e h₂ h₀
  let i := T ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H := uncurry (i ≫ W)
  have start : Δ[2] ◁ SSet.ι₀ ≫ H = d := by
    unfold H
    rw [← uncurry_natural_left, ← Category.assoc,
      show SSet.ι₀ ≫ i = lift (𝟙 T) (SSet.const coherentIso.x₀) from rfl, w₀, uncurry_curry]
  have finish : Δ[2] ◁ SSet.ι₁ ≫ H = e := by
    unfold H
    rw [← uncurry_natural_left, ← Category.assoc,
      show SSet.ι₁ ≫ i = lift (𝟙 T) (SSet.const coherentIso.x₁) from rfl, w₁, uncurry_curry]
  have spine (j : Fin 3) (hj : j ≠ 1) :
      stdSimplex.δ j ▷ _ ≫ H = Δ[1] ◁ fst _ _ ≫ stdSimplex.δ j ▷ T ≫ e := by
    have hs : (horn 2 1).ι ▷ _ ≫ H = Λ[2, 1].toSSet ◁ fst _ _ ≫ (horn 2 1).ι ▷ T ≫ e := by
      unfold H i
      rw [← uncurry_pre_app, Category.assoc, hw,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_natural_left,
        uncurry_pre_app, uncurry_curry]
    have h := congrArg (horn.ι 1 j hj ▷ (T ⊗ Δ[1]) ≫ ·) hs
    rwa [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc,
      ← Category.assoc (horn.ι 1 j hj ▷ T), ← comp_whiskerRight, horn.ι_ι] at h
  obtain ⟨c, _⟩ := comparePrism d e f g hd he ha hb H start finish spine
  exact ⟨c⟩

/-- Two Λ³₂ fillings and their induced comparison on the missing faces 013.
The indices on each triple are in omitted-vertex order 0, 1, 3. -/
structure Pasting (a b c a' b' c' : Δ[2] ⊗ T ⟶ Q)
    (f g : T ⟶ cylinderMappingFiber x z) where
  left : Δ[3] ⊗ T ⟶ Q
  right : Δ[3] ⊗ T ⟶ Q
  left₀ : stdSimplex.δ 0 ▷ T ≫ left = a
  left₁ : stdSimplex.δ 1 ▷ T ≫ left = b
  left₃ : stdSimplex.δ 3 ▷ T ≫ left = c
  right₀ : stdSimplex.δ 0 ▷ T ≫ right = a'
  right₁ : stdSimplex.δ 1 ▷ T ≫ right = b'
  right₃ : stdSimplex.δ 3 ▷ T ≫ right = c'
  trace : Comparison (stdSimplex.δ 2 ▷ T ≫ left) (stdSimplex.δ 2 ▷ T ≫ right) f g

private theorem rim_edges (D : Δ[3] ⊗ T ⟶ Q) :
    (stdSimplex.δ 2 ▷ T ≫ stdSimplex.δ 2 ▷ T ≫ D =
      stdSimplex.δ 2 ▷ T ≫ stdSimplex.δ 3 ▷ T ≫ D) ∧
    (stdSimplex.δ 0 ▷ T ≫ stdSimplex.δ 2 ▷ T ≫ D =
      stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 0 ▷ T ≫ D) ∧
    (stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 2 ▷ T ≫ D =
      stdSimplex.δ 1 ▷ T ≫ stdSimplex.δ 1 ▷ T ≫ D) := by
  simp only [← Category.assoc, ← comp_whiskerRight]
  have p := stdSimplex.{v}.δ_comp_δ (show (2 : Fin 3) ≤ 2 by decide)
  have q := stdSimplex.{v}.δ_comp_δ (show (0 : Fin 3) ≤ 1 by decide)
  have r := stdSimplex.{v}.δ_comp_δ (show (1 : Fin 3) ≤ 1 by decide)
  rw [show (2 : Fin 3).succ = 3 by decide, show (2 : Fin 3).castSucc = 2 by decide] at p
  rw [show (1 : Fin 3).succ = 2 by decide, show (0 : Fin 3).castSucc = 0 by decide] at q
  rw [show (1 : Fin 3).succ = 2 by decide, show (1 : Fin 3).castSucc = 1 by decide] at r
  rw [p, q, r]
  exact ⟨rfl, rfl, rfl⟩

private theorem paste [Q.Quasicategory] (a b c a' b' c' : Δ[2] ⊗ T ⟶ Q)
    (f g : T ⟶ cylinderMappingFiber x z)
    (h₀₂ : stdSimplex.δ 2 ▷ T ≫ b = stdSimplex.δ 1 ▷ T ≫ c)
    (h₁₂ : stdSimplex.δ 2 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ c)
    (h₂₃ : stdSimplex.δ 0 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ b)
    (h₀₂' : stdSimplex.δ 2 ▷ T ≫ b' = stdSimplex.δ 1 ▷ T ≫ c')
    (h₁₂' : stdSimplex.δ 2 ▷ T ≫ a' = stdSimplex.δ 0 ▷ T ≫ c')
    (h₂₃' : stdSimplex.δ 0 ▷ T ≫ a' = stdSimplex.δ 0 ▷ T ≫ b')
    (h₀₁ : stdSimplex.δ 2 ▷ T ≫ c = stdSimplex.δ 2 ▷ T ≫ c')
    (h₁₃ : stdSimplex.δ 1 ▷ T ≫ a = stdSimplex.δ 1 ▷ T ≫ a')
    (h₀₃ : stdSimplex.δ 1 ▷ T ≫ b = run f) (h₀₃' : stdSimplex.δ 1 ▷ T ≫ b' = run g)
    (ha : leftCylinderEndpoint 0 T ≫ stdSimplex.δ 2 ▷ T ≫ c' = SSet.const x)
    (hb : leftCylinderEndpoint 1 T ≫ stdSimplex.δ 1 ▷ T ≫ a' = SSet.const z) :
    Nonempty (Pasting a b c a' b' c' f g) := by
  obtain ⟨D, d₀, d₁, d₃⟩ := fill a b c h₀₂ h₁₂ h₂₃
  obtain ⟨E, e₀, e₁, e₃⟩ := fill a' b' c' h₀₂' h₁₂' h₂₃'
  obtain ⟨l, m, n⟩ := rim_edges D
  obtain ⟨r, s, t⟩ := rim_edges E
  refine ⟨⟨D, E, d₀, d₁, d₃, e₀, e₁, e₃, Classical.choice (comparison _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_)⟩⟩
  · rw [l, r, d₃, e₃, h₀₁]
  · rw [m, s, d₀, e₀, h₁₃]
  · rw [n, d₁, h₀₃]
  · rw [t, e₁, h₀₃']
  · rw [r, e₃, ha]
  · rw [s, e₀, hb]

end Families

section Square

variable {Q T : SSet.{v}} {x y : Q _⦋0⦌}
    (a : Δ[1] ⊗ T ⟶ Q)

private theorem repeat_src (ha : leftCylinderEndpoint 0 T ≫ a = SSet.const x) :
    stdSimplex.δ 2 ▷ T ≫ stdSimplex.σ 0 ▷ T ≫ a = SSet.const x := by
  have h := stdSimplex.{v}.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)
  rw [show (1 : Fin 2).succ = 2 by decide, show (0 : Fin 1).castSucc = 0 by decide,
    stdSimplex.δ_one_eq_const, SSet.comp_const] at h
  have p : SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ▷ T =
      snd _ _ ≫ leftCylinderEndpoint 0 T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [← Category.assoc, ← comp_whiskerRight, h, p, Category.assoc, ha, SSet.comp_const]

private theorem repeat_tgt (ha : leftCylinderEndpoint 1 T ≫ a = SSet.const y) :
    stdSimplex.δ 0 ▷ T ≫ stdSimplex.σ 1 ▷ T ≫ a = SSet.const y := by
  have h := stdSimplex.{v}.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) (by decide)
  rw [show (0 : Fin 2).castSucc = 0 by decide, show (0 : Fin 1).succ = 1 by decide,
    stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
  have p : SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ▷ T =
      snd _ _ ≫ leftCylinderEndpoint 1 T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [← Category.assoc, ← comp_whiskerRight, h, p, Category.assoc, ha, SSet.comp_const]

private theorem repeat₀ :
    stdSimplex.δ 0 ▷ T ≫ stdSimplex.σ 0 ▷ T ≫ a = a := by
  rw [← Category.assoc, ← comp_whiskerRight,
    dsimp% stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), id_whiskerRight, Category.id_comp]

private theorem repeat₂ :
    stdSimplex.δ 2 ▷ T ≫ stdSimplex.σ 1 ▷ T ≫ a = a := by
  rw [← Category.assoc, ← comp_whiskerRight,
    dsimp% stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)), id_whiskerRight, Category.id_comp]

private theorem repeat₁ (j : Fin 2) :
    stdSimplex.δ 1 ▷ T ≫ stdSimplex.σ j ▷ T ≫ a = a := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
  · rw [← Category.assoc, ← comp_whiskerRight,
      dsimp% stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)), id_whiskerRight, Category.id_comp]
  · rw [← Category.assoc, ← comp_whiskerRight,
      dsimp% stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)), id_whiskerRight, Category.id_comp]

end Square

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

local notation "V" => SimplicialCategory.homEquiv'

private theorem post {T : SSet.{v}} (a : T ⟶ sHom X Y) (f : of Y ⟶ of Z) :
    lift a (SSet.const (V Y Z f)) ≫ sHomComp X Y Z =
      a ≫ eHomWhiskerLeft SSet X (show Y ⟶ Z from f) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro t
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ Z from f))
    (i.unop.const ⦋0⦌ 0).op PUnit.unit
  exact congrArg (fun b ↦ (sHomComp X Y Z).app i (a.app i t, b)) h.symm

private theorem precomp {T : SSet.{v}} (g : of X ⟶ of Y) (a : T ⟶ sHom Y Z) :
    lift (SSet.const (V X Y g)) a ≫ sHomComp X Y Z =
      a ≫ eHomWhiskerRight SSet (show X ⟶ Y from g) Z := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro t
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from g))
    (i.unop.const ⦋0⦌ 0).op PUnit.unit
  exact congrArg (fun b ↦ (sHomComp X Y Z).app i (b, a.app i t)) h.symm

private theorem pre_edge {a b : of Y ⟶ of Z}
    (g : of X ⟶ of Y) (e : (sHom Y Z).Edge (V Y Z a) (V Y Z b)) :
    (eHomWhiskerRight SSet (show X ⟶ Y from g) Z).app _ e.edge =
      (horizontal (Edge.id (V X Y g)) e).edge := by
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from g))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  rw [horizontal_edge]
  exact congrArg (fun t ↦ (sHomComp X Y Z).app _ (t, e.edge)) h

private theorem post_edge {a b : of X ⟶ of Y}
    (e : (sHom X Y).Edge (V X Y a) (V X Y b)) (f : of Y ⟶ of Z) :
    (eHomWhiskerLeft SSet X (show Y ⟶ Z from f)).app _ e.edge =
      (horizontal e (Edge.id (V Y Z f))).edge := by
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ Z from f))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  rw [horizontal_edge]
  exact congrArg (fun t ↦ (sHomComp X Y Z).app _ (e.edge, t)) h

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (β : LeftFiller f g η ε) (m : UnitChoice f g η) (n : CounitChoice f g ε)

local notation "U" => K f g
local notation "k" => run (𝟙 U)
local notation "F" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)

/-- The two triangles in the enriched square first vary k (i = 1, j = 0)
or ε (i = 0, j = 1). -/
def squarePart (i j : Fin 2) : Δ[2] ⊗ U ⟶ sHom Y Y :=
  lift (stdSimplex.σ i ▷ U ≫ k) (stdSimplex.σ j ▷ U ≫ fixed U ε) ≫ sHomComp Y Y Y

/-- Actual tetrahedra interpolating between the transposed composite and
the identity, with β retained in the second 012 face. -/
abbrev CounitPasting :=
  Pasting (squarePart f g ε 1 0) (Δ[2] ◁ m.map ≫ n.triangle) (m.triangle ≫ F)
    (squarePart f g ε 0 1) (stdSimplex.σ 0 ▷ U ≫ k)
    (fst _ _ ≫ horn₃₂.ι₃ ≫ (tau f g η ε β).diagram) (m.map ≫ n.map) (𝟙 U)

private theorem square_edges :
    stdSimplex.δ 2 ▷ U ≫ squarePart f g ε 1 0 =
      k ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) ≫ F ∧
    stdSimplex.δ 0 ▷ U ≫ squarePart f g ε 1 0 = fixed U ε ∧
    stdSimplex.δ 2 ▷ U ≫ squarePart f g ε 0 1 =
      fixed U (horizontal (Edge.id (V Y Y (g ≫ f))) ε) ∧
    stdSimplex.δ 0 ▷ U ≫ squarePart f g ε 0 1 = k := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₂,
      repeat_src _ (fixed_start _ _)]
    refine (post k (g ≫ f)).trans ?_
    exact congrArg (k ≫ ·) (eHomWhiskerLeft_comp SSet Y (g : Y ⟶ X) (f : X ⟶ Y))
  · rw [squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₀,
      repeat_tgt _ h.2, precomp]
    erw [eHomWhiskerRight_id, Category.comp_id]
  · rw [squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₂,
      repeat_src _ h.1]
    refine (precomp (g ≫ f) (fixed U ε)).trans ?_
    rw [fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (pre_edge (g ≫ f) ε)
  · rw [squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₀,
      repeat_tgt _ (fixed_end _ _), post]
    erw [eHomWhiskerLeft_id, Category.comp_id]

private theorem square_end :
    leftCylinderEndpoint 1 U ≫ stdSimplex.δ 1 ▷ U ≫ squarePart f g ε 0 1 =
      SSet.const (V Y Y (𝟙 (of Y))) := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  rw [squarePart, CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁,
    CartesianMonoidalCategory.comp_lift_assoc, run, h.2, fixed_end, post]
  erw [eHomWhiskerLeft_id, Category.comp_id]

/-- The K-side homotopy exists for every choice of composition triangles.
Its target tetrahedron is built with the prescribed β. -/
theorem counit_pasting [Quasicategory (sHom Y Y)] :
    Nonempty (CounitPasting f g η ε β m n) := by
  obtain ⟨s, t, u, v⟩ := square_edges f g ε
  obtain ⟨b₂, b₀, b₁⟩ := tau_base_edges f g η ε β
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  apply paste
  · rw [← whisker_exchange_assoc, n.first, ← Category.assoc, ← run_naturality,
      Category.comp_id, ← Category.assoc, m.diagonal]
  · rw [← Category.assoc _ m.triangle, s, m.second, Category.assoc]
  · rw [t, ← whisker_exchange_assoc, n.second, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [repeat_src _ h.1, CartesianMonoidalCategory.whiskerRight_fst_assoc, b₁,
      Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, SSet.comp_const]
  · rw [u, CartesianMonoidalCategory.whiskerRight_fst_assoc, b₀]
  · rw [v, repeat₀]
  · rw [← Category.assoc, m.first, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, b₂, doubleWhisker_edge]
    exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (post_edge (rightFirst f g η) f)
  · rw [squarePart, squarePart, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁, repeat₁, repeat₁]
  · rw [← whisker_exchange_assoc, n.diagonal, run_naturality]
  · exact repeat₁ _ _
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, b₂]
    exact fixed_start U (doubleWhisker f g η)
  · exact square_end f g ε

include β in
theorem counit_homotopy [Quasicategory (sHom Y Y)] :
    Nonempty (SSet.Homotopy (m.map ≫ n.map) (𝟙 U)) := by
  obtain ⟨D⟩ := counit_pasting f g η ε β m n
  exact ⟨D.trace.homotopy⟩

section Evaluate

variable {T D E Q R : SSet.{v}}

/-- Evaluate a simplex family at a chosen vertex of its parameter. -/
def atVertex (w : Δ[0] ⟶ T) (d : D ⊗ T ⟶ Q) : D ⟶ Q :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ d

theorem atVertex_pre (w : Δ[0] ⟶ T) (r : E ⟶ D) (d : D ⊗ T ⟶ Q) :
    r ≫ atVertex w d = atVertex w (r ▷ T ≫ d) := by
  rw [atVertex, atVertex, CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, Category.comp_id, Category.id_comp,
    ← Category.assoc r, stdSimplex.isTerminalObj₀.hom_ext
      (r ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]

private theorem evaluate_run {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    atVertex (vertex e) (run (𝟙 _)) = SSet.yonedaEquiv.symm e.edge := by
  rw [atVertex,
    ← CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← run_naturality,
    Category.comp_id, run_vertex, fixed, CartesianMonoidalCategory.lift_fst_assoc,
    Category.id_comp]

private theorem paired {d : ℕ} (x : Q _⦋d⦌) (y : R _⦋d⦌) :
    lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) =
      (SSet.yonedaEquiv (X := Q ⊗ R) (n := ⦋d⦌)).symm (x, y) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    erw [SSet.yonedaEquiv_symm_comp]
  · exact CartesianMonoidalCategory.lift_fst _ _
  · exact CartesianMonoidalCategory.lift_snd _ _

end Evaluate

private theorem evaluate_square (i j : Fin 2) :
    atVertex (vertex ε) (squarePart f g ε i j) = SSet.yonedaEquiv.symm
      ((sHomComp Y Y Y).app _ ((sHom Y Y).σ i ε.edge, (sHom Y Y).σ j ε.edge)) := by
  rw [squarePart, atVertex, CartesianMonoidalCategory.comp_lift_assoc]
  change lift (atVertex (vertex ε) _) (atVertex (vertex ε) _) ≫ _ = _
  rw [← atVertex_pre, ← atVertex_pre, evaluate_run, fixed, atVertex,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
    stdSimplex.σ_comp_yonedaEquiv_symm, stdSimplex.σ_comp_yonedaEquiv_symm,
    paired]
  erw [SSet.yonedaEquiv_symm_comp]

/-- Evaluating the second tetrahedron at ε gives an extension of the exact
horn τ from A2 §1. In particular the β face has not been replaced. -/
theorem at_counit_tau (D : CounitPasting f g η ε β m n) :
    (horn 3 2).ι ≫ atVertex (vertex ε) D.right = (tau f g η ε β).diagram := by
  obtain ⟨_, a, b⟩ := tau_faces f g η ε β
  apply horn.hom_ext'
  intro j hj
  rw [← Category.assoc, horn.ι_ι, atVertex_pre]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
  · rw [D.right₀, evaluate_square]
    exact a.symm
  · rw [D.right₁, ← atVertex_pre, evaluate_run, stdSimplex.σ_comp_yonedaEquiv_symm]
    exact b.symm
  · rw [D.right₃, atVertex, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
