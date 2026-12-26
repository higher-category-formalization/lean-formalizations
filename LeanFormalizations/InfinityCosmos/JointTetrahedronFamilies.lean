module

public import LeanFormalizations.InfinityCosmos.PrescribedExtensionFamilies
public import LeanFormalizations.InfinityCosmos.AdjunctionTrianglePaths
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Joint tetrahedra with an arbitrary simplicial parameter

After the two triangles of [A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#1-statement-and-conventions)
are specified, a family of joint choices is exactly two diagrams on
Δ[3] × K agreeing on 013, with the two prescribed horns held constant.
No invertibility data or fibrancy of K is needed.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SimplicialCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open PrescribedTriangle

noncomputable section

variable {Q R K L : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q} (s t : Side b)

/-- Uncurry the underlying diagram, forgetting the chosen core presentation. -/
def family (a : K ⟶ extensions s) : (Δ[3] : SSet) ⊗ K ⟶ Q :=
  uncurry (a ≫ full s ≫ underlying Δ[3] Q)

private theorem horn_vertices :
    Function.Surjective ((horn.{v} 3 2).ι.app (op ⦋0⦌)) := by
  intro x
  have hx : x ∈ (horn.{v} 3 2).obj (op ⦋0⦌) := by
    rw [horn_obj_eq_univ (n := 3) 2 0]
    trivial
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem restriction {A B : SSet.{v}} (i : A ⟶ B) (d : A ⟶ Q)
    (u : K ⟶ (ihom B).obj Q) :
    u ≫ (pre i).app Q = stdSimplex.isTerminalObj₀.from K ≫ point _ _ d ≫ underlying A Q ↔
      i ▷ K ≫ uncurry u = fst A K ≫ d := by
  rw [← uncurry_injective.eq_iff, uncurry_pre_app, underlying, point_ι,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), uncurry_functionSpaceDiagramPoint]

theorem family_horn (a : K ⟶ extensions s) :
    (horn 3 2).ι ▷ K ≫ family s a = fst _ K ≫ s.diagram := by
  apply (restriction (horn 3 2).ι s.diagram _).mp
  rw [Category.assoc, Category.assoc, underlying, ← equivalenceCoreMap_ι]
  change a ≫ full s ≫ extensionCoreRestriction _ _ ≫ _ = _
  rw [full, pullback.condition_assoc, ← Category.assoc]
  exact congrArg (· ≫ point _ _ s.diagram ≫ underlying _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem family_injective : Function.Injective (family (K := K) s) := by
  intro a d h
  have e := uncurry_injective h
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply (cancel_mono (underlying Δ[3] Q)).mp
  simpa only [Category.assoc] using e

/-- The horn restriction alone puts every such family in the core. -/
theorem exists_family [Q.Quasicategory] (u : (Δ[3] : SSet) ⊗ K ⟶ Q)
    (h : (horn 3 2).ι ▷ K ≫ u = fst _ K ≫ s.diagram) :
    ∃ a : K ⟶ extensions s, family s a = u := by
  have sq := prescribed_square (horn 3 2).ι (point _ _ s.diagram) horn_vertices
  have hh := (restriction (horn 3 2).ι s.diagram (curry u)).mpr (by rwa [uncurry_curry])
  refine ⟨sq.lift _ _ hh, ?_⟩
  rw [family, full, sq.lift_fst, uncurry_curry]

private theorem face (a : K ⟶ extensions s) :
    stdSimplex.δ 2 ▷ K ≫ family s a =
      uncurry (a ≫ missing s ≫ triangle b ≫ underlying Δ[2] Q) := by
  rw [family, ← uncurry_pre_app, Category.assoc, Category.assoc, underlying,
    ← equivalenceCoreMap_ι, missing_triangle_assoc]

theorem same_face (a : K ⟶ extensions s) (d : K ⟶ extensions t) :
    stdSimplex.δ 2 ▷ K ≫ family s a = stdSimplex.δ 2 ▷ K ≫ family t d ↔
      a ≫ missing s = d ≫ missing t := by
  rw [face, face, uncurry_injective.eq_iff]
  constructor
  · intro h
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply (cancel_mono (underlying Δ[2] Q)).mp
    simpa only [Category.assoc] using h
  · intro h
    rw [← Category.assoc, ← Category.assoc d, h]

/-- The only constraints on an ordered pair of ordinary diagrams. -/
abbrev diagrams (K : SSet.{v}) :=
  {w : ((Δ[3] : SSet) ⊗ K ⟶ Q) × ((Δ[3] : SSet) ⊗ K ⟶ Q) //
    (horn 3 2).ι ▷ K ≫ w.1 = fst _ K ≫ s.diagram ∧
    (horn 3 2).ι ▷ K ≫ w.2 = fst _ K ≫ t.diagram ∧
    stdSimplex.δ 2 ▷ K ≫ w.1 = stdSimplex.δ 2 ▷ K ≫ w.2}

/-- Recover the two actual families on the entire parameter space. -/
def unpack (a : K ⟶ joint s t) : diagrams s t K :=
  ⟨(family s (a ≫ first s t), family t (a ≫ second s t)),
    family_horn _ _, family_horn _ _, (same_face _ _ _ _).mpr (by
      rw [Category.assoc, Category.assoc, first, second, pullback.condition])⟩

theorem unpack_bijective [Q.Quasicategory] : Function.Bijective (unpack (K := K) s t) := by
  constructor
  · intro a d h
    exact pullback.hom_ext (family_injective s (congrArg (fun w ↦ w.val.1) h))
      (family_injective t (congrArg (fun w ↦ w.val.2) h))
  · rintro ⟨⟨u, v⟩, hu, hv, he⟩
    obtain ⟨a, rfl⟩ := exists_family s u hu
    obtain ⟨d, rfl⟩ := exists_family t v hv
    refine ⟨pullback.lift a d ((same_face s t a d).mp he), Subtype.ext ?_⟩
    simp only [unpack, first, second, pullback.lift_fst, pullback.lift_snd]

/-- Ordinary diagrams classify the joint choices even on non-Kan parameters. -/
def diagramEquiv [Q.Quasicategory] (K : SSet.{v}) : (K ⟶ joint s t) ≃ diagrams s t K :=
  Equiv.ofBijective _ (unpack_bijective s t)

theorem unpack_pre (a : K ⟶ joint s t) (k : L ⟶ K) :
    (unpack s t (k ≫ a)).val =
      (Δ[3] ◁ k ≫ (unpack s t a).val.1, Δ[3] ◁ k ≫ (unpack s t a).val.2) := by
  simp only [unpack, family, Category.assoc, uncurry_natural_left]

private theorem post {Z : SSet.{v}} (a : K ⟶ Z) (m : Q ⟶ R)
    (f : Z ⟶ extensionCore Δ[3] Q) :
    uncurry (a ≫ f ≫ extensionCorePostcomp Δ[3] m ≫ underlying Δ[3] R) =
      uncurry (a ≫ f ≫ underlying Δ[3] Q) ≫ m := by
  rw [underlying, extensionCorePostcomp, equivalenceCoreMap_ι, ← Category.assoc,
    ← Category.assoc, uncurry_natural_right, Category.assoc]

theorem unpack_post (a : K ⟶ joint s t) (m : Q ⟶ R) :
    (unpack (s.post m) (t.post m) (a ≫ jointMap s t m)).val =
      ((unpack s t a).val.1 ≫ m, (unpack s t a).val.2 ≫ m) := by
  have e := congrArg (· ≫ underlying Δ[3] R) (jointMap_first s t m)
  have e' := congrArg (· ≫ underlying Δ[3] R) (jointMap_second s t m)
  simp only [Category.assoc] at e e'
  simp only [unpack, family, Category.assoc, e, e']
  exact Prod.ext (by simpa only [Category.assoc] using post a m (first s t ≫ full s))
    (by simpa only [Category.assoc] using post a m (second s t ≫ full t))

end

end LeanFormalizations.Quasicategories.JointTetrahedron

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  [Quasicategory (sHom Y Y)]

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β

/-- The two tetrahedra of the prescribed adjunction in arbitrary families.
The common face may vary across K. Only the two horns stay constant. -/
def tetrahedraEquiv (K : SSet.{v}) :
    (K ⟶ tetrahedra f g η ε α β) ≃
      {w : ((Δ[3] : SSet) ⊗ K ⟶ sHom Y Y) × ((Δ[3] : SSet) ⊗ K ⟶ sHom Y Y) //
        (horn 3 2).ι ▷ K ≫ w.1 = fst _ K ≫ (O).diagram ∧
        (horn 3 2).ι ▷ K ≫ w.2 = fst _ K ≫ (T).diagram ∧
        stdSimplex.δ 2 ▷ K ≫ w.1 = stdSimplex.δ 2 ▷ K ≫ w.2} :=
  diagramEquiv O T K

theorem tetrahedraEquiv_pre {K L : SSet.{v}} (w : K ⟶ tetrahedra f g η ε α β) (k : L ⟶ K) :
    (tetrahedraEquiv f g η ε α β L (k ≫ w)).val =
      (Δ[3] ◁ k ≫ (tetrahedraEquiv f g η ε α β K w).val.1,
       Δ[3] ◁ k ≫ (tetrahedraEquiv f g η ε α β K w).val.2) :=
  unpack_pre O T w k

/-- Postcomposition through the actual comparison on the joint space. -/
theorem tetrahedraEquiv_post {K R : SSet.{v}} [R.Quasicategory]
    (w : K ⟶ tetrahedra f g η ε α β) (m : sHom Y Y ⟶ R) :
    (diagramEquiv ((O).post m) ((T).post m) K (w ≫ jointMap O T m)).val =
      ((tetrahedraEquiv f g η ε α β K w).val.1 ≫ m,
       (tetrahedraEquiv f g η ε α β K w).val.2 ≫ m) :=
  unpack_post O T w m

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
