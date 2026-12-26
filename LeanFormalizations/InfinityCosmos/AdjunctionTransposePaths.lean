module

public import LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillers
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.TransposePathTransport
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Simplicial transpose maps at the counit

[A2 §§2–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#2-the-maps-through-the-triangles)
uses two transpose maps at a = u, b = identity. We work with the
corresponding mapping fibers in the enriched homs, writing g for u.
Keep the entire composing triangles. At the counit and identity,
compare them with the original right triangle and a degeneracy.
The last theorem applies the endpoint calculation given global homotopies
with the required value at the identity. It leaves their construction and
the higher comparison with the two tetrahedra open.

We use Mathlib’s [horn pushout](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L67-L99)
by Joël Riou and Nick Ward and [triangle structures](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L161-L251)
by Joël Riou and Arnoud van der Leer, Apache-2.0.
-/

@[expose] public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories

noncomputable section

section Composition

variable {Q T : SSet.{v}} {x y z : Q _⦋0⦌}

/-- The family represented by a map to a fixed-endpoint mapping space. -/
abbrev run (m : T ⟶ cylinderMappingFiber x y) :=
  (cylinderMappingFiberHomEquiv x y m).val

theorem run_naturality {S : SSet.{v}} (k : S ⟶ T) (f : T ⟶ cylinderMappingFiber x y) :
    run (k ≫ f) = Δ[1] ◁ k ≫ run f := cylinderMappingFiberHomEquiv_naturality x y k f

private theorem face (i : Fin 2) (T : SSet.{v}) :
    stdSimplex.δ i ▷ T = snd _ _ ≫ leftCylinderEndpoint (if i = 1 then 0 else 1) T := by
  apply CartesianMonoidalCategory.hom_ext <;> fin_cases i <;>
    simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]

/-- A triangle family whose outer endpoints are constant has a diagonal in the mapping fiber. -/
theorem exists_diagonal {a b : Δ[1] ⊗ T ⟶ Q}
    (ha : leftCylinderEndpoint 0 T ≫ a = SSet.const x)
    (hb : leftCylinderEndpoint 1 T ≫ b = SSet.const z)
    (d : Δ[2] ⊗ T ⟶ Q)
    (d₂ : stdSimplex.δ 2 ▷ T ≫ d = a) (d₀ : stdSimplex.δ 0 ▷ T ≫ d = b) :
    ∃ m : T ⟶ cylinderMappingFiber x z, stdSimplex.δ 1 ▷ T ≫ d = run m := by
  let e := stdSimplex.δ 1 ▷ T ≫ d
  have h₀ : stdSimplex.δ 1 ▷ T ≫ e = stdSimplex.δ 1 ▷ T ≫ a := by
    unfold e
    rw [← d₂, ← Category.assoc, ← Category.assoc (stdSimplex.δ _ ▷ T) (stdSimplex.δ _ ▷ T) d,
      ← comp_whiskerRight, ← comp_whiskerRight,
      dsimp% stdSimplex.δ_comp_δ_self (n := 0) (i := 1)]
  have h₁ : stdSimplex.δ 0 ▷ T ≫ e = stdSimplex.δ 0 ▷ T ≫ b := by
    unfold e
    rw [← d₀, ← Category.assoc, ← Category.assoc (stdSimplex.δ _ ▷ T) (stdSimplex.δ _ ▷ T) d,
      ← comp_whiskerRight, ← comp_whiskerRight,
      dsimp% stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) (by simp)]
  refine ⟨(cylinderMappingFiberHomEquiv _ _).symm ⟨e, ?_, ?_⟩, ?_⟩
  · rw [face, Category.assoc, Category.assoc, ite_eq_left rfl] at h₀
    apply Eq.trans _ ha
    simpa using congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ ·) h₀
  · rw [face, Category.assoc, Category.assoc, ite_eq_right (by decide)] at h₁
    apply Eq.trans _ hb
    simpa using congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ ·) h₁
  · rw [run, Equiv.apply_symm_apply]

/-- A chosen composite with its entire parameterized triangle. -/
structure Composite (a b : Δ[1] ⊗ T ⟶ Q) (x z : Q _⦋0⦌) where
  map : T ⟶ cylinderMappingFiber x z
  triangle : Δ[2] ⊗ T ⟶ Q
  first : stdSimplex.δ 2 ▷ T ≫ triangle = a
  second : stdSimplex.δ 0 ▷ T ≫ triangle = b
  diagonal : stdSimplex.δ 1 ▷ T ≫ triangle = run map

private theorem lift_horn [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{v}).rlp ((pre (horn 2 1).ι).app Q) :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre

theorem compose [Q.Quasicategory] (a b : Δ[1] ⊗ T ⟶ Q)
    (ha : leftCylinderEndpoint 0 T ≫ a = SSet.const x)
    (hab : leftCylinderEndpoint 1 T ≫ a = leftCylinderEndpoint 0 T ≫ b)
    (hb : leftCylinderEndpoint 1 T ≫ b = SSet.const z) :
    Nonempty (Composite a b x z) := by
  have eq : stdSimplex.δ 0 ▷ T ≫ a = stdSimplex.δ 1 ▷ T ≫ b := by
    rw [face, face, ite_eq_left rfl, ite_eq_right (by decide), Category.assoc,
      Category.assoc, hab]
  obtain ⟨h, hu, hv⟩ := (horn₂₁.isPushout.map (tensorRight T)).exists_desc a b eq
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms (lift_horn (Q := Q))
  let d := uncurry (curry h ≫ s)
  have hd : (horn 2 1).ι ▷ T ≫ d = h := by
    unfold d
    rw [← uncurry_pre_app, Category.assoc, hs, Category.comp_id,
      uncurry_curry]
  have h₂ : stdSimplex.δ 2 ▷ T ≫ d = a := by
    change horn₂₁.ι₀₁ ▷ T ≫ h = a at hu
    rw [← hu, ← hd, ← Category.assoc, ← comp_whiskerRight, horn.ι_ι]
  have h₀ : stdSimplex.δ 0 ▷ T ≫ d = b := by
    change horn₂₁.ι₁₂ ▷ T ≫ h = b at hv
    rw [← hv, ← hd, ← Category.assoc, ← comp_whiskerRight, horn.ι_ι]
  obtain ⟨m, hm⟩ := exists_diagonal ha hb d h₂ h₀
  exact ⟨⟨m, d, h₂, h₀, hm⟩⟩

/-- Agreement on the two short edges is agreement on the spine. -/
theorem spine_eq {d e : Δ[2] ⊗ T ⟶ Q}
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = stdSimplex.δ 2 ▷ T ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = stdSimplex.δ 0 ▷ T ≫ e) :
    curry d ≫ (pre (horn 2 1).ι).app Q = curry e ≫ (pre (horn 2 1).ι).app Q := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_pre_app, uncurry_curry, uncurry_curry]
  apply (horn₂₁.isPushout.map (tensorRight T)).hom_ext
  · change horn₂₁.ι₀₁ ▷ _ ≫ _ = horn₂₁.ι₀₁ ▷ _ ≫ _
    rwa [← Category.assoc, ← Category.assoc _ _ e, ← comp_whiskerRight, horn.ι_ι]
  · change horn₂₁.ι₁₂ ▷ _ ≫ _ = horn₂₁.ι₁₂ ▷ _ ≫ _
    rwa [← Category.assoc, ← Category.assoc _ _ e, ← comp_whiskerRight, horn.ι_ι]

/-- The comparison of two triangle families can be made constant over their common spine. -/
theorem relative_spine [Q.Quasicategory]
    (d e : Δ[2] ⊗ T ⟶ Q)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = stdSimplex.δ 2 ▷ T ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = stdSimplex.δ 0 ▷ T ≫ e) :
    ∃ W : T ⊗ coherentIso ⟶ (ihom Δ[2]).obj Q,
      lift (𝟙 T) (SSet.const coherentIso.x₀) ≫ W = curry d ∧
      lift (𝟙 T) (SSet.const coherentIso.x₁) ≫ W = curry e ∧
      W ≫ (pre (horn 2 1).ι).app Q = fst _ _ ≫ curry e ≫ (pre (horn 2 1).ι).app Q := by
  let p := (pre (horn 2 1).ι).app Q
  have he : curry d ≫ p = curry e ≫ p := spine_eq h₂ h₀
  exact exists_coherentHomotopy_over_of_rlp_monomorphisms lift_horn he (rfl : curry e ≫ p = _)

private theorem stationary_spine [Q.Quasicategory]
    (d e : Δ[2] ⊗ Δ[0] ⟶ Q)
    (h₂ : stdSimplex.δ 2 ▷ Δ[0] ≫ d = stdSimplex.δ 2 ▷ Δ[0] ≫ e)
    (h₀ : stdSimplex.δ 0 ▷ Δ[0] ≫ d = stdSimplex.δ 0 ▷ Δ[0] ≫ e) :
    ∃ H : Δ[2] ⊗ Δ[1] ⟶ Q,
      Δ[2] ◁ stdSimplex.δ 1 ≫ H = d ∧ Δ[2] ◁ stdSimplex.δ 0 ≫ H = e ∧
      (horn 2 1).ι ▷ Δ[1] ≫ H =
        Λ[2, 1].toSSet ◁ stdSimplex.isTerminalObj₀.from Δ[1] ≫
          (horn 2 1).ι ▷ Δ[0] ≫ e := by
  obtain ⟨W, w₀, w₁, hw⟩ := relative_spine d e h₂ h₀
  let i := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}))
    (SSet.yonedaEquiv.symm coherentIso.hom.edge)
  have i₀ : stdSimplex.δ 1 ≫ i = lift (𝟙 _) (SSet.const coherentIso.x₀) := by
    unfold i
    rw [CartesianMonoidalCategory.comp_lift,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)]
  have i₁ : stdSimplex.δ 0 ≫ i = lift (𝟙 _) (SSet.const coherentIso.x₁) := by
    unfold i
    rw [CartesianMonoidalCategory.comp_lift, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)]
  refine ⟨uncurry (i ≫ W), ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, ← Category.assoc, i₀, w₀, uncurry_curry]
  · rw [← uncurry_natural_left, ← Category.assoc, i₁, w₁, uncurry_curry]
  · rw [← uncurry_pre_app, Category.assoc, hw, ← Category.assoc,
      show i ≫ fst _ _ = _ from CartesianMonoidalCategory.lift_fst _ _,
      uncurry_natural_left, uncurry_pre_app, uncurry_curry]

/-- An actual fixed edge over any parameter. -/
abbrev fixed (T : SSet.{v}) (a : Q.Edge x y) : Δ[1] ⊗ T ⟶ Q :=
  fst _ _ ≫ SSet.yonedaEquiv.symm a.edge

theorem fixed_start (T : SSet.{v}) (a : Q.Edge x y) :
    leftCylinderEndpoint 0 T ≫ fixed T a = SSet.const x := by
  rw [fixed, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from T), ← stdSimplex.δ_one_eq_const,
    Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

theorem fixed_end (T : SSet.{v}) (a : Q.Edge x y) :
    leftCylinderEndpoint 1 T ≫ fixed T a = SSet.const y := by
  rw [fixed, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from T), ← stdSimplex.δ_zero_eq_const,
    Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

def vertex (a : Q.Edge x y) : Δ[0] ⟶ cylinderMappingFiber x y :=
  (cylinderMappingFiberHomEquiv _ _).symm ⟨fixed _ a, fixed_start _ a, fixed_end _ a⟩

theorem run_vertex (a : Q.Edge x y) : run (vertex a) = fixed _ a := by
  rw [vertex, run, Equiv.apply_symm_apply]

private theorem fixed_side {a : Q.Edge x y} {s : Q _⦋2⦌} {i : Fin 3}
    (h : Q.δ i s = a.edge) :
    stdSimplex.δ i ▷ Δ[0] ≫ fst _ _ ≫ SSet.yonedaEquiv.symm s = fixed Δ[0] a := by
  rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h]

/-- A path from the selected diagonal to the specified one, retaining the
entire prism with fixed 01 and 12. -/
structure Prism (d : Δ[2] ⊗ Δ[0] ⟶ Q) (m : Δ[0] ⟶ cylinderMappingFiber x z)
    {a : Q.Edge x y} {b : Q.Edge y z} {c : Q.Edge x z} (t : Edge.CompStruct a b c) where
  path : Δ[1] ⟶ cylinderMappingFiber x z
  start : stdSimplex.δ 1 ≫ path = m
  finish : stdSimplex.δ 0 ≫ path = vertex c
  diagram : Δ[2] ⊗ Δ[1] ⟶ Q
  bottom : Δ[2] ◁ stdSimplex.δ 1 ≫ diagram = d
  top : Δ[2] ◁ stdSimplex.δ 0 ≫ diagram = fst _ _ ≫ SSet.yonedaEquiv.symm t.simplex
  first : stdSimplex.δ 2 ▷ Δ[1] ≫ diagram = fixed _ a
  second : stdSimplex.δ 0 ▷ Δ[1] ≫ diagram = fixed _ b
  diagonal : stdSimplex.δ 1 ▷ Δ[1] ≫ diagram = run path

theorem compare [Q.Quasicategory] {A B : Δ[1] ⊗ T ⟶ Q}
    (m : Composite A B x z) (k : Δ[0] ⟶ T)
    {a : Q.Edge x y} {b : Q.Edge y z} {c : Q.Edge x z} (t : Edge.CompStruct a b c)
    (ha : Δ[1] ◁ k ≫ A = fixed _ a) (hb : Δ[1] ◁ k ≫ B = fixed _ b) :
    Nonempty (Prism (Δ[2] ◁ k ≫ m.triangle) (k ≫ m.map) t) := by
  let d := Δ[2] ◁ k ≫ m.triangle
  let e := fst _ (Δ[0] : SSet.{v}) ≫ SSet.yonedaEquiv.symm t.simplex
  have h₂ : stdSimplex.δ 2 ▷ Δ[0] ≫ d = stdSimplex.δ 2 ▷ Δ[0] ≫ e := by
    unfold d e
    rw [← whisker_exchange_assoc, m.first, ha, fixed_side t.d₂]
  have h₀ : stdSimplex.δ 0 ▷ Δ[0] ≫ d = stdSimplex.δ 0 ▷ Δ[0] ≫ e := by
    unfold d e
    rw [← whisker_exchange_assoc, m.second, hb, fixed_side t.d₀]
  obtain ⟨H, hstart, hend, hs⟩ := stationary_spine d e h₂ h₀
  have hA : stdSimplex.δ 2 ▷ Δ[1] ≫ H = fixed _ a := by
    have h := congrArg (horn₂₁.ι₀₁ ▷ Δ[1] ≫ ·) hs
    unfold e at h
    rw [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc,
      ← Category.assoc (horn₂₁.ι₀₁ ▷ _), ← comp_whiskerRight, horn.ι_ι, fixed_side t.d₂,
      fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at h
    exact h
  have hB : stdSimplex.δ 0 ▷ Δ[1] ≫ H = fixed _ b := by
    have h := congrArg (horn₂₁.ι₁₂ ▷ Δ[1] ≫ ·) hs
    unfold e at h
    rw [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc,
      ← Category.assoc (horn₂₁.ι₁₂ ▷ _), ← comp_whiskerRight, horn.ι_ι, fixed_side t.d₀,
      fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at h
    exact h
  obtain ⟨p, hp⟩ := exists_diagonal (fixed_start _ a) (fixed_end _ b) H hA hB
  refine ⟨⟨p, ?_, ?_, H, hstart, hend, hA, hB, hp⟩⟩
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_naturality, ← hp,
      whisker_exchange_assoc, hstart]
    unfold d
    rw [← whisker_exchange_assoc, m.diagonal, run_naturality]
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_vertex, run_naturality, ← hp,
      whisker_exchange_assoc, hend]
    exact fixed_side t.d₁

end Composition

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

local notation "V" => SimplicialCategory.homEquiv'

private theorem post_vertex (a : of X ⟶ of Y) (b : of Y ⟶ of Z) :
    (eHomWhiskerLeft SSet X (show Y ⟶ Z from b)).app _ (V X Y a) = V X Z (a ≫ b) :=
  congrArg (HomotopyCategory.objEquiv (X := sHom X Z))
    (CatEnrichedOrdinary.homEquiv_comp a b).symm

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

/-- Maps from fg to the identity, in the endomorphisms of Y. -/
abbrev K := cylinderMappingFiber (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))

/-- Maps from g to g. -/
abbrev L := cylinderMappingFiber (V Y X g) (V Y X g)

/-- The family of triangles defining φ. -/
abbrev UnitChoice :=
  Composite (fixed (K f g) (rightFirst f g η))
    (run (𝟙 (K f g)) ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g))
    (V Y X g) (V Y X g)

/-- The family of triangles defining ψ. -/
abbrev CounitChoice :=
  Composite (run (𝟙 (L g)) ≫ eHomWhiskerLeft SSet Y (show X ⟶ Y from f))
    (fixed (L g) ε) (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))

theorem choices [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    Nonempty (UnitChoice f g η × CounitChoice f g ε) := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 (K f g))).property
  have k := (cylinderMappingFiberHomEquiv _ _ (𝟙 (L g))).property
  obtain ⟨a⟩ : Nonempty (UnitChoice f g η) := by
    apply compose _ _ (fixed_start _ _)
    · rw [fixed_end, ← Category.assoc, run, h.1, SSet.const_comp]
      exact congrArg SSet.const (post_vertex (g ≫ f) g).symm
    · rw [← Category.assoc, run, h.2, SSet.const_comp, post_vertex (𝟙 (of Y)) g]
      exact congrArg SSet.const (congrArg (V Y X) (Category.id_comp g))
  obtain ⟨b⟩ : Nonempty (CounitChoice f g ε) := by
    apply compose _ _ _ _ (fixed_end _ _)
    · rw [← Category.assoc, run, k.1, SSet.const_comp, post_vertex]
    · rw [fixed_start, ← Category.assoc, run, k.2, SSet.const_comp, post_vertex]
  exact ⟨a, b⟩

private theorem atCounit :
    Δ[1] ◁ vertex ε ≫ run (𝟙 (K f g)) ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) =
      fixed _ (rightSecond f g ε) := by
  rw [← Category.assoc, ← run_naturality, Category.comp_id, run_vertex,
    fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
  have hg := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ X from g))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t)
    ((horizontal_edge ε (Edge.id (V Y X g))).trans
      (congrArg (fun y ↦ (sHomComp Y Y X).app _ (ε.edge, y)) hg.symm)).symm

private theorem atIdentity :
    Δ[1] ◁ vertex (Edge.id (V Y X g)) ≫ run (𝟙 (L g)) ≫
        eHomWhiskerLeft SSet Y (show X ⟶ Y from f) =
      fixed _ (Edge.id (V Y Y (g ≫ f))) := by
  rw [← Category.assoc, ← run_naturality, Category.comp_id, run_vertex, fixed, fixed,
    Category.assoc, SSet.yonedaEquiv_symm_comp, Edge.id_edge, Edge.id_edge,
    σ_naturality_apply, post_vertex g f]

/-- At ε the triangle defining φ deforms to the given α, with the
whole spine fixed. The diagonal of this prism is the path φ(ε) → 1. -/
theorem alpha_prism [Quasicategory (sHom Y X)] (m : UnitChoice f g η)
    (α : RightFiller f g η ε) :
    Nonempty (Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α) := by
  apply compare m (vertex ε) α _ (atCounit f g ε)
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- At 1 the triangle defining ψ deforms to the actual source degeneracy
of ε. The diagonal is the right-unit path r from ψ(1) to ε. -/
theorem unit_prism [Quasicategory (sHom Y Y)] (n : CounitChoice f g ε) :
    Nonempty (Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
      (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε)) := by
  apply compare n _ _ (atIdentity f g)
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem pair {Q : SSet.{v}} [Q.Quasicategory] {r s : Δ[1] ⟶ Q}
    (h : stdSimplex.δ 0 ≫ r = stdSimplex.δ 1 ≫ s) :
    ∃ a : Δ[2] ⟶ Q, stdSimplex.δ 2 ≫ a = r ∧ stdSimplex.δ 0 ≫ a = s := by
  obtain ⟨p, h₀, h₁⟩ := horn₂₁.isPushout.exists_desc r s h
  obtain ⟨a, ha⟩ := Quasicategory.hornFilling (by simp) (by simp) p
  exact ⟨a, by simp [← h₀, ha], by simp [← h₁, ha]⟩

variable {f g η ε} {m : UnitChoice f g η} {n : CounitChoice f g ε}
    {α : RightFiller f g η ε}
    (p : Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α)
    (r : Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
      (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε))

/-- Both composites in the right-unit calculation exist for every choice
of the two prisms. The first long edge is the required value of ρ at 1,
the second is the transported value on the counit side. -/
theorem composites [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    (∃ a : Δ[2] ⟶ L g,
      stdSimplex.δ 2 ≫ a = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ a = p.path) ∧
    (∃ b : Δ[2] ⟶ K f g,
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path) := by
  let : (L g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (K f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  constructor
  · apply pair
    rw [← Category.assoc, r.finish, p.start]
  · apply pair
    rw [← Category.assoc, p.finish, r.start]

open TransposePathTransport in
/-- Apply right-unit transport to the actual transposes. The remaining
input is a pair of global homotopies with the prescribed value of ρ at
the identity. No second composite needs to be supplied. -/
theorem at_counit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
    (σ : SSet.Homotopy (m.map ≫ n.map) (𝟙 _))
    (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 _))
    (a : Δ[2] ⟶ L g) (ha₂ : stdSimplex.δ 2 ≫ a = r.path ≫ m.map)
    (ha₀ : stdSimplex.δ 0 ≫ a = p.path)
    (ha₁ : point (stdSimplex.δ 1 ≫ a) = vertex (Edge.id (V Y X g)) ≫ family ρ) :
    ∃ (b : Δ[2] ⟶ K f g) (z w : Δ[0] ⟶ overUnit m.map n.map r.path),
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path ∧
      value m.map n.map r.path z 1 = vertex (Edge.id (V Y X g)) ≫ n.map ≫ family σ ∧
      value m.map n.map r.path w 1 = vertex (Edge.id (V Y X g)) ≫ family ρ ≫
        (ihom Δ[1]).map n.map ∧
      value m.map n.map r.path z 0 = vertex ε ≫ family σ ∧
      value m.map n.map r.path w 0 = point (stdSimplex.δ 1 ≫ b) ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints (K f g))
          (endpoints m.map n.map r.path) i) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  let : (K f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  obtain ⟨b, hb₂, hb₀⟩ := (composites p r).2
  obtain ⟨z, w, h, k, j, l, i⟩ := transport m.map n.map r.path σ ρ _ r.start p.path
    a b ha₂ ha₀ ha₁ hb₂ hb₀
  rw [← Category.assoc, r.finish] at j
  exact ⟨b, z, w, hb₂, hb₀, h, k, j, l, i⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
