module

public import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Opposite duality of the cylinder mapping comparisons

The opposite reverses the interval of the actual fixed-endpoint cylinder
and exchanges the two joins with a point. The resulting square identifies
the left and right comparison maps on every standard simplex. Reversing
an ordinary simplicial homotopy and using the Kan property gives the
right comparison of HTT Corollary 4.2.1.8.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory
noncomputable section

/-- Opposite of the cylinder with the interval reversed and the parameter taken opposite. -/
def cylinderReverse (T : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ T.op ≅ ((Δ[1] : SSet.{u}) ⊗ T).op :=
  ((SSet.stdSimplex.opIso ⦋1⦌).symm ⊗ᵢ Iso.refl T.op) ≪≫
    Functor.Monoidal.μIso SSet.opFunctor _ _

/-- Reversal is natural in the parameter of the cylinder. -/
theorem cylinderReverse_hom_natural {T U : SSet.{u}} (f : T ⟶ U) :
    ((Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map f) ≫ (cylinderReverse U).hom =
      (cylinderReverse T).hom ≫ SSet.opFunctor.map ((Δ[1] : SSet.{u}) ◁ f) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

/-- Reversal sends each cylinder endpoint to the opposite of the reversed endpoint. -/
theorem cylinderReverse_hom_endpoint (i : Fin 2) (T : SSet.{u}) :
    leftCylinderEndpoint i T.op ≫ (cylinderReverse T).hom =
      SSet.opFunctor.map (leftCylinderEndpoint i.rev T) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply Prod.ext
  · change ((SSet.stdSimplex.opIso ⦋1⦌).inv.app n
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : T.op ⟶ Δ[1]).app n a)) =
      (SSet.opFunctor.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev) : T ⟶ Δ[1])).app n a
    apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    simp only [SSet.stdSimplex.opIso_inv_app_hom_apply, SSet.opFunctor_map, Equiv.apply_symm_apply]
    rfl
  · rfl

/-- Taking opposites of a constant simplicial map takes the opposite vertex. -/
theorem op_const {T X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.opFunctor.map (SSet.const x : T ⟶ X) = SSet.const (SSet.opObjEquiv.symm x) := by
  rw [show (SSet.const x : T ⟶ X) =
    SSet.stdSimplex.isTerminalObj₀.from T ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) by rfl]
  rw [Functor.map_comp, opFunctor_map_const_vertex, ← Category.assoc, SSet.comp_const]

private def oppositeCylinderTests {T X : SSet.{u}} (x y : X _⦋0⦌) :
    (T ⟶ cylinderMappingFiber x y) ≃
      (T.op ⟶ cylinderMappingFiber (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
  let e : (((Δ[1] : SSet.{u}) ⊗ T) ⟶ X) ≃ (((Δ[1] : SSet.{u}) ⊗ T.op) ⟶ X.op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
      ((cylinderReverse T).symm.homCongr (Iso.refl X.op))
  have he (a : ((Δ[1] : SSet.{u}) ⊗ T) ⟶ X) :
      e a = (cylinderReverse T).hom ≫ SSet.opFunctor.map a := by
    change ((cylinderReverse T).hom ≫ SSet.opFunctor.map a) ≫ 𝟙 X.op = _
    rw [Category.comp_id]
  refine (cylinderMappingFiberHomEquiv x y).trans
    ((e.subtypeEquiv ?_).trans (cylinderMappingFiberHomEquiv _ _).symm)
  intro f
  have eq₀ : leftCylinderEndpoint 0 T.op ≫ e f = SSet.opFunctor.map (leftCylinderEndpoint 1 T ≫ f) := by
    rw [he, ← Category.assoc, cylinderReverse_hom_endpoint]
    rfl
  have eq₁ : leftCylinderEndpoint 1 T.op ≫ e f = SSet.opFunctor.map (leftCylinderEndpoint 0 T ≫ f) := by
    rw [he, ← Category.assoc, cylinderReverse_hom_endpoint]
    rfl
  rw [eq₀, eq₁, ← op_const (T := T) y, ← op_const (T := T) x]
  let h := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv
    (X := T) (Y := X)
  exact and_comm.trans (and_congr h.injective.eq_iff.symm h.injective.eq_iff.symm)

private theorem oppositeCylinderTests_computation {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv _ _ (oppositeCylinderTests x y f)).val =
      (cylinderReverse T).hom ≫ SSet.opFunctor.map (cylinderMappingFiberHomEquiv x y f).val := by
  simp only [oppositeCylinderTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ((cylinderReverse T).hom ≫ SSet.opFunctor.map
    (cylinderMappingFiberHomEquiv x y f).val) ≫ 𝟙 X.op = _
  rw [Category.comp_id]

private theorem oppositeCylinderTests_natural {T U X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ U) (g : U ⟶ cylinderMappingFiber x y) :
    oppositeCylinderTests x y (f ≫ g) = SSet.opFunctor.map f ≫ oppositeCylinderTests x y g := by
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  rw [oppositeCylinderTests_computation, cylinderMappingFiberHomEquiv_naturality,
    cylinderMappingFiberHomEquiv_naturality, oppositeCylinderTests_computation,
    Functor.map_comp, ← Category.assoc, ← cylinderReverse_hom_natural, Category.assoc]

private def oppositeCylinderHom {X : SSet.{u}} (x y : X _⦋0⦌) :
    (cylinderMappingFiber x y).op ⟶
      cylinderMappingFiber (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  oppositeCylinderTests x y (𝟙 _)

private theorem oppositeCylinderHom_comp {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ cylinderMappingFiber x y) :
    SSet.opFunctor.map f ≫ oppositeCylinderHom x y = oppositeCylinderTests x y f := by
  rw [oppositeCylinderHom, ← oppositeCylinderTests_natural, Category.comp_id]

private theorem isIso_of_oppositeTestEquivs {P Q : SSet.{u}} (f : P.op ⟶ Q)
    (tests : ∀ T : SSet.{u}, (T ⟶ P) ≃ (T.op ⟶ Q))
    (comp_tests : ∀ (T : SSet.{u}) (g : T ⟶ P), SSet.opFunctor.map g ≫ f = tests T g) :
    IsIso f := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e : T ≅ T.op.op := (SSet.opFunctorCompOpFunctorIso.app T).symm
  let e₁ := (e.homCongr (Iso.refl P.op)).symm
  let e₂ := (e.homCongr (Iso.refl Q)).symm
  let o : (T.op ⟶ P) ≃ (T.op.op ⟶ P.op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv
  have z : Function.Bijective (fun g : T.op.op ⟶ P.op ↦ g ≫ f) := by
    have h := (o.symm.trans (tests T.op)).bijective
    have he (g : T.op.op ⟶ P.op) : (o.symm.trans (tests T.op)) g = g ≫ f := by
      rw [Equiv.trans_apply, ← comp_tests]
      exact congrArg (fun g ↦ g ≫ f) (o.apply_symm_apply g)
    rw [show ⇑(o.symm.trans (tests T.op)) = _ from funext he] at h
    exact h
  have hz := (e₂.bijective.comp z).comp e₁.symm.bijective
  have he (g : T ⟶ P.op) : e₂ (e₁.symm g ≫ f) = g ≫ f := by
    change e.hom ≫ (e.inv ≫ g ≫ 𝟙 _) ≫ f ≫ 𝟙 _ = _
    simp
  change Function.Bijective (fun g ↦ e₂ (e₁.symm g ≫ f)) at hz
  rw [show (fun g ↦ e₂ (e₁.symm g ≫ f)) = _ from funext he] at hz
  exact hz

private theorem oppositeCylinderHom_isIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsIso (oppositeCylinderHom x y) :=
  isIso_of_oppositeTestEquivs _ (fun _ ↦ oppositeCylinderTests x y)
    (fun _ ↦ oppositeCylinderHom_comp x y)

private def joinReverse (T : SSet.{u}) :
    simplicialJoin T.op (Δ[0] : SSet.{u}) ≅ (simplicialJoin (Δ[0] : SSet.{u}) T).op :=
  (simplicialJoinBifunctor.mapIso
    ((Iso.refl T.op).prod (SSet.stdSimplex.opIso ⦋0⦌).symm)) ≪≫
    (simplicialJoinOpIso Δ[0] T).symm

private theorem joinReverse_hom_inl (T : SSet.{u}) :
    simplicialJoinInl T.op Δ[0] ≫ (joinReverse T).hom =
      SSet.opFunctor.map (simplicialJoinInr Δ[0] T) := by
  apply (cancel_mono (simplicialJoinOpIso Δ[0] T).hom).1
  simp only [joinReverse, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, simplicialJoinOpIso_inr]
  change simplicialJoinInl T.op Δ[0] ≫ simplicialJoinBifunctor.map
    (𝟙 T.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) = _
  rw [simplicialJoinInl_naturality, Category.id_comp]

private theorem joinReverse_hom_inr (T : SSet.{u}) :
    simplicialJoinInr T.op Δ[0] ≫ (joinReverse T).hom =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInl Δ[0] T) := by
  apply (cancel_mono (simplicialJoinOpIso Δ[0] T).hom).1
  simp only [joinReverse, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, simplicialJoinOpIso_inl]
  change simplicialJoinInr T.op Δ[0] ≫ simplicialJoinBifunctor.map
    (𝟙 T.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) = _
  rw [simplicialJoinInr_naturality]

private theorem joinReverse_hom_natural {T U : SSet.{u}} (f : T ⟶ U) :
    simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (joinReverse U).hom =
      (joinReverse T).hom ≫ SSet.opFunctor.map
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  apply (cancel_mono (simplicialJoinOpIso Δ[0] U).hom).1
  simp only [joinReverse, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  have h := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) f
  rw [SSet.opFunctor.map_id] at h
  rw [h, Iso.inv_hom_id_assoc]
  change simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 Δ[0]) ≫
    simplicialJoinBifunctor.map (𝟙 U.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) =
    simplicialJoinBifunctor.map (𝟙 T.op ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
    simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 Δ[0].op)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))

private theorem joinReverse_map {T U X : SSet.{u}} (f : T ⟶ U)
    (g : simplicialJoin (Δ[0] : SSet.{u}) U ⟶ X) :
    (joinReverse T).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ g) =
      simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinReverse U).hom ≫ SSet.opFunctor.map g := by
  rw [Functor.map_comp, ← Category.assoc, ← joinReverse_hom_natural, Category.assoc]

private def oppositeJoinTests {T X : SSet.{u}} (x y : X _⦋0⦌) :
    (T ⟶ leftMappingSpace x y) ≃
      (T.op ⟶ rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
  let e : (simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X) ≃
      (simplicialJoin T.op (Δ[0] : SSet.{u}) ⟶ X.op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
      ((joinReverse T).symm.homCongr (Iso.refl X.op))
  have he (a : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X) :
      e a = (joinReverse T).hom ≫ SSet.opFunctor.map a := by
    change ((joinReverse T).hom ≫ SSet.opFunctor.map a) ≫ 𝟙 X.op = _
    rw [Category.comp_id]
  refine (leftMappingSpaceHomEquiv T x y).trans
    ((e.subtypeEquiv ?_).trans (rightMappingSpaceHomEquiv T.op _ _).symm)
  intro f
  have hl : simplicialJoinInl T.op Δ[0] ≫ e f =
      SSet.opFunctor.map (simplicialJoinInr Δ[0] T ≫ f) := by
    rw [he, ← Category.assoc, joinReverse_hom_inl, Functor.map_comp]
  have hr : simplicialJoinInr T.op Δ[0] ≫ e f =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map
        (simplicialJoinInl Δ[0] T ≫ f) := by
    rw [he, ← Category.assoc, joinReverse_hom_inr, Functor.map_comp, Category.assoc]
  have hpoint (g : (Δ[0] : SSet.{u}) ⟶ X) :
      ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map g = SSet.const (SSet.opObjEquiv.symm x)) ↔
        g = SSet.const x := by
    have h := opFunctor_map_const_vertex x
    constructor
    · intro k
      have km := congrArg (fun l ↦ (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ l) k
      rw [Iso.hom_inv_id_assoc, ← h] at km
      exact SSet.opEquivalence.fullyFaithfulFunctor.map_injective km
    · rintro rfl
      rw [h, Iso.inv_hom_id_assoc]
  rw [hl, hr, hpoint, ← op_const (T := T) y]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨congrArg SSet.opFunctor.map h₂, h₁⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₂, SSet.opEquivalence.fullyFaithfulFunctor.map_injective h₁⟩

private theorem oppositeJoinTests_computation {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ leftMappingSpace x y) :
    (rightMappingSpaceHomEquiv T.op _ _ (oppositeJoinTests x y f)).val =
      (joinReverse T).hom ≫ SSet.opFunctor.map (leftMappingSpaceHomEquiv T x y f).val := by
  simp only [oppositeJoinTests, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ((joinReverse T).hom ≫ SSet.opFunctor.map (leftMappingSpaceHomEquiv T x y f).val) ≫ 𝟙 X.op = _
  rw [Category.comp_id]

private theorem oppositeJoinTests_natural {T U X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ U) (g : U ⟶ leftMappingSpace x y) :
    oppositeJoinTests x y (f ≫ g) = SSet.opFunctor.map f ≫ oppositeJoinTests x y g := by
  apply (rightMappingSpaceHomEquiv T.op _ _).injective
  apply Subtype.ext
  rw [oppositeJoinTests_computation, rightMappingSpaceHomEquiv_naturality,
    leftMappingSpaceHomEquiv_naturality, oppositeJoinTests_computation]
  exact joinReverse_map f (leftMappingSpaceHomEquiv U x y g).val

private theorem stdSimplex_hom_ext_on_vertices {A : SSet.{u}} {n : ℕ}
    {f g : A ⟶ (Δ[n] : SSet.{u})}
    (h : ∀ a : A _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.stdSimplex.ext
  intro i
  let k := (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
  have hf := congrArg (fun m : A.obj (op ⦋d⦌) ⟶ (Δ[n] : SSet.{u}).obj (op ⦋0⦌) ↦ m a)
    (f.naturality k)
  have hg := congrArg (fun m : A.obj (op ⦋d⦌) ⟶ (Δ[n] : SSet.{u}).obj (op ⦋0⦌) ↦ m a)
    (g.naturality k)
  have hv := h (A.map k a)
  change f.app (op ⦋0⦌) (A.map k a) = (Δ[n] : SSet.{u}).map k (f.app _ a) at hf
  change g.app (op ⦋0⦌) (A.map k a) = (Δ[n] : SSet.{u}).map k (g.app _ a) at hg
  rw [hf, hg] at hv
  exact congrArg (fun (v : (Δ[n] : SSet.{u}) _⦋0⦌) ↦ v (0 : Fin 1)) hv

private theorem standardCylinder_hom_ext_on_endpoints {n m : ℕ}
    {f g : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ Δ[m]}
    (h₀ : leftCylinderEndpoint 0 Δ[n] ≫ f = leftCylinderEndpoint 0 Δ[n] ≫ g)
    (h₁ : leftCylinderEndpoint 1 Δ[n] ≫ f = leftCylinderEndpoint 1 Δ[n] ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  rintro ⟨i,a⟩
  let k := SSet.stdSimplex.obj₀Equiv i
  have hi : (SSet.stdSimplex.obj₀Equiv.symm k : (Δ[1] : SSet.{u}) _⦋0⦌) = i :=
    Equiv.symm_apply_apply _ _
  have he (j : Fin 2)
      (hj : leftCylinderEndpoint j Δ[n] ≫ f = leftCylinderEndpoint j Δ[n] ≫ g) :
      f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, a) =
        g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, a) := by
    exact congrArg (fun l ↦ l.app (op ⦋0⦌) a) hj
  have h : ∀ j : Fin 2, f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, a) =
        g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j, a) := by
    intro j
    fin_cases j
    · exact he 0 h₀
    · exact he 1 h₁
  simpa only [hi] using h k

private theorem reverse_standard_collapse (n : ℕ) :
    ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).inv) ≫ (cylinderReverse Δ[n]).hom ≫
        SSet.opFunctor.map (cylinderToPrefixPointJoin n) =
      cylinderToSuffixPointJoin n ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (joinReverse Δ[n]).hom := by
  let e := SSet.opFunctor.mapIso (simplicialJoinStdIso.{u} 0 n) ≪≫ SSet.stdSimplex.opIso ⦋0 + n + 1⦌
  apply (cancel_mono e.hom).1
  have ep (i : Fin 2) :
      leftCylinderEndpoint i (Δ[n] : SSet.{u}) ≫
          ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).inv) =
        (SSet.stdSimplex.opIso ⦋n⦌).inv ≫ leftCylinderEndpoint i (Δ[n] : SSet.{u}).op := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  have hconst :
      SSet.opFunctor.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom =
      (SSet.stdSimplex.opIso ⦋n⦌).hom ≫
        SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  apply standardCylinder_hom_ext_on_endpoints
  · simp only [Category.assoc]
    rw [reassoc_of% (ep 0), reassoc_of% (cylinderReverse_hom_endpoint 0 Δ[n]),
      ← reassoc_of% (SSet.opFunctor.map_comp ..), show (0 : Fin 2).rev = 1 from rfl,
      (cylinderToPrefixPointJoin_endpoints n).2, reassoc_of% (cylinderToSuffixPointJoin_endpoints n).1,
      reassoc_of% (simplicialJoinInl_naturality (SSet.stdSimplex.opIso ⦋n⦌).inv (𝟙 Δ[0])),
      reassoc_of% (joinReverse_hom_inl Δ[n])]
  · simp only [Category.assoc]
    rw [reassoc_of% (ep 1), reassoc_of% (cylinderReverse_hom_endpoint 1 Δ[n]),
      ← reassoc_of% (SSet.opFunctor.map_comp ..), show (1 : Fin 2).rev = 0 from rfl,
      (cylinderToPrefixPointJoin_endpoints n).1, reassoc_of% (cylinderToSuffixPointJoin_endpoints n).2,
      reassoc_of% (simplicialJoinInr_naturality (SSet.stdSimplex.opIso ⦋n⦌).inv (𝟙 Δ[0])),
      reassoc_of% (joinReverse_hom_inr Δ[n]),
      SSet.opFunctor.map_comp]
    simp only [Category.assoc]
    have h : (SSet.stdSimplex.opIso ⦋n⦌).inv ≫
        SSet.opFunctor.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫
          (SSet.stdSimplex.opIso ⦋0⦌).inv := by
      apply (cancel_mono (SSet.stdSimplex.opIso ⦋0⦌).hom).1
      rw [Category.assoc, hconst, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have h' : SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h', reassoc_of% h]

private def oppositeJoinHom {X : SSet.{u}} (x y : X _⦋0⦌) :
    (leftMappingSpace x y).op ⟶
      rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  oppositeJoinTests x y (𝟙 _)

private theorem oppositeJoinHom_comp {T X : SSet.{u}} (x y : X _⦋0⦌)
    (f : T ⟶ leftMappingSpace x y) :
    SSet.opFunctor.map f ≫ oppositeJoinHom x y = oppositeJoinTests x y f := by
  rw [oppositeJoinHom, ← oppositeJoinTests_natural, Category.comp_id]

private theorem oppositeJoinHom_isIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsIso (oppositeJoinHom x y) :=
  isIso_of_oppositeTestEquivs _ (fun _ ↦ oppositeJoinTests x y)
    (fun _ ↦ oppositeJoinHom_comp x y)

private theorem opposite_actual_mappingComparison {X : SSet.{u}} (x y : X _⦋0⦌) :
    SSet.opFunctor.map (leftMappingSpaceToCylinderFiber x y) ≫ oppositeCylinderHom x y =
      oppositeJoinHom x y ≫
        rightMappingSpaceToCylinderFiber (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
  let a := SSet.opObjEquiv.symm y
  let b := SSet.opObjEquiv.symm x
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro u
  let σ := SSet.yonedaEquiv.symm u
  let o : ((Δ[n] : SSet.{u}) ⟶ leftMappingSpace x y) ≃
      ((Δ[n] : SSet.{u}).op ⟶ (leftMappingSpace x y).op) :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv
  let i := SSet.stdSimplex.opIso ⦋n⦌
  let f := o.symm (i.hom ≫ σ)
  have hf : i.inv ≫ SSet.opFunctor.map f = σ := by
    change i.inv ≫ o f = σ
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have eval (g : (leftMappingSpace x y).op ⟶ cylinderMappingFiber a b) :
      g.app (op ⦋n⦌) u = SSet.yonedaEquiv (σ ≫ g) := by
    rw [SSet.yonedaEquiv_comp]
    change g.app (op ⦋n⦌) u = g.app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u))
    rw [Equiv.apply_symm_apply]
  rw [eval, eval]
  congr 1
  rw [← hf]
  simp only [Category.assoc]
  rw [← Category.assoc (SSet.opFunctor.map f) (SSet.opFunctor.map (leftMappingSpaceToCylinderFiber x y)),
    ← SSet.opFunctor.map_comp, oppositeCylinderHom_comp, reassoc_of% (oppositeJoinHom_comp x y f)]
  apply (cylinderMappingFiberHomEquiv a b).injective
  apply Subtype.ext
  rw [cylinderMappingFiberHomEquiv_naturality, oppositeCylinderTests_computation,
    leftMappingSpaceToCylinderFiber_computation, ← Category.assoc i.inv,
    rightMappingSpaceToCylinderFiber_computation,
    rightMappingSpaceHomEquiv_naturality, oppositeJoinTests_computation, SSet.opFunctor.map_comp]
  change (((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).inv) ≫
      (cylinderReverse Δ[n]).hom ≫ SSet.opFunctor.map (cylinderToPrefixPointJoin n)) ≫
        SSet.opFunctor.map (leftMappingSpaceHomEquiv Δ[n] x y f).val =
    cylinderToSuffixPointJoin n ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      (joinReverse Δ[n]).hom ≫ SSet.opFunctor.map (leftMappingSpaceHomEquiv Δ[n] x y f).val
  rw [reverse_standard_collapse]
  simp only [Category.assoc]

private def homotopyUnderOpposite {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    SSet.Homotopy (SSet.opFunctor.map g) (SSet.opFunctor.map f) where
  h := (β_ A.op (Δ[1] : SSet.{u})).hom ≫ (cylinderReverse A).hom ≫
    SSet.opFunctor.map ((β_ A (Δ[1] : SSet.{u})).inv ≫ H.h)
  h₀ := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc, cylinderReverse_hom_endpoint, ← SSet.opFunctor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 1 A ≫ _) = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc ι₁, Iso.hom_inv_id_assoc, SSet.Homotopy.h₁]
    rfl
  h₁ := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc, cylinderReverse_hom_endpoint, ← SSet.opFunctor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 0 A ≫ _) = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc ι₀, Iso.hom_inv_id_assoc, SSet.Homotopy.h₀]
    rfl
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem hasSimplicialHomotopyInverse_op {A B : SSet.{u}}
    [A.op.KanComplex] [B.op.KanComplex] {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (SSet.opFunctor.map f) := by
  obtain ⟨g, ⟨hg₀⟩, ⟨hg₁⟩⟩ := hf
  refine ⟨SSet.opFunctor.map g, ?_, ?_⟩
  · rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_id]
    exact (equivalence_simplicialHomotopy _ _).symm ⟨homotopyUnderOpposite hg₀⟩
  · rw [← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_id]
    exact (equivalence_simplicialHomotopy _ _).symm ⟨homotopyUnderOpposite hg₁⟩

/-- The map of strict cylinder fibers induced by an ambient simplicial map. -/
def cylinderMappingFiberMap {X Y : SSet.{u}} (m : X ⟶ Y) (x y : X _⦋0⦌) :
    cylinderMappingFiber x y ⟶
      cylinderMappingFiber (m.app (op ⦋0⦌) x) (m.app (op ⦋0⦌) y) := by
  let d := cylinderMappingFiberHomEquiv x y (𝟙 (cylinderMappingFiber x y))
  refine (cylinderMappingFiberHomEquiv _ _).symm ⟨d.val ≫ m, ?_, ?_⟩
  · rw [← Category.assoc, d.property.1, SSet.const_comp]
  · rw [← Category.assoc, d.property.2, SSet.const_comp]

/-- The induced map postcomposes every fixed-endpoint cylinder by the ambient map. -/
theorem cylinderMappingFiberMap_homEquiv {T X Y : SSet.{u}} (m : X ⟶ Y)
    (x y : X _⦋0⦌) (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv _ _ (f ≫ cylinderMappingFiberMap m x y)).val =
      (cylinderMappingFiberHomEquiv x y f).val ≫ m := by
  rw [cylinderMappingFiberHomEquiv_naturality]
  have h := cylinderMappingFiberHomEquiv_naturality x y f (𝟙 _)
  rw [Category.comp_id] at h
  rw [h]
  simp only [cylinderMappingFiberMap, Equiv.apply_symm_apply, Category.assoc]

private theorem postcompose_tests_bijective {T X Y : SSet.{u}} (e : X ≅ Y)
    (P : (T ⟶ X) → Prop) (Q : (T ⟶ Y) → Prop)
    (h : ∀ f, P f ↔ Q (f ≫ e.hom)) :
    Function.Bijective (fun f : {f // P f} ↦ (⟨f.val ≫ e.hom, (h f.val).1 f.property⟩ : {g // Q g})) := by
  let k := ((Iso.refl T).homCongr e)
  have hk (f : T ⟶ X) : k f = f ≫ e.hom := by simp [k, Iso.homCongr]
  let a := k.subtypeEquiv (fun f ↦ (hk f).symm ▸ h f)
  let c (f : {f // P f}) : {g // Q g} := ⟨f.val ≫ e.hom, (h f.val).1 f.property⟩
  have ha : ⇑a = c := funext (fun f ↦ Subtype.ext (hk f.val))
  change Function.Bijective c
  rw [← ha]
  exact a.bijective

private theorem cylinderMappingFiberMap_isIso {X Y : SSet.{u}} (e : X ≅ Y) (x y : X _⦋0⦌) :
    IsIso (cylinderMappingFiberMap e.hom x y) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let a := cylinderMappingFiberHomEquiv (T := T) x y
  let b := cylinderMappingFiberHomEquiv (T := T) (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)
  have p (f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) :
      (leftCylinderEndpoint 0 T ≫ f = SSet.const x ∧ leftCylinderEndpoint 1 T ≫ f = SSet.const y) ↔
      (leftCylinderEndpoint 0 T ≫ (f ≫ e.hom) = SSet.const (e.hom.app (op ⦋0⦌) x) ∧
        leftCylinderEndpoint 1 T ≫ (f ≫ e.hom) = SSet.const (e.hom.app (op ⦋0⦌) y)) := by
    simp only [← SSet.const_comp, ← Category.assoc, cancel_mono]
  have h := (b.symm.bijective.comp (postcompose_tests_bijective e _ _ p)).comp a.bijective
  have hc (f : T ⟶ cylinderMappingFiber x y) :
      b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩ =
        f ≫ cylinderMappingFiberMap e.hom x y := by
    apply b.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (cylinderMappingFiberMap_homEquiv e.hom x y f).symm
  change Function.Bijective (fun f : T ⟶ cylinderMappingFiber x y ↦
    b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩) at h
  rw [show (fun f : T ⟶ cylinderMappingFiber x y ↦
    b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩) = _ from funext hc] at h
  exact h

private theorem rightMappingSpaceMap_isIso {X Y : SSet.{u}} (e : X ≅ Y) (x y : X _⦋0⦌) :
    IsIso (rightMappingSpaceMap e.hom x y) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let a := rightMappingSpaceHomEquiv T x y
  let b := rightMappingSpaceHomEquiv T (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)
  have p (f : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ X) :
      (simplicialJoinInl T Δ[0] ≫ f = SSet.const x ∧ simplicialJoinInr T Δ[0] ≫ f = SSet.const y) ↔
      (simplicialJoinInl T Δ[0] ≫ (f ≫ e.hom) = SSet.const (e.hom.app (op ⦋0⦌) x) ∧
        simplicialJoinInr T Δ[0] ≫ (f ≫ e.hom) = SSet.const (e.hom.app (op ⦋0⦌) y)) := by
    simp only [← SSet.const_comp, ← Category.assoc, cancel_mono]
  have h := (b.symm.bijective.comp (postcompose_tests_bijective e _ _ p)).comp a.bijective
  have hc (f : T ⟶ rightMappingSpace x y) :
      b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩ =
        f ≫ rightMappingSpaceMap e.hom x y := by
    apply b.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (rightMappingSpaceMap_homEquiv e.hom x y f).symm
  change Function.Bijective (fun f : T ⟶ rightMappingSpace x y ↦
    b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩) at h
  rw [show (fun f : T ⟶ rightMappingSpace x y ↦
    b.symm ⟨(a f).val ≫ e.hom, (p (a f).val).1 (a f).property⟩) = _ from funext hc] at h
  exact h

/-- Naturality of the suffix comparison for every ambient simplicial map. -/
theorem rightMappingSpaceToCylinderFiber_naturality {X Y : SSet.{u}} (m : X ⟶ Y)
    (x y : X _⦋0⦌) :
    rightMappingSpaceToCylinderFiber x y ≫ cylinderMappingFiberMap m x y =
      rightMappingSpaceMap m x y ≫ rightMappingSpaceToCylinderFiber
        (m.app (op ⦋0⦌) x) (m.app (op ⦋0⦌) y) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro u
  let f := SSet.yonedaEquiv.symm u
  have hf : SSet.yonedaEquiv f = u := Equiv.apply_symm_apply _ _
  rw [← hf, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  congr 1
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  simp only [← Category.assoc]
  rw [cylinderMappingFiberMap_homEquiv, rightMappingSpaceToCylinderFiber_computation,
    rightMappingSpaceToCylinderFiber_computation, rightMappingSpaceMap_homEquiv, Category.assoc]

/-- Simplicial homotopy equivalence is invariant under isomorphism of Kan-complex arrows. -/
theorem hasSimplicialHomotopyInverse_of_iso_square
    {A B C D : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex] [D.KanComplex]
    (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) [IsIso a] [IsIso b]
    (w : f ≫ b = a ≫ g) (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse g := by
  let A₀ : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B₀ : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  let D₀ : KanHomotopyCategory.{u} := ⟨D, inferInstance⟩
  let a₀ := classOf (X := A₀) (Y := C₀) a
  let b₀ := classOf (X := B₀) (Y := D₀) b
  let f₀ := classOf (X := A₀) (Y := B₀) f
  let g₀ := classOf (X := C₀) (Y := D₀) g
  have wa : IsIso a₀ :=
    ⟨⟨classOf (inv a), by rw [← classOf_comp, IsIso.hom_inv_id, classOf_id],
      by rw [← classOf_comp, IsIso.inv_hom_id, classOf_id]⟩⟩
  have wb : IsIso b₀ :=
    ⟨⟨classOf (inv b), by rw [← classOf_comp, IsIso.hom_inv_id, classOf_id],
      by rw [← classOf_comp, IsIso.inv_hom_id, classOf_id]⟩⟩
  let : IsIso f₀ := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  have wc := congrArg (classOf (X := A₀) (Y := D₀)) w
  rw [classOf_comp (X := A₀) (Y := B₀) (Z := D₀), classOf_comp (X := A₀) (Y := C₀) (Z := D₀)] at wc
  change f₀ ≫ b₀ = a₀ ≫ g₀ at wc
  have hab : IsIso (a₀ ≫ g₀) := by rw [← wc]; infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (IsIso.of_isIso_comp_left a₀ g₀)

private theorem kanComplex_of_iso {A B : SSet.{u}} [B.KanComplex] (i : A ⟶ B) [IsIso i] :
    A.KanComplex := by
  let : Fibration i := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration i

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber_op
    {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceToCylinderFiber (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
  let a := SSet.opObjEquiv.symm y
  let b := SSet.opObjEquiv.symm x
  let : X.op.Quasicategory := quasicategory_op
  let : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  let : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex a b
  let : IsIso (oppositeJoinHom x y) := oppositeJoinHom_isIso x y
  let : IsIso (oppositeCylinderHom x y) := oppositeCylinderHom_isIso x y
  let : (leftMappingSpace x y).op.KanComplex := kanComplex_of_iso (oppositeJoinHom x y)
  let : (cylinderMappingFiber x y).op.KanComplex := kanComplex_of_iso (oppositeCylinderHom x y)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ _ _
    (opposite_actual_mappingComparison x y)
    (hasSimplicialHomotopyInverse_op (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y))

/-- The actual suffix comparison from the right mapping space to the strict cylinder
fiber is a simplicial homotopy equivalence. This is the right comparison in
HTT Corollary 4.2.1.8. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
    {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceToCylinderFiber x y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : X.op.op.Quasicategory := quasicategory_op (X := X.op)
  let x' : X.op.op _⦋0⦌ := SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x)
  let y' : X.op.op _⦋0⦌ := SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)
  let e : X.op.op ≅ X := SSet.opFunctorCompOpFunctorIso.app X
  have h : HasSimplicialHomotopyInverse (rightMappingSpaceToCylinderFiber x' y') :=
    hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber_op
      (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex x' y'
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  let a := e.hom.app (op ⦋0⦌) x'
  let b := e.hom.app (op ⦋0⦌) y'
  let : (rightMappingSpace a b).KanComplex := rightMappingSpace_kanComplex a b
  let : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex a b
  let : IsIso (rightMappingSpaceMap e.hom x' y') := rightMappingSpaceMap_isIso e x' y'
  let : IsIso (cylinderMappingFiberMap e.hom x' y') := cylinderMappingFiberMap_isIso e x' y'
  have result : HasSimplicialHomotopyInverse (rightMappingSpaceToCylinderFiber a b) :=
    hasSimplicialHomotopyInverse_of_iso_square _ _ _ _
      (rightMappingSpaceToCylinderFiber_naturality e.hom x' y') h
  have ha : a = x := by
    change SSet.opObjEquiv (SSet.opObjEquiv x') = x
    simp [x']
  have hb : b = y := by
    change SSet.opObjEquiv (SSet.opObjEquiv y') = y
    simp [y']
  rwa [ha, hb] at result

end
end LeanFormalizations.Quasicategories
