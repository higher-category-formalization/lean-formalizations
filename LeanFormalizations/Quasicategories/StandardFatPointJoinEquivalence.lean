module

public import LeanFormalizations.Quasicategories.VertexConstantInverseTriangle
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.PointFatJoinDeformation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Categorical equivalence of the standard fat point join comparison

A vertex-constant simplicial homotopy into a quasicategory gives an
isomorphism in the homotopy category of the internal hom. Its
left inverse remains vertex-constant, so it has a left inverse too.
This verifies the categorical-equivalence test for the actual
standard fat point join deformation. See HTT Proposition 4.2.1.2
and Riehl–Verity Proposition D.4.6 and Corollary D.4.16.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet CartesianMonoidalCategory

noncomputable section

private def curryTime {T P X : SSet.{u}} (m : T ⊗ P ⟶ X) : T ⟶ (ihom P).obj X :=
  curry ((β_ P T).hom ≫ m)

private theorem curryTime_whiskerRight {T U P X : SSet.{u}} (f : T ⟶ U) (m : U ⊗ P ⟶ X) :
    f ≫ curryTime m = curryTime ((f ▷ P) ≫ m) := by
  apply uncurry_injective
  dsimp only [curryTime]
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

private theorem face_whiskerRight (i : Fin 2) (P : SSet.{u}) :
    stdSimplex.δ i ▷ P = snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint i.rev P := by
  fin_cases i
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    · simp [leftCylinderEndpoint]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
    · simp [leftCylinderEndpoint]

private def homotopyVertex {P X : SSet.{u}} (f : P ⟶ X) : ((ihom P).obj X) _⦋0⦌ :=
  SSet.yonedaEquiv (curryTime (snd (Δ[0] : SSet.{u}) P ≫ f))

private theorem homotopy_δ (i : Fin 2) {P X : SSet.{u}} (e : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X) :
    ((ihom P).obj X).δ i (SSet.yonedaEquiv (curryTime e)) =
      homotopyVertex (leftCylinderEndpoint i.rev P ≫ e) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, curryTime_whiskerRight, face_whiskerRight,
    Category.assoc, homotopyVertex]

private def homotopyEdge {P X : SSet.{u}} (e : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X) :
    Edge (homotopyVertex (leftCylinderEndpoint 0 P ≫ e)) (homotopyVertex (leftCylinderEndpoint 1 P ≫ e)) :=
  Edge.mk (SSet.yonedaEquiv (curryTime e)) (homotopy_δ 1 e) (homotopy_δ 0 e)

private theorem vertexDegenerate {P X : SSet.{u}} (h : P ⟶ X) :
    SSet.yonedaEquiv (curryTime (snd (Δ[1] : SSet.{u}) P ≫ h)) =
      (Edge.id (homotopyVertex h)).edge := by
  rw [Edge.id_edge, homotopyVertex, ← stdSimplex.yonedaEquiv_σ_comp, curryTime_whiskerRight,
    CartesianMonoidalCategory.whiskerRight_snd_assoc]

private theorem epi_snd_stdSimplex_zero (P : SSet.{u}) : Epi (snd (Δ[0] : SSet.{u}) P) := by
  refine ⟨fun {Z} f g eq ↦ ?_⟩
  let sec := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from P) (𝟙 P)
  have hsec : sec ≫ snd (Δ[0] : SSet.{u}) P = 𝟙 P := by simp [sec]
  simpa only [← Category.assoc, hsec, Category.id_comp] using congrArg (sec ≫ ·) eq

private theorem faceAtOne {P X : SSet.{u}} (m : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X)
    {e : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X}
    (he : (stdSimplex.δ (2 : Fin 3) ▷ P) ≫ m = e) :
    leftCylinderEndpoint 0 P ≫ (stdSimplex.δ (0 : Fin 3) ▷ P) ≫ m =
      leftCylinderEndpoint 1 P ≫ e := by
  have hi : (stdSimplex.δ.{u} (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    decide
  have ho (i : Fin 2) :
      snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint i P =
        stdSimplex.δ i.rev ▷ P := by
    simpa using (face_whiskerRight i.rev P).symm
  let : Epi (snd (Δ[0] : SSet.{u}) P) := epi_snd_stdSimplex_zero P
  apply (cancel_epi (snd (Δ[0] : SSet.{u}) P)).1
  rw [reassoc_of% ho 0, reassoc_of% ho 1]
  change (stdSimplex.δ (1 : Fin 2) ▷ P) ≫ (stdSimplex.δ (0 : Fin 3) ▷ P) ≫ m =
    (stdSimplex.δ (0 : Fin 2) ▷ P) ≫ e
  rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc, he]

private theorem faceAtTwo {P X : SSet.{u}} (m : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X)
    {f : P ⟶ X}
    (hf : (stdSimplex.δ (1 : Fin 3) ▷ P) ≫ m = snd (Δ[1] : SSet.{u}) P ≫ f) :
    leftCylinderEndpoint 1 P ≫ (stdSimplex.δ (0 : Fin 3) ▷ P) ≫ m = f := by
  have hi : (stdSimplex.δ.{u} (0 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    decide
  let : Epi (snd (Δ[0] : SSet.{u}) P) := epi_snd_stdSimplex_zero P
  apply (cancel_epi (snd (Δ[0] : SSet.{u}) P)).1
  have face0 : stdSimplex.δ (0 : Fin 2) ▷ P = snd (Δ[0] : SSet.{u}) P ≫ leftCylinderEndpoint 1 P :=
    face_whiskerRight 0 P
  rw [← reassoc_of% face0, ← comp_whiskerRight_assoc, hi,
    comp_whiskerRight_assoc, hf, CartesianMonoidalCategory.whiskerRight_snd_assoc]

private theorem timeTriangle_face {P X : SSet.{u}} (m : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X) (i : Fin 3) :
    ((ihom P).obj X).δ i (SSet.yonedaEquiv (curryTime m)) =
      SSet.yonedaEquiv (curryTime ((stdSimplex.δ i ▷ P) ≫ m)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, curryTime_whiskerRight]

private theorem edge_ofEq_unchanged {P : SSet.{u}} {a b c d : P _⦋0⦌} (e : Edge a b)
    (ha : a = c) (hb : b = d) : (e.ofEq ha hb).edge = e.edge := by
  subst c d
  rfl

private theorem twoSidedInverse_from_vertex_constant {P X : SSet.{u}} [X.Quasicategory]
    (e : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X) (v : P ⟶ X)
    (hV : ∀ a : P _⦋0⦌,
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ e =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v) :
    IsIsomorphic (HomotopyCategory.mk (homotopyVertex (leftCylinderEndpoint 0 P ≫ e)))
      (HomotopyCategory.mk (homotopyVertex (leftCylinderEndpoint 1 P ≫ e))) := by
  obtain ⟨m, he, hf, hc⟩ := exists_leftInverseTriangle_of_vertex_constant_homotopy e v hV
  let g : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X := (stdSimplex.δ (0 : Fin 3) ▷ P) ≫ m
  have g0 : leftCylinderEndpoint 0 P ≫ g = leftCylinderEndpoint 1 P ≫ e :=
    faceAtOne m he
  have g1 : leftCylinderEndpoint 1 P ≫ g = leftCylinderEndpoint 0 P ≫ e :=
    faceAtTwo m hf
  have gV (a : P _⦋0⦌) :
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)) ≫ g =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v := by
    dsimp only [g]
    rw [whisker_exchange_assoc, hc, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  let eEdge := homotopyEdge e
  let gEdge := (homotopyEdge g).ofEq (congrArg homotopyVertex g0) (congrArg homotopyVertex g1)
  have gEdge_value : gEdge.edge = SSet.yonedaEquiv (curryTime g) :=
    edge_ofEq_unchanged _ _ _
  have left : Edge.CompStruct eEdge gEdge (Edge.id _) := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv (curryTime m)) ?_ ?_ ?_
    · rw [timeTriangle_face, he]
      rfl
    · rw [timeTriangle_face, gEdge_value]
    · rw [timeTriangle_face, hf, vertexDegenerate]
  obtain ⟨n, hg, hf', _⟩ := exists_leftInverseTriangle_of_vertex_constant_homotopy g v gV
  let k : ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X := (stdSimplex.δ (0 : Fin 3) ▷ P) ≫ n
  have k0 : leftCylinderEndpoint 0 P ≫ k = leftCylinderEndpoint 0 P ≫ e :=
    (faceAtOne n hg).trans g1
  have k1 : leftCylinderEndpoint 1 P ≫ k = leftCylinderEndpoint 1 P ≫ e :=
    (faceAtTwo n hf').trans g0
  let kEdge := (homotopyEdge k).ofEq (congrArg homotopyVertex k0) (congrArg homotopyVertex k1)
  have kEdge_value : kEdge.edge = SSet.yonedaEquiv (curryTime k) :=
    edge_ofEq_unchanged _ _ _
  have right : Edge.CompStruct gEdge kEdge (Edge.id _) := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv (curryTime n)) ?_ ?_ ?_
    · rw [timeTriangle_face, hg, gEdge_value]
    · rw [timeTriangle_face, kEdge_value]
    · rw [timeTriangle_face, hf', vertexDegenerate, g0]
  have leftEq := (HomotopyCategory.homMk_comp_homMk left).trans (HomotopyCategory.homMk_id _)
  have rightEq := (HomotopyCategory.homMk_comp_homMk right).trans (HomotopyCategory.homMk_id _)
  have eq : HomotopyCategory.homMk eEdge = HomotopyCategory.homMk kEdge := by
    calc
      _ = HomotopyCategory.homMk eEdge ≫
          (HomotopyCategory.homMk gEdge ≫ HomotopyCategory.homMk kEdge) := by rw [rightEq, Category.comp_id]
      _ = _ := by rw [← Category.assoc, leftEq, Category.id_comp]
  refine ⟨⟨HomotopyCategory.homMk eEdge, HomotopyCategory.homMk gEdge, leftEq, ?_⟩⟩
  rw [eq]
  exact rightEq

private theorem map_pre_eq_of_vertex_constant_homotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (H : ((Δ[1] : SSet.{u}) ⊗ A) ⟶ B) (v : A ⟶ B)
    (h₀ : leftCylinderEndpoint 0 A ≫ H = f) (h₁ : leftCylinderEndpoint 1 A ≫ H = g)
    (hV : ∀ a : A _⦋0⦌,
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre g).app Q) := by
  apply ConcreteCategory.hom_ext
  intro t
  refine Quotient.inductionOn t ?_
  intro a
  induction a using HomotopyCategory.rec with
  | mk z =>
    let w := SSet.yonedaEquiv.symm z
    let pointSection := lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B)
    let u := pointSection ≫ uncurry w
    have vertexPre (k : A ⟶ B) :
        homotopyVertex (k ≫ u) = ((pre k).app Q).app _ z := by
      have hright : fst A Δ[0] ≫ k ≫ pointSection = k ▷ Δ[0] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [pointSection]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have hcur : curryTime (snd (Δ[0] : SSet.{u}) A ≫ k ≫ u) =
          w ≫ (pre k).app Q := by
        apply uncurry_injective
        dsimp only [curryTime, u]
        rw [uncurry_curry, uncurry_pre_app,
          CartesianMonoidalCategory.braiding_hom_snd_assoc, reassoc_of% hright]
      simpa only [homotopyVertex, SSet.yonedaEquiv_comp, w, Equiv.apply_symm_apply] using
        congrArg SSet.yonedaEquiv hcur
    have hU (a : A _⦋0⦌) :
        ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H ≫ u =
          snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ v ≫ u := by
      rw [← Category.assoc, hV, Category.assoc, Category.assoc]
    have iso := twoSidedInverse_from_vertex_constant (H ≫ u) (v ≫ u) hU
    simp only [← Category.assoc, h₀, h₁, vertexPre] at iso
    apply Quotient.sound
    exact iso

/-- The deformation with constant vertex cylinders suffices for the actual
categorical-equivalence test of a strict section and retraction. -/
theorem categoricalEquivalences_of_vertex_constant_deformation {A B : SSet.{u}}
    {p : A ⟶ B} {s : B ⟶ A} (hs : s ≫ p = 𝟙 B)
    (H : ((Δ[1] : SSet.{u}) ⊗ A) ⟶ A)
    (h₀ : leftCylinderEndpoint 0 A ≫ H = p ≫ s)
    (h₁ : leftCylinderEndpoint 1 A ≫ H = 𝟙 A)
    (hV : ∀ a : A _⦋0⦌,
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a) :
    categoricalEquivalences p ∧ categoricalEquivalences s := by
  have hp : categoricalEquivalences p := by
    intro Q _
    let F := hoFunctor ⋙ isomorphismClasses
    let fp := (pre p).app Q
    let fs := (pre s).app Q
    have hleft : fp ≫ fs = 𝟙 _ := by
      change ((pre p) ≫ (pre s)).app Q = _
      rw [← pre_map, hs, pre_id]
      rfl
    have hright : F.map (fs ≫ fp) = 𝟙 _ := by
      change F.map ((pre s ≫ pre p).app Q) = _
      have hV' (a : A _⦋0⦌) :
          ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H =
            snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a ≫ 𝟙 A := by simpa using hV a
      rw [← pre_map, map_pre_eq_of_vertex_constant_homotopy H (𝟙 A) h₀ h₁ hV' Q, pre_id]
      exact F.map_id _
    have hleft' : F.map fp ≫ F.map fs = 𝟙 _ := by
      rw [← F.map_comp, hleft, F.map_id]
    have L : Function.LeftInverse (F.map fs) (F.map fp) := fun x ↦
      ConcreteCategory.congr_hom hleft' x
    have R : Function.RightInverse (F.map fs) (F.map fp) := fun x ↦
      ConcreteCategory.congr_hom ((F.map_comp fs fp).symm.trans hright) x
    exact ⟨L.injective, R.surjective⟩
  refine ⟨hp, categoricalEquivalences.of_postcomp s p hp ?_⟩
  rw [hs]
  exact categoricalEquivalences.id_mem _

/-- The actual fat point join comparison on a standard simplex is a categorical equivalence. -/
theorem categoricalEquivalences_pointFatJoinComparison_stdSimplex (n : ℕ) :
    categoricalEquivalences (pointFatJoinComparison (Δ[n] : SSet.{u})) := by
  let A := pointFatJoin (Δ[n] : SSet.{u})
  let E := pointFatJoinStdDeformation.{u} n
  let left := (β_ (Δ[1] : SSet.{u}) A).hom ≫ E
  have flipTwice : (β_ A (Δ[1] : SSet.{u})).hom ≫ (β_ (Δ[1] : SSet.{u}) A).hom = 𝟙 _ :=
    SymmetricCategory.symmetry A (Δ[1] : SSet.{u})
  have hzero : leftCylinderEndpoint 0 A ≫ left =
      pointFatJoinComparison (Δ[n] : SSet.{u}) ≫ pointFatJoinStdSection n := by
    change leftCylinderEndpoint 0 A ≫ (β_ (Δ[1] : SSet.{u}) A).hom ≫ E = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact ι₀_pointFatJoinStdDeformation n
  have hone : leftCylinderEndpoint 1 A ≫ left = 𝟙 A := by
    change leftCylinderEndpoint 1 A ≫ (β_ (Δ[1] : SSet.{u}) A).hom ≫ E = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact ι₁_pointFatJoinStdDeformation n
  have hv (a : A _⦋0⦌) :
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ left =
        snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a := by
    dsimp only [left]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      pointFatJoinStdDeformation_onVertex, CartesianMonoidalCategory.braiding_hom_fst_assoc]
  exact (categoricalEquivalences_of_vertex_constant_deformation
    (pointFatJoinStdSection_comp n) left hzero hone hv).1

end

end LeanFormalizations.Quasicategories
