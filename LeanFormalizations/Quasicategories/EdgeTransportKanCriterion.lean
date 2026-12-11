module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.FixedEdgeKanCriterion
public import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# The transport criterion for Kan fibrations

A left fibration is Kan precisely when each base edge has a transport map
which is invertible up to ordinary simplicial homotopies. For the converse,
source evaluation is trivial Kan. A homotopy inverse for transport gives an
inverse for target evaluation, using a homotopy from the source section
composite to the identity on the section space. The Kan lifting criterion
for fixed-edge target evaluation then applies.

[HTT Proposition 2.1.3.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L427-L500)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- A map admits an inverse up to two ordinary simplicial homotopies. -/
@[expose]
def HasSimplicialHomotopyInverse {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ t : B ⟶ A, Nonempty (SSet.Homotopy (f ≫ t) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy (t ≫ f) (𝟙 B))

private noncomputable def homotopyOfCylinder {A B : SSet.{u}} {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- Restriction along the actual forward edge turns a coherent cylinder
homotopy into an ordinary simplicial homotopy with the same endpoints. -/
noncomputable def homotopyOfCoherentCylinder {A B : SSet.{u}} {f g : A ⟶ B}
    (H : A ⊗ coherentIso.{u} ⟶ B)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g) :
    SSet.Homotopy f g := by
  let edge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  refine homotopyOfCylinder (A ◁ edge ≫ H) ?_ ?_
  · rw [← h₀, ← Category.assoc]
    congr 1
  · rw [← h₁, ← Category.assoc]
    congr 1

private noncomputable def whiskerHomotopy {A B C D : SSet.{u}} {f g : B ⟶ C}
    (a : A ⟶ B) (b : C ⟶ D) (H : SSet.Homotopy f g) :
    SSet.Homotopy (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  homotopyOfCylinder (a ▷ Δ[1] ≫ H.h ≫ b)
    (by rw [ι₀_comp_assoc, H.h₀_assoc])
    (by rw [ι₁_comp_assoc, H.h₁_assoc])

private theorem whiskerLeft_source (A : SSet.{u}) :
    A ◁ stdSimplex.δ (1 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem whiskerLeft_target (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 2) = fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

private noncomputable def homotopyCommonSource {A B : SSet.{u}} [B.KanComplex]
    {f g h : A ⟶ B} (H : SSet.Homotopy f g) (K : SSet.Homotopy f h) :
    SSet.Homotopy g h := by
  have he : stdSimplex.δ (1 : Fin 2) ≫ curry H.h =
      stdSimplex.δ (1 : Fin 2) ≫ curry K.h := by
    rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_source,
      Category.assoc, H.h₀, Category.assoc, K.h₀]
  let p := terminal.from ((ihom A).obj B)
  choose e h₀ h₁ _ using exists_edge_in_fiber_of_parallel_image_edges p he
    (terminalIsTerminal.hom_ext _ _)
  have hend (L : A ⊗ Δ[1] ⟶ B) :
      uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry L) = fst A (Δ[0] : SSet.{u}) ≫ ι₁ ≫ L := by
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_target, Category.assoc]
  let unit : A ⟶ A ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hUnit : unit ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A :=
    CartesianMonoidalCategory.lift_fst _ _
  refine homotopyOfCylinder (uncurry e) ?_ ?_
  · have hh := congrArg (fun (v : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B) ↦ uncurry v) h₀
    rw [uncurry_natural_left, whiskerLeft_source, hend, Category.assoc, H.h₁] at hh
    simpa only [← Category.assoc unit, hUnit, Category.id_comp] using congrArg (unit ≫ ·) hh
  · have hh := congrArg (fun (v : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B) ↦ uncurry v) h₁
    rw [uncurry_natural_left, whiskerLeft_target, hend, Category.assoc, K.h₁] at hh
    simpa only [← Category.assoc unit, hUnit, Category.id_comp] using congrArg (unit ≫ ·) hh

private noncomputable def homotopyRefl {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.Homotopy f f :=
  homotopyOfCylinder (fst A Δ[1] ≫ f) (by simp) (by simp)

private noncomputable def homotopyTrans {A B : SSet.{u}} [B.KanComplex]
    {f g h : A ⟶ B} (H : SSet.Homotopy f g) (K : SSet.Homotopy g h) :
    SSet.Homotopy f h :=
  homotopyCommonSource (homotopyCommonSource H (homotopyRefl f)) K

/-- Ordinary simplicial homotopy is an equivalence relation when the codomain is Kan. -/
theorem equivalence_simplicialHomotopy (A B : SSet.{u}) [B.KanComplex] :
    Equivalence (fun f g : A ⟶ B ↦ Nonempty (SSet.Homotopy f g)) where
  refl f := ⟨homotopyRefl f⟩
  symm := fun ⟨H⟩ ↦ ⟨homotopyCommonSource H (homotopyRefl _)⟩
  trans := fun ⟨H⟩ ⟨K⟩ ↦ ⟨homotopyTrans H K⟩

/-- A homotopy inverse to transport along a fixed edge makes its target
evaluation lift against all simplicial monomorphisms. -/
theorem rlp_monomorphisms_edgeSectionEvaluation_target_of_transport_inverse
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) (g : Δ[1] ⟶ Y)
    (s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g)
    (hs : s ≫ edgeSectionEvaluation p g 1 = 𝟙 _)
    (t : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶ pullback p (stdSimplex.δ (1 : Fin 2) ≫ g))
    (H : SSet.Homotopy ((s ≫ edgeSectionEvaluation p g 0) ≫ t) (𝟙 _))
    (K : SSet.Homotopy (t ≫ (s ≫ edgeSectionEvaluation p g 0)) (𝟙 _)) :
    (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 0) := by
  let q := edgeSectionEvaluation p g 1
  let r := edgeSectionEvaluation p g 0
  have hq := rlp_monomorphisms_edgeSectionEvaluation_source p hp g
  have hqSec : (q ≫ s) ≫ q = q := by
    rw [Category.assoc]
    change q ≫ (s ≫ edgeSectionEvaluation p g 1) = q
    rw [hs, Category.comp_id]
  obtain ⟨L, hL₀, hL₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq
    hqSec (Category.id_comp q)
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)) :=
    kanComplex_pullback_of_leftFibrations p hp _
  let : Fibration q := (HomotopicalAlgebra.fibration_iff q).2
    (fun _ _ j hj ↦ hq j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  let : KanComplex (sectionSpace p g) := isFibrant_of_fibration q
  let : Fibration r := fibration_edgeSectionEvaluation_target p hp g
  let F := homotopyOfCoherentCylinder L hL₀ hL₁
  have F₁ : SSet.Homotopy (q ≫ s ≫ r ≫ t ≫ s) (r ≫ t ≫ s) := by
    simpa only [Category.assoc, Category.id_comp] using whiskerHomotopy (𝟙 _) (r ≫ t ≫ s) F
  have F₂ : SSet.Homotopy (q ≫ s ≫ r ≫ t ≫ s) (q ≫ s) := by
    simpa only [Category.assoc, Category.id_comp] using whiskerHomotopy q s H
  have G : SSet.Homotopy (r ≫ (t ≫ s)) (𝟙 _) :=
    homotopyTrans (homotopyCommonSource F₁ F₂) F
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse r (t ≫ s) G
    (by simpa only [Category.assoc] using K)

/-- Every source-evaluation section of a Kan fibration induces a transport
map with an ordinary simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_edgeTransport_of_fibration
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (g : Δ[1] ⟶ Y)
    (s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g)
    (hs : s ≫ edgeSectionEvaluation p g 1 = 𝟙 _) :
    HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation p g 0) := by
  obtain ⟨t, HA, HB, _, hA₀, hA₁, hB₀, hB₁⟩ :=
    exists_edgeTransport_coherentInverse_of_fibration p g s hs
  exact ⟨t ≫ edgeSectionEvaluation p g 1,
    ⟨homotopyOfCoherentCylinder HA hA₀ hA₁⟩,
    ⟨homotopyOfCoherentCylinder HB hB₀ hB₁⟩⟩

/-- A left fibration is Kan exactly when every base edge admits a transport
choice with an ordinary simplicial homotopy inverse (HTT Proposition 2.1.3.1). -/
theorem fibration_iff_edgeTransport_homotopyInverse
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) :
    Fibration p ↔ ∀ g : (Δ[1] : SSet.{u}) ⟶ Y,
      ∃ s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g,
        s ≫ edgeSectionEvaluation p g 1 = 𝟙 _ ∧
        HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation p g 0) := by
  constructor
  · intro hF g
    let : Fibration p := hF
    obtain ⟨s, hs⟩ := exists_section_edgeSectionEvaluation_source p hp g
    exact ⟨s, hs, hasSimplicialHomotopyInverse_edgeTransport_of_fibration p g s hs⟩
  · intro h
    apply (fibration_iff_rlp_monomorphisms_edgeSectionEvaluation_target p hp).2
    intro g
    obtain ⟨s, hs, t, ⟨H⟩, ⟨K⟩⟩ := h g
    exact rlp_monomorphisms_edgeSectionEvaluation_target_of_transport_inverse p hp g s hs t H K

end LeanFormalizations.Quasicategories
