module

public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Right lifting along the terminal endpoint of a simplicial cylinder

For every simplicial set the upper endpoint inclusion into its cylinder
is right anodyne. This gives the boundary-cylinder extension in the
proof of [HTT Lemma 2.1.3.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L459-L484).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The terminal one-horn is the standard vertex. -/
def terminalHornIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 1] : SSet.{u}) := by
  have hhorn : horn.{u} 1 (1 : Fin 2) = stdSimplex.face {(0 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 0 1 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    fin_cases k
    · exact le_rfl
    · exact (hk rfl).elim
  exact stdSimplex.faceSingletonComplIso 0 ≪≫ Subcomplex.eqToIso hhorn.symm

/-- Including the terminal one-horn gives the terminal coface of the standard edge. -/
theorem terminalHornIso_hom_ι :
    terminalHornIso.{u}.hom ≫ Λ[1, 1].ι = stdSimplex.δ (0 : Fin 2) := by
  dsimp only [terminalHornIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι]

/-- The terminal endpoint of an arbitrary simplicial cylinder is right anodyne. -/
theorem rightAnodyneExtensions_terminalCylinderEndpoint (X : SSet.{u}) :
    rightAnodyneExtensions (SSet.ι₁ (X := X)) := by
  let j := (horn.{u} 1 1).ι
  let i : (⊥_ SSet.{u}) ⟶ X := initial.to X
  let : Mono i := inferInstanceAs (Mono (initial.to X))
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦
    hq _ (rightHornInclusions.intro 1 (by decide))
  have hp : rightAnodyneExtensions (X ◁ j) :=
    rightAnodyneExtensions_cartesianPushoutProduct hj
      (.ofIsInitialLeft (curriedTensor _) i j initialIsInitial)
  let H := (Λ[1, 1] : SSet.{u})
  let t : IsTerminal H := stdSimplex.isTerminalObj₀.ofIso terminalHornIso
  let f : X ⟶ H := stdSimplex.isTerminalObj₀.from X ≫ terminalHornIso.hom
  have hf : f ≫ j = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    dsimp only [f, j]
    rw [Category.assoc, terminalHornIso_hom_ι]
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    have hz : ((stdSimplex.isTerminalObj₀.from X).app (Opposite.op ⦋m⦌) z) k = 0 :=
      @Subsingleton.elim (Fin 1) inferInstance _ _
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (((stdSimplex.isTerminalObj₀.from X).app _ z) k) = 1
    rw [hz]
    decide
  let v : X ⟶ X ⊗ H := lift (𝟙 X) f
  have hv₁ : v ≫ fst X H = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
  have hv₂ : fst X H ≫ v = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, hv₁]
    · exact t.hom_ext _ _
  let : IsIso v := ⟨⟨fst X H, hv₁, hv₂⟩⟩
  have hv : v ≫ (X ◁ j) = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [v, SSet.ι₁]
    · simp [v, SSet.ι₁, hf]
  rw [← hv]
  exact (rightFibrations.llp).comp_mem _ _ (MorphismProperty.of_isIso _ v) hp


/-- A lift prescribed at the terminal endpoint extends to the whole cylinder
over the given base homotopy. -/
theorem exists_cylinderLift_of_rightFibrations {A X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (a : A ⟶ X) (b : A ⊗ Δ[1] ⟶ Y)
    (w : a ≫ p = SSet.ι₁ ≫ b) :
    ∃ l, SSet.ι₁ ≫ l = a ∧ l ≫ p = b := by
  let sq : CommSq a SSet.ι₁ p b := ⟨w⟩
  obtain ⟨l⟩ := ((rightAnodyneExtensions_terminalCylinderEndpoint A p hp).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩


/-- A prescribed boundary lift extends across the collapsing cylinder. Its lower
endpoint factors through the actual pullback fiber over the initial vertex. -/
theorem exists_boundaryCylinderLift_of_rightFibrations {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (n : ℕ) (g : Δ[n] ⟶ Y)
    (a : (∂Δ[n] : SSet.{u}) ⟶ X) (w : a ≫ p = (boundary n).ι ≫ g) :
    ∃ l : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      SSet.ι₁ ≫ l = a ∧
      l ≫ p = (boundary n).ι ▷ Δ[1] ≫ standardSimplexCylinderCollapse n ≫ g ∧
      ∃ h : (∂Δ[n] : SSet.{u}) ⟶ pullback p
          ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) : Δ[0] ⟶ Δ[n]) ≫ g),
        h ≫ pullback.fst _ _ = SSet.ι₀ ≫ l ∧
        h ≫ pullback.snd _ _ = stdSimplex.isTerminalObj₀.from _ := by
  let b := (boundary n).ι ▷ Δ[1] ≫ standardSimplexCylinderCollapse n ≫ g
  have hb : a ≫ p = SSet.ι₁ ≫ b := by
    rw [w]
    dsimp only [b]
    rw [← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc,
      ← Category.assoc SSet.ι₁, (standardSimplexCylinderCollapse_endpoints n).2, Category.id_comp]
  obtain ⟨l, hl, hq⟩ := exists_cylinderLift_of_rightFibrations p hp a b hb
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let t := stdSimplex.isTerminalObj₀.from (∂Δ[n] : SSet.{u})
  have hf : (SSet.ι₀ ≫ l) ≫ p = t ≫ (v ≫ g) := by
    rw [Category.assoc, hq]
    dsimp only [b]
    rw [← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc,
      ← Category.assoc SSet.ι₀, (standardSimplexCylinderCollapse_endpoints n).1]
    simp only [v, ← Category.assoc, SSet.comp_const]
  let h := pullback.lift (SSet.ι₀ ≫ l) t hf
  exact ⟨l, hl, hq, h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end LeanFormalizations.Quasicategories
