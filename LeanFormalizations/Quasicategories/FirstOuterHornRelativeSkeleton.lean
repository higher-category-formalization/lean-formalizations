module

public import LeanFormalizations.Quasicategories.FirstOuterHornSkeletalStage
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Relative skeletal extension of the first outer horn

A monomorphism surjective on vertices adds only positive-dimensional
cells. A compatible old triangle extends over the relative skeleton
if the actual initial corner of each attaching cell admits inverse
data. Both the given triangle and the entire horn are retained.
This applies to the standard-join comparison in HTT Proposition
4.2.1.2 via Riehl–Verity Proposition D.4.6 and Corollary D.4.16.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet
open SSet.relativeCellComplexOfMono

noncomputable section

private theorem relativeVertexStage_isIso {K P : SSet.{u}} (i : K ⟶ P)
    (h0 : Function.Surjective (i.app (op ⦋0⦌))) : IsIso (r i 0) := by
  let : IsEmpty (Cell i 0) := ⟨fun c ↦ c.notMem (h0 c.simplex)⟩
  let rev : sigmaStdSimplex i 0 ⟶ sigmaBoundary i 0 := Sigma.desc fun c ↦ isEmptyElim c
  let : IsIso (l i 0) := ⟨⟨rev, by ext c : 1; exact isEmptyElim c,
    by ext c : 1; exact isEmptyElim c⟩⟩
  exact (isPushout i 0).isIso_inl_of_isIso

/-- Extend a first outer two-horn along a monomorphism surjective on vertices,
preserving the full original horn and previously constructed triangle. -/
theorem exists_firstOuterTwoHorn_extension_of_mono_surjective_vertices {K P X : SSet.{u}}
    [X.Quasicategory] (i : K ⟶ P) [Mono i]
    (h0 : Function.Surjective (i.app (op ⦋0⦌)))
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ X) (old : ((Δ[2] : SSet.{u}) ⊗ K) ⟶ X)
    (hOld : ((horn 2 0).ι ▷ K) ≫ old = (horn 2 0 : SSet.{u}) ◁ i ≫ f)
    (hCorner : ∀ (n : ℕ) (c : Cell i (n + 1)), Nonempty (Edge.mk'
      ((((horn 2 0 : SSet.{u}) ◁ c.map) ≫ f).app (op ⦋1⦌)
        (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ i) ≫ g = old ∧ ((horn 2 0).ι ▷ P) ≫ g = f := by
  let H := horn.{u} 2 0
  let T := (Δ[2] : SSet.{u})
  let rcc := SSet.relativeCellComplexOfMono i
  let S (n : ℕ) := (skeletonOfMono i n : SSet.{u})
  let inc (n : ℕ) : S n ⟶ P := (skeletonOfMono i n).ι
  let F (n : ℕ) : (H : SSet.{u}) ⊗ S n ⟶ X := (H : SSet.{u}) ◁ inc n ≫ f
  let Step (n : ℕ) := { next : T ⊗ S n ⟶ X // (H.ι ▷ S n) ≫ next = F n }
  let isoBot : S 0 ≅ K :=
    Subcomplex.eqToIso (skeletonOfMono_zero i) ≪≫ (asIso (Subcomplex.toRange i)).symm
  have hIso : isoBot.inv ≫ inc 0 = i := by
    dsimp [isoBot, inc]
    simp
  have hIso' : isoBot.hom ≫ i = inc 0 := by
    calc
      isoBot.hom ≫ i = isoBot.hom ≫ isoBot.inv ≫ inc 0 :=
        congrArg (isoBot.hom ≫ ·) hIso.symm
      _ = inc 0 := by rw [Iso.hom_inv_id_assoc]
  let start : Step 0 := ⟨(T ◁ isoBot.hom) ≫ old, by
    dsimp only [F]
    rw [← whisker_exchange_assoc, hOld, ← whiskerLeft_comp_assoc, hIso']⟩
  have fstep (n : ℕ) : ((H : SSet.{u}) ◁ r i n) ≫ F (n + 1) = F n := by
    dsimp only [F]
    rw [← whiskerLeft_comp_assoc]
    rfl
  have advance (d : ℕ) (prev : Step d) : ∃ next : Step (d + 1),
      (T ◁ r i d) ≫ next.val = prev.val := by
    cases d with
    | zero =>
        let : IsIso (r i 0) := relativeVertexStage_isIso i h0
        let next := inv (T ◁ r i 0) ≫ prev.val
        have hprev : (T ◁ r i 0) ≫ next = prev.val := by simp [next]
        have hnext : (H.ι ▷ S 1) ≫ next = F 1 := by
          apply (cancel_epi ((H : SSet.{u}) ◁ r i 0)).1
          rw [whisker_exchange_assoc, hprev, prev.property, fstep]
        exact ⟨⟨next, hnext⟩, hprev⟩
    | succ n =>
        have corners (c : Cell i (n + 1)) :
            Nonempty (Edge.mk' ((((H : SSet.{u}) ◁
                (Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c ≫ b i (n + 1))) ≫
                F (n + 2)).app (op ⦋1⦌) (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct := by
          have hmap :
              ((H : SSet.{u}) ◁
                (Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c ≫ b i (n + 1))) ≫
                F (n + 2) = ((H : SSet.{u}) ◁ c.map) ≫ f := by
            dsimp only [F]
            rw [← whiskerLeft_comp_assoc]
            have he : (Sigma.ι (fun _ : Cell i (n + 1) ↦ (Δ[n + 1] : SSet.{u})) c ≫ b i (n + 1)) ≫
                inc (n + 2) = c.map := c.ι_b_ι
            rw [he]
          rw [hmap]
          exact hCorner n c
        obtain ⟨next, hprev, hnext⟩ := exists_firstOuterTwoHorn_extension_of_attach_family
          (t i (n + 1)) (r i (n + 1)) (b i (n + 1)) (isPushout i (n + 1))
          (F (n + 2)) prev.val (prev.property.trans (fstep (n + 1)).symm) corners
        exact ⟨⟨next, hnext⟩, hprev⟩
  let build : (d : ℕ) → Step d :=
    Nat.rec start (fun d prev ↦ (advance d prev).choose)
  have hNext (d : ℕ) : (T ◁ r i d) ≫ (build (d + 1)).val = (build d).val :=
    (advance d (build d)).choose_spec
  have hLe {m n : ℕ} (le : m ≤ n) :
      (T ◁ Subcomplex.homOfLE ((skeletonOfMono i).monotone le)) ≫ (build n).val = (build m).val := by
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp le
      change (T ◁ 𝟙 _) ≫ (build 0).val = (build 0).val
      simp
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le le with rfl | hlt
      · change (T ◁ 𝟙 _) ≫ (build (n + 1)).val = (build (n + 1)).val
        simp
      · have hle := Nat.lt_succ_iff.mp hlt
        have eq : Subcomplex.homOfLE ((skeletonOfMono i).monotone le) =
            Subcomplex.homOfLE ((skeletonOfMono i).monotone hle) ≫ r i n := rfl
        rw [eq, whiskerLeft_comp_assoc, hNext n, ih hle]
  let cocone : Cocone (rcc.F ⋙ tensorLeft T) :=
    { pt := X
      ι :=
        { app := fun d => (build d).val
          naturality := fun m n h => by
            change (T ◁ Subcomplex.homOfLE ((skeletonOfMono i).monotone (leOfHom h))) ≫
              (build n).val = (build m).val ≫ 𝟙 X
            rw [Category.comp_id]
            exact hLe (leOfHom h) } }
  let timeLimit := isColimitOfPreserves (tensorLeft T) rcc.isColimit
  let g := timeLimit.desc cocone
  have hfac (d : ℕ) : (T ◁ inc d) ≫ g = (build d).val := timeLimit.fac cocone d
  have hgOld : (T ◁ i) ≫ g = old := by
    calc
      (T ◁ i) ≫ g = (T ◁ (isoBot.inv ≫ inc 0)) ≫ g :=
        congrArg (fun j : K ⟶ P ↦ (T ◁ j) ≫ g) hIso.symm
      _ = old := by
        rw [whiskerLeft_comp_assoc, hfac]
        change (T ◁ isoBot.inv) ≫ (T ◁ isoBot.hom) ≫ old = old
        rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  refine ⟨g, hgOld, ?_⟩
  apply (isColimitOfPreserves (tensorLeft (H : SSet.{u})) rcc.isColimit).hom_ext
  intro d
  change ((H : SSet.{u}) ◁ inc d) ≫ (H.ι ▷ P) ≫ g = F d
  rw [whisker_exchange_assoc, hfac]
  exact (build d).property

end

end LeanFormalizations.Quasicategories
