module

public import LeanFormalizations.Quasicategories.KanPushoutGluing
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Sequential colimits in the Kan homotopy category

For a comparison of sequences of simplicial sets, if Kan replacement inverts
every component then it inverts the map of colimits. Two applications of
boundary factorization reduce arbitrary sequences to ones with monic
transitions. Restriction into a Kan complex then gives towers of fibrations.

This is the countable colimit step for a skeletal argument in the Kan
localization, as needed for [HTT Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L322).
General filtered diagrams and comparison with geometric realization are
separate questions.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem inverted_of_homotopyInverse {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) : IsIso (toKanHomotopyCategory.map f) := by
  have h : anodyneExtensions.IsInvertedBy toKanHomotopyCategory.{u} :=
    fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi
  obtain ⟨g, ⟨h₀⟩, ⟨h₁⟩⟩ := hf
  refine ⟨⟨toKanHomotopyCategory.map g, ?_, ?_⟩⟩
  · rw [← Functor.map_comp, map_eq_of_homotopy_of_inverts_anodyneExtensions _ h h₀,
      toKanHomotopyCategory.map_id]
  · rw [← Functor.map_comp, map_eq_of_homotopy_of_inverts_anodyneExtensions _ h h₁,
      toKanHomotopyCategory.map_id]

private theorem inverted_colimMap_of_mono {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G)
    (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_add_right n 1))))
    (hG : ∀ n, Mono (G.map (homOfLE (Nat.le_add_right n 1))))
    (h : ∀ n, IsIso (toKanHomotopyCategory.map (η.app n))) :
    IsIso (toKanHomotopyCategory.map (colimMap η)) := by
  apply (isIso_toKanHomotopyCategory_map_iff_pre _).mpr
  intro Q _
  let U := internalHom.flip.obj Q
  let v := Functor.whiskerRight (NatTrans.op η) U
  have hv : HasSimplicialHomotopyInverse (limMap v) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers v
      (fun n ↦ inferInstanceAs (((ihom (G.obj n)).obj Q).KanComplex))
      (fun n ↦ inferInstanceAs (((ihom (F.obj n)).obj Q).KanComplex))
      (fun n ↦ inferInstanceAs (Fibration ((pre (G.map (homOfLE (Nat.le_add_right n 1)))).app Q)))
      (fun n ↦ inferInstanceAs (Fibration ((pre (F.map (homOfLE (Nat.le_add_right n 1)))).app Q)))
      (fun n ↦ (isIso_toKanHomotopyCategory_map_iff_pre _).mp (h n) Q)
  -- Identify restriction along the colimit map by every projection of the limit.
  let cF := isLimitOfPreserves U (colimit.isColimit F).op
  let cG := isLimitOfPreserves U (colimit.isColimit G).op
  let eF : (ihom (colimit F)).obj Q ≅ limit (F.op ⋙ U) :=
    cF.conePointUniqueUpToIso (limit.isLimit (F.op ⋙ U))
  let eG : (ihom (colimit G)).obj Q ≅ limit (G.op ⋙ U) :=
    cG.conePointUniqueUpToIso (limit.isLimit (G.op ⋙ U))
  have w : (pre (colimMap η)).app Q ≫ eF.hom = eG.hom ≫ limMap v := by
    apply limit.hom_ext
    rintro ⟨n⟩
    have a : eF.hom ≫ limit.π (F.op ⋙ U) (op n) = (pre (colimit.ι F n)).app Q :=
      cF.conePointUniqueUpToIso_hom_comp _ (op n)
    have b : eG.hom ≫ limit.π (G.op ⋙ U) (op n) = (pre (colimit.ι G n)).app Q :=
      cG.conePointUniqueUpToIso_hom_comp _ (op n)
    rw [Category.assoc, a, Category.assoc, limMap_π, ← Category.assoc, b]
    change (pre (colimMap η)).app Q ≫ (pre (colimit.ι F n)).app Q =
      (pre (colimit.ι G n)).app Q ≫ (pre (η.app n)).app Q
    simpa only [pre_map, NatTrans.comp_app] using
      congrArg (fun k ↦ (pre k).app Q) (ι_colimMap η n)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map eF.hom),
    ← Functor.map_comp, w, Functor.map_comp, isIso_comp_left_iff]
  exact inverted_of_homotopyInverse hv

/-- Kan replacement inverts the induced map on sequential colimits whenever
it inverts all components. Neither sequence needs to have monic transitions. -/
theorem isIso_toKanHomotopyCategory_map_colimMap_of_sequence {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G)
    (h : ∀ n, IsIso (toKanHomotopyCategory.map (η.app n))) :
    IsIso (toKanHomotopyCategory.map (colimMap η)) := by
  -- First resolve F, then factor its composite to G. This produces a commuting
  -- square with monic transitions in the two auxiliary sequences A and B.
  let O := (Functor.const ℕ).obj (⊥_ SSet.{u})
  let f : O ⟶ F := { app _ := initial.to _, naturality _ _ _ := initial.hom_ext _ _ }
  obtain ⟨A, _, p, _, hA, hp⟩ := exists_monoSequence_factorization f
    (fun _ ↦ inferInstanceAs (Mono (𝟙 (⊥_ SSet.{u}))))
  obtain ⟨B, i, q, w, hB, hq⟩ := exists_monoSequence_factorization (p ≫ η) hA
  have cp (n : ℕ) := categoricalEquivalence_of_rlp_monomorphisms (hp n)
  have cq (n : ℕ) := categoricalEquivalence_of_rlp_monomorphisms (hq n)
  have hi (n : ℕ) : IsIso (toKanHomotopyCategory.map (i.app n)) := by
    have := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (cp n)
    have := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (cq n)
    have wn : i.app n ≫ q.app n = p.app n ≫ η.app n :=
      congrArg (fun k ↦ k.app n) w
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (q.app n)),
      ← Functor.map_comp, wn, Functor.map_comp, isIso_comp_left_iff]
    exact h n
  have := inverted_colimMap_of_mono i hA hB hi
  have := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalences_colimMap_of_sequence p cp)
  have := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalences_colimMap_of_sequence q cq)
  have wc : colimMap i ≫ colimMap q = colimMap p ≫ colimMap η := by
    simp only [← colim_map, ← Functor.map_comp, w]
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (colimMap p)),
    ← Functor.map_comp, ← wc, Functor.map_comp]
  infer_instance

/-- The sequential colimit test for an actual comparison between any two
colimit cocones, expressed by the equations at their structure maps. -/
theorem isIso_toKanHomotopyCategory_map_of_isColimit_sequence
    {F G : ℕ ⥤ SSet.{u}} {cF : Cocone F} {cG : Cocone G}
    (hF : IsColimit cF) (hG : IsColimit cG) (η : F ⟶ G) (d : cF.pt ⟶ cG.pt)
    (w : ∀ n, cF.ι.app n ≫ d = η.app n ≫ cG.ι.app n)
    (h : ∀ n, IsIso (toKanHomotopyCategory.map (η.app n))) :
    IsIso (toKanHomotopyCategory.map d) := by
  let a := hF.coconePointUniqueUpToIso (colimit.isColimit F)
  let b := hG.coconePointUniqueUpToIso (colimit.isColimit G)
  have e : d ≫ b.hom = a.hom ≫ colimMap η := by
    apply hF.hom_ext
    intro n
    have ea : cF.ι.app n ≫ a.hom = colimit.ι F n :=
      hF.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) n
    have eb : cG.ι.app n ≫ b.hom = colimit.ι G n :=
      hG.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) n
    rw [reassoc_of% (w n), eb, reassoc_of% ea, ι_colimMap]
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map b.hom),
    ← Functor.map_comp, e, Functor.map_comp, isIso_comp_left_iff]
  exact isIso_toKanHomotopyCategory_map_colimMap_of_sequence η h

end LeanFormalizations.Quasicategories
