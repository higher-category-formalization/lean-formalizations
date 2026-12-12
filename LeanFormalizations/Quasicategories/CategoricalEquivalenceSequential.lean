module

public import LeanFormalizations.Quasicategories.CategoricalAnodyneSequential
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Final

/-!
# Categorical equivalences on colimits of sequences

A levelwise categorical equivalence between simplicial sequences factors through categorical anodyne relative attachments
and a levelwise trivial fibration. This is the colimit step needed for the
point case of HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace SSet

noncomputable section

private abbrev nextHom (n : ℕ) : n ⟶ n + 1 := homOfLE (Nat.le_add_right n 1)

private abbrev BoundaryFactor {A B : SSet.{u}} (f : A ⟶ B) :=
  MapFactorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f

private def boundaryFactor {A B : SSet.{u}} (f : A ⟶ B) : BoundaryFactor f :=
  factorizationData _ _ f

private abbrev nextMap {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) (n : ℕ)
    (d : BoundaryFactor (η.app n)) :
    pushout d.i (F.map (nextHom n)) ⟶ G.obj (n + 1) :=
  pushout.desc (d.p ≫ G.map (nextHom n)) (η.app (n + 1)) (by
    rw [← Category.assoc, d.fac, η.naturality])

private def nextFactor {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) (n : ℕ)
    (d : BoundaryFactor (η.app n)) : BoundaryFactor (η.app (n + 1)) where
  Z := (boundaryFactor (nextMap η n d)).Z
  i := pushout.inr d.i (F.map (nextHom n)) ≫ (boundaryFactor (nextMap η n d)).i
  p := (boundaryFactor (nextMap η n d)).p
  fac := by rw [Category.assoc, (boundaryFactor (nextMap η n d)).fac, pushout.inr_desc]
  hi := (monomorphisms SSet.{u}).comp_mem _ _
    ((monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout d.i _).flip d.hi)
    (boundaryFactor (nextMap η n d)).hi
  hp := (boundaryFactor (nextMap η n d)).hp

private def stages {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) :
    ∀ n, BoundaryFactor (η.app n)
  | 0 => boundaryFactor (η.app 0)
  | n + 1 => nextFactor η n (stages η n)

private abbrev stageMap {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) (n : ℕ) :
    (stages η n).Z ⟶ (stages η (n + 1)).Z :=
  pushout.inl (stages η n).i (F.map (nextHom n)) ≫
    (boundaryFactor (nextMap η n (stages η n))).i

private def stageDiagram {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (stageMap η)

private def stageInclusion {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) : F ⟶ stageDiagram η :=
  NatTrans.ofSequence (fun n ↦ (stages η n).i) (by
    intro n
    change F.map (nextHom n) ≫
      (pushout.inr (stages η n).i _ ≫ (boundaryFactor (nextMap η n (stages η n))).i) =
      (stages η n).i ≫ (stageDiagram η).map (nextHom n)
    have hm := Functor.ofSequence_map_homOfLE_succ (stageMap η) n
    change (stageDiagram η).map (nextHom n) = stageMap η n at hm
    rw [hm]
    change F.map (nextHom n) ≫ pushout.inr (stages η n).i _ ≫
        (boundaryFactor (nextMap η n (stages η n))).i =
      (stages η n).i ≫ pushout.inl _ _ ≫ (boundaryFactor (nextMap η n (stages η n))).i
    exact (pushout.condition_assoc (f := (stages η n).i) (g := F.map (nextHom n)) _).symm)

private def stageProjection {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) : stageDiagram η ⟶ G :=
  NatTrans.ofSequence (fun n ↦ (stages η n).p) (by
    intro n
    change (stageDiagram η).map (nextHom n) ≫ (boundaryFactor (nextMap η n (stages η n))).p =
      (stages η n).p ≫ G.map (nextHom n)
    have hm := Functor.ofSequence_map_homOfLE_succ (stageMap η) n
    change (stageDiagram η).map (nextHom n) = stageMap η n at hm
    rw [hm]
    let d := boundaryFactor (nextMap η n (stages η n))
    let l := pushout.inl (stages η n).i (F.map (nextHom n))
    change (l ≫ d.i) ≫ d.p = (stages η n).p ≫ G.map (nextHom n)
    exact (Category.assoc l d.i d.p).trans
      ((congrArg (l ≫ ·) d.fac).trans (pushout.inl_desc _ _ _)))

/-- A comparison from a sequence with monic transitions factors through another
such sequence. The second factor lifts against all monomorphisms at each stage.
The target sequence is unrestricted. -/
theorem exists_monoSequence_factorization {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G)
    (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_add_right n 1)))) :
    ∃ (Z : ℕ ⥤ SSet.{u}) (i : F ⟶ Z) (p : Z ⟶ G), i ≫ p = η ∧
      (∀ n, Mono (Z.map (homOfLE (Nat.le_add_right n 1)))) ∧
      ∀ n, (monomorphisms SSet.{u}).rlp (p.app n) := by
  refine ⟨stageDiagram η, stageInclusion η, stageProjection η, ?_, ?_, fun n ↦ (stages η n).hp⟩
  · apply NatTrans.ext
    funext n
    exact (stages η n).fac
  · intro n
    rw [stageDiagram, Functor.ofSequence_map_homOfLE_succ]
    exact (monomorphisms SSet.{u}).comp_mem _ _
      ((monomorphisms SSet.{u}).of_isPushout
        (IsPushout.of_hasPushout (stages η n).i (F.map (nextHom n))) (hF n))
      (boundaryFactor (nextMap η n (stages η n))).hi

private theorem seqRlp {F G : ℕ ⥤ SSet.{u}} (p : F ⟶ G)
    (hp : ∀ n, (monomorphisms SSet.{u}).rlp (p.app n)) :
    (monomorphisms SSet.{u}).rlp (colimMap p) := by
  let o : ULift.{u} ℕ ≃o ℕ := ⟨Equiv.ulift, Iff.rfl⟩
  let K := o.equivalence.functor
  let : K.IsEquivalence := o.equivalence.isEquivalence_functor
  let iF := Functor.Final.colimitIso K F
  let iG := Functor.Final.colimitIso K G
  have hh := rlp_monomorphisms_colimitMap_of_filtered (Functor.whiskerLeft K p)
    (fun n ↦ hp n.down)
  have he : colimMap p = iF.inv ≫ colimMap (Functor.whiskerLeft K p) ≫ iG.hom := by
    apply colimit.hom_ext
    intro n
    have hn : K.obj (ULift.up n) = n := rfl
    rw [← hn]
    rw [ι_colimMap, Functor.Final.ι_colimitIso_inv_assoc,
      ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
    rfl
  rw [he]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ hh (MorphismProperty.of_isIso _ _))

/-- Sequential colimits carry a componentwise categorical equivalence to
a categorical equivalence. -/
theorem categoricalEquivalences_colimMap_of_sequence
    {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G)
    (h : ∀ n, categoricalEquivalences (η.app n)) :
    categoricalEquivalences (colimMap η) := by
  let i := stageInclusion η
  let p := stageProjection η
  have fac : i ≫ p = η := by
    apply NatTrans.ext
    funext n
    exact (stages η n).fac
  have hi (n : ℕ) : categoricalAnodyneExtensions (i.app n) := by
    refine ⟨(stages η n).hi,
      categoricalEquivalences.of_postcomp _ (p.app n)
        (categoricalEquivalence_of_rlp_monomorphisms (stages η n).hp) ?_⟩
    rw [show i.app n ≫ p.app n = η.app n from congrArg (fun f ↦ f.app n) fac]
    exact h n
  have hk (n : ℕ) : categoricalAnodyneExtensions (relativeStage i n) := by
    let d := boundaryFactor (nextMap η n (stages η n))
    have e : relativeStage i n = d.i := by
      apply pushout.hom_ext
      · rw [pushout.inl_desc]
        exact Functor.ofSequence_map_homOfLE_succ (stageMap η) n
      · rw [pushout.inr_desc]
        rfl
    rw [e]
    refine ⟨d.hi, ?_⟩
    have hn : categoricalAnodyneExtensions (pushout.inr (i.app n) (F.map (nextHom n))) :=
      categoricalAnodyneExtensions_of_isPushout (IsPushout.of_hasPushout _ _) (hi n)
    exact categoricalEquivalences.of_precomp _ _ hn.2 (hi (n + 1)).2
  have h_i := categoricalEquivalences_colimMap_of_categoricalAnodyneStages i (hi 0) hk
  have h_p := categoricalEquivalence_of_rlp_monomorphisms
    (seqRlp p (fun n ↦ (stages η n).hp))
  rw [← fac, ← colim_map, Functor.map_comp]
  exact categoricalEquivalences.comp_mem _ _ h_i h_p

end

end SSet
