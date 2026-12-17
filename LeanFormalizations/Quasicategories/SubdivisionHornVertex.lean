module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Order.Closure

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The singleton vertex of subdivided horn flags

The nonempty subsets of an ordinal that omit some vertex other than the
horn index form a poset. Inserting the horn index is a closure operator
whose least fixed point is its singleton. The nerve of the fixed subposet
deforms to that point, and its inclusion into the flag model is right
anodyne by the order comparison with the closure operator.

This supplies the Kan lifting property of the chosen vertex used in
[Jardine, *Simplicial approximation*, Lemma 6.4](https://www2.math.ethz.ch/EMIS/journals/TAC/volumes/12/2/12-02.pdf#page=28).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite PartialOrder SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

private abbrev orderNerveMap (f : P →o Q) : nerve P ⟶ nerve Q :=
  nerveMap f.monotone.functor

private def orderCylinder (f g : P →o Q) (h : ∀ x, f x ≤ g x) :
    nerve P ⊗ (Δ[1] : SSet.{u}) ⟶ nerve Q where
  app d := ↾fun z ↦
    let t := stdSimplex.asOrderHom z.2
    let value (j : Fin (d.unop.len + 1)) :=
      if t j = 0 then f (z.1.obj j) else g (z.1.obj j)
    let hm : Monotone value := by
      intro i j hij
      have hflag := leOfHom (z.1.map (homOfLE hij))
      by_cases hj : t j = 0
      · have hi : t i = 0 := le_antisymm ((t.monotone hij).trans (le_of_eq hj)) (Fin.zero_le _)
        simpa only [value, ite_eq_left hi, ite_eq_left hj] using f.monotone hflag
      · by_cases hi : t i = 0
        · simpa only [value, ite_eq_left hi, ite_eq_right hj] using (h (z.1.obj i)).trans (g.monotone hflag)
        · simpa only [value, ite_eq_right hi, ite_eq_right hj] using g.monotone hflag
    hm.functor
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem orderCylinder_ι₀ (f g : P →o Q) (h : ∀ x, f x ≤ g x) :
    SSet.ι₀ ≫ orderCylinder f g h = orderNerveMap f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem orderCylinder_ι₁ (f g : P →o Q) (h : ∀ x, f x ≤ g x) :
    SSet.ι₁ ≫ orderCylinder f g h = orderNerveMap g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem whiskerRight_orderCylinder_of_fixed {A : SSet.{u}} (i : A ⟶ nerve P)
    (f g : P →o P) (h : ∀ x, f x ≤ g x)
    (hf : ∀ d (x : A.obj d) j, f ((i.app d x).obj j) = (i.app d x).obj j)
    (hg : ∀ d (x : A.obj d) j, g ((i.app d x).obj j) = (i.app d x).obj j) :
    (i ▷ (Δ[1] : SSet.{u})) ≫ orderCylinder f g h = fst A Δ[1] ≫ i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (if stdSimplex.asOrderHom x.2 j = 0 then f ((i.app d x.1).obj j)
    else g ((i.app d x.1).obj j)) = (i.app d x.1).obj j
  rw [hf, hg, ite_self]

private theorem anodyneExtensions_nerveVertex_of_least (v : P) (hv : ∀ x, v ≤ x) :
    SSet.anodyneExtensions (SSet.const (ComposableArrows.mk₀ v) : (Δ[0] : SSet.{u}) ⟶ nerve P) := by
  let i : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.const (ComposableArrows.mk₀ v)
  let r := stdSimplex.isTerminalObj₀.from (nerve P)
  have hr : i ≫ r = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  let : Mono i := mono_of_mono_fac hr
  let f : P →o P := OrderHom.const _ v
  let g : P →o P := OrderHom.id
  refine CompleteSegalSpaces.anodyneExtensions_of_compatible_deformation r (orderCylinder f g hv)
    (fst (Δ[0] : SSet.{u}) Δ[1]) ?_ ?_ ?_ ?_ ?_
  · refine (orderCylinder_ι₀ f g hv).trans ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  · refine (orderCylinder_ι₁ f g hv).trans ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  · rw [SSet.ι₀_fst, hr]
  · exact SSet.ι₁_fst _
  · exact whiskerRight_orderCylinder_of_fixed i f g hv (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- The inclusion of the least closed point of a poset with a closure
operator is Kan anodyne on nerves. -/
theorem anodyneExtensions_nerveVertex_of_closure (c : ClosureOperator P) (v : c.Closeds)
    (hv : ∀ x : c.Closeds, v ≤ x) :
    SSet.anodyneExtensions (SSet.const (ComposableArrows.mk₀ v.val) :
      (Δ[0] : SSet.{u}) ⟶ nerve P) := by
  let r : P →o c.Closeds := ⟨c.toCloseds, fun _ _ h ↦ c.monotone h⟩
  let s : c.Closeds →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let rs := orderNerveMap r
  let ss := orderNerveMap s
  have hsec : ss ≫ rs = 𝟙 _ := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun j ↦ Subtype.ext (x.obj j).property.closure_eq)
      (fun _ _ ↦ Subsingleton.elim _ _)
  let : Mono ss := mono_of_mono_fac hsec
  let f : P →o P := OrderHom.id
  let g := c.toOrderHom
  have hss : rightAnodyneExtensions ss := by
    refine rightAnodyneExtensions_of_deformation ss rs (orderCylinder f g c.le_closure)
      (fst (nerve c.Closeds) Δ[1]) ?_ ?_ ?_
    · refine (orderCylinder_ι₀ f g c.le_closure).trans ?_
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    · refine (orderCylinder_ι₁ f g c.le_closure).trans ?_
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    · exact whiskerRight_orderCylinder_of_fixed ss f g c.le_closure (fun _ _ _ ↦ rfl)
        (fun _ x j ↦ (x.obj j).property.closure_eq)
  have hcomp : (SSet.const (ComposableArrows.mk₀ v) : (Δ[0] : SSet.{u}) ⟶ nerve c.Closeds) ≫ ss =
      SSet.const (ComposableArrows.mk₀ v.val) := by
    exact (SSet.const_comp (ComposableArrows.mk₀ v) ss).trans
      (congrArg SSet.const (nerveMap_app_mk₀ s.monotone.functor v))
  exact hcomp ▸ SSet.anodyneExtensions.comp_mem _ _
    (anodyneExtensions_nerveVertex_of_least v hv)
    (rightAnodyneExtensions_le_anodyneExtensions _ hss)

/-- The nonempty subsets that omit some vertex other than the chosen horn index. -/
abbrev SubdivisionHornSubsets (n : ℕ) (i : Fin (n + 2)) :=
  {s : NonemptyFiniteChains (ULift.{u} (Fin (n + 2))) //
    ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ s.finset}

/-- The singleton at the index of a positive-dimensional horn. -/
def subdivisionHornSingleton (n : ℕ) (i : Fin (n + 2)) : SubdivisionHornSubsets.{u} n i :=
  ⟨{ finset := {ULift.up i}
     comparable := fun a b ↦ le_total a.val b.val }, by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj, fun h ↦ hj (congrArg ULift.down (Finset.mem_singleton.mp h))⟩⟩

private def subdivisionHornClosure (n : ℕ) (i : Fin (n + 2)) :
    ClosureOperator (SubdivisionHornSubsets.{u} n i) where
  toFun s :=
    ⟨{ finset := insert (ULift.up i) s.val.finset
       comparable := fun a b ↦ le_total a.val b.val }, by
      obtain ⟨j, hj, hs⟩ := s.property
      refine ⟨j, hj, fun hj' ↦ ?_⟩
      rcases Finset.mem_insert.mp hj' with h | h
      · exact hj (congrArg ULift.down h)
      · exact hs h⟩
  monotone' _ _ h := Finset.insert_subset_insert _ h
  le_closure' _ := Finset.subset_insert _ _
  idempotent' _ := Subtype.ext (NonemptyFiniteChains.ext (Finset.insert_idem _ _))

/-- The singleton vertex of the subdivided-horn flag nerve is Kan anodyne. -/
theorem anodyneExtensions_subdivisionHornSingleton (n : ℕ) (i : Fin (n + 2)) :
    SSet.anodyneExtensions
      (SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton n i)) :
        (Δ[0] : SSet.{u}) ⟶ nerve (SubdivisionHornSubsets.{u} n i)) := by
  let c := subdivisionHornClosure.{u} n i
  let v : c.Closeds := ⟨subdivisionHornSingleton n i, c.isClosed_iff.mpr (by
    apply Subtype.ext
    apply NonemptyFiniteChains.ext
    change insert (ULift.up i) ({ULift.up i} : Finset (ULift.{u} (Fin (n + 2)))) = _
    exact Finset.insert_eq_of_mem (Finset.mem_singleton_self _))⟩
  apply anodyneExtensions_nerveVertex_of_closure c v
  intro s
  have hi : ULift.up i ∈ (c s.val).val.finset := Finset.mem_insert_self _ _
  rw [s.property.closure_eq] at hi
  exact Finset.singleton_subset_iff.mpr hi

/-- Include the horn flags into the nerve used for the ordinal subdivision. -/
def subdivisionHornFlagInclusion (n : ℕ) (i : Fin (n + 2)) :
    nerve (SubdivisionHornSubsets.{u} n i) ⟶ SimplexCategory.sd.{u}.obj ⦋n + 1⦌ :=
  nerveMap (show Monotone (Subtype.val : SubdivisionHornSubsets.{u} n i → _) from
    fun _ _ h ↦ h).functor

instance (n : ℕ) (i : Fin (n + 2)) : Mono (subdivisionHornFlagInclusion.{u} n i) :=
  (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ ComposableArrows.ext
      (fun j ↦ Subtype.ext (congrArg (fun c : (SimplexCategory.sd.{u}.obj ⦋n + 1⦌).obj d ↦ c.obj j) h))
      (fun _ _ ↦ Subsingleton.elim _ _)

/-- The last subset of a flag detects whether the flag is in the horn model. -/
theorem mem_range_subdivisionHornFlagInclusion_iff {n : ℕ} {i : Fin (n + 2)}
    {d : SimplexCategoryᵒᵖ} (c : (SimplexCategory.sd.{u}.obj ⦋n + 1⦌).obj d) :
    c ∈ (Subcomplex.range (subdivisionHornFlagInclusion n i)).obj d ↔
      ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ (c.obj (Fin.last d.unop.len)).finset := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (y.obj (Fin.last d.unop.len)).property
  · rintro ⟨j, hj, hc⟩
    let vert (k : Fin (d.unop.len + 1)) : SubdivisionHornSubsets.{u} n i :=
      ⟨c.obj k, ⟨j, hj, fun hk ↦ hc ((leOfHom (c.map (homOfLE (Fin.le_last k)))) hk)⟩⟩
    let y : ComposableArrows (SubdivisionHornSubsets.{u} n i) d.unop.len :=
      (show Monotone vert from fun _ _ h ↦ leOfHom (c.map (homOfLE h))).functor
    exact ⟨y, ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)⟩

/-- The image of the chosen vertex in the ambient flag nerve is the actual
singleton subset. -/
theorem subdivisionHornSingleton_comp_flagInclusion (n : ℕ) (i : Fin (n + 2)) :
    (SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton n i)) :
      (Δ[0] : SSet.{u}) ⟶ nerve (SubdivisionHornSubsets.{u} n i)) ≫
      subdivisionHornFlagInclusion n i =
    SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton n i).val) := by
  exact (SSet.const_comp (ComposableArrows.mk₀ (subdivisionHornSingleton n i))
    (subdivisionHornFlagInclusion n i)).trans (congrArg SSet.const
      (nerveMap_app_mk₀ _ (subdivisionHornSingleton n i)))

/-- Subdividing the standard ordinal map that selects the horn index sends
the vertex of the subdivided point to the chosen singleton. -/
theorem sd_map_hornIndex (n : ℕ) (i : Fin (n + 2))
    (w : (SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌) :
    (SimplexCategory.sd.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i)).app (op ⦋0⦌) w =
      ComposableArrows.mk₀ (subdivisionHornSingleton n i).val := by
  apply ComposableArrows.ext₀
  apply NonemptyFiniteChains.ext
  ext x
  change ULift.{u} (Fin (n + 2)) at x
  let s : NonemptyFiniteChains (ULift.{u} (Fin 1)) := w.obj 0
  let f : ULift.{u} (Fin 1) →o ULift.{u} (Fin (n + 2)) :=
    (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).toOrderHom.uliftMap
  change x ∈ (s.map f).finset ↔ x ∈ ({ULift.up i} : Finset (ULift.{u} (Fin (n + 2))))
  rw [NonemptyFiniteChains.mem_map_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, _, h⟩
    exact h.symm
  · rintro rfl
    obtain ⟨j, hj⟩ := s.nonempty
    exact ⟨j, hj, rfl⟩

end

end LeanFormalizations.Quasicategories
