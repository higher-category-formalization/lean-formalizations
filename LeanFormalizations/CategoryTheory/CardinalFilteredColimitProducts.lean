module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Cardinal-filtered colimits of products

In types, representatives of fewer than κ colimit elements can be moved to
one stage of a κ-filtered diagram. Equality of two such tuples is witnessed
at a single later stage by taking a common extension of the coordinatewise
equalities. Evaluation applies the argument degreewise to simplicial sets.

The simplicial-set comparison is the strict product input in the proof of
[HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=413)
(April 9, 2017, printed p. 395).
-/

public section

open CategoryTheory ConcreteCategory Limits Opposite

universe u v

namespace LeanFormalizations.CategoryTheory

private theorem colimMap_ι_apply {J : Type u} [SmallCategory J]
    {A B : J ⥤ Type u} (η : A ⟶ B) (j : J) (x : A.obj j) :
    colimMap η (colimit.ι A j x) = colimit.ι B j (η.app j x) :=
  congr_hom (ι_colimMap η j) x

/-- The colimit functor for a κ-filtered category preserves κ-small products of types. -/
theorem preservesLimitsOfShape_colim_types_of_isCardinalFiltered
    {J I : Type u} [SmallCategory J] {κ : Cardinal.{v}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hI : HasCardinalLT I κ) :
    PreservesLimitsOfShape (Discrete I) (colim : (J ⥤ Type u) ⥤ Type u) := by
  classical
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let hD : HasCardinalLT (Discrete I) κ :=
    (hasCardinalLT_iff_of_equiv (discreteEquiv : Discrete I ≃ I) κ).2 hI
  constructor
  intro F
  constructor
  intro c hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  let stage (j : J) := ((evaluation J (Type u)).obj j).mapCone c
  have stageBijective (j : J) : Function.Bijective (Types.sectionOfCone (stage j)) :=
    (Types.isLimit_iff_bijective_sectionOfCone _).1
      ⟨isLimitOfPreserves ((evaluation J (Type u)).obj j) hc⟩
  constructor
  · intro a b hab
    obtain ⟨j, x, y, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (colimit.isColimit c.pt) a b
    have hcoord (i : Discrete I) :
        colimit.ι (F.obj i) j ((c.π.app i).app j x) =
          colimit.ι (F.obj i) j ((c.π.app i).app j y) := by
      have hi := (Functor.sections_ext_iff.1 hab) i
      change colimMap (c.π.app i) (colimit.ι c.pt j x) =
        colimMap (c.π.app i) (colimit.ι c.pt j y) at hi
      exact (colimMap_ι_apply (c.π.app i) j x).symm.trans
        (hi.trans (colimMap_ι_apply (c.π.app i) j y))
    choose k f hf using fun i : Discrete I ↦
      (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit (F.obj i)) _ _).1 (hcoord i)
    obtain ⟨t, g, h, hcomp⟩ := IsCardinalFiltered.wideSpan f hD
    apply (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit c.pt) _ _).2
    refine ⟨t, h, (stageBijective t).injective (Functor.sections_ext_iff.2 fun i ↦ ?_)⟩
    change (c.π.app i).app t (c.pt.map h x) = (c.π.app i).app t (c.pt.map h y)
    have changeStage (z : c.pt.obj j) :
        (c.π.app i).app t (c.pt.map h z) =
          (F.obj i).map (g i) ((F.obj i).map (f i) ((c.π.app i).app j z)) := by
      rw [← hcomp i]
      exact (congr_hom ((c.π.app i).naturality (f i ≫ g i)) z).trans
        (congr_hom ((F.obj i).map_comp (f i) (g i)) ((c.π.app i).app j z))
    rw [changeStage x, changeStage y, hf i]
  · intro s
    choose k x hx using fun i : Discrete I ↦
      Types.jointly_surjective_of_isColimit (colimit.isColimit (F.obj i)) (s.val i)
    obtain ⟨t, ⟨g⟩⟩ := IsCardinalFiltered.exists_max k hD
    let tuple : (F ⋙ (evaluation J (Type u)).obj t).sections :=
      ⟨fun i ↦ (F.obj i).map (g i) (x i), by
        intro i i' e
        have he : i = i' := discreteEquiv.injective (Discrete.eq_of_hom e)
        subst i'
        rw [show e = 𝟙 i from Subsingleton.elim _ _]
        exact congr_hom ((F ⋙ (evaluation J (Type u)).obj t).map_id i) _⟩
    obtain ⟨y, hy⟩ := (stageBijective t).surjective tuple
    refine ⟨colimit.ι c.pt t y, Functor.sections_ext_iff.2 fun i ↦ ?_⟩
    have hi := (Functor.sections_ext_iff.1 hy) i
    change (c.π.app i).app t y = (F.obj i).map (g i) (x i) at hi
    change colimMap (c.π.app i) (colimit.ι c.pt t y) = s.val i
    calc
      colimMap (c.π.app i) (colimit.ι c.pt t y) =
          colimit.ι (F.obj i) t ((c.π.app i).app t y) := colimMap_ι_apply (c.π.app i) t y
      _ = colimit.ι (F.obj i) t ((F.obj i).map (g i) (x i)) := congrArg _ hi
      _ = colimit.ι (F.obj i) (k i) (x i) := congr_hom (colimit.w (F.obj i) (g i)) (x i)
      _ = s.val i := hx i

/-- The colimit functor for a κ-filtered category preserves κ-small products of
simplicial sets, by evaluation in each degree. -/
theorem preservesLimitsOfShape_colim_sSet_of_isCardinalFiltered
    {J I : Type u} [SmallCategory J] {κ : Cardinal.{v}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hI : HasCardinalLT I κ) :
    PreservesLimitsOfShape (Discrete I) (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) := by
  apply preservesLimitsOfShape_of_evaluation
  intro d
  let := preservesLimitsOfShape_colim_types_of_isCardinalFiltered (J := J) hI
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  exact preservesLimitsOfShape_of_natIso (preservesColimitNatIso ev).symm

end LeanFormalizations.CategoryTheory
