module

public import LeanFormalizations.Quasicategories.FixedFamilyColimits

/-!
# Fixed-object functor families over coproducts

A supplied coproduct of simplicial categories induces a limit fan of spaces of
functor families. Each projection is restriction along the original coproduct
injection with the prescribed object labels. This includes empty coproducts
and coproducts indexed in an arbitrary universe.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison EnrichedColimitObjects
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {I : Type w} {F : I → SCat.{u}} (c : Cofan F) {D : SCat.{u}}
  (φ : c.pt → D) (labels : ∀ i, F i → D) (h : ∀ i, φ ∘ (c.inj i).obj = labels i)

/-- The actual coproduct restrictions, with the chosen object functions on each summand. -/
def cofanMappingFan : Fan (fun i ↦ space (labels i)) :=
  Fan.mk (space φ) (fun i ↦ restriction (c.inj i) φ (labels i) (h i))

@[simp] theorem cofanMappingFan_proj (i : I) :
    (cofanMappingFan c φ labels h).proj i = restriction (c.inj i) φ (labels i) (h i) :=
  rfl

/-- For literal composite labels the projections are the original restrictions without transport. -/
theorem cofanMappingFan_proj_pre (i : I) :
    (cofanMappingFan c φ (fun j ↦ φ ∘ (c.inj j).obj) (fun _ ↦ rfl)).proj i =
      pre φ (c.inj i) :=
  restriction_rfl (c.inj i) φ

set_option backward.isDefEq.respectTransparency false in
/-- Mapping out of the supplied coproduct into the powered target glues the
families, and joint surjectivity of the original injections gives the prescribed
global object function. Thus the actual restriction fan is a limit. -/
def cofanMappingFanIsLimit (hc : IsColimit c) : IsLimit (cofanMappingFan c φ labels h) := by
  let represented (s : Fan (fun i ↦ space (labels i))) : Cofan F :=
    Cofan.mk (power s.pt D) (fun i ↦ (represent (labels i) s.pt (s.proj i)).val)
  let glue (s : Fan (fun i ↦ space (labels i))) : Fixed φ s.pt := by
    refine ⟨hc.desc (represented s), ?_⟩
    funext x
    obtain ⟨⟨i⟩, y, rfl⟩ := objects_jointly_surjective hc x
    have e := congrArg (fun q : F i ⟶ power s.pt D ↦ q.obj y) (hc.fac (represented s) (Discrete.mk i))
    exact e.trans ((congrFun (represent (labels i) s.pt (s.proj i)).property y).trans ((congrFun (h i) y).symm))
  let lift (s : Fan (fun i ↦ space (labels i))) : s.pt ⟶ space φ :=
    (represent φ s.pt).symm (glue s)
  refine Fan.IsLimit.mk _ lift ?_ ?_
  · intro s i
    apply represent_hom_ext
    rw [cofanMappingFan_proj, represent_restriction]
    change c.inj i ≫ (represent φ s.pt ((represent φ s.pt).symm (glue s))).val = _
    rw [Equiv.apply_symm_apply]
    exact hc.fac (represented s) (Discrete.mk i)
  · intro s m hm
    apply represent_hom_ext
    change (represent φ s.pt m).val = (represent φ s.pt ((represent φ s.pt).symm (glue s))).val
    rw [Equiv.apply_symm_apply]
    apply hc.hom_ext
    rintro ⟨i⟩
    change c.inj i ≫ (represent φ s.pt m).val = c.inj i ≫ hc.desc (represented s)
    have hi := hm i
    rw [cofanMappingFan_proj] at hi
    exact (represent_restriction (c.inj i) (h i) m).symm.trans
      ((congrArg (fun n ↦ (represent (labels i) s.pt n).val) hi).trans
        (hc.fac (represented s) (Discrete.mk i)).symm)

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
