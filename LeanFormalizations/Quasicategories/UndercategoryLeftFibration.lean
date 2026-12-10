module

public import LeanFormalizations.Quasicategories.LeftHornOvercategoryRestriction
public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# Left fibrations of arbitrary simplicial undercategories

For a map K → C into a quasicategory, the actual simplicial undercategory
projects to C by a left fibration, as in HTT Corollary 2.1.2.2.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The undercategory of any simplicial diagram in a quasicategory
projects by a left fibration. -/
theorem leftFibrations_joinExtensionsProjection {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : leftFibrations (joinExtensionsProjection p) := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let H : SSet.{u} := Λ[n + 1, i]
  let D : SSet.{u} := Δ[n + 1]
  let j : H ⟶ D := (SSet.horn (n + 1) i).ι
  let adj := simplicialJoinUnderLeftAdjunction K
  let pK := Under.mk p
  let a := (adj.homEquiv H pK).symm f
  have ha : adj.homEquiv H pK a = f := (adj.homEquiv H pK).apply_symm_apply f
  have haBase : simplicialJoinInr K H ≫ a.right = j ≫ g := by
    have h := simplicialJoinUnderLeft_homEquiv_projection a
    change adj.homEquiv H pK a ≫ joinExtensionsProjection p = _ at h
    rw [ha] at h
    exact h.symm.trans sq.w
  let adjH := simplicialJoinUnderRightAdjunction H
  let adjD := simplicialJoinUnderRightAdjunction D
  let pH := Under.mk (j ≫ g)
  let pD := Under.mk g
  let aH : (simplicialJoinUnderRight H).obj K ⟶ pH := Under.homMk a.right haBase
  let b : K ⟶ leftJoinExtensions (j ≫ g) := adjH.homEquiv K pH aH
  let r := leftJoinExtensionsRestrict j g
  let U : K.Subcomplex := ⊥
  let e : IsInitial (U : SSet.{u}) := SSet.Subcomplex.isInitialBot
  let emptySquare : CommSq (e.to (leftJoinExtensions g)) U.ι r b := ⟨e.hom_ext _ _⟩
  have hLift : HasLiftingProperty U.ι r :=
    rlp_monomorphisms_leftJoinExtensionsRestrict_horn i hi g _ (show Mono U.ι from inferInstance)
  let : emptySquare.HasLift := hLift.sq_hasLift emptySquare
  let lift : K ⟶ leftJoinExtensions g := emptySquare.lift
  let tD := (adjD.homEquiv K pD).symm lift
  have hRes := leftJoinExtensionsRestrict_homEquiv j g tD
  have htUnder : restrictJoinUnderRight j g tD = aH := by
    apply (adjH.homEquiv K pH).injective
    have hId : adjD.homEquiv K pD tD = lift :=
      (adjD.homEquiv K pD).apply_symm_apply lift
    have hEq : lift ≫ r = b := emptySquare.fac_right
    exact hRes.symm.trans ((congrArg (fun v : K ⟶ leftJoinExtensions g ↦ v ≫ r) hId).trans hEq)
  let t : simplicialJoin K D ⟶ C := tD.right
  have htHorn : simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ t = a.right :=
    congrArg (fun v : (simplicialJoinUnderRight H).obj K ⟶ pH ↦ v.right) htUnder
  have htK : simplicialJoinInl K D ≫ t = p := by
    have hn := simplicialJoinInl_naturality (𝟙 K) j
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, htHorn]
    exact Under.w a
  let out : (simplicialJoinUnderLeft K).obj D ⟶ pK := Under.homMk t htK
  have hout : (simplicialJoinUnderLeft K).map j ≫ out = a := Under.UnderMorphism.ext htHorn
  refine CommSq.HasLift.mk' ⟨adj.homEquiv D pK out, ?_, ?_⟩
  · exact (adj.homEquiv_naturality_left j out).symm.trans
      ((congrArg (adj.homEquiv H pK) hout).trans ha)
  · exact (simplicialJoinUnderLeft_homEquiv_projection out).trans (Under.w tD)

/-- The undercategory of any simplicial diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_joinExtensions {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : SSet.Quasicategory (joinExtensions p) := by
  have : SSet.InnerFibration (joinExtensionsProjection p) :=
    ⟨leftFibrations_le_innerFibrations _ (leftFibrations_joinExtensionsProjection p)⟩
  exact SSet.quasicategory_of_innerFibration (joinExtensionsProjection p)

end LeanFormalizations.Quasicategories
