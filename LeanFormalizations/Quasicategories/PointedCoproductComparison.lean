module

public import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Coproducts under a simplicial point

The coproduct of a family under a point is the pushout identifying its
summand points. A family of categorical equivalences gives a categorical
equivalence of these actual pushouts by gluing along the inclusions of
the summand points. This supplies simultaneous attaching families in
Lurie, HTT Proposition 4.2.1.2.
-/

public section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section


private abbrev underPointBases {I : Type u} (X : I → Under (Δ[0] : SSet.{u})) (i : I) : SSet.{u} :=
  (X i).right

private abbrev underPointInclusions {I : Type u} (X : I → Under (Δ[0] : SSet.{u})) :
    (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ ∐ (underPointBases X) :=
  Limits.Sigma.map fun i ↦ (X i).hom

private abbrev underPointFold (I : Type u) : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ (Δ[0] : SSet.{u}) :=
  Sigma.desc fun _ ↦ 𝟙 (Δ[0] : SSet.{u})

/-- The coproduct cocone under a point, formed by identifying the
specified points in the ambient simplicial coproduct. -/
@[expose]
def underPointCofan {I : Type u} (X : I → Under (Δ[0] : SSet.{u})) : Cofan X :=
  let a := Limits.Sigma.map fun i ↦ (X i).hom
  let c := Sigma.desc (fun _ : I ↦ 𝟙 (Δ[0] : SSet.{u}))
  Cofan.mk (Under.mk (pushout.inr a c))
    (fun i ↦ Under.homMk (Sigma.ι (fun j ↦ (X j).right) i ≫ pushout.inl a c) (by
      have h := congrArg ((Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i) ≫ ·)
        (pushout.condition (f := a) (g := c))
      simpa [a, c, Category.assoc] using h))

/-- The actual cocone under the point is a coproduct cocone. -/
def underPointCofanIsColimit {I : Type u} (X : I → Under (Δ[0] : SSet.{u})) :
    IsColimit (underPointCofan X) := by
  let left (s : Cofan X) := Sigma.desc fun i ↦ (s.inj i).right
  have square (s : Cofan X) :
      underPointInclusions X ≫ left s = underPointFold I ≫ s.pt.hom := by
    apply Sigma.hom_ext
    intro i
    rw [Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    rw [show underPointFold I = Sigma.desc (fun _ : I ↦ 𝟙 (Δ[0] : SSet.{u})) from rfl,
      Sigma.ι_comp_desc_assoc, Category.id_comp]
    exact Under.w (s.inj i)
  refine Cofan.IsColimit.mk (underPointCofan X)
    (fun s ↦ Under.homMk (pushout.desc (left s) s.pt.hom (square s)) (pushout.inr_desc _ _ _)) ?_ ?_
  · intro s i
    ext : 1
    change (Sigma.ι (underPointBases X) i ≫ pushout.inl _ _) ≫
      pushout.desc (left s) s.pt.hom (square s) = (s.inj i).right
    rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]
  · intro s m hm
    ext : 1
    apply pushout.hom_ext
    · change pushout.inl (underPointInclusions X) (underPointFold I) ≫ m.right =
          pushout.inl _ _ ≫ pushout.desc (left s) s.pt.hom (square s)
      rw [pushout.inl_desc]
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc]
      exact congrArg (fun a => a.right) (hm i)
    · change pushout.inr (underPointInclusions X) (underPointFold I) ≫ m.right =
          pushout.inr _ _ ≫ pushout.desc (left s) s.pt.hom (square s)
      rw [pushout.inr_desc]
      exact Under.w m

/-- The map of the actual coproducts induced by a family of morphisms
under the distinguished point. -/
def underPointCoproductMap {I : Type u} {X Y : I → Under (Δ[0] : SSet.{u})}
    (f : ∀ i, X i ⟶ Y i) : (underPointCofan X).pt ⟶ (underPointCofan Y).pt :=
  (underPointCofanIsColimit X).desc (Cofan.mk _ (fun i ↦ f i ≫ (underPointCofan Y).inj i))

/-- The coproduct map restricts to the specified map on each summand. -/
@[reassoc]
theorem underPointCofan_inj_coproductMap {I : Type u}
    {X Y : I → Under (Δ[0] : SSet.{u})} (f : ∀ i, X i ⟶ Y i) (i : I) :
    (underPointCofan X).inj i ≫ underPointCoproductMap f = f i ≫ (underPointCofan Y).inj i :=
  (underPointCofanIsColimit X).fac
    (Cofan.mk _ (fun j ↦ f j ≫ (underPointCofan Y).inj j)) ⟨i⟩

private theorem mono_from_point {T : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ T) : Mono p := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro x y _
  apply stdSimplex.objEquiv.injective
  ext
  exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) _)

/-- A pointwise categorical equivalence under the point induces a
categorical equivalence on the underlying actual coproduct map. -/
theorem categoricalEquivalences_underPointCoproductMap {I : Type u} {X Y : I → Under (Δ[0] : SSet.{u})}
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, categoricalEquivalences (f i).right) :
    categoricalEquivalences (underPointCoproductMap f).right := by
  let a := underPointInclusions X
  let b := underPointInclusions Y
  let c := underPointFold I
  let F := Limits.Sigma.map fun i ↦ (f i).right
  let : ∀ i, Mono ((X i).hom) := fun i ↦ mono_from_point (X i).hom
  let : ∀ i, Mono ((Y i).hom) := fun i ↦ mono_from_point (Y i).hom
  let : Mono a := inferInstanceAs (Mono (Limits.Sigma.map fun i ↦ (X i).hom))
  let : Mono b := inferInstanceAs (Mono (Limits.Sigma.map fun i ↦ (Y i).hom))
  have square : a ≫ F = 𝟙 _ ≫ b := by
    apply Sigma.hom_ext
    intro i
    simp only [a, b, F, Category.id_comp, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map]
    rw [← Category.assoc, Under.w (f i)]
  let g := pushout.map a c b c F (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) square (by simp)
  have hg : categoricalEquivalences g :=
    categoricalEquivalences_pushout_map_of_mono_left a c b c (𝟙 _) F (𝟙 _) square (by simp)
      (categoricalEquivalences.id_mem _) (categoricalEquivalences_sigmaMap _ hf)
      (categoricalEquivalences.id_mem _)
  have compare : (underPointCoproductMap f).right = g := by
    apply pushout.hom_ext
    · rw [show pushout.inl a c ≫ g = F ≫ pushout.inl b c from pushout.inl_desc _ _ _]
      apply Sigma.hom_ext
      intro i
      have h := (underPointCofanIsColimit X).fac
        (Cofan.mk (underPointCofan Y).pt (fun i ↦ f i ≫ (underPointCofan Y).inj i)) ⟨i⟩
      simpa [underPointCoproductMap, underPointCofan, F, Category.assoc] using
        congrArg (fun a => a.right) h
    · rw [show pushout.inr a c ≫ g = 𝟙 (Δ[0] : SSet.{u}) ≫ pushout.inr b c from pushout.inr_desc _ _ _,
        Category.id_comp]
      exact Under.w (underPointCoproductMap f)
  rwa [compare]

end

end LeanFormalizations.Quasicategories
