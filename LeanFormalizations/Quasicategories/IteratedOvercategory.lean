module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Extensions over a cone as an iterated overcategory

Reassociating the join identifies the overcategory of a cone vertex
with extensions of its entire cone diagram. The projection to the
original overcategory then restricts along the original diagram's
inclusion. This uses the join description in Lurie, *Higher Topos
Theory*, Proposition 1.2.9.2, and applies to the representable limit
comparison in Cnossen, Definition 1.7.1.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K X : SSet.{u}}

/-- The cone diagram corresponding to the given vertex of the overcategory. -/
def overcategoryConeDiagram (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X :=
  c.right

/-- The cone diagram is the underlying join extension of the vertex. -/
theorem overcategoryConeDiagram_eq_right (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    overcategoryConeDiagram p c = c.right := by
  unfold overcategoryConeDiagram
  rfl

@[reassoc]
theorem simplicialJoinInr_overcategoryConeDiagram (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ overcategoryConeDiagram p c = p :=
  Under.w c

set_option backward.isDefEq.respectTransparency false in
private theorem overcategoryConeDiagram_homEquiv (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    (simplicialJoinUnderRightAdjunction K).homEquiv (Δ[0] : SSet.{u}) (Under.mk p)
      (Under.homMk (overcategoryConeDiagram p c) (simplicialJoinInr_overcategoryConeDiagram p c)) =
      SSet.const c := by
  let P := (Δ[0] : SSet.{u})
  let a : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p :=
    Under.homMk (overcategoryConeDiagram p c) (simplicialJoinInr_overcategoryConeDiagram p c)
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply Under.UnderMorphism.ext
  change (((simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk p) a).app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 P))).right = overcategoryConeDiagram p c
  rw [simplicialJoinUnderRight_homEquiv_app_right, Equiv.symm_apply_apply]
  let r : simplicialJoin P K ⟶ X := a.right
  change simplicialJoinBifunctor.map (𝟙 (P, K)) ≫ r = r
  rw [simplicialJoinBifunctor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem coneBoundary_iff {T : SSet.{u}} (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌)
    (f : (simplicialJoinUnderRight K).obj (simplicialJoin T (Δ[0] : SSet.{u})) ⟶ Under.mk p) :
    simplicialJoinInr T (Δ[0] : SSet.{u}) ≫
      (simplicialJoinUnderRightAdjunction K).homEquiv (simplicialJoin T Δ[0]) (Under.mk p) f =
      SSet.const c ↔
    simplicialJoinBifunctor.map (simplicialJoinInr T Δ[0] ×ₘ 𝟙 K) ≫ f.right =
      overcategoryConeDiagram p c := by
  let P := (Δ[0] : SSet.{u})
  let adj := simplicialJoinUnderRightAdjunction K
  let a : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p :=
    Under.homMk (overcategoryConeDiagram p c) (simplicialJoinInr_overcategoryConeDiagram p c)
  rw [← adj.homEquiv_naturality_left (simplicialJoinInr T P) f, ← overcategoryConeDiagram_homEquiv p c]
  constructor
  · intro h
    exact congrArg Under.Hom.right ((adj.homEquiv P (Under.mk p)).injective h)
  · intro h
    exact congrArg (adj.homEquiv P (Under.mk p)) (Under.UnderMorphism.ext h)

set_option backward.isDefEq.respectTransparency false in
private def overConeUnderEquiv (T : SSet.{u}) (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (SSet.const c)) ≃
      ((simplicialJoinUnderRight (simplicialJoin (Δ[0] : SSet.{u}) K)).obj T ⟶
        Under.mk (overcategoryConeDiagram p c)) := by
  let P := (Δ[0] : SSet.{u})
  let I := simplicialJoinAssociator T P K
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv (simplicialJoin T P) (Under.mk p)
  have face : simplicialJoinInr (simplicialJoin T P) K ≫ I.hom =
      simplicialJoinInr P K ≫ simplicialJoinInr T (simplicialJoin P K) := by
    rw [← simplicialJoinMapInr_comp_associator T P K, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  let extend : ((simplicialJoinUnderRight P).obj T ⟶ Under.mk (SSet.const c)) →
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj T ⟶
        Under.mk (overcategoryConeDiagram p c)) := fun f ↦
    let fX := e.symm f.right
    let r : simplicialJoin (simplicialJoin T P) K ⟶ X := fX.right
    Under.homMk (I.inv ≫ r) (by
      change simplicialJoinInr T (simplicialJoin P K) ≫ I.inv ≫ r = overcategoryConeDiagram p c
      rw [← simplicialJoinMapInr_comp_associator T P K, Category.assoc, ← Category.assoc I.hom,
        I.hom_inv_id, Category.id_comp]
      exact (coneBoundary_iff p c fX).mp (by
        rw [show e fX = f.right from e.apply_symm_apply _]
        exact Under.w f))
  let toTranspose :
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj T ⟶ Under.mk (overcategoryConeDiagram p c)) →
      ((simplicialJoinUnderRight K).obj (simplicialJoin T P) ⟶ Under.mk p) := fun f ↦
    let r : simplicialJoin T (simplicialJoin P K) ⟶ X := f.right
    have hr : simplicialJoinInr T (simplicialJoin P K) ≫ r = overcategoryConeDiagram p c := Under.w f
    Under.homMk (I.hom ≫ r) (by
      change simplicialJoinInr (simplicialJoin T P) K ≫ I.hom ≫ r = p
      rw [← Category.assoc, face, Category.assoc, hr, simplicialJoinInr_overcategoryConeDiagram])
  let restrict :
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj T ⟶ Under.mk (overcategoryConeDiagram p c)) →
      ((simplicialJoinUnderRight P).obj T ⟶ Under.mk (SSet.const c)) := fun f ↦
    let r : simplicialJoin T (simplicialJoin P K) ⟶ X := f.right
    have hr : simplicialJoinInr T (simplicialJoin P K) ≫ r = overcategoryConeDiagram p c := Under.w f
    Under.homMk (e (toTranspose f)) ((coneBoundary_iff p c (toTranspose f)).mpr (by
      change simplicialJoinBifunctor.map (simplicialJoinInr T P ×ₘ 𝟙 K) ≫ I.hom ≫ r = _
      rw [← Category.assoc, simplicialJoinMapInr_comp_associator, hr]))
  refine ⟨extend, restrict, ?_, ?_⟩
  · intro f
    apply Under.UnderMorphism.ext
    let fX := e.symm f.right
    have eq : (restrict (extend f)).right = e fX := by
      apply congrArg e
      apply Under.UnderMorphism.ext
      change I.hom ≫ I.inv ≫ fX.right = fX.right
      simp
    exact eq.trans (e.apply_symm_apply _)
  · intro f
    apply Under.UnderMorphism.ext
    let fX := toTranspose f
    change I.inv ≫ (e.symm (e fX)).right = f.right
    rw [e.symm_apply_apply]
    change I.inv ≫ I.hom ≫ f.right = f.right
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem overConeUnderEquiv_naturality {T U : SSet.{u}}
    (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) (k : U ⟶ T)
    (f : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (SSet.const c)) :
    overConeUnderEquiv U p c ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).map k ≫ f) =
      (simplicialJoinUnderRight (simplicialJoin (Δ[0] : SSet.{u}) K)).map k ≫
        overConeUnderEquiv T p c f := by
  let P := (Δ[0] : SSet.{u})
  let adj := simplicialJoinUnderRightAdjunction K
  let A := Under.mk p
  let g := (adj.homEquiv (simplicialJoin T P) A).symm f.right
  let i := simplicialJoinBifunctor.map (k ×ₘ 𝟙 P)
  have natural : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin P K)) ≫
        (simplicialJoinAssociator T P K).inv =
      (simplicialJoinAssociator U P K).inv ≫
        simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) := by
    have h := simplicialJoinAssociator_naturality k (𝟙 P) (𝟙 K)
    rw [show simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 K) = 𝟙 (simplicialJoin P K) from
      simplicialJoinBifunctor.map_id (P, K)] at h
    apply (cancel_mono (simplicialJoinAssociator T P K).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = (simplicialJoinAssociator U P K).inv ≫
      (simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ×ₘ 𝟙 K) ≫
        (simplicialJoinAssociator T P K).hom)
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply Under.UnderMorphism.ext
  change (simplicialJoinAssociator U P K).inv ≫
      ((adj.homEquiv (simplicialJoin U P) A).symm (i ≫ f.right)).right =
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin P K)) ≫
      (simplicialJoinAssociator T P K).inv ≫ g.right
  rw [adj.homEquiv_naturality_left_symm, ← Category.assoc, natural, Category.assoc]
  rfl

private def overConeHomEquiv (T : SSet.{u}) (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    (T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) ≃
      (T ⟶ leftJoinExtensions (overcategoryConeDiagram p c)) :=
  (((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv T
    (Under.mk (SSet.const c))).symm.trans (overConeUnderEquiv T p c)).trans
    ((simplicialJoinUnderRightAdjunction (simplicialJoin (Δ[0] : SSet.{u}) K)).homEquiv T
      (Under.mk (overcategoryConeDiagram p c)))

set_option backward.isDefEq.respectTransparency false in
private theorem overConeHomEquiv_naturality {T U : SSet.{u}}
    (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) (k : U ⟶ T)
    (f : T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) :
    overConeHomEquiv U p c (k ≫ f) = k ≫ overConeHomEquiv T p c f := by
  let P := (Δ[0] : SSet.{u})
  let adjP := simplicialJoinUnderRightAdjunction P
  let adjPK := simplicialJoinUnderRightAdjunction (simplicialJoin P K)
  let C := Under.mk (SSet.const c : P ⟶ leftJoinExtensions p)
  let Q := Under.mk (overcategoryConeDiagram p c)
  change (adjPK.homEquiv U Q) (overConeUnderEquiv U p c ((adjP.homEquiv U C).symm (k ≫ f))) =
    k ≫ (adjPK.homEquiv T Q) (overConeUnderEquiv T p c ((adjP.homEquiv T C).symm f))
  rw [adjP.homEquiv_naturality_left_symm, overConeUnderEquiv_naturality, adjPK.homEquiv_naturality_left]

/-- The overcategory of a specified cone vertex is isomorphic to the
simplicial set of extensions of the entire chosen cone. -/
def iteratedOvercategoryIso (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) ≅
      leftJoinExtensions (overcategoryConeDiagram p c) := by
  let A := leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
  let B := leftJoinExtensions (overcategoryConeDiagram p c)
  let e := overConeHomEquiv A p c
  let e' := overConeHomEquiv B p c
  let f := e (𝟙 A)
  let g := e'.symm (𝟙 B)
  have hg : e' g = 𝟙 B := e'.apply_symm_apply _
  refine { hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply e.injective
    exact (overConeHomEquiv_naturality p c f g).trans (by rw [hg, Category.comp_id])
  · exact ((overConeHomEquiv_naturality p c g (𝟙 A)).symm.trans (by
      rw [Category.comp_id]
      exact hg))


private theorem leftJoinExtensions_homEquiv_transport {T : SSet.{u}} {p q : K ⟶ X}
    (h : p = q) (f : (simplicialJoinUnderRight K).obj T ⟶ Under.mk p) :
    (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk p) f ≫
        eqToHom (congrArg leftJoinExtensions h) =
      (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk q)
        (Under.homMk f.right ((Under.w f).trans h)) := by
  subst q
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk p)
  let g : T ⟶ leftJoinExtensions p := e f
  change g ≫ 𝟙 (leftJoinExtensions p) = e (Under.homMk f.right (Under.w f))
  refine (Category.comp_id g).trans ?_
  apply congrArg e
  apply Under.UnderMorphism.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem overConeUnderEquiv_projection (T : SSet.{u}) (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌)
    (f : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (SSet.const c)) :
    (simplicialJoinUnderRightAdjunction (simplicialJoin (Δ[0] : SSet.{u}) K)).homEquiv T
      (Under.mk (overcategoryConeDiagram p c)) (overConeUnderEquiv T p c f) ≫
        leftJoinExtensionsRestrict (simplicialJoinInr Δ[0] K) (overcategoryConeDiagram p c) ≫
        eqToHom (congrArg leftJoinExtensions (simplicialJoinInr_overcategoryConeDiagram p c)) =
      simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ f.right := by
  let P := (Δ[0] : SSet.{u})
  let i := simplicialJoinInr P K
  let q := overcategoryConeDiagram p c
  let h : i ≫ q = p := simplicialJoinInr_overcategoryConeDiagram p c
  let adj := simplicialJoinUnderRightAdjunction K
  let fX := (adj.homEquiv (simplicialJoin T P) (Under.mk p)).symm f.right
  let a := restrictJoinUnderRight i q (overConeUnderEquiv T p c f)
  let a' : (simplicialJoinUnderRight K).obj T ⟶ Under.mk p :=
    Under.homMk a.right ((Under.w a).trans h)
  have e : a' = (simplicialJoinUnderRight K).map (simplicialJoinInl T P) ≫ fX := by
    apply Under.UnderMorphism.ext
    let r : simplicialJoin (simplicialJoin T P) K ⟶ X := fX.right
    change simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫ ((simplicialJoinAssociator T P K).inv ≫ r) =
      simplicialJoinBifunctor.map (simplicialJoinInl T P ×ₘ 𝟙 K) ≫ r
    rw [← simplicialJoinMapInl_comp_associator T P K, Category.assoc, ← Category.assoc
      (simplicialJoinAssociator T P K).hom, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc, leftJoinExtensionsRestrict_homEquiv,
    leftJoinExtensions_homEquiv_transport h]
  change (adj.homEquiv T (Under.mk p)) a' = _
  rw [e, adj.homEquiv_naturality_left]
  exact congrArg (simplicialJoinInl T P ≫ ·)
    ((adj.homEquiv (simplicialJoin T P) (Under.mk p)).apply_symm_apply f.right)

/-- The iterated projection to the original overcategory is restriction
of extensions along the inclusion of the original diagram in the cone. -/
theorem iteratedOvercategoryIso_hom_comp_restrict (p : K ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    (iteratedOvercategoryIso p c).hom ≫
      leftJoinExtensionsRestrict (simplicialJoinInr (Δ[0] : SSet.{u}) K) (overcategoryConeDiagram p c) ≫
      eqToHom (congrArg leftJoinExtensions (simplicialJoinInr_overcategoryConeDiagram p c)) =
      leftJoinExtensionsProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) := by
  let P := (Δ[0] : SSet.{u})
  let q : P ⟶ leftJoinExtensions p := SSet.const c
  let T := leftJoinExtensions q
  let equiv := (simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk q)
  let f := equiv.symm (𝟙 T)
  refine (overConeUnderEquiv_projection T p c f).trans ?_
  exact (simplicialJoinUnderRight_homEquiv_projection f).symm.trans
    ((congrArg (fun k ↦ k ≫ leftJoinExtensionsProjection q) (equiv.apply_symm_apply (𝟙 T))).trans
      (Category.id_comp _))

/-- Postcomposition acts on the underlying join map of the cone. -/
theorem overcategoryConeDiagram_postcomp {Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌) :
    overcategoryConeDiagram p c ≫ q =
      overcategoryConeDiagram (p ≫ q) ((leftJoinExtensionsPostcomp p q).app (op ⦋0⦌) c) := by
  rw [overcategoryConeDiagram_eq_right, overcategoryConeDiagram_eq_right]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem overConeUnderEquiv_postcomp {T Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌)
    (f : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (SSet.const c)) :
    let h := leftJoinExtensionsPostcomp p q
    let c' := h.app (op ⦋0⦌) c
    let f' : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (SSet.const c') :=
      Under.homMk (f.right ≫ h) (by
        rw [← Category.assoc, Under.w f]
        exact SSet.const_comp c h)
    (overConeUnderEquiv T (p ≫ q) c' f').right = (overConeUnderEquiv T p c f).right ≫ q := by
  dsimp only
  let P := (Δ[0] : SSet.{u})
  let h := leftJoinExtensionsPostcomp p q
  let adj := simplicialJoinUnderRightAdjunction K
  let e := adj.homEquiv (simplicialJoin T P) (Under.mk p)
  let e' := adj.homEquiv (simplicialJoin T P) (Under.mk (p ≫ q))
  let a := Under.homMk (U := Under.mk p) (V := Under.mk (p ≫ q)) q rfl
  let r := e.symm f.right
  have he : e' (r ≫ a) = f.right ≫ h := by
    rw [← leftJoinExtensionsPostcomp_homEquiv, e.apply_symm_apply]
  have hea : e'.symm (f.right ≫ h) = r ≫ a := e'.injective ((e'.apply_symm_apply _).trans he.symm)
  change (simplicialJoinAssociator T P K).inv ≫ (e'.symm (f.right ≫ h)).right =
    ((simplicialJoinAssociator T P K).inv ≫ r.right) ≫ q
  rw [hea, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem overConeHomEquiv_postcomp {T Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌)
    (f : T ⟶ leftJoinExtensions (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)) :
    let h := leftJoinExtensionsPostcomp p q
    let c' := h.app (op ⦋0⦌) c
    let v : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p := SSet.const c
    overConeHomEquiv T (p ≫ q) c'
      (f ≫ leftJoinExtensionsPostcomp v h ≫ eqToHom (congrArg leftJoinExtensions (SSet.const_comp c h))) =
      overConeHomEquiv T p c f ≫ leftJoinExtensionsPostcomp (overcategoryConeDiagram p c) q ≫
        eqToHom (congrArg leftJoinExtensions (overcategoryConeDiagram_postcomp p q c)) := by
  dsimp only
  let P := (Δ[0] : SSet.{u})
  let A := simplicialJoin P K
  let h := leftJoinExtensionsPostcomp p q
  let c' := h.app (op ⦋0⦌) c
  let v : P ⟶ leftJoinExtensions p := SSet.const c
  let v' : P ⟶ leftJoinExtensions (p ≫ q) := SSet.const c'
  let E := (simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk v)
  let E' := (simplicialJoinUnderRightAdjunction P).homEquiv T (Under.mk v')
  let D' := (simplicialJoinUnderRightAdjunction A).homEquiv T (Under.mk (overcategoryConeDiagram (p ≫ q) c'))
  let a := E.symm f
  have ha : E a = f := E.apply_symm_apply f
  have fv : f ≫ leftJoinExtensionsPostcomp v h ≫ eqToHom (congrArg leftJoinExtensions (SSet.const_comp c h)) =
      E' (Under.homMk (a.right ≫ h) (by
        rw [← Category.assoc, Under.w a]
        exact SSet.const_comp c h)) := by
    calc
      _ = (E a ≫ leftJoinExtensionsPostcomp v h) ≫ eqToHom
          (congrArg leftJoinExtensions (SSet.const_comp c h)) := by rw [ha, Category.assoc]
      _ = _ := by
        rw [leftJoinExtensionsPostcomp_homEquiv, leftJoinExtensions_homEquiv_transport (SSet.const_comp c h)]
        apply congrArg E'
        apply Under.UnderMorphism.ext
        rfl
  change D' (overConeUnderEquiv T (p ≫ q) c' (E'.symm _)) = _
  rw [fv, E'.symm_apply_apply]
  conv_rhs =>
    rw [← Category.assoc, show overConeHomEquiv T p c f =
      (simplicialJoinUnderRightAdjunction A).homEquiv T (Under.mk (overcategoryConeDiagram p c))
        (overConeUnderEquiv T p c a) from rfl,
      leftJoinExtensionsPostcomp_homEquiv, leftJoinExtensions_homEquiv_transport]
  apply congrArg D'
  apply Under.UnderMorphism.ext
  exact overConeUnderEquiv_postcomp p q c (E.symm f)

/-- The iterated overcategory isomorphism commutes with postcomposition of
both the original diagram and its cone vertex. -/
theorem iteratedOvercategoryIso_hom_postcomp {Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌) :
    let h := leftJoinExtensionsPostcomp p q
    let c' := h.app (op ⦋0⦌) c
    let v : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p := SSet.const c
    leftJoinExtensionsPostcomp v h ≫ eqToHom (congrArg leftJoinExtensions (SSet.const_comp c h)) ≫
      (iteratedOvercategoryIso (p ≫ q) c').hom =
    (iteratedOvercategoryIso p c).hom ≫ leftJoinExtensionsPostcomp (overcategoryConeDiagram p c) q ≫
      eqToHom (congrArg leftJoinExtensions (overcategoryConeDiagram_postcomp p q c)) := by
  dsimp only
  let h := leftJoinExtensionsPostcomp p q
  let c' := h.app (op ⦋0⦌) c
  let v : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p := SSet.const c
  let a := leftJoinExtensionsPostcomp v h ≫ eqToHom (congrArg leftJoinExtensions (SSet.const_comp c h))
  have eq := overConeHomEquiv_postcomp p q c (𝟙 (leftJoinExtensions v))
  dsimp only at eq
  rw [Category.id_comp] at eq
  change a ≫ overConeHomEquiv _ (p ≫ q) c' (𝟙 _) = _
  rw [← overConeHomEquiv_naturality, Category.comp_id]
  exact eq

end

end LeanFormalizations.Quasicategories
