module

public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.OvercategoryRestriction
public import LeanFormalizations.Quasicategories.UndercategoryRestriction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Opposite duality for simplicial slices

Taking opposites exchanges the overcategory and undercategory of a
diagram with the corresponding slice of the opposite diagram. The
comparisons intertwine the actual projections.
-/

public section

open CategoryTheory MorphismProperty Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

local notation "O" => SSet.opFunctor
local notation "std" => SSet.stdSimplex

/-- The opposite simplex isomorphisms intertwine standard simplex maps with their reversals. -/
theorem stdSimplex_opIso_inv_naturality {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.stdSimplex.{u}).map f ≫ (SSet.stdSimplex.opIso e).inv =
      (SSet.stdSimplex.opIso d).inv ≫ (O).map ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f)) := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  apply SSet.hom_ext
  rintro ⟨n⟩
  obtain ⟨n⟩ := n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.stdSimplex.opIso_inv_app_hom_apply,
    SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply, SSet.opFunctor_map, Equiv.apply_symm_apply]
  change (f.toOrderHom (x i.rev)).rev =
    (SimplexCategory.rev.map f).toOrderHom ((x i.rev).rev)
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

private def oppositeJoinSimplexIso (K : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin ((SSet.stdSimplex.{u}).obj d) K).op ≅ simplicialJoin K.op ((SSet.stdSimplex.{u}).obj d) :=
  simplicialJoinOpIso ((SSet.stdSimplex.{u}).obj d) K ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (SSet.stdSimplex.opIso d))

private theorem oppositeJoinSimplexIso_fixed (K : SSet.{u}) (d : SimplexCategory) :
    (O).map (simplicialJoinInr ((SSet.stdSimplex.{u}).obj d) K) ≫ (oppositeJoinSimplexIso K d).hom =
      simplicialJoinInl K.op ((SSet.stdSimplex.{u}).obj d) := by
  simp only [oppositeJoinSimplexIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [simplicialJoinOpIso_inr]
  change simplicialJoinInl K.op ((SSet.stdSimplex.{u}).obj d).op ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso d).hom) = _
  rw [simplicialJoinInl_naturality, Category.id_comp]

private theorem oppositeJoinSimplexIso_free (K : SSet.{u}) (d : SimplexCategory) :
    (O).map (simplicialJoinInl ((SSet.stdSimplex.{u}).obj d) K) ≫ (oppositeJoinSimplexIso K d).hom =
      (SSet.stdSimplex.opIso d).hom ≫ simplicialJoinInr K.op ((SSet.stdSimplex.{u}).obj d) := by
  simp only [oppositeJoinSimplexIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [simplicialJoinOpIso_inl]
  exact simplicialJoinInr_naturality (𝟙 K.op) (SSet.stdSimplex.opIso d).hom

private def opFullyFaithful : (O).FullyFaithful :=
  SSet.opEquivalence.fullyFaithfulFunctor

private def oppositeJoinSimplexHomEquiv (K X : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin ((SSet.stdSimplex.{u}).obj d) K ⟶ X) ≃ (simplicialJoin K.op ((SSet.stdSimplex.{u}).obj d) ⟶ X.op) :=
  (opFullyFaithful.homEquiv).trans ((oppositeJoinSimplexIso K d).homCongr (Iso.refl X.op))

private theorem oppositeJoinSimplexHomEquiv_apply (K X : SSet.{u}) (d : SimplexCategory)
    (f : simplicialJoin ((SSet.stdSimplex.{u}).obj d) K ⟶ X) :
    oppositeJoinSimplexHomEquiv K X d f = (oppositeJoinSimplexIso K d).inv ≫ (O).map f := by
  simp [oppositeJoinSimplexHomEquiv]

private def overcategoryOpSimplexEquiv {K X : SSet.{u}} (p : K ⟶ X) (d : SimplexCategory) :
    (leftJoinExtensions p).op.obj (op d) ≃ (joinExtensions ((O).map p)).obj (op d) :=
  SSet.opObjEquiv.trans ((leftJoinExtensionsSimplexEquiv p d).trans
    ((Equiv.subtypeEquiv (oppositeJoinSimplexHomEquiv K X d) (by
      intro f
      rw [oppositeJoinSimplexHomEquiv_apply, ← Category.assoc, ← oppositeJoinSimplexIso_fixed]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
      exact ⟨congrArg (O).map, fun h ↦ opFullyFaithful.map_injective h⟩)).trans
      (joinExtensionsSimplexEquiv ((O).map p) d).symm))

private theorem join_map_right_comp {K A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ f) ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ g) =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ (f ≫ g)) := by
  rw [← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext (Category.id_comp _) rfl)

private theorem oppositeJoinSimplexIso_inv_naturality (K : SSet.{u}) {d e : SimplexCategory}
    (f : d ⟶ e) :
    simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.{u}).map f) ≫ (oppositeJoinSimplexIso K e).inv =
      (oppositeJoinSimplexIso K d).inv ≫
        (O).map (simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f) ×ₘ 𝟙 K)) := by
  let a := simplicialJoinOpIso ((SSet.stdSimplex.{u}).obj d) K
  let b := simplicialJoinOpIso ((SSet.stdSimplex.{u}).obj e) K
  let m := (O).map (simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f) ×ₘ 𝟙 K))
  let n := simplicialJoinBifunctor.map
    (𝟙 K.op ×ₘ (O).map ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f)))
  have hn : m ≫ b.hom = a.hom ≫ n := by
    have h := simplicialJoinOpIso_naturality ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f)) (𝟙 K)
    have hid : (O).map (𝟙 K) = 𝟙 K.op := (O).map_id _
    rw [hid] at h
    exact h
  have h : n ≫ b.inv = a.inv ≫ m := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.{u}).map f) ≫
      (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso e).inv) ≫ b.inv) =
    (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso d).inv) ≫ a.inv) ≫ m
  rw [← Category.assoc, join_map_right_comp, stdSimplex_opIso_inv_naturality,
    ← join_map_right_comp, Category.assoc]
  change simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.opIso d).inv) ≫ (n ≫ b.inv) = _
  rw [h, ← Category.assoc]

/-- The opposite of the simplicial overcategory is the undercategory of
the opposite diagram. -/
def leftJoinExtensionsOpIso {K X : SSet.{u}} (p : K ⟶ X) :
    (leftJoinExtensions p).op ≅ joinExtensions ((O).map p) :=
  NatIso.ofComponents (fun d ↦ (overcategoryOpSimplexEquiv p d.unop).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro s
    apply Under.UnderMorphism.ext
    let t : simplicialJoin ((SSet.stdSimplex.{u}).obj d.unop) K ⟶ X := (SSet.opObjEquiv s).right
    change (oppositeJoinSimplexIso K e.unop).inv ≫
        (O).map (simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map
          (SimplexCategory.rev.map f.unop) ×ₘ 𝟙 K) ≫ t) =
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (SSet.stdSimplex.{u}).map f.unop) ≫
        ((oppositeJoinSimplexIso K d.unop).inv ≫ (O).map t)
    rw [(O).map_comp, ← Category.assoc, ← Category.assoc, oppositeJoinSimplexIso_inv_naturality])

private theorem oppositeJoinSimplexIso_inv_free (K : SSet.{u}) (d : SimplexCategory) :
    simplicialJoinInr K.op ((SSet.stdSimplex.{u}).obj d) ≫ (oppositeJoinSimplexIso K d).inv =
      (SSet.stdSimplex.opIso d).inv ≫ (O).map (simplicialJoinInl ((SSet.stdSimplex.{u}).obj d) K) := by
  apply (cancel_mono (oppositeJoinSimplexIso K d).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    oppositeJoinSimplexIso_free, Iso.inv_hom_id_assoc]

/-- A simplex map becomes the opposite simplex under the standard simplex isomorphism. -/
theorem yonedaEquiv_map_op {X : SSet.{u}} {d : SimplexCategory}
    (f : (SSet.stdSimplex.{u}).obj d ⟶ X) :
    SSet.yonedaEquiv ((SSet.stdSimplex.opIso d).inv ≫ (O).map f) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  change SSet.opObjEquiv
      (((SSet.stdSimplex.opIso d).inv ≫ (O).map f).app (op d)
        (SSet.stdSimplex.objEquiv.symm (𝟙 d))) =
    f.app (op d) (SSet.stdSimplex.objEquiv.symm (𝟙 d))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map, Equiv.apply_symm_apply]
  congr 1
  obtain ⟨d⟩ := d
  apply SSet.stdSimplex.ext
  intro i
  rw [SSet.stdSimplex.opIso_inv_app_hom_apply, SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev i

/-- Opposite duality identifies the actual overcategory and undercategory projections. -/
theorem leftJoinExtensionsOpIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (leftJoinExtensionsOpIso p).hom ≫ joinExtensionsProjection ((O).map p) =
      (O).map (leftJoinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let a : simplicialJoin ((SSet.stdSimplex.{u}).obj d.unop) K ⟶ X := (SSet.opObjEquiv s).right
  change SSet.yonedaEquiv (simplicialJoinInr K.op ((SSet.stdSimplex.{u}).obj d.unop) ≫
      ((oppositeJoinSimplexIso K d.unop).inv ≫ (O).map a)) =
    SSet.opObjEquiv.symm (SSet.yonedaEquiv (simplicialJoinInl ((SSet.stdSimplex.{u}).obj d.unop) K ≫ a))
  rw [← Category.assoc, oppositeJoinSimplexIso_inv_free, Category.assoc, ← Functor.map_comp]
  exact yonedaEquiv_map_op _

/-- The opposite of a join with a standard simplex on the right. -/
def oppositeUnderJoinSimplexIso (K : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin K ((SSet.stdSimplex.{u}).obj d)).op ≅ simplicialJoin ((SSet.stdSimplex.{u}).obj d) K.op :=
  simplicialJoinOpIso K ((SSet.stdSimplex.{u}).obj d) ≪≫
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.opIso d).prod (Iso.refl K.op))

/-- Under the opposite join comparison the fixed factor becomes the right inclusion. -/
theorem oppositeUnderJoinSimplexIso_fixed (K : SSet.{u}) (d : SimplexCategory) :
    (O).map (simplicialJoinInl K ((SSet.stdSimplex.{u}).obj d)) ≫ (oppositeUnderJoinSimplexIso K d).hom =
      simplicialJoinInr ((SSet.stdSimplex.{u}).obj d) K.op := by
  simp only [oppositeUnderJoinSimplexIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [simplicialJoinOpIso_inl]
  change simplicialJoinInr ((SSet.stdSimplex.{u}).obj d).op K.op ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso d).hom ×ₘ 𝟙 K.op) = _
  rw [simplicialJoinInr_naturality, Category.id_comp]

/-- The free simplex becomes the left inclusion after identifying the opposite simplex. -/
theorem oppositeUnderJoinSimplexIso_free (K : SSet.{u}) (d : SimplexCategory) :
    (O).map (simplicialJoinInr K ((SSet.stdSimplex.{u}).obj d)) ≫ (oppositeUnderJoinSimplexIso K d).hom =
      (SSet.stdSimplex.opIso d).hom ≫ simplicialJoinInl ((SSet.stdSimplex.{u}).obj d) K.op := by
  simp only [oppositeUnderJoinSimplexIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [simplicialJoinOpIso_inr]
  exact simplicialJoinInl_naturality (SSet.stdSimplex.opIso d).hom (𝟙 K.op)

private def oppositeUnderJoinSimplexHomEquiv (K X : SSet.{u}) (d : SimplexCategory) :
    (simplicialJoin K ((SSet.stdSimplex.{u}).obj d) ⟶ X) ≃ (simplicialJoin ((SSet.stdSimplex.{u}).obj d) K.op ⟶ X.op) :=
  (opFullyFaithful.homEquiv).trans ((oppositeUnderJoinSimplexIso K d).homCongr (Iso.refl X.op))

private theorem oppositeUnderJoinSimplexHomEquiv_apply (K X : SSet.{u}) (d : SimplexCategory)
    (f : simplicialJoin K ((SSet.stdSimplex.{u}).obj d) ⟶ X) :
    oppositeUnderJoinSimplexHomEquiv K X d f = (oppositeUnderJoinSimplexIso K d).inv ≫ (O).map f := by
  simp [oppositeUnderJoinSimplexHomEquiv]

private def undercategoryOpSimplexEquiv {K X : SSet.{u}} (p : K ⟶ X) (d : SimplexCategory) :
    (joinExtensions p).op.obj (op d) ≃ (leftJoinExtensions ((O).map p)).obj (op d) :=
  SSet.opObjEquiv.trans ((joinExtensionsSimplexEquiv p d).trans
    ((Equiv.subtypeEquiv (oppositeUnderJoinSimplexHomEquiv K X d) (by
      intro f
      rw [oppositeUnderJoinSimplexHomEquiv_apply, ← Category.assoc, ← oppositeUnderJoinSimplexIso_fixed]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
      exact ⟨congrArg (O).map, fun h ↦ opFullyFaithful.map_injective h⟩)).trans
      (leftJoinExtensionsSimplexEquiv ((O).map p) d).symm))

private theorem join_map_left_comp {K A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 K) =
      simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 K) := by
  rw [← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext rfl (Category.id_comp _))

private theorem oppositeUnderJoinSimplexIso_inv_naturality (K : SSet.{u}) {d e : SimplexCategory}
    (f : d ⟶ e) :
    simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map f ×ₘ 𝟙 K.op) ≫ (oppositeUnderJoinSimplexIso K e).inv =
      (oppositeUnderJoinSimplexIso K d).inv ≫
        (O).map (simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f))) := by
  let a := simplicialJoinOpIso K ((SSet.stdSimplex.{u}).obj d)
  let b := simplicialJoinOpIso K ((SSet.stdSimplex.{u}).obj e)
  let m := (O).map (simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f)))
  let n := simplicialJoinBifunctor.map
    ((O).map ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f)) ×ₘ 𝟙 K.op)
  have hn : m ≫ b.hom = a.hom ≫ n := by
    have h := simplicialJoinOpIso_naturality (𝟙 K) ((SSet.stdSimplex.{u}).map (SimplexCategory.rev.map f))
    have hid : (O).map (𝟙 K) = 𝟙 K.op := (O).map_id _
    rw [hid] at h
    exact h
  have h : n ≫ b.inv = a.inv ≫ m := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map f ×ₘ 𝟙 K.op) ≫
      (simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso e).inv ×ₘ 𝟙 K.op) ≫ b.inv) =
    (simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso d).inv ×ₘ 𝟙 K.op) ≫ a.inv) ≫ m
  rw [← Category.assoc, join_map_left_comp, stdSimplex_opIso_inv_naturality,
    ← join_map_left_comp, Category.assoc]
  change simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso d).inv ×ₘ 𝟙 K.op) ≫ (n ≫ b.inv) = _
  rw [h, ← Category.assoc]

/-- The opposite of the simplicial undercategory is the overcategory of
the opposite diagram. -/
def joinExtensionsOpIso {K X : SSet.{u}} (p : K ⟶ X) :
    (joinExtensions p).op ≅ leftJoinExtensions ((O).map p) :=
  NatIso.ofComponents (fun d ↦ (undercategoryOpSimplexEquiv p d.unop).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro s
    apply Under.UnderMorphism.ext
    let t : simplicialJoin K ((SSet.stdSimplex.{u}).obj d.unop) ⟶ X := (SSet.opObjEquiv s).right
    change (oppositeUnderJoinSimplexIso K e.unop).inv ≫
        (O).map (simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.stdSimplex.{u}).map
          (SimplexCategory.rev.map f.unop)) ≫ t) =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.{u}).map f.unop ×ₘ 𝟙 K.op) ≫
        ((oppositeUnderJoinSimplexIso K d.unop).inv ≫ (O).map t)
    rw [(O).map_comp, ← Category.assoc, ← Category.assoc, oppositeUnderJoinSimplexIso_inv_naturality])

/-- The actual slice isomorphism acts on a simplex by taking the opposite
join extension and identifying the two join shapes. -/
theorem joinExtensionsOpIso_hom_app_right {K X : SSet.{u}} (p : K ⟶ X)
    (d : SimplexCategoryᵒᵖ) (s : (joinExtensions p).op.obj d) :
    ((joinExtensionsOpIso p).hom.app d s).right =
      (oppositeUnderJoinSimplexIso K d.unop).inv ≫ (O).map (SSet.opObjEquiv s).right := by
  unfold joinExtensionsOpIso undercategoryOpSimplexEquiv
  exact oppositeUnderJoinSimplexHomEquiv_apply K X d.unop (SSet.opObjEquiv s).right

private theorem oppositeUnderJoinSimplexIso_inv_free (K : SSet.{u}) (d : SimplexCategory) :
    simplicialJoinInl ((SSet.stdSimplex.{u}).obj d) K.op ≫ (oppositeUnderJoinSimplexIso K d).inv =
      (SSet.stdSimplex.opIso d).inv ≫ (O).map (simplicialJoinInr K ((SSet.stdSimplex.{u}).obj d)) := by
  apply (cancel_mono (oppositeUnderJoinSimplexIso K d).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]

/-- The opposite of the actual undercategory projection is the overcategory projection
under the slice isomorphism. -/
theorem joinExtensionsOpIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (joinExtensionsOpIso p).hom ≫ leftJoinExtensionsProjection ((O).map p) =
      (O).map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let a : simplicialJoin K ((SSet.stdSimplex.{u}).obj d.unop) ⟶ X := (SSet.opObjEquiv s).right
  change SSet.yonedaEquiv (simplicialJoinInl ((SSet.stdSimplex.{u}).obj d.unop) K.op ≫
      ((oppositeUnderJoinSimplexIso K d.unop).inv ≫ (O).map a)) =
    SSet.opObjEquiv.symm (SSet.yonedaEquiv (simplicialJoinInr K ((SSet.stdSimplex.{u}).obj d.unop) ≫ a))
  rw [← Category.assoc, oppositeUnderJoinSimplexIso_inv_free, Category.assoc, ← Functor.map_comp]
  exact yonedaEquiv_map_op _

private theorem oppositeUnderJoinSimplexIso_inv_diagram_naturality {K L : SSet.{u}} (k : K ⟶ L)
    (d : SimplexCategory) :
    simplicialJoinBifunctor.map (𝟙 ((SSet.stdSimplex.{u}).obj d) ×ₘ (O).map k) ≫
        (oppositeUnderJoinSimplexIso L d).inv =
      (oppositeUnderJoinSimplexIso K d).inv ≫
        (O).map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 ((SSet.stdSimplex.{u}).obj d))) := by
  let T := (SSet.stdSimplex.{u}).obj d
  let a := simplicialJoinOpIso K T
  let b := simplicialJoinOpIso L T
  let m := (O).map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 T))
  let n := simplicialJoinBifunctor.map (𝟙 T.op ×ₘ (O).map k)
  have hn : m ≫ b.hom = a.hom ≫ n := by
    have h := simplicialJoinOpIso_naturality k (𝟙 T)
    rw [(O).map_id] at h
    exact h
  have h : n ≫ b.inv = a.inv ≫ m := by
    apply (cancel_mono b.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let i := (SSet.stdSimplex.opIso d).inv
  have hi : simplicialJoinBifunctor.map (𝟙 T ×ₘ (O).map k) ≫
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 L.op) =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 K.op) ≫ n := by
    change _ = simplicialJoinBifunctor.map (i ×ₘ 𝟙 K.op) ≫
      simplicialJoinBifunctor.map (𝟙 T.op ×ₘ (O).map k)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ (O).map k) ≫
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 L.op) ≫ b.inv) =
    (simplicialJoinBifunctor.map (i ×ₘ 𝟙 K.op) ≫ a.inv) ≫ m
  rw [← Category.assoc, hi, Category.assoc, h, Category.assoc]

/-- Opposite slice duality intertwines restriction along the actual diagram map.
See HTT Proposition 1.2.9.2 and Remark 1.2.9.5. -/
theorem joinExtensionsOpIso_restrict {K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) :
    (O).map (joinExtensionsRestrict k p) ≫ (joinExtensionsOpIso (k ≫ p)).hom =
      (joinExtensionsOpIso p).hom ≫ leftJoinExtensionsRestrict ((O).map k) ((O).map p) ≫
        eqToHom (congrArg leftJoinExtensions ((O).map_comp k p).symm) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  let t : simplicialJoin L ((SSet.stdSimplex.{u}).obj d.unop) ⟶ X := (SSet.opObjEquiv s).right
  change (oppositeUnderJoinSimplexIso K d.unop).inv ≫
      (O).map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ t) =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (O).map k) ≫
      ((oppositeUnderJoinSimplexIso L d.unop).inv ≫ (O).map t)
  rw [(O).map_comp, ← Category.assoc, ← Category.assoc, oppositeUnderJoinSimplexIso_inv_diagram_naturality]

/-- Lifts against all monomorphisms in the opposite overcategory give the
corresponding lifts for restriction in the actual undercategory. -/
theorem rlp_monomorphisms_joinExtensionsRestrict_of_op {K L X : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X)
    (h : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict ((O).map k) ((O).map p))) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRestrict k p) := by
  let e : Arrow.mk ((O).map (joinExtensionsRestrict k p)) ≅
      Arrow.mk (leftJoinExtensionsRestrict ((O).map k) ((O).map p)) :=
    Arrow.isoMk (joinExtensionsOpIso p)
      ((joinExtensionsOpIso (k ≫ p)) ≪≫ eqToIso (congrArg leftJoinExtensions ((O).map_comp k p))) (by
        change (joinExtensionsOpIso p).hom ≫ leftJoinExtensionsRestrict ((O).map k) ((O).map p) =
          (O).map (joinExtensionsRestrict k p) ≫ ((joinExtensionsOpIso (k ≫ p)).hom ≫
            eqToHom (congrArg leftJoinExtensions ((O).map_comp k p)))
        rw [← Category.assoc, joinExtensionsOpIso_restrict]
        simp)
  intro A B i hi
  let : Mono i := hi
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hi' : Mono ((O).map i) := inferInstance
  exact (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i _).1
    ((HasLiftingProperty.iff_of_arrow_iso_right ((O).map i) e).2 (h _ hi'))

end

end LeanFormalizations.Quasicategories
