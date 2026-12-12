module

public import LeanFormalizations.Quasicategories.MixedCategoryPushout
public import LeanFormalizations.Quasicategories.StraighteningTriangle
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Homs into a category attached along its initial object

In the [proof of HTT 2.2.4.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L844-L853),
the bottom map h collapses the interval attached at y. In each degree
the relevant pushout of categories attaches the interval by its initial
object. We compute Homs from the old category into the attached one by
gluing the arrows out of its initial object to identities on the base.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.Straightening

noncomputable section

namespace InitialPushout

variable {X A B P : Type u} [SmallCategory X] [SmallCategory A]
  [SmallCategory B] [SmallCategory P]

private def initialArrows (c : A ⥤ P) {a : A} (ha : Limits.IsInitial a) : A ⥤ Arrow P where
  obj t := Arrow.mk (c.map (ha.to t))
  map {s t} f := Arrow.homMk (𝟙 (c.obj a)) (c.map f) (by
    change 𝟙 _ ≫ c.map (ha.to t) = c.map (ha.to s) ≫ c.map f
    rw [Category.id_comp, ← c.map_comp, ha.hom_ext (ha.to t) (ha.to s ≫ f)])
  map_id _ := Arrow.hom_ext _ _ rfl (c.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm (c.map_comp _ _)

private def identities (j : B ⥤ P) : B ⥤ Arrow P where
  obj x := Arrow.mk (𝟙 (j.obj x))
  map f := Arrow.homMk (j.map f) (j.map f)
  map_id _ := Arrow.hom_ext _ _ (j.map_id _) (j.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _ (j.map_comp _ _) (j.map_comp _ _)

variable {i : X ⥤ A} {k : X ⥤ B} {c : A ⥤ P} {j : B ⥤ P} {q : P ⥤ B}
  (h : IsPushout i.toCatHom k.toCatHom c.toCatHom j.toCatHom)
  (hj : j ⋙ q = 𝟭 B) (p : X) (hc : c ⋙ q = (Functor.const A).obj (k.obj p))
  (ha : Limits.IsInitial (i.obj p))

include h in
private theorem glued : c.obj (i.obj p) = j.obj (k.obj p) :=
  Functor.congr_obj (show i ⋙ c = k ⋙ j from congrArg Cat.Hom.toFunctor h.w) p

include h hj hc ha in
private theorem exists_arrows [Subsingleton X] [∀ z : X, Subsingleton (z ⟶ z)] :
    ∃ u : P ⥤ Arrow P, u ⋙ Arrow.leftFunc = q ⋙ j ∧ u ⋙ Arrow.rightFunc = 𝟭 P ∧
      j ⋙ u = identities j := by
  have w : i ⋙ initialArrows c ha = k ⋙ identities j := by
    apply MixedCategoryPushout.point_ext p
    change Arrow.mk (c.map (ha.to (i.obj p))) = Arrow.mk (𝟙 (j.obj (k.obj p)))
    rw [ha.to_self, c.map_id, glued h p]
  let u := (h.desc (initialArrows c ha).toCatHom (identities j).toCatHom
    (Cat.ext w)).toFunctor
  have uc : c ⋙ u = initialArrows c ha :=
    congrArg Cat.Hom.toFunctor (h.inl_desc (initialArrows c ha).toCatHom
      (identities j).toCatHom (Cat.ext w))
  have uj : j ⋙ u = identities j :=
    congrArg Cat.Hom.toFunctor (h.inr_desc (initialArrows c ha).toCatHom
      (identities j).toCatHom (Cat.ext w))
  have ext {F G : P ⥤ P} (e : c ⋙ F = c ⋙ G) (d : j ⋙ F = j ⋙ G) : F = G :=
    congrArg Cat.Hom.toFunctor (h.hom_ext (k := F.toCatHom) (l := G.toCatHom)
      (Cat.ext e) (Cat.ext d))
  refine ⟨u, ext ?_ ?_, ext ?_ ?_, uj⟩
  · change (c ⋙ u) ⋙ Arrow.leftFunc = (c ⋙ q) ⋙ j
    rw [uc, hc]
    change (Functor.const A).obj (c.obj (i.obj p)) = (Functor.const A).obj (k.obj p) ⋙ j
    rw [glued h p]
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
    change 𝟙 _ = eqToHom _ ≫ j.map (𝟙 _) ≫ eqToHom _
    simp only [j.map_id, eqToHom_refl, Category.id_comp]
  · change (j ⋙ u) ⋙ Arrow.leftFunc = (j ⋙ q) ⋙ j
    rw [uj, hj]
    rfl
  · change (c ⋙ u) ⋙ Arrow.rightFunc = c
    rw [uc]
    rfl
  · change (j ⋙ u) ⋙ Arrow.rightFunc = j
    rw [uj]
    rfl

include h hj hc ha in
/-- Collapsing the attached category back to the gluing point induces a
bijection on Homs from the base to every object in the attached category. -/
theorem bijective [Subsingleton X] [∀ z : X, Subsingleton (z ⟶ z)] (x : B) (t : A) :
    Function.Bijective (q.map (X := j.obj x) (Y := c.obj t)) := by
  obtain ⟨u, left, right, base⟩ := exists_arrows h hj p hc ha
  constructor
  · intro f g e
    have hl : (u.map f).left = (u.map g).left :=
      (congrArg (fun F : P ⥤ P ↦ F.map f = F.map g) left).mpr (congrArg j.map e)
    have hepi : Epi (u.obj (j.obj x)).hom := by
      have hu : u.obj (j.obj x) = Arrow.mk (𝟙 (j.obj x)) := Functor.congr_obj base x
      rw [hu]
      exact (inferInstance : Epi (𝟙 (j.obj x)))
    have hr : (u.map f).right = (u.map g).right := by
      apply (cancel_epi (u.obj (j.obj x)).hom).mp
      rw [← Arrow.w, ← Arrow.w, hl]
    exact (congrArg (fun F : P ⥤ P ↦ F.map f = F.map g) right).mp hr
  · let a := c.map (ha.to t)
    have iso : IsIso (q.map a) :=
      (congrArg (fun F : A ⥤ B ↦ IsIso (F.map (ha.to t))) hc).mpr
        (inferInstance : IsIso (𝟙 (k.obj p)))
    have surj : Function.Surjective (q.map (X := j.obj x) (Y := c.obj (i.obj p))) := by
      rw [glued h p]
      have hs : Function.Surjective ((j ⋙ q).map (X := x) (Y := k.obj p)) := by
        rw [hj]
        exact fun f ↦ ⟨f, rfl⟩
      intro f
      obtain ⟨g, hg⟩ := hs f
      exact ⟨j.map g, hg⟩
    intro f
    obtain ⟨g, hg⟩ := surj (f ≫ inv (q.map a))
    exact ⟨g ≫ a, by rw [q.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end InitialPushout
variable {S : SSet.{u}} (F : SSet.{u} ⥤ Cat.{u,u}) (y : S _⦋0⦌)
  [PreservesColimit (span (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) (pointMap y)) F]
  [Subsingleton (F.obj Δ[0])] [∀ z : F.obj Δ[0], Subsingleton (z ⟶ z)]

/-- For a degree of realization preserving the point-cone square, the collapse
is bijective from each old object into every object of the attached interval.
The point must realize to a strict point and the interval must be attached
by an initial object. -/
theorem pointConeCollapse_bijective (p : F.obj Δ[0])
    (ha : Limits.IsInitial ((F.map (simplicialJoinInl Δ[0] Δ[0])).toFunctor.obj p))
    (x : F.obj S) (t : F.obj (simplicialJoin Δ[0] Δ[0])) :
    Function.Bijective ((F.map (pointConeCollapse y)).toFunctor.map
      (X := (F.map (base (pointMap y))).toFunctor.obj x)
      (Y := (F.map (cone (pointMap y))).toFunctor.obj t)) := by
  have h := (IsPushout.of_hasPushout (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
    (pointMap y)).map F
  refine InitialPushout.bijective (i := (F.map (simplicialJoinInl Δ[0] Δ[0])).toFunctor)
    (k := (F.map (pointMap y)).toFunctor) (c := (F.map (cone (pointMap y))).toFunctor)
    (j := (F.map (base (pointMap y))).toFunctor) (q := (F.map (pointConeCollapse y)).toFunctor)
    h ?_ p ?_ ha x t
  · exact congrArg Cat.Hom.toFunctor (show F.map (base (pointMap y)) ≫
        F.map (pointConeCollapse y) = 𝟙 _ by rw [← F.map_comp, base_pointConeCollapse, F.map_id])
  · let r := SSet.stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])
    have eq : F.map (cone (pointMap y)) ≫ F.map (pointConeCollapse y) =
        F.map r ≫ F.map (pointMap y) := by
      rw [← F.map_comp, cone_pointConeCollapse, ← F.map_comp, pointMap, SSet.comp_const]
    refine (congrArg Cat.Hom.toFunctor eq).trans ?_
    change (F.map r).toFunctor ⋙ (F.map (pointMap y)).toFunctor =
      (Functor.const _).obj ((F.map (pointMap y)).toFunctor.obj p)
    have hk : (F.map (pointMap y)).toFunctor =
        (Functor.const _).obj ((F.map (pointMap y)).toFunctor.obj p) :=
      MixedCategoryPushout.point_ext p rfl
    exact congrArg (fun G ↦ (F.map r).toFunctor ⋙ G) hk

end
end LeanFormalizations.Quasicategories.Straightening
