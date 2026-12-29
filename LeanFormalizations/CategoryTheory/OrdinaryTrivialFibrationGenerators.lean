module

public import LeanFormalizations.CategoryTheory.CatDiagramObjectLifting
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# The three ordinary trivial-fibration generators

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 3.3.10.
The three lifting tests recover object-surjectivity, fullness, and faithfulness.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace LeanFormalizations.OrdinaryTrivialFibrationGenerators

set_option backward.isDefEq.respectTransparency false

abbrev EmptyCat : Cat.{u, u} := Cat.of (AsSmall.{u} (Discrete Empty))
abbrev PointCat : Cat.{u, u} := Cat.of (AsSmall.{u} (Discrete Unit))
abbrev TwoObjects : Cat.{u, u} := Cat.of (AsSmall.{u} (Discrete (Fin 2)))
abbrev WalkingArrow : Cat.{u, u} := Cat.of (AsSmall.{u} (Fin 2))
abbrev ParallelArrows : Cat.{u, u} := Cat.of (AsSmall.{u} WalkingParallelPair)

private abbrev up {A : Type} [SmallCategory A] : A ⥤ AsSmall.{u} A := AsSmall.up

private abbrev down {A : Type} [SmallCategory A] : AsSmall.{u} A ⥤ A := AsSmall.down

private abbrev edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The empty category includes into the point. -/
@[expose] def addObject : EmptyCat.{u} ⟶ PointCat.{u} :=
  (AsSmall.down ⋙ Discrete.functor fun x : Empty => nomatch x).toCatHom

/-- An arrow is added between the two discrete objects. -/
@[expose] def addArrow : TwoObjects.{u} ⟶ WalkingArrow.{u} :=
  (AsSmall.down ⋙ Discrete.functor (AsSmall.up.obj : Fin 2 → _)).toCatHom

/-- Both parallel arrows are sent to the unique forward arrow. -/
@[expose] def identifyArrows : ParallelArrows.{u} ⟶ WalkingArrow.{u} :=
  (AsSmall.down ⋙ parallelPair (AsSmall.up.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    (AsSmall.up.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))).toCatHom

private theorem discrete_ext {I : Type} {C : Cat.{u, u}}
    {a b : Cat.of (AsSmall.{u} (Discrete I)) ⟶ C}
    (h : ∀ x, a.toFunctor.obj x = b.toFunctor.obj x) : a = b := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  have hxy : x = y :=
    congrArg (fun i => (⟨Discrete.mk i⟩ : AsSmall.{u} (Discrete I))) (Discrete.eq_of_hom f.down)
  subst y
  obtain rfl : f = 𝟙 x := by
    apply ULift.ext
    exact Subsingleton.elim (α := ULift.down x ⟶ ULift.down x) _ _
  simp

private theorem surjective_of_lift {C D : Cat.{u, u}} (p : C ⟶ D)
    [HasLiftingProperty addObject.{u} p] : Function.Surjective p.toFunctor.obj := by
  intro y
  let a : EmptyCat.{u} ⟶ C := (down ⋙ Discrete.functor fun z : Empty => nomatch z).toCatHom
  let b : PointCat.{u} ⟶ D := (down ⋙ Discrete.functor fun _ : Unit => y).toCatHom
  let sq : CommSq a addObject p b := ⟨discrete_ext (by rintro ⟨⟨z⟩⟩; cases z)⟩
  let pt : PointCat.{u} := ⟨Discrete.mk ()⟩
  exact ⟨sq.lift.toFunctor.obj pt, Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_right) pt⟩

private theorem homLift_of_comp_eq {C D E : Cat.{u, u}} (a : E ⟶ C) (b : E ⟶ D)
    (p : C ⟶ D) (h : a ≫ p = b) {x y : E} (f : x ⟶ y) :
    p.toFunctor.IsHomLift (b.toFunctor.map f) (a.toFunctor.map f) := by
  subst b
  exact IsHomLift.map _ _

private theorem full_of_lift {C D : Cat.{u, u}} (p : C ⟶ D)
    [HasLiftingProperty addArrow.{u} p] : p.toFunctor.Full where
  map_surjective {x y} f := by
    let a : TwoObjects.{u} ⟶ C :=
      (down ⋙ Discrete.functor fun i : Fin 2 => Fin.cases x (fun _ => y) i).toCatHom
    let b : WalkingArrow.{u} ⟶ D := (down ⋙ ComposableArrows.mk₁ f).toCatHom
    let sq : CommSq a addArrow p b := ⟨by
      apply discrete_ext
      rintro ⟨⟨i⟩⟩
      fin_cases i <;> rfl⟩
    let e := up.{u}.map edge
    have h0 : sq.lift.toFunctor.obj (up.{u}.obj (0 : Fin 2)) = x :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) ⟨Discrete.mk 0⟩
    have h1 : sq.lift.toFunctor.obj (up.{u}.obj (1 : Fin 2)) = y :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) ⟨Discrete.mk 1⟩
    have hl : p.toFunctor.IsHomLift f (sq.lift.toFunctor.map e) :=
      homLift_of_comp_eq sq.lift b p sq.fac_right e
    let g := eqToHom h0.symm ≫ sq.lift.toFunctor.map e ≫ eqToHom h1
    have hg : p.toFunctor.IsHomLift f g := by
      apply (IsHomLift.comp_eqToHom_lift_iff _ _ _ h0.symm).2
      exact (IsHomLift.eqToHom_comp_lift_iff _ _ _ h1).2 hl
    exact ⟨g, (IsHomLift.eq_of_isHomLift p.toFunctor f g).symm⟩

private theorem faithful_of_lift {C D : Cat.{u, u}} (p : C ⟶ D)
    [HasLiftingProperty identifyArrows.{u} p] : p.toFunctor.Faithful where
  map_injective {x y} f g h := by
    let a : ParallelArrows.{u} ⟶ C := (down ⋙ parallelPair f g).toCatHom
    let b : WalkingArrow.{u} ⟶ D := (down ⋙ ComposableArrows.mk₁ (p.toFunctor.map f)).toCatHom
    let sq : CommSq a identifyArrows p b := ⟨by
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (by rintro ⟨(_ | _)⟩ <;> rfl) ?_
      rintro ⟨s⟩ ⟨t⟩ ⟨k⟩
      cases k with
      | left =>
        change p.toFunctor.map f = 𝟙 _ ≫ p.toFunctor.map f ≫ 𝟙 _
        simp
      | right =>
        change p.toFunctor.map g = 𝟙 _ ≫ p.toFunctor.map f ≫ 𝟙 _
        simpa using h.symm
      | id s =>
        cases s
        · change p.toFunctor.map (𝟙 x) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          simp
        · change p.toFunctor.map (𝟙 y) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          simp⟩
    let left := (up.{u} (A := WalkingParallelPair)).map WalkingParallelPairHom.left
    let right := (up.{u} (A := WalkingParallelPair)).map WalkingParallelPairHom.right
    have hf := congrArg Cat.Hom.toFunctor sq.fac_left.symm
    change a.toFunctor.map left = a.toFunctor.map right
    rw [Functor.congr_hom hf left, Functor.congr_hom hf right]
    rfl

private theorem lift_of_injective_objects {A B C D : Cat.{u, u}} (i : A ⟶ B) (p : C ⟶ D)
    (hi : Function.Injective i.toFunctor.obj) (hp : CatDiagramObjectLifting.trivial p) :
    HasLiftingProperty i p := by
  classical
  let : p.toFunctor.Full := ⟨fun {x y} => (hp.2 x y).surjective⟩
  let : p.toFunctor.Faithful := ⟨fun {x y} => (hp.2 x y).injective⟩
  constructor
  intro a b sq
  let o (y : B) := if h : ∃ x, i.toFunctor.obj x = y then a.toFunctor.obj h.choose
    else (hp.1 (b.toFunctor.obj y)).choose
  have ho (y : B) : p.toFunctor.obj (o y) = b.toFunctor.obj y := by
    dsimp [o]
    split
    · rename_i h
      exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) h.choose).trans
        (congrArg b.toFunctor.obj h.choose_spec)
    · exact (hp.1 (b.toFunctor.obj y)).choose_spec
  have hleft (x : A) : o (i.toFunctor.obj x) = a.toFunctor.obj x := by
    have hx : ∃ z, i.toFunctor.obj z = i.toFunctor.obj x := ⟨x, rfl⟩
    simp only [o, dite_eq_left hx]
    exact congrArg a.toFunctor.obj (hi hx.choose_spec)
  let d := CatDiagramObjectLifting.component p b o ho
  have hr : d ≫ p = b := CatDiagramObjectLifting.component_right p b o ho
  refine CommSq.HasLift.mk' ⟨d, CatDiagramObjectLifting.ext_over p hleft ?_, hr⟩
  rw [Category.assoc, hr, sq.w]

private inductive Generator
  | object | arrow | parallel

private def domain : Generator → Cat.{u, u}
  | .object => EmptyCat
  | .arrow => TwoObjects
  | .parallel => ParallelArrows

private def codomain : Generator → Cat.{u, u}
  | .object => PointCat
  | .arrow => WalkingArrow
  | .parallel => WalkingArrow

private def generator : (j : Generator) → domain.{u} j ⟶ codomain.{u} j
  | .object => addObject
  | .arrow => addArrow
  | .parallel => identifyArrows

/-- The three printed generators for the ordinary trivial fibrations. -/
def generators : MorphismProperty Cat.{u, u} := ofHoms generator

instance : IsSmall.{0} generators.{u} := isSmall_ofHoms.{0} generator.{u}

/-- Right lifting against all three generators is equivalent to object-surjectivity
and bijectivity on each Hom. -/
theorem generators_rlp_eq : generators.{u}.rlp = CatDiagramObjectLifting.trivial := by
  apply le_antisymm
  · intro C D p hp
    let : HasLiftingProperty addObject p := hp _ ⟨Generator.object⟩
    let : HasLiftingProperty addArrow p := hp _ ⟨Generator.arrow⟩
    let : HasLiftingProperty identifyArrows p := hp _ ⟨Generator.parallel⟩
    let : p.toFunctor.Full := full_of_lift p
    let : p.toFunctor.Faithful := faithful_of_lift p
    exact ⟨surjective_of_lift p, (Functor.FullyFaithful.ofFullyFaithful p.toFunctor).map_bijective⟩
  · intro C D p hp A B i hi
    obtain ⟨j⟩ := hi
    cases j
    · exact lift_of_injective_objects addObject p (by rintro ⟨⟨x⟩⟩; cases x) hp
    · exact lift_of_injective_objects addArrow p (by rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ h; cases h; rfl) hp
    · exact lift_of_injective_objects identifyArrows p
        (by
          rintro ⟨x⟩ ⟨y⟩ h
          have h' := congrArg (fun z : WalkingArrow.{u} => (down.obj z : Fin 2)) h
          cases x <;> cases y
          · rfl
          · exact ((by decide : (0 : Fin 2) ≠ 1) h').elim
          · exact ((by decide : (1 : Fin 2) ≠ 0) h').elim
          · rfl) hp

end LeanFormalizations.OrdinaryTrivialFibrationGenerators
