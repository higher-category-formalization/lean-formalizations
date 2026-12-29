module

public import RiehlVerity.InfinityCosmos.InitialElementCriterion
public import RiehlVerity.InfinityCosmos.RepresentableAdjunction
public import RiehlVerity.InfinityCosmos.HomotopyCategoryAdjunction
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
# Initiality in the representable quasicategories

Riehl–Verity, *Elements*, [Remark 2.2.4][r] and [Exercise 2.2.i][e].
Take the point of Fun(X,A) with domain Fun(X,T), itself terminal.
For reflection, evaluate the universal property in QCat at the simplicial
unit. The closed unit isomorphism identifies the result with the cells
from the original constant diagram. No compatibility between probes is required.

[r]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=62
[e]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=63

Mathlib's [closed unit isomorphism][u] by Kim Morrison,
Bhavik Mehta, Daniel Carranza and Joël Riou is used under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).

[u]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L226-L234
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory Enriched MonoidalCategory MonoidalClosed

open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.RepresentableInitial

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : T ⟶ A)


include hT in
/-- Conical terminality identifies the domain of the represented point. -/
theorem terminal (X : C) : Nonempty (IsTerminal (functorQCat K X T)) := by
  let : HasConicalTerminal SSet.{v} C := K.terminal
  let ht : IsTerminal (sHom X T) := IsTerminal.isTerminalObj (eCoyoneda SSet.{v} X) T hT
  let t : IsTerminal (functorQCat K X T) := IsTerminal.ofUniqueHom
    (fun Q ↦ ObjectProperty.homMk (ht.from Q.obj))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (ht.hom_ext _ _))
  exact ⟨t⟩

/-- The representable takes the terminal object to a terminal quasicategory,
and postcomposition with the given point is initial there (Elements 2.2.4). -/
theorem forward (a : IsInitialElement hT (ofHom i)) (X : C) :
    ∃ t : IsTerminal (functorQCat K X T), IsInitialElement t (ofHom (postcomposeQCat K X i)) := by
  obtain ⟨t⟩ := terminal K hT X
  refine ⟨t, ?_⟩
  unfold IsInitialElement
  rw [t.hom_ext (t.from _) (postcomposeQCat K X (hT.from A))]
  exact a.map (fun b ↦ representableAdjunction K X b)

/-- The point selected by this functor is the actual constant at i. -/
theorem constant (X : C) :
    (postcomposeQCat K X i).hom.app (Opposite.op ⦋0⦌) (homEquiv' X T (hT.from X)) =
      homEquiv' X A (hT.from X ≫ i) := by
  exact congrArg SSet.HomotopyCategory.objEquiv (postcomposition_obj X i (ofHom (hT.from X)))

open SSet in
private def point : QCat.{v} :=
  ⟨𝟙_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩


/-- Applying the represented adjunction at the simplicial unit makes the
target hom-set a hom-set into a terminal quasicategory. -/
private theorem native_unique (Q R : SSet.QCat.{v}) (t : IsTerminal Q)
    (j : Q ⟶ R) (h : IsInitialElement t (ofHom j))
    (x : (sHom point Q).HomotopyCategory) (y : (sHom point R).HomotopyCategory) :
    Nonempty (Unique ((onHomotopyCategory point j).obj x ⟶ y)) := by
  obtain ⟨b⟩ := h
  let a := homotopyCategoryAdjunction quasicategoryInfinityCosmos point b
  suffices Nonempty (Unique (x ⟶ (onHomotopyCategory point (t.from R)).obj y)) by
    obtain ⟨u⟩ := this
    exact ⟨(a.homEquiv x y).unique⟩
  generalize (onHomotopyCategory point (t.from R)).obj y = z
  obtain ⟨f, rfl⟩ := (homFunctor_obj_bijective point Q).surjective x
  obtain ⟨g, rfl⟩ := (homFunctor_obj_bijective point Q).surjective z
  let := terminalTwoCellUnique quasicategoryInfinityCosmos t point f g
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful (homFunctor point Q)).homEquiv.symm.unique⟩

private def unitEquiv (X : SSet.{v}) :
    X.HomotopyCategory ≌ ((ihom (𝟙_ SSet.{v})).obj X).HomotopyCategory := by
  let e := SSet.hoFunctor.mapIso (unitNatIso.app X)
  exact CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
    (eqToIso (congrArg Cat.Hom.toFunctor e.hom_inv_id.symm))
    (eqToIso (congrArg Cat.Hom.toFunctor e.inv_hom_id))

private theorem naturality {Q R : SSet.QCat.{v}} (j : Q ⟶ R)
    (x : Q.obj.HomotopyCategory) :
    (unitEquiv R.obj).functor.obj ((SSet.mapHomotopyCategory j.hom).obj x) =
      (onHomotopyCategory point j).obj ((unitEquiv Q.obj).functor.obj x) := by
  let e : 𝟭 SSet.{v} ≅ ihom (𝟙_ SSet.{v}) := unitNatIso
  exact congrArg (fun g ↦ (SSet.mapHomotopyCategory g).obj x) (e.hom.naturality j.hom)


/-- A single represented initial point gives uniqueness at that probe.
Evaluate in QCat at the unit, then remove the internal hom out of the unit. -/
theorem unique (X : C) (t : IsTerminal (functorQCat K X T))
    (h : IsInitialElement t (ofHom (postcomposeQCat K X i))) (f : of X ⟶ of A) :
    Nonempty (Unique (ofHom (hT.from X) ≫ ofHom i ⟶ f)) := by
  let H := homFunctor X A ⋙ (unitEquiv (sHom X A)).functor
  suffices Nonempty (Unique (H.obj (ofHom (hT.from X) ≫ ofHom i) ⟶ H.obj f)) by
    obtain ⟨u⟩ := this
    exact ⟨(Functor.FullyFaithful.ofFullyFaithful H).homEquiv.unique⟩
  dsimp only [H, Functor.comp_obj]
  rw [← postcomposition_obj X i (ofHom (hT.from X))]
  let x := (homFunctor X T).obj (ofHom (hT.from X))
  let j := postcomposeQCat K X i
  change Nonempty (Unique ((unitEquiv (sHom X A)).functor.obj
    ((SSet.mapHomotopyCategory j.hom).obj x) ⟶ H.obj f))
  erw [naturality j x]
  exact native_unique _ _ t j h _ _

/-- Elements 2.2.4 and 2.2.i. The reverse implication uses 2.2.5
after obtaining uniqueness for every generalized element. -/
theorem iff_representably :
    IsInitialElement hT (ofHom i) ↔
      ∀ X : C, ∃ t : IsTerminal (functorQCat K X T),
        IsInitialElement t (ofHom (postcomposeQCat K X i)) := by
  refine ⟨forward K hT i, fun h ↦ (isInitialElement_iff K hT (ofHom i)).mpr ?_⟩
  intro X f
  obtain ⟨t, ht⟩ := h X
  exact unique K hT i X t ht f

end

end LeanFormalizations.InfinityCosmos.RepresentableInitial
