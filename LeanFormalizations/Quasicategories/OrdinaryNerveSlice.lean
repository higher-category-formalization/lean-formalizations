module

public import LeanFormalizations.Quasicategories.JoinExtensions
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

import LeanFormalizations.Quasicategories.JoinWithTerminal
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The ordinary nerve of a point slice

Cisinski, *Higher Categories and Homotopical Algebra*, 3.4.14, printed p. 102
(30 July 2026), and HTT Remark 1.2.9.6. The ordinary slice over an object
models the actual simplicial slice of the nerve at that vertex.

A simplex of the latter is an extension over the right vertex of a join.
The standard join comparison reads it as a chain with prescribed last
object. Removing that object while retaining the maps to it gives the
corresponding chain in the ordinary slice.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v w h

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory JoinWithTerminal

noncomputable section

section TerminalDiagrams

variable {J : Type w} [Category.{h} J]
variable {C : Type u} [Category.{v} C] {X : C}

private def extendOver (F : J ⥤ Over X) : FixedStar J X :=
  ⟨WithTerminal.lift (F ⋙ Over.forget X) (fun j ↦ (F.obj j).hom)
    (fun _ _ f ↦ Over.w (F.map f)), rfl⟩

private def restrictOver (F : FixedStar J X) : J ⥤ Over X :=
  (WithTerminal.incl ⋙ F.val).toOver X
    (fun j ↦ F.val.map (WithTerminal.homFrom j) ≫ eqToHom F.property)
    (by
      intro i j f
      change F.val.map (WithTerminal.incl.map f) ≫
          F.val.map (WithTerminal.homFrom j) ≫ eqToHom F.property =
        F.val.map (WithTerminal.homFrom i) ≫ eqToHom F.property
      rw [← Category.assoc, ← Functor.map_comp]
      exact congrArg (fun k ↦ F.val.map k ≫ eqToHom F.property) (Subsingleton.elim _ _))

private theorem restrictOver_extendOver (F : J ⥤ Over X) :
    restrictOver (extendOver F) = F := by
  have obj (j : J) : (restrictOver (extendOver F)).obj j = F.obj j := by
    change Over.mk ((F.obj j).hom ≫ eqToHom rfl) = F.obj j
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  refine CategoryTheory.Functor.ext obj ?_
  intro i j f
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.eqToHom_left]
  change (F.map f).left =
    eqToHom (rfl : (F.obj i).left = _) ≫ (F.map f).left ≫
      eqToHom (rfl : (F.obj j).left = _)
  simp

private theorem extendOver_restrictOver (F : FixedStar J X) :
    extendOver (restrictOver F) = F := by
  rcases F with ⟨F, hF⟩
  subst X
  apply Subtype.ext
  refine CategoryTheory.Functor.ext (by rintro (_ | _) <;> rfl) ?_
  rintro (i | _) (j | _) f
  · change F.map f =
      eqToHom (rfl : F.obj (WithTerminal.of i) = _) ≫ F.map f ≫
        eqToHom (rfl : F.obj (WithTerminal.of j) = _)
    simp
  · rw [show f = WithTerminal.homFrom i from Subsingleton.elim _ _]
    change F.map (WithTerminal.homFrom i) ≫ eqToHom (rfl : F.obj WithTerminal.star = _) =
      eqToHom (rfl : F.obj (WithTerminal.of i) = _) ≫ F.map (WithTerminal.homFrom i) ≫
        eqToHom (rfl : F.obj WithTerminal.star = _)
    simp
  · exact (WithTerminal.false_of_from_star f).elim
  · rw [show f = 𝟙 _ from Subsingleton.elim _ _]
    simp

private def terminalDiagramOverEquiv (J : Type w) [Category.{h} J] (X : C) :
    FixedStar J X ≃ (J ⥤ Over X) where
  toFun := restrictOver
  invFun := extendOver
  left_inv := extendOver_restrictOver
  right_inv := restrictOver_extendOver

private theorem terminalDiagramOverEquiv_naturality {I : Type*} [Category* I]
    (f : I ⥤ J) (F : FixedStar J X) :
    terminalDiagramOverEquiv I X ⟨WithTerminal.map f ⋙ F.val, F.property⟩ =
      f ⋙ terminalDiagramOverEquiv J X F := by
  rfl

end TerminalDiagrams

local instance withTerminalOrdinalThin (n : ℕ) :
    Quiver.IsThin (WithTerminal (Fin n)) := by
  rintro (x | _) (y | _)
  · change Subsingleton (x ⟶ y)
    infer_instance
  · change Subsingleton PUnit
    infer_instance
  · change Subsingleton PEmpty
    infer_instance
  · change Subsingleton PUnit
    infer_instance

private abbrev addLast (n : ℕ) : WithTerminal (Fin (n + 1)) ⥤ Fin (n + 2) :=
  WithTerminal.lift (Fin.castSuccFunctor _) (fun i ↦ homOfLE (Fin.le_last i.castSucc))
    (by intros; exact Subsingleton.elim _ _)

private def separateLast (n : ℕ) : Fin (n + 2) ⥤ WithTerminal (Fin (n + 1)) where
  obj := Fin.lastCases WithTerminal.star WithTerminal.of
  map {i j} f := by
    revert f
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        intro _
        simpa only [Fin.lastCases_last] using
          (𝟙 (WithTerminal.star : WithTerminal (Fin (n + 1))))
      | cast j =>
        intro f
        exact ((not_le_of_gt (Fin.castSucc_lt_last j)) (leOfHom f)).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        intro _
        rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact WithTerminal.homFrom i
      | cast j =>
        intro f
        have h : i ≤ j := by simpa using leOfHom f
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact WithTerminal.incl.map (homOfLE h)

private theorem addLast_separateLast (n : ℕ) :
    addLast n ⋙ separateLast n = 𝟭 (WithTerminal (Fin (n + 1))) := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  rintro (i | _)
  · change Fin.lastCases WithTerminal.star WithTerminal.of i.castSucc = WithTerminal.of i
    rw [Fin.lastCases_castSucc]
  · change Fin.lastCases WithTerminal.star WithTerminal.of (Fin.last (n + 1)) =
      WithTerminal.star
    rw [Fin.lastCases_last]

private theorem separateLast_addLast (n : ℕ) :
    separateLast n ⋙ addLast n = 𝟭 (Fin (n + 2)) := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  induction i using Fin.lastCases with
  | last =>
    change (addLast n).obj (Fin.lastCases WithTerminal.star WithTerminal.of (Fin.last (n + 1))) = _
    rw [Fin.lastCases_last]
    rfl
  | cast i =>
    change (addLast n).obj (Fin.lastCases WithTerminal.star WithTerminal.of i.castSucc) = _
    rw [Fin.lastCases_castSucc]
    rfl

variable {C : Type u} [Category.{v} C]

/-- The map selecting the indicated zero-simplex of the ordinary nerve. -/
def ordinaryNervePoint (X : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm X)

private theorem ordinaryNervePoint_value (X : C) :
    nerveEquiv (SSet.yonedaEquiv (ordinaryNervePoint X)) = X :=
  (congrArg (nerveEquiv (C := C))
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).apply_symm_apply (nerveEquiv.symm X))).trans
      (nerveEquiv.apply_symm_apply X)

private theorem inl_point_index (n : ℕ) (i : Fin (n + 1)) :
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom i = i.castSucc := by
  rw [inl'_eval]
  exact Fin.ext rfl

private theorem inr_point_index (n : ℕ) :
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 = Fin.last (n + 1) := by
  rw [inr'_eval]
  exact Fin.ext rfl

private def joinedPointChain (S : SSet.{u}) (n : ℕ) :
    (simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ S) ≃ S.obj (op ⦋n + 1⦌) where
  toFun f := SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f)
  invFun a := (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm a
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  right_inv a := by
    dsimp only
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private theorem joinedPointChain_right (S : SSet.{u}) (n : ℕ)
    (f : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ S) :
    SSet.yonedaEquiv (simplicialJoinInr Δ[n] Δ[0] ≫ f) =
      S.map (inr' ⦋n⦌ ⦋0⦌).op (joinedPointChain S n f) := by
  change _ = S.map _ (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f))
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inr,
    Category.assoc, Iso.hom_inv_id_assoc]

private def extensionLastChain (X : C) (n : ℕ) :
    (leftJoinExtensions (ordinaryNervePoint X)).obj (op ⦋n⦌) ≃
      { F : ComposableArrows C (n + 1) // F.obj (Fin.last (n + 1)) = X } :=
  (leftJoinExtensionsSimplexEquiv (ordinaryNervePoint X) ⦋n⦌).trans
    ((joinedPointChain (nerve C) n).subtypeEquiv fun f ↦ by
      have h : nerveEquiv (SSet.yonedaEquiv (simplicialJoinInr Δ[n] Δ[0] ≫ f)) =
          (joinedPointChain (nerve C) n f).obj (Fin.last (n + 1)) := by
        rw [joinedPointChain_right]
        change (joinedPointChain (nerve C) n f).obj ((inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) = _
        rw [inr_point_index]
      rw [← h]
      constructor
      · intro e
        rw [e, ordinaryNervePoint_value]
      · intro e
        apply SSet.yonedaEquiv.injective
        apply nerveEquiv.injective
        exact e.trans (ordinaryNervePoint_value X).symm)

private def lastChainStar (X : C) (n : ℕ) :
    { F : ComposableArrows C (n + 1) // F.obj (Fin.last (n + 1)) = X } ≃
      FixedStar (Fin (n + 1)) X where
  toFun F := ⟨addLast n ⋙ F.val, F.property⟩
  invFun F := ⟨separateLast n ⋙ F.val, by
    change F.val.obj (Fin.lastCases WithTerminal.star WithTerminal.of (Fin.last (n + 1))) = _
    rw [Fin.lastCases_last, F.property]⟩
  left_inv F := by
    apply Subtype.ext
    change separateLast n ⋙ addLast n ⋙ F.val = F.val
    rw [← Functor.assoc, separateLast_addLast, Functor.id_comp]
  right_inv F := by
    apply Subtype.ext
    change addLast n ⋙ separateLast n ⋙ F.val = F.val
    rw [← Functor.assoc, addLast_separateLast, Functor.id_comp]

/-- The point slice and the nerve of the ordinary overcategory agree in each degree. -/
private def ordinaryNerveSliceSimplexEquiv (X : C) (n : ℕ) :
    (leftJoinExtensions (ordinaryNervePoint X)).obj (op ⦋n⦌) ≃
      (nerve (Over X)).obj (op ⦋n⦌) :=
  (extensionLastChain X n).trans
    ((lastChainStar X n).trans (terminalDiagramOverEquiv (Fin (n + 1)) X))

private theorem joinedPointChain_map {m n : ℕ} (S : SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (f : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ S) :
    joinedPointChain S m
        (simplicialJoinBifunctor.map (SSet.stdSimplex.map g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f) =
      S.map (tensorHomOf g (𝟙 ⦋0⦌)).op (joinedPointChain S n f) := by
  have commute :
      (simplicialJoinStdIso m 0).inv ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.map g ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        SSet.stdSimplex.map (tensorHomOf g (𝟙 ⦋0⦌)) ≫ (simplicialJoinStdIso n 0).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
    simpa only [CategoryTheory.Functor.map_id] using simplicialJoinStdIso_naturality.{u} g (𝟙 ⦋0⦌)
  change SSet.yonedaEquiv ((simplicialJoinStdIso m 0).inv ≫ _ ≫ f) =
    S.map (tensorHomOf g (𝟙 ⦋0⦌)).op (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f))
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc, commute, Category.assoc]

private abbrev simplexOnFin {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) : Fin (m + 1) ⥤ Fin (n + 1) :=
  (SimplexCategory.toCat.map g).toFunctor

private theorem addLast_then_tensor {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    addLast m ⋙ simplexOnFin (tensorHomOf g (𝟙 ⦋0⦌)) =
      WithTerminal.map (simplexOnFin g) ⋙ addLast n := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  rintro (i | _)
  · have h := inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) g (𝟙 ⦋0⦌)
    change inl' ⦋m⦌ ⦋0⦌ ≫ tensorHomOf g (𝟙 ⦋0⦌) = g ≫ inl' ⦋n⦌ ⦋0⦌ at h
    have hi := congrArg (fun (f : ⦋m⦌ ⟶ ⦋n + 1⦌) ↦ f.toOrderHom i) h
    change (tensorHomOf g (𝟙 ⦋0⦌)).toOrderHom ((inl' ⦋m⦌ ⦋0⦌).toOrderHom i) =
      (inl' ⦋n⦌ ⦋0⦌).toOrderHom (g.toOrderHom i) at hi
    change (tensorHomOf g (𝟙 ⦋0⦌)).toOrderHom i.castSucc = (g.toOrderHom i).castSucc
    simpa only [inl_point_index] using hi
  · have h := inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) g (𝟙 ⦋0⦌)
    change inr' ⦋m⦌ ⦋0⦌ ≫ tensorHomOf g (𝟙 ⦋0⦌) = (𝟙 ⦋0⦌) ≫ inr' ⦋n⦌ ⦋0⦌ at h
    have hi := congrArg (fun (f : ⦋0⦌ ⟶ ⦋n + 1⦌) ↦ f.toOrderHom 0) h
    change (tensorHomOf g (𝟙 ⦋0⦌)).toOrderHom ((inr' ⦋m⦌ ⦋0⦌).toOrderHom 0) =
      (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0 at hi
    change (tensorHomOf g (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)
    simpa only [inr_point_index] using hi

/-- The actual overcategory of the vertex `X` in the ordinary nerve is the
nerve of the ordinary slice over `X`. -/
def ordinaryNerveSliceIso (X : C) :
    leftJoinExtensions (ordinaryNervePoint X) ≅ nerve (Over X) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (ordinaryNerveSliceSimplexEquiv X d.unop.len)) (by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ g
    apply ConcreteCategory.hom_ext
    intro a
    let α : ⦋m⦌ ⟶ ⦋n⦌ := g.unop
    let z := (extensionLastChain X n a).val
    have hc : (extensionLastChain X m ((leftJoinExtensions (ordinaryNervePoint X)).map g a)).val =
        simplexOnFin (tensorHomOf α (𝟙 ⦋0⦌)) ⋙ z := by
      exact joinedPointChain_map (nerve C) α a.right
    have hs : lastChainStar X m (extensionLastChain X m
          ((leftJoinExtensions (ordinaryNervePoint X)).map g a)) =
        ⟨WithTerminal.map (simplexOnFin α) ⋙
          (lastChainStar X n (extensionLastChain X n a)).val,
          (lastChainStar X n (extensionLastChain X n a)).property⟩ := by
      apply Subtype.ext
      change addLast m ⋙ _ = WithTerminal.map _ ⋙ addLast n ⋙ _
      rw [hc]
      simpa only [CategoryTheory.Functor.assoc] using
        congrArg (fun b : WithTerminal (Fin (m + 1)) ⥤ Fin (n + 2) ↦ b ⋙ z)
          (addLast_then_tensor α)
    change terminalDiagramOverEquiv (Fin (m + 1)) X
        (lastChainStar X m (extensionLastChain X m
          ((leftJoinExtensions (ordinaryNervePoint X)).map g a))) =
      simplexOnFin α ⋙
        terminalDiagramOverEquiv (Fin (n + 1)) X (lastChainStar X n (extensionLastChain X n a))
    rw [hs]
    exact terminalDiagramOverEquiv_naturality (simplexOnFin α)
      (lastChainStar X n (extensionLastChain X n a)))

private theorem include_addLast (n : ℕ) :
    WithTerminal.incl ⋙ addLast n = simplexOnFin (inl' ⦋n⦌ ⦋0⦌) := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  change i.castSucc = (inl' ⦋n⦌ ⦋0⦌).toOrderHom i
  exact (inl_point_index n i).symm

/-- Forgetting the ordinary slice maps recovers the free-factor projection. -/
theorem ordinaryNerveSliceIso_hom_app_forget (X : C) (d : SimplexCategoryᵒᵖ)
    (a : (leftJoinExtensions (ordinaryNervePoint X)).obj d) :
    (show ComposableArrows (Over X) d.unop.len from
        (ordinaryNerveSliceIso X).hom.app d a) ⋙ Over.forget X =
      (leftJoinExtensionsProjection (ordinaryNervePoint X)).app d a := by
  obtain ⟨⟨n⟩⟩ := d
  let f : simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ nerve C := a.right
  let z : Fin (n + 2) ⥤ C := joinedPointChain (nerve C) n f
  change WithTerminal.incl ⋙ addLast n ⋙ z =
    SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ f)
  rw [← CategoryTheory.Functor.assoc, include_addLast]
  change (nerve C).map (inl' ⦋n⦌ ⦋0⦌).op
      (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f)) = _
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inl,
    Category.assoc, Iso.hom_inv_id_assoc]

end

end LeanFormalizations.Quasicategories
