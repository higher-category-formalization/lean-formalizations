module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.IdempotentSimplexAppend

/-!
# The right-cone retraction of the walking idempotent

HTT Lemma 4.4.5.9 retracts the right cone on `Idem` by using the idempotent
for arrows from the original nerve to the cone vertex. The retraction makes
`Idem` filtered at every regular cardinal, as in HTT Example 5.3.1.9.
-/

public section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u v

namespace LeanFormalizations.Quasicategories

noncomputable section

open AugmentedSimplexCategory

private abbrev idemAugmentation : AugmentedSSet.{u} := terminalAugmentation.obj Idem
local notation "empty" => (WithInitial.star : AugmentedSimplexCategory)

private def constantIdemSimplex (q : AugmentedSimplexCategory) : idemAugmentation.{u}.obj (op q) :=
  match q with
  | .star => PUnit.unit
  | .of q => (Functor.const (Fin (q.len + 1))).obj (SingleObj.star _)

private def appendIdem (p q : AugmentedSimplexCategory) :
    idemAugmentation.{u}.obj (op p) → idemAugmentation.{u}.obj (op (p ⊗ q)) :=
  match p, q with
  | .star, q => fun _ ↦ constantIdemSimplex q
  | .of _, .star => id
  | .of _, .of q => appendIdempotentBlock q

private theorem appendIdem_left (p q : AugmentedSimplexCategory) (x : idemAugmentation.{u}.obj (op p)) :
    idemAugmentation.{u}.map (inl p q).op (appendIdem p q x) = x := by
  cases p with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of p =>
    cases q with
    | star => rfl
    | of q => exact nerve_map_inl'_appendIdempotentBlock x

private theorem appendIdem_right (p q : AugmentedSimplexCategory) (x : idemAugmentation.{u}.obj (op p)) :
    idemAugmentation.{u}.map (inr p q).op (appendIdem p q x) = constantIdemSimplex q := by
  cases q with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of q =>
    cases p with
    | star => rfl
    | of p => exact nerve_map_inr'_appendIdempotentBlock x

private theorem tensorBlockCases (p q : SimplexCategory) (i : Fin ((tensorObjOf p q).len + 1)) :
    (∃ j, (inl' p q).toOrderHom j = i) ∨ (∃ j, (inr' p q).toOrderHom j = i) := by
  let k := i.cast (Nat.succ_add p.len (q.len + 1)).symm
  have hi : i = k.cast (Nat.succ_add p.len (q.len + 1)) := by simp [k]
  rw [hi]
  cases k using Fin.addCases with
  | left j => exact Or.inl ⟨j, inl'_eval p q j⟩
  | right j => exact Or.inr ⟨j, inr'_eval p q j⟩

private def idemCrossAgreement : (p q : AugmentedSimplexCategory) →
    idemAugmentation.{u}.obj (op (p ⊗ q)) → idemAugmentation.{u}.obj (op (p ⊗ q)) → Prop
  | .of p, .of q, x, y =>
    ∀ (i : Fin (p.len + 1)) (j : Fin (q.len + 1))
      (h : (inl' p q).toOrderHom i ⟶ (inr' p q).toOrderHom j),
      (show ULift.{u} WalkingIdempotentEnd from x.map h) = y.map h
  | _, _, _, _ => True

-- The restrictions determine the arrows within each block. In Idem the
-- cross-block arrows must also be compared, since the target is not thin.
private theorem idemExtOfBlocks (p q : SimplexCategory)
    {x y : ComposableArrows WalkingIdempotent.{u} (tensorObjOf p q).len}
    (hl : Idem.map (inl' p q).op x = Idem.map (inl' p q).op y)
    (hr : Idem.map (inr' p q).op x = Idem.map (inr' p q).op y)
    (hc : idemCrossAgreement (.of p) (.of q) x y) : x = y := by
  refine Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro i j h
  apply heq_of_eq
  rcases tensorBlockCases p q i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases tensorBlockCases p q j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hab : a ≤ b := by
        simpa only [Fin.le_def, inl'_eval, Fin.val_cast, Fin.val_castAdd] using leOfHom h
      have hh : h = ((inl' p q).toOrderHom.monotone.functor).map (homOfLE hab) :=
        Subsingleton.elim _ _
      rw [hh]
      exact congrArg (fun s : ComposableArrows WalkingIdempotent.{u} p.len ↦
        (show ULift.{u} WalkingIdempotentEnd from s.map (homOfLE hab))) hl
    · exact hc a b h
  · rcases tensorBlockCases p q j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hh := leOfHom h
      simp only [Fin.le_def, inl'_eval, inr'_eval, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hh
      omega
    · have hab : a ≤ b := by
        simpa only [Fin.le_def, inr'_eval, Fin.val_cast, Fin.val_natAdd, Nat.add_le_add_iff_left]
          using leOfHom h
      have hh : h = ((inr' p q).toOrderHom.monotone.functor).map (homOfLE hab) :=
        Subsingleton.elim _ _
      rw [hh]
      exact congrArg (fun s : ComposableArrows WalkingIdempotent.{u} q.len ↦
        (show ULift.{u} WalkingIdempotentEnd from s.map (homOfLE hab))) hr

private theorem augmentedIdemExt (p q : AugmentedSimplexCategory) {x y : idemAugmentation.{u}.obj (op (p ⊗ q))}
    (hl : idemAugmentation.{u}.map (inl p q).op x = idemAugmentation.{u}.map (inl p q).op y)
    (hr : idemAugmentation.{u}.map (inr p q).op x = idemAugmentation.{u}.map (inr p q).op y)
    (hc : idemCrossAgreement p q x y) : x = y := by
  cases p with
  | star =>
    cases q with
    | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    | of q => exact hr
  | of p =>
    cases q with
    | star => exact hl
    | of q => exact idemExtOfBlocks p q hl hr hc

private theorem map_constantIdemSimplex {p q : AugmentedSimplexCategory} (f : p ⟶ q) :
    idemAugmentation.{u}.map f.op (constantIdemSimplex q) = constantIdemSimplex p := by
  cases p with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of p =>
    cases q with
    | star => cases f
    | of q => rfl

private theorem appendIdem_map_cross_of_vertices {p q : SimplexCategory}
    (x : ComposableArrows WalkingIdempotent.{u} p.len)
    {i j : Fin ((tensorObjOf p q).len + 1)} (l : Fin (p.len + 1)) (r : Fin (q.len + 1))
    (hl : i = (inl' p q).toOrderHom l) (hr : j = (inr' p q).toOrderHom r) (h : i ⟶ j) :
    (appendIdempotentBlock q x).map h = ULift.up WalkingIdempotentEnd.idempotent := by
  subst i
  subst j
  exact appendIdempotentBlock_map_cross x l r h

private theorem map_appendIdem {p p' q q' : AugmentedSimplexCategory} (f : p ⟶ p') (g : q ⟶ q')
    (x : idemAugmentation.{u}.obj (op p')) :
    idemAugmentation.{u}.map (f ⊗ₘ g).op (appendIdem p' q' x) =
      appendIdem p q (idemAugmentation.{u}.map f.op x) := by
  apply augmentedIdemExt p q
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inl_comp_tensorHom,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, appendIdem_left, appendIdem_left]
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inr_comp_tensorHom,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, appendIdem_right, map_constantIdemSimplex,
      appendIdem_right]
  · cases p with
    | star => trivial
    | of p =>
      cases q with
      | star => trivial
      | of q =>
        cases p' with
        | star => cases f
        | of p' =>
          cases q' with
          | star => cases g
          | of q' =>
            have hLeft := inl_comp_tensorHom f g
            have hRight := inr_comp_tensorHom f g
            change p ⟶ p' at f
            change q ⟶ q' at g
            change inl' p q ≫ tensorHomOf f g = f ≫ inl' p' q' at hLeft
            change inr' p q ≫ tensorHomOf f g = g ≫ inr' p' q' at hRight
            intro i j h
            change (appendIdempotentBlock q' x).map
              ((tensorHomOf f g).toOrderHom.monotone.functor.map h) =
              (appendIdempotentBlock q (Idem.map f.op x)).map h
            rw [appendIdempotentBlock_map_cross (Idem.map f.op x) i j h]
            exact appendIdem_map_cross_of_vertices x (f.toOrderHom i) (g.toOrderHom j)
              (congrArg (fun k : p ⟶ tensorObjOf p' q' ↦ k.toOrderHom i) hLeft)
              (congrArg (fun k : q ⟶ tensorObjOf p' q' ↦ k.toOrderHom j) hRight) _

private def idemConeUnit :
    (idemAugmentation.{u} ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})) ⟶
      augmentedOrdinalSum ⋙ idemAugmentation.{u} where
  app pq := ↾fun xy ↦ appendIdem pq.1.unop pq.2.unop xy.1
  naturality {p q} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (map_appendIdem f.1.unop f.2.unop x.1).symm

private def idemConeDesc :
    augmentedJoinBifunctor.obj (idemAugmentation.{u}, terminalAugmentation.obj (Δ[0] : SSet.{u})) ⟶
      idemAugmentation.{u} :=
  Functor.descOfIsLeftKanExtension
    (augmentedOrdinalSum.lan.obj (idemAugmentation.{u} ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})))
    (augmentedOrdinalSum.lanUnit.app _) idemAugmentation.{u} idemConeUnit

/-- The simplicial right cone on `Idem` maps back to `Idem`, sending crossing
arrows to the idempotent. -/
def idemConeRetraction : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ Idem :=
  ((Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op).map idemConeDesc

/-- The right-cone map restricts to the identity on `Idem`. -/
theorem simplicialJoinInl_idemConeRetraction :
    simplicialJoinInl (Idem : SSet.{u}) Δ[0] ≫ idemConeRetraction = 𝟙 Idem := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have h := Functor.descOfIsLeftKanExtension_fac_app
    (augmentedOrdinalSum.lan.obj (idemAugmentation.{u} ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})))
    (augmentedOrdinalSum.lanUnit.app _) idemAugmentation.{u} idemConeUnit
    (AugmentedSimplexCategory.inclusion.op.obj d, op empty)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, PUnit.unit)

/-- `Idem` is filtered at every regular cardinal, as in HTT Example 5.3.1.9. -/
theorem isKappaFiltered_idem {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Idem : SSet.{u}) κ :=
  isKappaFiltered_of_retract hκ idemConeRetraction simplicialJoinInl_idemConeRetraction

private def coneEdge : (simplicialJoin (Idem : SSet.{u}) Δ[0]) _⦋1⦌ :=
  let p : AugmentedSimplexCategoryᵒᵖ := op (WithInitial.of ⦋0⦌)
  (augmentedOrdinalSum.lanUnit.app
    (idemAugmentation.{u} ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u}))).app (p, p)
      (ComposableArrows.mk₀ (SingleObj.star _), SSet.stdSimplex.obj₀Equiv.symm 0)

-- The edge from the original vertex to the new vertex maps to the idempotent.
example : (idemConeRetraction.app (op ⦋1⦌) coneEdge.{u}).map' 0 1 =
    ULift.up WalkingIdempotentEnd.idempotent := by
  let p : AugmentedSimplexCategoryᵒᵖ := op (WithInitial.of ⦋0⦌)
  let X := idemAugmentation.{u} ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})
  let x : idemAugmentation.{u}.obj p := ComposableArrows.mk₀ (SingleObj.star _)
  have h := Functor.descOfIsLeftKanExtension_fac_app (augmentedOrdinalSum.lan.obj X)
    (augmentedOrdinalSum.lanUnit.app X) idemAugmentation.{u} idemConeUnit (p, p)
  have hx := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h
    (x, SSet.stdSimplex.obj₀Equiv.symm 0)
  change idemConeRetraction.app (op ⦋1⦌) coneEdge.{u} = appendIdempotentBlock ⦋0⦌ x at hx
  rw [hx]
  exact appendIdem_map_cross_of_vertices (p := ⦋0⦌) (q := ⦋0⦌) x
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) 0 0
    (by apply Fin.ext; simp [inl'_eval]) (by apply Fin.ext; simp [inr'_eval])
    (homOfLE (Fin.zero_le 1))

end

end LeanFormalizations.Quasicategories
