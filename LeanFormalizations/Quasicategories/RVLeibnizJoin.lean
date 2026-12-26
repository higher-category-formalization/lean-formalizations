module

public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoinPushout
public import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# The Leibniz join of a horn and a boundary, in both orders

Riehl–Verity, Elements of ∞-Category Theory, D.2.11. The maps are
the actual pushout comparisons of the ordinary simplicial join. The
boundary may have dimension zero, and the horn may be either outer horn.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RVLeibnizJoin

noncomputable section

/-- The canonical map from the chosen pushout of the two actual join arms. -/
def leibnizJoin {A B X Y : SSet.{u}} (a : A ⟶ X) (b : B ⟶ Y) :
    pushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ b))
      (simplicialJoinBifunctor.map (a ×ₘ 𝟙 B)) ⟶ simplicialJoin X Y :=
  pushout.desc
    (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y))
    (simplicialJoinBifunctor.map (𝟙 X ×ₘ b)) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map
        (Prod.ext (by simp) (by simp)))

@[reassoc (attr := simp)]
theorem inl_leibnizJoin {A B X Y : SSet.{u}} (a : A ⟶ X) (b : B ⟶ Y) :
    pushout.inl _ _ ≫ leibnizJoin a b =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_leibnizJoin {A B X Y : SSet.{u}} (a : A ⟶ X) (b : B ⟶ Y) :
    pushout.inr _ _ ≫ leibnizJoin a b =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ b) :=
  pushout.inr_desc _ _ _

/-- A comparison from any specified pushout of the original span to an
arrow with the same two arms is an isomorphism of arrows. -/
private def isoOfPushout {A B X Y P Z : SSet.{u}}
    (a : A ⟶ X) (b : B ⟶ Y)
    {s : simplicialJoin A Y ⟶ P} {t : simplicialJoin X B ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ b))
      (simplicialJoinBifunctor.map (a ×ₘ 𝟙 B)) s t)
    (v : P ⟶ Z) (e : simplicialJoin X Y ≅ Z)
    (hs : s ≫ v = simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫ e.hom)
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 X ×ₘ b) ≫ e.hom) :
    Arrow.mk (leibnizJoin a b) ≅ Arrow.mk v := by
  let h := IsPushout.of_hasPushout
    (simplicialJoinBifunctor.map (𝟙 A ×ₘ b))
    (simplicialJoinBifunctor.map (a ×ₘ 𝟙 B))
  let q := h.isoIsPushout _ _ po
  refine Arrow.isoMk' _ _ q e ?_
  apply h.hom_ext
  · simp only [← Category.assoc, q, IsPushout.inl_isoIsPushout_hom, inl_leibnizJoin]
    exact hs
  · simp only [← Category.assoc, q, IsPushout.inr_isoIsPushout_hom, inr_leibnizJoin]
    exact ht

/-- Transport of the opposite of a subcomplex through an ambient isomorphism.
This is the generic construction used for both boundary and horn reversal. -/
private def opSubcomplexArrowIso {X Y : SSet.{u}} (e : X.op ≅ Y)
    (A : X.Subcomplex) (B : Y.Subcomplex) (h : A.op.preimage e.inv = B) :
    Arrow.mk (SSet.opFunctor.map A.ι) ≅ Arrow.mk B.ι := by
  let C := A.op
  let D := C.preimage e.inv
  let j : (C : SSet.{u}) ⟶ (D : SSet.{u}) :=
    D.lift (C.ι ≫ e.hom) (by
      rw [← SSet.Subcomplex.image_eq_range, ← SSet.Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ D.ι = C.ι ≫ e.hom := SSet.Subcomplex.lift_ι _ _
  have hk : C.fromPreimage e.inv ≫ C.ι = D.ι ≫ e.inv :=
    SSet.Subcomplex.fromPreimage_ι _ _
  let e' : (C : SSet.{u}) ≅ (D : SSet.{u}) :=
    { hom := j
      inv := C.fromPreimage e.inv
      hom_inv_id := (cancel_mono C.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]
        simp)
      inv_hom_id := (cancel_mono D.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]
        simp) }
  change Arrow.mk C.ι ≅ Arrow.mk B.ι
  exact Arrow.isoMk' _ _ (e' ≪≫ SSet.Subcomplex.eqToIso h) e (by
    rw [Iso.trans_hom, Category.assoc, SSet.Subcomplex.eqToIso_hom,
      SSet.Subcomplex.homOfLE_ι, hj])

private def opBoundary (m : ℕ) :
    Arrow.mk (SSet.opFunctor.map (SSet.boundary.{u} m).ι) ≅
      Arrow.mk (SSet.boundary.{u} m).ι :=
  opSubcomplexArrowIso (SSet.stdSimplex.opIso ⦋m⦌)
    (SSet.boundary m) (SSet.boundary m) (SSet.op_boundary m)

private def opHorn (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk (SSet.opFunctor.map (SSet.horn.{u} n i).ι) ≅
      Arrow.mk (SSet.horn.{u} n i.rev).ι :=
  opSubcomplexArrowIso (SSet.stdSimplex.opIso ⦋n⦌)
    (SSet.horn n i) (SSet.horn n i.rev) (SSet.op_horn i)

private def joinOpIso {A B A' B' : SSet.{u}} (ea : A.op ≅ A') (eb : B.op ≅ B') :
    (simplicialJoin A B).op ≅ simplicialJoin B' A' :=
  simplicialJoinOpIso A B ≪≫ simplicialJoinBifunctor.mapIso (eb.prod ea)

private theorem joinOpIso_naturality {A B X Y A' B' X' Y' : SSet.{u}}
    (ea : A.op ≅ A') (ex : X.op ≅ X') (eb : B.op ≅ B') (ey : Y.op ≅ Y')
    (a : A ⟶ X) (b : B ⟶ Y) (a' : A' ⟶ X') (b' : B' ⟶ Y')
    (ha : SSet.opFunctor.map a ≫ ex.hom = ea.hom ≫ a')
    (hb : SSet.opFunctor.map b ≫ ey.hom = eb.hom ≫ b') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (a ×ₘ b)) ≫
        (joinOpIso ex ey).hom =
      (joinOpIso ea eb).hom ≫ simplicialJoinBifunctor.map (b' ×ₘ a') := by
  change _ ≫ ((simplicialJoinOpIso X Y).hom ≫
      simplicialJoinBifunctor.map (ey.hom ×ₘ ex.hom)) =
    ((simplicialJoinOpIso A B).hom ≫
      simplicialJoinBifunctor.map (eb.hom ×ₘ ea.hom)) ≫ _
  rw [← Category.assoc, simplicialJoinOpIso_naturality, Category.assoc, Category.assoc]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext hb ha)

/-- Reversal of the chosen pushout comparison, with both actual join factors
reversed by specified isomorphisms of the two input arrows. -/
private def reverseLeibnizJoin {A B X Y A' B' X' Y' : SSet.{u}}
    (a : A ⟶ X) (b : B ⟶ Y) (a' : A' ⟶ X') (b' : B' ⟶ Y')
    (ea : A.op ≅ A') (ex : X.op ≅ X') (eb : B.op ≅ B') (ey : Y.op ≅ Y')
    (ha : SSet.opFunctor.map a ≫ ex.hom = ea.hom ≫ a')
    (hb : SSet.opFunctor.map b ≫ ey.hom = eb.hom ≫ b') :
    Arrow.mk (SSet.opFunctor.map (leibnizJoin a b)) ≅
      Arrow.mk (leibnizJoin b' a') := by
  let F := SSet.opEquivalence.{u}.functor
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.{u}.functor.IsEquivalence)
  let f := simplicialJoinBifunctor.map (𝟙 A ×ₘ b)
  let g := simplicialJoinBifunctor.map (a ×ₘ 𝟙 B)
  let P := pushout f g
  let eAB : F.obj (simplicialJoin A B) ≅ simplicialJoin B' A' := joinOpIso ea eb
  let eAY : F.obj (simplicialJoin A Y) ≅ simplicialJoin Y' A' := joinOpIso ea ey
  let eXB : F.obj (simplicialJoin X B) ≅ simplicialJoin B' X' := joinOpIso ex eb
  let eXY : F.obj (simplicialJoin X Y) ≅ simplicialJoin Y' X' := joinOpIso ex ey
  let s' := eXB.inv ≫ F.map (pushout.inr f g)
  let t' := eAY.inv ≫ F.map (pushout.inl f g)
  let v' := F.map (leibnizJoin a b) ≫ eXY.hom
  have h₁ : F.map g ≫ eXB.hom =
      eAB.hom ≫ simplicialJoinBifunctor.map (𝟙 B' ×ₘ a') :=
    joinOpIso_naturality ea ex eb eb a (𝟙 B) a' (𝟙 B') ha (by simp)
  have h₂ : F.map f ≫ eAY.hom =
      eAB.hom ≫ simplicialJoinBifunctor.map (b' ×ₘ 𝟙 A') :=
    joinOpIso_naturality ea ea eb ey (𝟙 A) b (𝟙 A') b' (by simp) hb
  have po' : IsPushout
      (simplicialJoinBifunctor.map (𝟙 B' ×ₘ a'))
      (simplicialJoinBifunctor.map (b' ×ₘ 𝟙 A')) s' t' := by
    refine (((IsPushout.of_hasPushout f g).map F).flip).of_iso
      eAB eXB eAY (Iso.refl (F.obj P)) h₁ h₂ ?_ ?_
    · change F.map (pushout.inr f g) ≫ 𝟙 (F.obj P) =
        eXB.hom ≫ eXB.inv ≫ F.map (pushout.inr f g)
      exact (Category.comp_id _).trans (eXB.hom_inv_id_assoc _).symm
    · change F.map (pushout.inl f g) ≫ 𝟙 (F.obj P) =
        eAY.hom ≫ eAY.inv ≫ F.map (pushout.inl f g)
      exact (Category.comp_id _).trans (eAY.hom_inv_id_assoc _).symm
  have h₃ :
      F.map (simplicialJoinBifunctor.map (𝟙 X ×ₘ b)) ≫ eXY.hom =
        eXB.hom ≫ simplicialJoinBifunctor.map (b' ×ₘ 𝟙 X') :=
    joinOpIso_naturality ex ex eb ey (𝟙 X) b (𝟙 X') b' (by simp) hb
  have h₄ :
      F.map (simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y)) ≫ eXY.hom =
        eAY.hom ≫ simplicialJoinBifunctor.map (𝟙 Y' ×ₘ a') :=
    joinOpIso_naturality ea ex ey ey a (𝟙 Y) a' (𝟙 Y') ha (by simp)
  have hs' : s' ≫ v' = simplicialJoinBifunctor.map (b' ×ₘ 𝟙 X') := by
    change (eXB.inv ≫ F.map (pushout.inr f g)) ≫
      (F.map (leibnizJoin a b) ≫ eXY.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, inr_leibnizJoin, h₃]
    exact eXB.inv_hom_id_assoc _
  have ht' : t' ≫ v' = simplicialJoinBifunctor.map (𝟙 Y' ×ₘ a') := by
    change (eAY.inv ≫ F.map (pushout.inl f g)) ≫
      (F.map (leibnizJoin a b) ≫ eXY.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, inl_leibnizJoin, h₄]
    exact eAY.inv_hom_id_assoc _
  change Arrow.mk (F.map (leibnizJoin a b)) ≅ _
  exact Arrow.isoMk' (F.map (leibnizJoin a b)) v' (Iso.refl _) eXY
    (Category.id_comp v') ≪≫
    (isoOfPushout b' a' po' v' (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using hs')
      (by simpa only [Iso.refl_hom, Category.comp_id] using ht')).symm

/-- The dimension of the joined standard simplex, in the two stock cases. -/
private def dim (m n : ℕ) : ℕ :=
  match m with
  | 0 => n + 2
  | m + 1 => m + n + 3

private theorem dim_eq (m n : ℕ) : dim m n = m + n + 2 := by
  cases m with
  | zero =>
    change n + 2 = 0 + n + 2
    omega
  | succ m =>
    change m + n + 3 = (m + 1) + n + 2
    omega

private def shifted (m n : ℕ) (i : Fin (n + 2)) : Fin (dim m n + 1) :=
  match m with
  | 0 => i.succ
  | m + 1 => standardBoundaryHornJoinIndex (m := m) i

private theorem shifted_val (m n : ℕ) (i : Fin (n + 2)) :
    (shifted m n i).val = m + 1 + i.val := by
  cases m with
  | zero =>
    change i.val + 1 = 0 + 1 + i.val
    omega
  | succ m =>
    change (standardBoundaryHornJoinIndex (m := m) i).val = m + 1 + 1 + i.val
    rw [standardBoundaryHornJoinIndex_val]

private def unshifted (m n : ℕ) (i : Fin (n + 2)) : Fin (dim m n + 1) :=
  ⟨i.val, by rw [dim_eq]; have hi := i.isLt; omega⟩

private theorem shifted_rev (m n : ℕ) (i : Fin (n + 2)) :
    (shifted m n i.rev).rev = unshifted m n i := by
  apply Fin.ext
  rw [Fin.val_rev, shifted_val, Fin.val_rev]
  change dim m n + 1 - (m + 1 + (n + 2 - (i.val + 1)) + 1) = i.val
  rw [dim_eq]
  have hi := i.isLt
  omega

private def boundaryHornRaw (m n : ℕ) (i : Fin (n + 2)) :
    Arrow.mk (leibnizJoin (SSet.boundary.{u} m).ι (SSet.horn (n + 1) i).ι) ≅
      Arrow.mk (SSet.horn (dim m n) (shifted m n i)).ι := by
  cases m with
  | zero =>
    exact isoOfPushout _ _ (zeroBoundaryHornJoin_isPushout.{u} i).flip _
      (prefixPointJoinStdIso (n + 1))
      (zeroBoundaryJoinToHorn_comp_inclusion i) (prefixPointJoinHornToHorn_ι i)
  | succ m =>
    exact isoOfPushout _ _ (standardBoundaryHornJoin_isPushout.{u} (m := m) i) _
      (standardBoundaryHornJoinIso m n)
      (standardBoundaryJoinToHorn_comp_inclusion i) (standardHornJoinToHorn_comp_inclusion i)

private def hornBoundaryRaw (m n : ℕ) (i : Fin (n + 2)) :
    Arrow.mk (leibnizJoin (SSet.horn.{u} (n + 1) i).ι (SSet.boundary m).ι) ≅
      Arrow.mk (SSet.horn (dim m n) (unshifted m n i)).ι := by
  let h := (SSet.horn.{u} (n + 1) i).ι
  let b := (SSet.boundary.{u} m).ι
  let hr := (SSet.horn.{u} (n + 1) i.rev).ι
  let eh := opHorn (n + 1) i
  let eb := opBoundary m
  let rev := reverseLeibnizJoin h b hr b
    (Arrow.leftFunc.mapIso eh) (Arrow.rightFunc.mapIso eh)
    (Arrow.leftFunc.mapIso eb) (Arrow.rightFunc.mapIso eb)
    (Arrow.w eh.hom).symm (Arrow.w eb.hom).symm
  let r := rev ≪≫ boundaryHornRaw m n i.rev
  let v := leibnizJoin h b
  let eta := SSet.opFunctorCompOpFunctorIso.{u}
  let dd : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map v)) ≅ Arrow.mk v :=
    Arrow.isoMk' _ _ (eta.app _) (eta.app _) (eta.hom.naturality v).symm
  have er : Arrow.mk (SSet.opFunctor.map
      (SSet.horn.{u} (dim m n) (shifted m n i.rev)).ι) ≅
      Arrow.mk (SSet.horn (dim m n) (unshifted m n i)).ι := by
    rw [← shifted_rev m n i]
    exact opHorn (dim m n) (shifted m n i.rev)
  exact dd.symm ≪≫ SSet.opFunctor.mapArrow.mapIso r ≪≫ er

/-- In the boundary–horn order the omitted vertex has index `m + 1 + i`. -/
@[expose] def rightIndex (m n : ℕ) (i : Fin (n + 2)) : Fin (m + n + 3) :=
  ⟨m + 1 + i.val, by have hi := i.isLt; omega⟩

/-- In the horn–boundary order the omitted vertex remains at index `i`. -/
@[expose] def leftIndex (m n : ℕ) (i : Fin (n + 2)) : Fin (m + n + 3) :=
  ⟨i.val, by have hi := i.isLt; omega⟩

private theorem hornArrow_cast {d d' : ℕ} (h : d = d') (i : Fin (d + 1)) :
    Arrow.mk (SSet.horn.{u} d i).ι =
      Arrow.mk (SSet.horn d' (i.cast (congrArg (fun n => n + 1) h))).ι := by
  subst d'
  rfl

/-- **RV D.2.11, second equation.** A boundary followed by a horn gives the
single horn with shifted index. The horn dimension is `n + 1`. -/
def boundaryHornArrowIso (m n : ℕ) (i : Fin (n + 2)) :
    Arrow.mk (leibnizJoin (SSet.boundary.{u} m).ι (SSet.horn (n + 1) i).ι) ≅
      Arrow.mk (SSet.horn (m + n + 2) (rightIndex m n i)).ι := by
  let e := dim_eq m n
  have hi : (shifted m n i).cast (congrArg (fun d => d + 1) e) =
      rightIndex m n i := by
    apply Fin.ext
    exact shifted_val m n i
  exact boundaryHornRaw m n i ≪≫ eqToIso
    ((hornArrow_cast e (shifted m n i)).trans
      (congrArg (fun j => Arrow.mk (SSet.horn (m + n + 2) j).ι) hi))

/-- **RV D.2.11, first equation.** A horn followed by a boundary gives the
single horn with unchanged index. The ambient dimension is
`m + n + 2 = (n + 1) + 1 + m`. -/
def hornBoundaryArrowIso (m n : ℕ) (i : Fin (n + 2)) :
    Arrow.mk (leibnizJoin (SSet.horn.{u} (n + 1) i).ι (SSet.boundary m).ι) ≅
      Arrow.mk (SSet.horn (m + n + 2) (leftIndex m n i)).ι := by
  let e := dim_eq m n
  have hi : (unshifted m n i).cast (congrArg (fun d => d + 1) e) =
      leftIndex m n i := by
    apply Fin.ext
    rfl
  exact hornBoundaryRaw m n i ≪≫ eqToIso
    ((hornArrow_cast e (unshifted m n i)).trans
      (congrArg (fun j => Arrow.mk (SSet.horn (m + n + 2) j).ι) hi))

end

end LeanFormalizations.Quasicategories.RVLeibnizJoin
