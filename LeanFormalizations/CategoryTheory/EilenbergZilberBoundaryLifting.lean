module

public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalModels

/-!
# Lifting against the representable boundaries

In presheaves on an Eilenberg–Zilber category, a morphism with the right
lifting property against the actual representable boundaries has the
right lifting property against every monomorphism. A partial lift extends
over a least-degree missing cell, and compatible lifts glue on their union.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A]
  {F X Y : Aᵒᵖ ⥤ Type (max w v)} {S : Subfunctor F}
  {p : X ⟶ Y} {f : S.toFunctor ⟶ X} {g : F ⟶ Y}

private theorem inclusion_id {T : Subfunctor F} :
    Subfunctor.homOfLe (le_refl T) = 𝟙 T.toFunctor := rfl

private theorem inclusion_comp {T U V : Subfunctor F} (h : T ≤ U) (k : U ≤ V) :
    Subfunctor.homOfLe h ≫ Subfunctor.homOfLe k = Subfunctor.homOfLe (h.trans k) := rfl

structure PartialLift (p : X ⟶ Y) (f : S.toFunctor ⟶ X) (g : F ⟶ Y) where
  carrier : Subfunctor F
  contains : S ≤ carrier
  lift : carrier.toFunctor ⟶ X
  extends_top : Subfunctor.homOfLe contains ≫ lift = f
  over_bottom : lift ≫ p = carrier.ι ≫ g

instance : LE (PartialLift p f g) where
  le x y := ∃ h : x.carrier ≤ y.carrier, Subfunctor.homOfLe h ≫ y.lift = x.lift

instance : Preorder (PartialLift p f g) where
  le_refl x := ⟨le_rfl, by rw [inclusion_id, Category.id_comp]⟩
  le_trans x y z := by
    rintro ⟨h, h₁⟩ ⟨k, k₁⟩
    exact ⟨h.trans k, by rw [← inclusion_comp h k, Category.assoc, k₁, h₁]⟩

private theorem partialLift_carrier_mono :
    Monotone (PartialLift.carrier (p := p) (f := f) (g := g)) :=
  fun _ _ h => h.choose

set_option backward.isDefEq.respectTransparency false in
private theorem exists_maximal_partialLift (hfg : f ≫ p = S.ι ≫ g) :
    ∃ M : PartialLift p f g, IsMax M := by
  classical
  let : Nonempty (PartialLift p f g) := ⟨⟨S, le_rfl, f,
    by rw [inclusion_id, Category.id_comp], hfg⟩⟩
  apply zorn_le_nonempty
  intro chain hchain hne
  let first : chain := ⟨hne.choose, hne.choose_spec⟩
  let : IsDirectedOrder chain := ⟨fun x y => by
    rcases hchain.total x.2 y.2 with h | h
    · exact ⟨y, h, le_rfl⟩
    · exact ⟨x, le_rfl, h⟩⟩
  let T (j : chain) := j.1.carrier
  have hT : Monotone T := fun _ _ h => partialLift_carrier_mono h
  have hcompat (j k : chain) (h : j ≤ k) :
      Subfunctor.homOfLe (hT h) ≫ k.1.lift = j.1.lift := h.choose_spec
  obtain ⟨l, hl, _⟩ := DirectedUnion.existsUnique_hom_from_iSup T hT
    (fun j => j.1.lift) hcompat
  let U := ⨆ j, T j
  let hs : S ≤ U := first.1.contains.trans (le_iSup T first)
  have hleft : Subfunctor.homOfLe hs ≫ l = f := by
    rw [← inclusion_comp first.1.contains (le_iSup T first), Category.assoc, hl, first.1.extends_top]
  have hright : l ≫ p = U.ι ≫ g := by
    apply DirectedUnion.hom_iSup_ext T hT
    intro j
    rw [← Category.assoc, hl, j.1.over_bottom]
    exact ((Category.assoc _ _ _).symm.trans (Subfunctor.homOfLe_ι _ =≫ g)).symm
  exact ⟨⟨U, hs, l, hleft, hright⟩, fun j hj => ⟨le_iSup T ⟨j, hj⟩, hl ⟨j, hj⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem maximal_carrier_eq_top (E : EilenbergZilber A)
    (hboundary : ∀ a : A, HasLiftingProperty (E.boundary a).uliftFunctorInclusion.{w} p)
    (M : PartialLift p f g) (hM : IsMax M) :
    M.carrier = ⊤ := by
  classical
  by_contra hproper
  obtain ⟨T, hMT, a, _, q, b, _, cell⟩ := CellAttachment.exists_cellExtension E M.carrier hproper
  let j := (E.boundary a).uliftFunctorInclusion.{w}
  let inc := Subfunctor.homOfLe hMT.le
  have hc : q ≫ M.carrier.ι = j ≫ b ≫ T.ι := by
    calc
      _ = (q ≫ inc) ≫ T.ι :=
        ((Category.assoc _ _ _).trans (q ≫= Subfunctor.homOfLe_ι _)).symm
      _ = (j ≫ b) ≫ T.ι := cell.w =≫ T.ι
      _ = _ := Category.assoc _ _ _
  let square : CommSq (q ≫ M.lift) j p (b ≫ T.ι ≫ g) := ⟨by
    rw [Category.assoc, M.over_bottom, ← Category.assoc, hc, Category.assoc, Category.assoc]⟩
  let : HasLiftingProperty j p := hboundary a
  let l : T.toFunctor ⟶ X := cell.desc M.lift square.lift square.fac_left.symm
  have hl : inc ≫ l = M.lift := cell.inl_desc _ _ _
  have hr : b ≫ l = square.lift := cell.inr_desc _ _ _
  have hov : l ≫ p = T.ι ≫ g := by
    apply cell.hom_ext
    · change inc ≫ l ≫ p = inc ≫ T.ι ≫ g
      rw [← Category.assoc, hl, M.over_bottom, ← Category.assoc inc, Subfunctor.homOfLe_ι]
    · rw [← Category.assoc, hr, square.fac_right]
  let N : PartialLift p f g :=
    ⟨T, M.contains.trans hMT.le, l,
      by rw [← inclusion_comp M.contains hMT.le, Category.assoc, hl, M.extends_top], hov⟩
  exact (not_le_of_gt hMT) (partialLift_carrier_mono (hM (show M ≤ N from ⟨hMT.le, hl⟩)))

set_option backward.isDefEq.respectTransparency false in
private theorem hasLiftingProperty_subfunctor (E : EilenbergZilber A)
    (hboundary : ∀ a : A, HasLiftingProperty (E.boundary a).uliftFunctorInclusion.{w} p) :
    HasLiftingProperty S.ι p where
  sq_hasLift {f g} sq := by
    obtain ⟨M, hM⟩ := exists_maximal_partialLift sq.w
    have htop := maximal_carrier_eq_top E hboundary M hM
    let : IsIso M.carrier.ι := by
      rw [htop]
      infer_instance
    have hi : S.ι ≫ inv M.carrier.ι = Subfunctor.homOfLe M.contains := by
      apply (cancel_mono M.carrier.ι).mp
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Subfunctor.homOfLe_ι]
    exact ⟨⟨⟨inv M.carrier.ι ≫ M.lift,
      by rw [← Category.assoc, hi, M.extends_top],
      by rw [Category.assoc, M.over_bottom, IsIso.inv_hom_id_assoc]⟩⟩⟩

/-- Right lifting against the actual lifted representable boundaries implies
right lifting against every monomorphism of Eilenberg–Zilber presheaves. -/
public theorem hasLiftingProperty_mono_of_boundary (E : EilenbergZilber A)
    (p : X ⟶ Y)
    (hboundary : ∀ a : A, HasLiftingProperty (E.boundary a).uliftFunctorInclusion.{w} p)
    {U V : Aᵒᵖ ⥤ Type (max w v)} (i : U ⟶ V) [Mono i] :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    let r := Subfunctor.toRange i
    let S := Subfunctor.range i
    have e : r ≫ S.ι = i := Subfunctor.toRange_ι i
    let : HasLiftingProperty S.ι p := hasLiftingProperty_subfunctor E hboundary
    have hr : inv r ≫ i = S.ι :=
      (inv r ≫= e.symm).trans (IsIso.inv_hom_id_assoc r S.ι)
    let sq' : CommSq (inv r ≫ f) S.ι p g :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hr]⟩
    exact ⟨⟨⟨sq'.lift,
      by
        calc
          _ = (r ≫ S.ι) ≫ sq'.lift := e.symm =≫ sq'.lift
          _ = r ≫ inv r ≫ f := (Category.assoc _ _ _).trans (r ≫= sq'.fac_left)
          _ = f := IsIso.hom_inv_id_assoc r f,
      sq'.fac_right⟩⟩⟩

end LeanFormalizations.EilenbergZilber
