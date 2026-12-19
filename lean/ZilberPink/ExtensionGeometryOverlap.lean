import ZilberPink.ExtensionGeometryPatch
import ZilberPink.ExtensionGeometryMarked

/-!
# Extending the change of marking

Transport inside the punctured overlap determines a
single transition at its center, even if omitted.
-/

namespace ZilberPink.Coordinates.Variation.PunctureMark

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r} (P L K : V.PunctureMark) {x : X}

def Agrees (x : X) (e : RationalChange r) : Prop :=
  M.Near x fun y => ∀ h : y ∈ U, P.mark ⟨y,h⟩ * (L.mark ⟨y,h⟩)⁻¹ = e

theorem near (hx : x ∈ P.W) : M.Near x (· ∈ P.W) := (M.isOpen_points_iff _).mp P.isOpen _ hx

variable [IrreducibleSpace X] [Nonempty U]

theorem agrees_unique {e f : RationalChange r} (he : P.Agrees L x e) (hf : P.Agrees L x f) : e = f := by
  obtain ⟨_,hy,h₁,h₂⟩ := M.exists_in_open_near ho (nonempty_coe_sort.mp inferInstance) (he.and hf)
  exact (h₁ hy).symm.trans (h₂ hy)

theorem exists_agrees (hs : M.Smooth) (hp : x ∈ P.W) (hl : x ∈ L.W) : ∃ e, P.Agrees L x e := by
  obtain ⟨D,hD,hx,_,hpaths⟩ := exists_join_puncture (ho := ho) hs (W := P.W ∩ L.W) ((P.near hp).and (L.near hl))
  have hnear := (M.isOpen_points_iff _).mp hD _ hx
  obtain ⟨u,hu,hu'⟩ := M.exists_in_open_near ho (nonempty_coe_sort.mp inferInstance) hnear
  let y : U := ⟨u,hu⟩
  refine ⟨P.mark y * (L.mark y)⁻¹,hnear.mono fun v hv hv' => ?_⟩
  obtain ⟨γ,hγ⟩ := hpaths ⟨v,hv'⟩ y hv hu'
  rw [← P.parallel _ _ γ (fun t => (hγ t).1),← L.parallel _ _ γ (fun t => (hγ t).2),
    mul_inv_rev,mul_assoc,mul_inv_cancel_left]

noncomputable def overlap (hs : M.Smooth) (x : X) : RationalChange r := by
  classical
  exact if h : x ∈ P.W ∩ L.W then (P.exists_agrees L hs h.1 h.2).choose else 1

variable (hs : M.Smooth)

theorem agrees (hp : x ∈ P.W) (hl : x ∈ L.W) : P.Agrees L x (P.overlap L hs x) := by
  rw [overlap,dif_pos (show x ∈ P.W ∩ L.W from ⟨hp,hl⟩)]
  exact (P.exists_agrees L hs hp hl).choose_spec

theorem locallyConstant (hp : x ∈ P.W) (hl : x ∈ L.W) :
    M.Near x fun y => P.overlap L hs y = P.overlap L hs x :=
  (((P.near hp).and (L.near hl)).and (P.agrees L hs hp hl).near).mono
    fun _ hy => P.agrees_unique L (P.agrees L hs hy.1.1 hy.1.2) hy.2

theorem overlap_val (y : U) (hp : y.val ∈ P.W) (hl : y.val ∈ L.W) :
    P.overlap L hs y.val = P.mark y * (L.mark y)⁻¹ := ((P.agrees L hs hp hl).self y.property).symm

theorem overlap_self (hp : x ∈ P.W) : P.overlap P hs x = 1 :=
  P.agrees_unique P (P.agrees P hs hp hp) ((P.near hp).mono fun _ _ _ => mul_inv_cancel _)

theorem cocycle (hp : x ∈ P.W) (hl : x ∈ L.W) (hk : x ∈ K.W) :
    P.overlap L hs x * L.overlap K hs x = P.overlap K hs x := by
  refine P.agrees_unique K ?_ (P.agrees K hs hp hk)
  apply ((P.agrees L hs hp hl).and (L.agrees K hs hl hk)).mono
  intro y hy hu
  rw [← hy.1 hu,← hy.2 hu,mul_assoc,inv_mul_cancel_left]

theorem overlap_inv (hp : x ∈ P.W) (hl : x ∈ L.W) : (P.overlap L hs x)⁻¹ = L.overlap P hs x :=
  inv_eq_of_mul_eq_one_right ((P.cocycle L P hs hp hl hp).trans (P.overlap_self hs hp))

theorem integral_isometry (hp : x ∈ P.W) (hl : x ∈ L.W) :
    let e := P.overlap L hs x
    e.integral ∧ ∀ v u, pairing P.Q (e.l.mulVec v) (e.l.mulVec u) = pairing L.Q v u := by
  obtain ⟨t,ht,⟨hp',hl'⟩,he⟩ := M.exists_in_open_near ho (nonempty_coe_sort.mp inferInstance)
    (((P.near hp).and (L.near hl)).and (P.agrees L hs hp hl))
  let y : U := ⟨t,ht⟩
  dsimp only
  rw [← he ht]
  have hi := L.integral y hl'
  refine ⟨RationalChange.integral_comp (P.integral y hp') ⟨hi.2,hi.1⟩,fun v u => ?_⟩
  rw [RationalChange.mul_l,RationalChange.inv_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    P.isometry _ hp',← L.isometry _ hl',Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(L.mark y).lv]
  simp

theorem overlap_piece (y : U) (hp : y.val ∈ P.W) (hl : y.val ∈ L.W) (p : ℤ) :
    (P.overlap L hs y.val).l.mulVec '' piece V.label (L.H y) p = piece V.label (P.H y) p := by
  rw [P.overlap_val L hs y hp hl,← L.piece_eq y hl,← RationalChange.comp_image]
  change ((P.mark y * (L.mark y)⁻¹) * L.mark y).l.mulVec '' _ = _
  rw [inv_mul_cancel_right,P.piece_eq y hp]

end ZilberPink.Coordinates.Variation.PunctureMark
