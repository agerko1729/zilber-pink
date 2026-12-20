import ZilberPink.SmoothPiece
import ZilberPink.ABZAction
import ZilberPink.ZariskiDensity

/-!
# Smooth pieces of conjugate varieties

Use the open detected by coordinate collisions. Its definition is
algebraic and transports even when the subvariety itself moves under a
field automorphism. Each piece is classically dense in its own variety.
-/

namespace ZilberPink.Coordinates.AnchorSpread

open Set Topology ProjectiveModel Function
noncomputable section

def piece (B : ModelObj) (Y : Subvariety B.X) : SmoothPiece B Y := by
  let U := B.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen U := B.M.isOpen_goodCoordinates _ _
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho (B.M.exists_goodCoordinates Y))
  let A : ModelObj := ⟨_,B.n,B.M.onOpenClosed ho Y.isClosed,
    (B.M.smooth_on_goodCoordinates ho inter_subset_left).smooth⟩
  exact ⟨A,Subtype.val,(B.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    IsEmbedding.subtypeVal,U,ho,Subtype.range_val⟩

theorem same (B : ModelObj) (Y : Subvariety B.X) :
    (piece B Y).B.M.SameCoordinates B.M (piece B Y).val :=
  B.M.sameCoordinates_onOpenClosed (piece B Y).isOpen Y.isClosed

variable {B : ModelObj} {Y : Subvariety B.X} {x : B.X}

theorem mem_closure_range (P : SmoothPiece B Y) (hx : x ∈ (Y : Set B.X)) :
    B.M.point x ∈ closure (range P.regular.onPoints) := by
  obtain ⟨t,ht,ht'⟩ := P.nonempty
  have hn : ¬ (Y : Set B.X) ⊆ P.Uᶜ := fun h => h ht' ht
  have hc : B.M.point x ∈ closure (B.M.value ⁻¹' ((Y : Set B.X) \ P.Uᶜ)) := by
    rw [B.M.closure_diff P.isOpen.isClosed_compl hn]
    exact hx
  refine closure_mono ?_ hc
  rintro z ⟨hy,hu⟩
  obtain ⟨a,ha⟩ := P.range_val.symm.subset ⟨not_not.mp hu,hy⟩
  exact ⟨P.B.M.point a,congrArg B.M.point ha⟩

theorem mem_conjugate (hb : B.M.StableOverAlgebraics) (hx : x ∈ (Y : Set B.X))
    (ha : Chow.DefinedOverAlgebraics B.M.chow {x}) (σ : ArithmeticAut) :
    x ∈ (subvarietyAction (hb.act σ) Y : Set B.X) := by
  have he : hb.act σ x = x := by simpa using hb.image_eq_of_definedOverAlgebraics ha σ
  exact ⟨x,hx,he⟩

private theorem maps_collisions (hb : B.M.StableOverAlgebraics)
    (σ : ArithmeticAut) {S T : Set B.X} (h : MapsTo (hb.act σ) S T)
    (j : Fin B.n) {d : ℕ} (q : Fin d → Fin B.n) :
    MapsTo ((B.M.stableOverAlgebraics_segre B.M hb hb).act σ)
      (B.M.collisions S j q) (B.M.collisions T j q) := by
  rintro t ⟨hs,ht,hu,hv,he,hn⟩
  obtain ⟨hu',h₁⟩ := hb.chart_act σ hu
  obtain ⟨hv',h₂⟩ := hb.chart_act σ hv
  rw [B.M.act_segre B.M hb hb]
  refine ⟨h hs,h ht,hu',hv',?_,(hb.act σ).injective.ne hn⟩
  change B.M.chart j (hb.act σ t.fst) ∘ q = B.M.chart j (hb.act σ t.snd) ∘ q
  rw [h₁,h₂,Function.comp_assoc,Function.comp_assoc,he]

private theorem maps_good (hb : B.M.StableOverAlgebraics)
    (σ : ArithmeticAut) {S T : Set B.X} (h : MapsTo (hb.act σ.symm) T S) (d : ℕ) :
    MapsTo (hb.act σ) (B.M.goodCoordinates S d) (B.M.goodCoordinates T d) := by
  rintro x ⟨j,q,hj,hn⟩
  refine ⟨j,q,(hb.chart_act σ hj).1,fun he => hn ?_⟩
  have hm := (maps_collisions hb σ.symm h j q).closure
    ((B.M.stableOverAlgebraics_segre B.M hb hb).act σ.symm).continuous he
  rw [B.M.act_segre B.M hb hb,hb.act_symm] at hm
  simpa only [Homeomorph.symm_apply_apply] using hm

theorem image_range (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X) (σ : ArithmeticAut) :
    hb.act σ '' range (piece B Y).val = range (piece B (subvarietyAction (hb.act σ) Y)).val := by
  let Z := subvarietyAction (hb.act σ) Y
  have h : MapsTo (hb.act σ) (Y : Set B.X) (Z : Set B.X) := fun _ ht => ⟨_,ht,rfl⟩
  have h' : MapsTo (hb.act σ.symm) (Z : Set B.X) (Y : Set B.X) := by
    rintro _ ⟨u,hu,rfl⟩
    rwa [hb.act_symm,Homeomorph.symm_apply_apply]
  have hd : Order.height Z = Order.height Y := Order.height_orderIso _ _
  rw [(piece B Y).range_val,(piece B Z).range_val]
  change hb.act σ '' (B.M.goodCoordinates Y (Order.height Y).toNat ∩ (Y : Set B.X)) =
    B.M.goodCoordinates Z (Order.height Z).toNat ∩ (Z : Set B.X)
  rw [hd]
  apply Subset.antisymm
  · rintro _ ⟨u,⟨hu,hy⟩,rfl⟩
    exact ⟨maps_good hb σ h' _ hu,h hy⟩
  rintro t ⟨ht,hz⟩
  refine ⟨hb.act σ.symm t,⟨maps_good hb σ.symm h _ ht,h' hz⟩,?_⟩
  rw [hb.act_symm,Homeomorph.apply_symm_apply]

end
end ZilberPink.Coordinates.AnchorSpread
