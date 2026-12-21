import ZilberPink.CMFilling
import ZilberPink.CMSubmersiveRank
import ZilberPink.PairDropPowers
import ZilberPink.TRFrozen

/-!
# Full period dimension on the sources of a sum
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set Filter
open scoped Topology
noncomputable section

variable {A B C : ModelObj} {w : ℤ} {hb : B.M.StableOverAlgebraics}
    {U T : WeightedVariation B.M w}

/-- The system is locally represented by an equivariant pullback from
a stable source with full period dimension. The source system must
have the same weight. The map to the source need not be dominant. -/
def FillingSource (hb : B.M.StableOverAlgebraics) (U : WeightedVariation B.M w) : Prop :=
  ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (W : WeightedVariation A.M w)
    (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f),
    W.V.data.a (whole A.X) ≤ W.V.data.p (whole A.X) ∧
    (∀ σ y, f (hb.act σ y) = ha.act σ (f y)) ∧ (W.V.pullback hf).LocalHodgeRepresentation U.V

namespace FillingSource

theorem self (hb : B.M.StableOverAlgebraics) (h : U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X)) :
    FillingSource hb U := ⟨B,hb,U,id,B.M.regular_id,h,fun _ _ => rfl,.refl _⟩

theorem pull (h : FillingSource hb U) (ha : A.M.StableOverAlgebraics) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (he : ∀ σ y, f (ha.act σ y) = hb.act σ (f y)) :
    FillingSource ha (pullback hf U) := by
  obtain ⟨C,hc,W,g,hg,hr,hσ,hu⟩ := h
  exact ⟨C,hc,W,g ∘ f,hg.comp hf,hr,fun σ y => (congrArg g (he σ y)).trans (hσ σ _),hu.pullback hf⟩

private theorem full_product (V : WeightedVariation A.M w) (W : WeightedVariation C.M w)
    (hv : V.V.data.a (whole A.X) ≤ V.V.data.p (whole A.X))
    (hw : W.V.data.a (whole C.X) ≤ W.V.data.p (whole C.X)) :
    let R := V.V.productSum W.V (W.weight.trans V.weight.symm)
    R.data.a (whole (A.product C).X) ≤ R.data.p (whole (A.product C).X) := by
  intro R
  letI : Nonempty A.M.Points := ⟨A.M.point (Classical.arbitrary _)⟩
  letI : Nonempty C.M.Points := ⟨C.M.point (Classical.arbitrary _)⟩
  obtain ⟨x,hx⟩ := (V.V.dense_submersivePeriodAt hv).nonempty
  obtain ⟨y,hy⟩ := (W.V.dense_submersivePeriodAt hw).nonempty
  obtain ⟨d,L,F,hF,hr⟩ := V.V.productSum_submersivePeriodAt W.V (W.weight.trans V.weight.symm) hx hy
  exact hr.ge.trans (R.flagRank_le_period L.plot L.lands (L.center.symm ▸ R.covers _) hF)

/-- The independent product of the sources fills its domain.
No rank condition is imposed on the joint image of the maps. -/
theorem plus (hu : FillingSource hb U) (ht : FillingSource hb T) : FillingSource hb (U.plus T) := by
  obtain ⟨C,hc,W,f,hf,hW,he,hu'⟩ := hu
  obtain ⟨D,hd,V,g,hg,hV,ht',hv⟩ := ht
  let P := D.product C
  let R : WeightedVariation P.M w := ⟨_,V.V.productSum W.V (W.weight.trans V.weight.symm),W.weight⟩
  let i : B.X → P.X := fun y => ⟨g y,f y⟩
  have hi : B.M.RegularInCharts P.M i := hg.segreMk hf
  have hp : P.M.StableOverAlgebraics := D.M.stableOverAlgebraics_segre C.M hd hc
  have hσ (σ : ArithmeticAut) (y : B.X) : i (hb.act σ y) = hp.act σ (i y) :=
    (ProjectiveModel.Product.ext (ht' σ y) (he σ y)).trans (D.M.act_segre C.M hd hc σ (i y)).symm
  exact ⟨P,hp,R,i,hi,full_product V W hV hW,hσ,
    representation_plus (U:=pullback hf W) (W:=pullback hg V) hu' hv⟩

theorem list (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, FillingSource hb U) : FillingSource hb (sum L) := by
  induction L with
  | nil =>
    let V := (empty B.M w).V
    obtain ⟨x,_,he⟩ := (V.domain_isGreatest (whole B.X)).1
    have hv : V.pointOrbitRank x = 0 := by
      apply Filtered.rank_eq_zero_of_le
      intro T _
      rw [Subsingleton.elim (α:=Mat 0) T 0]
      exact Submodule.zero_mem _
    apply self
    change V.data.a (whole B.X) ≤ V.data.p (whole B.X)
    rw [←he,hv]
    exact Int.natCast_nonneg _
  | cons U L ih =>
    exact (h U (List.mem_cons_self ..)).plus (ih fun W hw => h W (List.mem_cons_of_mem _ hw))

theorem arithmetic (h : FillingSource hb U) : U.V.ArithmeticSpecials := by
  obtain ⟨C,hc,W,_,hf,hw,he,hU⟩ := h
  exact ((W.V.arithmetic_specials_of_filling hc hw).pullback hf hb hc he).representation hU

theorem square (h : FillingSource hb U) : PairDrop.SquareSpecials U := by
  let P := B.product B
  have hp : P.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have hf := h.pull hp (B.M.regular_fst B.M)
    (fun σ y => congrArg ProjectiveModel.Product.fst (B.M.act_segre B.M hb hb σ y))
  have hg := h.pull hp (B.M.regular_snd B.M)
    (fun σ y => congrArg ProjectiveModel.Product.snd (B.M.act_segre B.M hb hb σ y))
  exact (hg.plus hf).arithmetic

theorem powers (h : FillingSource hb U) (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    (D.joint B U n).V.ArithmeticSpecials := PairDrop.power_arithmetic _ hb h.square D hd n

end FillingSource

end
end ZilberPink.Coordinates.WeightedVariation
