import ZilberPink.BKUAnchorMinimum
import ZilberPink.BKUReturnProductRank

/-!
# Growth of orbit gain along an optimal slice

The arithmetic envelope of a subvariety in a fiber gains at least
the envelope dimension of the base point. Thus an optimum whose
orbit gain does not exceed the gain at that point attains the
minimum change of defect.
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Set ProjectiveModel OwnEnvelope
noncomputable section
variable {A B : ModelObj} {r s m : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {U : Variation A.M r} {V : Variation B.M s} {W : Variation (A.product B).M m}
    (hu : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hv : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M)))
    {C : Set (A.product B).X} (t : A.X) {S : Set B.X} (hS : ∀ x, (⟨t,x⟩ : (A.product B).X) ∈ C ↔ x ∈ S)

local instance : T1Space (A.M.Product B.M) := (A.M.segre B.M).t1

include hv hS in
theorem slice_optimal {Z : Subvariety B.X} (hz : Z ∈ optima V.data.e (inside S)) (hs : IsClosed S) :
    A.M.productVariety B.M (ZilberPink.point t) Z ∈
      optima W.data.e (inside (C ∩ Product.fst ⁻¹' {t})) := by
  let g : (A.product B).M.RegularInCharts B.M (fun z => z.snd) := A.M.regular_snd B.M
  let K : Subvariety (A.product B).X := A.M.productVariety B.M (ZilberPink.point t) Z
  change K ∈ _
  have hk : g.imageClosure K = Z := product_image_snd _ _
  have hd : sdim K = sdim Z := (A.M.sdim_productVariety B.M _ Z).trans (by rw [A.point_dim,zero_add])
  refine ⟨?_,fun Y hY hlt => ?_⟩
  · rintro ⟨u,x⟩ ⟨rfl,hx⟩
    exact ⟨(hS x).mpr (hz.1 hx),rfl⟩
  have hy : g.imageClosure Y ∈ inside S := by
    apply closure_minimal _ hs
    rintro _ ⟨⟨u,x⟩,hx,rfl⟩
    obtain ⟨hc,rfl⟩ := hY hx
    exact (hS x).mp hc
  have hl : Y ≤ A.M.productVariety B.M (ZilberPink.point t) (g.imageClosure Y) :=
    fun y hy => ⟨(hY hy).2,subset_closure ⟨y,hy,rfl⟩⟩
  have hm : sdim Y ≤ sdim (g.imageClosure Y) := by
    refine ((sdim_strictMono (A.product B).smooth.1).monotone hl).trans_eq ?_
    exact (A.M.sdim_productVariety B.M _ _).trans (by rw [A.point_dim,zero_add])
  have hle : Z ≤ g.imageClosure Y := hk.ge.trans (closure_mono (image_mono hlt.le))
  have hn : Z ≠ g.imageClosure Y := by
    intro he
    rw [← he] at hl
    exact hlt.not_ge hl
  have he := hz.2 _ hy (lt_of_le_of_ne hle hn)
  have hi := hv.increment (A.product B).smooth hlt.le
  change W.data.a K - (V.pullback g).data.a K ≤ W.data.a Y - (V.pullback g).data.a Y at hi
  rw [(V.pullback_ranks g B.smooth K).2,hk,(V.pullback_ranks g B.smooth Y).2] at hi
  simp only [Variation.source_defect_sdim] at he ⊢
  omega

include hu hv hS in
theorem finite_slice_gain (hc : Chow.DefinedOverAlgebraics (A.product B).M.chow C)
    (hs : IsClosed S)
    (hp : (optima W.data.e ((A.product B).M.arithmeticInside
      (C ∩ Product.fst ⁻¹' (ha.envelope (ZilberPink.point t) : Set A.X)))).Finite) :
    {Z ∈ optima V.data.e (inside S) |
      W.envelopeGain (B:=A.product B) (A.M.stableOverAlgebraics_segre B.M ha hb)
        (A.M.productVariety B.M (ZilberPink.point t) Z) ≤ U.envelopeGain ha (ZilberPink.point t)}.Finite := by
  let f : (A.product B).M.RegularInCharts A.M (fun z => z.fst) := A.M.regular_fst B.M
  let hh : (A.product B).M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  have he (σ : ArithmeticAut) (x : (A.product B).X) : (hh.act σ x).fst = ha.act σ x.fst :=
    congrArg Product.fst (A.M.act_segre B.M ha hb σ x)
  have ht := finite_minimum (A:=A.product B) (B:=A) hh ha f he hu hc hp
  let j : Subvariety B.X → Subvariety (A.product B).X := A.M.productVariety B.M (ZilberPink.point t)
  have hi : Function.Injective j :=
    (show Function.LeftInverse (A.M.regular_snd B.M).imageClosure j from fun _ => product_image_snd _ _).injective
  refine (ht.preimage hi.injOn).subset ?_
  rintro Z ⟨hZ,hg⟩
  refine ⟨slice_optimal (A:=A) (B:=B) hv t hS hZ hs,?_⟩
  have hdim := f.dimension_gain_envelope hh ha he (j Z)
  rw [show f.imageClosure (j Z) = ZilberPink.point t from product_image_fst _ _,A.point_dim] at hdim
  change W.envelopeGain (B:=A.product B) hh (j Z) ≤ _ at hg
  unfold Variation.envelopeGain at hg
  rw [U.domain_point] at hg
  unfold excess
  simp only [Variation.source_defect_sdim]
  omega

end
end ZilberPink.Coordinates.RelativeExcess
