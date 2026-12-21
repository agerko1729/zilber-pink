import ZilberPink.CMSubmersive
import ZilberPink.CMOrbitDensity
import ZilberPink.CMDominantMatch
import ZilberPink.BKUCrossArithmetic
import ZilberPink.BKUFieldDescent
import ZilberPink.MovingFieldGeneric

/-!
# Arithmetic descent for variations with full period dimension

Critical points are allowed. A rational translate carries the marked
flag to one attained at a submersive point. A dominant correspondence
through the two points has minimal joint orbit dimension. On its
arithmetic envelope both projections preserve orbit dimension. This
transfers equality of the orbit dimensions at a point and on its
arithmetic envelope back to the original, possibly critical, point.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

section Translate

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)

local notation "G" => V.genericGroup x
local notation "O" => orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)

private theorem orbit_dense {C : Mat r} (hC : C ∈ O) :
    O ⊆ closure {D ∈ O | ∃ e : RationalChange r, e.l ∈ realIdentityGroup G ∧
      ∀ p, step V.label (e.l * C) p = step V.label D p} := by
  have hG := V.rational_genericGroup B.smooth x
  have hQ := V.genericGroup_le_similitudeGroup B.smooth x
  have hB := V.polarized x x (V.covers x)
  obtain ⟨_,T,hT,he⟩ := hC
  have hb := hB.of_real_similitude_group hQ hT
  have ht := RationalOrbit.torus_translate hG hB.basis (V.torus_subset_genericGroup x)
    (realIdentityGroup_subset hT)
  have hd := RationalOrbit.dense_flags hG hb ht hQ
  have hh : T * V.H x x ∈ O := ⟨hb.basis,T,hT,fun _ => rfl⟩
  rw [hG.orbitFrames_eq_of_mem_real hB.basis hh] at hd
  refine hd.trans (closure_mono ?_)
  rintro D ⟨hD,e,he',hm⟩
  exact ⟨hD,e,he',fun p => (step_mul_congr e.l (he p)).trans (hm p)⟩

/-- The initial flag need only belong to the marked domain.
It need not occur as a value of the period map. -/
theorem exists_submersive_translate {C : Mat r} (hC : C ∈ O)
    (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    ∃ y ∈ V.patch x, V.SubmersivePeriodAt y ∧ B.M.Near y (fun u => V.H x u ∈ O) ∧
      ∃ e : RationalChange r, e.l ∈ realIdentityGroup G ∧
        ∀ p, step V.label (e.l * C) p = step V.label (V.H x y) p := by
  have hG := V.rational_genericGroup B.smooth x
  have hT := V.torus_subset_genericGroup x
  have hH := V.polarized x x (V.covers x)
  have hdense := V.orbit_dense x hC
  have hh := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hh
  have hO : B.M.Near x fun y => V.H x y ∈ O :=
    (hh.and (V.near_real_orbit_of_subset B.smooth (V.covers x) hG (pointGroup_le _ _ _ hG hT))).mono
      fun y hu => hu.2 (hu.1 (mem_univ y)).2
  obtain ⟨z,⟨hz,hz'⟩,hr⟩ := V.exists_regularCM_near h ((V.openPatch x x (V.covers x)).and hO.near)
  obtain ⟨P⟩ := B.smooth.2.exists_local_plot z
  have hc : P.g 0 ∈ V.patch x := P.center.symm ▸ hz
  obtain ⟨F,hF⟩ := V.transversality x _ _ P.plot (P.plot.eventually_of_near (V.openPatch _ _ hc))
  have aF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hk := h.trans_eq (hr.2 _ P x hz F hF).symm
  have hs := V.submersivePeriodAt_of_plot P.plot hc hF hk
  have hgm : B.M.Near (P.g 0) (fun y => V.H x y ∈ O) := P.center.symm ▸ hz'
  have hA : ∀ᶠ t in 𝓝 0, F t ∈ O := (hF.flags.and (P.plot.eventually_of_near hgm)).mono
    fun _ u => mem_orbitFrames_of_step_eq u.1.1 u.1.2 u.2
  have ht := hG.regularAt_realOrbit_of_mem hH hT hA.self_of_nhds
  rw [←domain_eq_generic_rank V x] at ht
  obtain ⟨q,hq,hq₀,he⟩ := exists_orbitFlags_section ht aF hA (by omega)
  have hnear := (V.openPatch x _ hc).and ((V.near_submersivePeriodAt hs).and hgm.near)
  have hlim : Tendsto q (𝓝 (F 0)) (𝓝 0) := by simpa only [hq₀] using hq.continuousAt.tendsto
  have hf := hlim.eventually ((P.plot.eventually_of_near hnear).and hF.flags)
  obtain ⟨D,⟨hD,e,hE,hm⟩,he',⟨hy,hsub,hglob⟩,_,hflags⟩ :=
    ((mem_closure_iff_frequently.mp (hdense hA.self_of_nhds)).and_eventually (he.and hf)).exists
  exact ⟨P.g (q D),hy,hsub,hglob,e,hE,
    fun p => (hm p).trans ((he' hD p).trans (hflags p))⟩

/-- A rational translate of the marked flag occurs at a point of full
differential rank, even if the original point is critical. -/
theorem exists_regular_translate (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    ∃ y ∈ V.patch x, V.SubmersivePeriodAt y ∧ B.M.Near y (fun u => V.H x u ∈ O) ∧
      ∃ e : RationalChange r, e.l ∈ G ∧ ReturnLocus.Match V x e ⟨x,y⟩ := by
  have hG := V.rational_genericGroup B.smooth x
  have hx := hG.mem_real_orbit_self (a:=V.label) (V.polarized x x (V.covers x)).basis
  obtain ⟨y,hy,hs,hg,e,he,hm⟩ := V.exists_submersive_translate x hx h
  exact ⟨y,hy,hs,hg,e,realIdentityGroup_subset he,hm⟩

end Translate
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    (hb : B.M.StableOverAlgebraics) {x y : B.X} {Y : Subvariety (B.product B).X}

/-- A dominant correspondence of minimal Hodge orbit dimension
preserves point orbit dimensions and those of arithmetic envelopes. -/
theorem same_ranks_of_correspondence
    (hxy : (⟨x,y⟩ : (B.product B).X) ∈ (Y : Set (B.product B).X))
    (hr : (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X))
    (hf : (B.M.regular_fst B.M).imageClosure Y = whole B.X)
    (hg : (B.M.regular_snd B.M).imageClosure Y = whole B.X) :
    V.pointOrbitRank x = V.pointOrbitRank y ∧
      V.data.a (hb.envelope (point x)) = V.data.a (hb.envelope (point y)) := by
  let C := B.product B
  let a : C.X := ⟨x,y⟩
  let hc : C.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let E := hc.envelope Y
  let W : Variation C.M (r+r) := V.productSum V rfl
  let f : C.M.RegularInCharts B.M (fun t : C.X => t.fst) := B.M.regular_fst B.M
  let g : C.M.RegularInCharts B.M (fun t : C.X => t.snd) := B.M.regular_snd B.M
  let U := V.pullback f
  let T := V.pullback g
  have hu : W.LocalHodgeRepresentation U := (T.directSum_quotient_right U rfl).representation
  have ht : W.LocalHodgeRepresentation T := (T.directSum_quotient_left U rfl).representation
  have he : W.data.a E ≤ V.data.a (whole B.X) := (V.product_envelope_eq V rfl hc hf hg).trans_le hr
  have h₁ : V.data.a (whole B.X) ≤ U.data.a E := by
    have h := U.domain_mono (hc.le_envelope Y)
    rw [(V.pullback_ranks f B.smooth Y).2,show f.imageClosure Y = whole B.X from hf] at h
    exact h
  have h₂ : V.data.a (whole B.X) ≤ T.data.a E := by
    have h := T.domain_mono (hc.le_envelope Y)
    rw [(V.pullback_ranks g B.smooth Y).2,show g.imageClosure Y = whole B.X from hg] at h
    exact h
  have hd (Z : Subvariety C.X) (hz : Z ≤ E) : U.data.a Z = T.data.a Z := by
    have hU := hu.increment C.smooth hz
    have hT := ht.increment C.smooth hz
    have kU := hu.orbit_le Z
    have kT := ht.orbit_le Z
    omega
  have hpt : point a ≤ E := singleton_subset_iff.mpr (hc.le_envelope Y hxy)
  have hp := hd _ hpt
  rw [domain_point,domain_point] at hp
  refine ⟨hp,?_⟩
  have hleft (σ) (t : C.X) : (hc.act σ t).fst = hb.act σ t.fst :=
    congrArg (fun t : C.X => t.fst) (B.M.act_segre B.M hb hb σ t)
  have hright (σ) (t : C.X) : (hc.act σ t).snd = hb.act σ t.snd :=
    congrArg (fun t : C.X => t.snd) (B.M.act_segre B.M hb hb σ t)
  have h := hd _ (hc.envelope_le (hc.envelope_defined Y) hpt)
  exact (V.point_envelope_pullback hb hc f hleft a).symm.trans
    (h.trans (V.point_envelope_pullback hb hc g hright a))

include hb in
/-- At full period dimension every special subvariety on a stable
model descends to the algebraic numbers, including one contained
in the critical locus of the period map. -/
theorem arithmetic_specials_of_filling (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    V.ArithmeticSpecials := by
  apply (arithmeticSpecials_iff_point_envelope hb).mpr
  intro u
  obtain ⟨v,hv,hs,ho,e,he,hm⟩ := V.exists_regular_translate u h
  obtain ⟨Z,_,hr,hz,hf,hg⟩ := V.exists_dominant_match hv hs ho e he hm
  obtain ⟨h₁,h₂⟩ := V.same_ranks_of_correspondence hb hz hr hf hg
  exact h₁.trans ((V.envelope_of_submersion hb hs).symm.trans h₂.symm)

end
end ZilberPink.Coordinates.Variation
