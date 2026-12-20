import ZilberPink.TotalFamilyEnd
import ZilberPink.BoundaryFamilyRankLeaf

/-! Parameter transversality on a punctured line by vanishing
for the graded endomorphism system. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

open PlaneVariation HiggsGerm
variable {P : Finset ℂ} {p : Pole P} {V : Variation (AffineLine.model P) r}
  {x : punctured P} {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

def Horizontal (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r) (a : Fin r → ℤ) (s : E) :=
  ∀ z U, Branch H U (s,z) → ∀ v, velocity (flat U F) v (s,z) ∈ endFiltration a (flat U F (s,z)) (-1)

theorem horizontal_of_ends (h : Center H s F x R) (hf : ∀ᶠ y in 𝓝 s, Fiberwise H F V.label Γ y)
    (hv : EndVanishing V) (U : Motion H s P)
    (ht : ∀ p, ∃ T, H.Link s (U.chart p) T ∧ Nonempty (EndTest (V.endBasis (line_curve P) p) R (U.chart p) T F)) :
    Horizontal H F V.label s := by
  haveI := h.pathConnected
  have hk := hf.self_of_nhds
  have hr : ReturnLevel H Γ s := hf.mono fun _ h => h.returns
  have hg (z : ℂ) (hz : z ∉ P) : ∃ W, Branch H W (s,z) := by
    have ht : z ∈ H.D s := by rw [h.domain];exact hz
    obtain ⟨M,hm⟩ := hk.regular.exists_reached ht
    obtain ⟨W,ha,_,hh⟩ := hk.regular.branch hm
    exact ⟨W,ha,hh⟩
  intro z W hW v
  have hz := hW.2.self_of_nhds.2.1
  have hP : z ∈ punctured P := h.domain ▸ hz
  let G := drift H F s v.1
  have ha (z : ℂ) (hz : z ∉ P) : DifferentiableAt ℂ G z := by
    obtain ⟨B,hB⟩ := hg z hz
    have hh := hB.2.self_of_nhds.2.1
    exact (hB.analytic_drift hk.regular hr (hk.analytic _ hh) (hk.det _ hh) v.1).differentiableAt
  have hd : ∀ y p, MapsTo (Realization.covariant (H.coeff s) G (AffineLine.coord y)).mulVec
      (R.filtration y p) (R.filtration y (p-1)) := by
    intro y p
    obtain ⟨B,hB⟩ := hg _ (AffineLine.coord_notMem y)
    rw [h.flags,h.flags,sub_eq_add_neg]
    exact fiber_covariant h hf hB v.1 p
  have he (p : Pole P) : TransverseAt (R.bettiEnd G) (V.endBasis (line_curve P) p) := by
    obtain ⟨T,hT,⟨D⟩⟩ := ht p
    exact end_displacement D h (U.center p) (U.endMap p) hT hk hr v.1
  let y := AffineLine.of z hP
  have hu := hv.horizontal (R.infinitesimal_fieldEnd ha hd) he y
  have hh : R.fieldEnd G y ∈ step V.endomorphisms.label (V.endomorphisms.H y y) (-1) := by
    apply (EndHodge.step_iff (V.polarized _ _ (V.covers y)).basis _ _).mpr
    simpa only [Realization.fieldEnd,EndHodge.unpack_pack] using hu
  have hG : G z ∈ endFiltration V.label (F (s,z)) (-1) := by
    intro p
    have hp := (R.mem_fieldEnd G y (-1)).mp hh p
    rw [h.flags,h.flags] at hp
    exact hp
  have hb := hW.det hk.regular
  have hF := hk.det _ hz
  have hM := mem_conjugate (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hb)).ne_zero hG
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)] at hM
  have hv' : v = (v.1,0) + v.2 • (0,1) := by simp
  have hF' : (flat W F (s,z)).det ≠ 0 := det_flat hb hF
  rw [hv',velocity_add,velocity_smul,hW.displaced hk.regular hr (hk.analytic _ hz) hF]
  exact mem_sum hF' hM (mem_scale hF' (hk.fiber _ _ hW) _)

theorem horizontal_of_arithmetic {n h : ℕ} {v : Vec h} {C : Specialization.Chart v n} {f : E → Vec n}
    (hc : Center H s F x R) (hf : ∀ᶠ y in 𝓝 s, Fiberwise H F V.label Γ y) (hv : EndVanishing V)
    (U : Motion H s P) (ha : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (he : ∀ p, Nonempty (ArithmeticEnd C f H s (U.chart p) V.label F)) : Horizontal H F V.label s := by
  haveI := hc.pathConnected
  obtain ⟨T,hT⟩ := U.exists_links hf.self_of_nhds.regular (hf.mono fun _ h => h.returns)
  refine horizontal_of_ends hc hf hv U fun p => ?_
  obtain ⟨D,_⟩ := (he p).some.exists_test (V.endBasis (line_curve P) p) R ha h₀ (U.center p) (hT p)
  exact ⟨T p,hT p,⟨D⟩⟩

end
end ZilberPink.Fuchsian.TotalFamily
