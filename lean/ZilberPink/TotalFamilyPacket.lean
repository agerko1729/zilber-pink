import ZilberPink.BoundaryFamilyRankPacket
import ZilberPink.TotalFamilyLeaf
import ZilberPink.TotalFamilyRestriction
import ZilberPink.TotalFamilySimple

/-! The integral polarized variation on the analytic total space
above the joint level of monodromy and polarization. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates PlaneVariation LogDegree PlaneFlag PathCover FrameTuple FreeCoordinates
open ArithmeticKernel RealizedFamily BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l h n e : ℕ} {P : Finset ℂ} {x : punctured P} {d : Fin r → ℤ}
    {p : Vec (h+r*r)} {C : Specialization.Chart p n} {v : Vec h → Fin l → ℂ}
    {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)}

open TotalFamily

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)
  {k : ℕ} {f : Vec k → Vec n} {s : Vec k}

include H in
theorem HodgeChart.total_leaf (hf : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (hl : ∀ᶠ y in 𝓝 s, BettiLevel S C W Q e V N (f y))
    (hv : NoHighFixed V.endomorphisms (AffineLine.of x.val x.property)) :
    ∃ O : Set (Vec k), s ∈ O ∧ AnalyticOnNhd ℂ f O ∧ (∀ y ∈ O, BettiLevel S C W Q e V N (f y)) ∧
      Atlas ((family C W v x.val N).reparam f) (reparam f (flags C B)) V.weight V.label
        (form V x) (RealizedFamily.group V x) O := by
  let A := family C W v x.val N
  let Z := flags C B
  let T := A.reparam f
  let G := reparam f Z
  let Γ := RealizedFamily.group V x
  let D := H.splitProfile
  have hT : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  have hA : ∀ᶠ y in 𝓝 s, Actual T G V.weight V.label (form V x) (D.points (f y)) y := by
    filter_upwards [hT.eventually H.supports_near,hl] with y hy hl
    exact ⟨rfl,hy hl⟩
  have hF : ∀ᶠ y in 𝓝 s, Fiberwise T G V.label Γ y := by
    filter_upwards [hA,hf.eventually_analyticAt,hT.eventually H.regular_family,hl,
      hT.eventually H.nearby,hT.eventually C.analytic.eventually_analyticAt] with y hA hf hr he hu hC
    have hr' := hr.reparam hf rfl
    have ha := hr.fibers.self_of_nhds.1
    have hm := (he.matches H.mark hu.2.1 ha).returns hu.2.1 ha hr.det
    apply hA.fiberwise hr' hm
    · intro z _
      exact (flags_analytic hC B z).comp_of_eq ((hf.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
    exact fun z _ => hu.2.2.basis z
  obtain ⟨R,hR,ha⟩ := H.realized
  have hc : Center A 0 Z x R := ⟨congrArg punctured H.central,rfl,hR.symm,ha⟩
  obtain ⟨R',hc'⟩ := hc.reparam h₀
  have ht : TotalFamily.Test T G V.label s := (test_iff hc').mpr hv
  have hu := horizontal_leaf D hf h₀ ht hF hA
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hl.and (hF.and (hu.and (H.polar_leaf hf h₀ hl)))))
  refine ⟨Metric.ball s δ,Metric.mem_ball_self hδ,fun _ hy => (hh hy).1,fun _ hy => (hh hy).2.1,?_⟩
  exact ⟨Metric.isOpen_ball,fun y _ => pathConnected_punctured (D.points (f y)),fun _ hy => (hh hy).2.2.1,
    group_integral V x,group_isometry V x,fun _ hy => (hh hy).2.2.2.2,fun _ hy => (hh hy).2.2.2.1⟩

def HodgeChart.HasTotalSlice (_H : HodgeChart C W Q B v e V x N S) :=
  ∃ (k : ℕ) (b : Vec k → Vec n) (q : Vec n → Vec k) (O : Set (Vec k)),
    q 0 ∈ O ∧ b (q 0) = 0 ∧ AnalyticAt ℂ q 0 ∧ AnalyticOnNhd ℂ b O ∧
    (∀ y ∈ O, BettiLevel S C W Q e V N (b y)) ∧ (∀ᶠ y in 𝓝 (q 0), q (b y) = y) ∧
    (∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → q t ∈ O ∧ b (q t) = t) ∧
    Atlas ((family C W v x.val N).reparam b) (reparam b (flags C B)) V.weight V.label
      (form V x) (RealizedFamily.group V x) O

theorem HodgeChart.total_slice (hv : NoHighFixed V.endomorphisms (AffineLine.of x.val x.property)) :
    H.HasTotalSlice := by
  obtain ⟨k,s,L,_,hh⟩ := (H.separation.1 _ C.g (chart_coordinate C)).1
  obtain ⟨b,hb,hb₀,hm,he⟩ := hh.self_of_nhds.2.2.2
  let q := select s ∘ C.g
  have hq : AnalyticAt ℂ q 0 := ((select s).analyticAt _).comp C.analytic
  have hu : Tendsto b (𝓝 (q 0)) (𝓝 0) := by simpa only [hb₀,q,Function.comp_apply] using hb.continuousAt.tendsto
  obtain ⟨O,hO,ha,hl,hA⟩ := H.total_leaf hb hb₀ (hm.mono fun y hy => (H.level.eq_iff _).mp hy.1) hv
  refine ⟨k,b,q,O,hO,hb₀,hq,ha,hl,hm.mono (fun _ hy => hy.2),?_,hA⟩
  filter_upwards [he,C.coords,(hu.comp hq.continuousAt.tendsto).eventually C.coords,
    hq.continuousAt.eventually (hA.opened.eventually_mem hO)] with t he h₁ h₂ hO hl
  refine ⟨hO,?_⟩
  have h' : C.g (b (q t)) = C.g t := he ((H.level.eq_iff _).mpr hl)
  change C.g (b (q t)) ∘ C.idx = _ at h₂
  rw [h',h₁] at h₂
  exact (add_left_cancel h₂).symm

theorem HodgeChart.total_slice_of_full {z : AffineLine.Space P}
    (hv : V.FullMonodromyLie (AffineLine.smooth P) z) : H.HasTotalSlice :=
  H.total_slice (noHighFixed_of_full rfl hv.endomorphisms _)

theorem HodgeChart.total_slice_of_irreducible
    (hv : Scott.Irreducible (V.piMatrices ((AffineLine.model P).point (AffineLine.of x.val x.property)))) :
    H.HasTotalSlice :=
  H.total_slice (noHighFixed_of_irreducible hv)

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
