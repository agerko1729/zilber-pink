import ZilberPink.PrescribedCurve
import ZilberPink.LevelReturnDimension
import ZilberPink.ListVanishing

/-!
# Persistence of varying curve equations on implicit systems
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)}
    {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {C : ℕ → PrescribedCurve n}

structure Low (I : Ultrafilter ℕ) (u : ℕ → ℕ) (C : ℕ → PrescribedCurve n) : Prop where
  eqs : LowHeightList I u (fun a => (C a).eqs)
  pole : LowHeight I u (fun a => (C a).pole)
  field : Subpower I (fun a => finrank ℚ (C a).J) u
  bounded : ∃ m, ∀ᶠ a in (I : Filter ℕ), (C a).complexity ≤ m

variable (D : Low I u C)
include D

theorem Low.prime (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ (C k).base) :
    ∀ᶠ k in (I : Filter ℕ), ∀ v ∈ PrimeChart.locus (N.prime k), eval v (C k).pole ≠ 0 → v ∈ (C k).base := by
  have h : ∀ᶠ k in (I : Filter ℕ), ∀ p ∈ (C k).eqs, p ∈ (N.prime k).asIdeal := by
    apply D.eqs.eventually_all
    intro f hf he
    apply (N.low_iff hu hf).mpr
    filter_upwards [hz] with k hz
    rcases he k with hp | hp
    · exact (((C k).equations _).mp hz).2 _ hp
    rw [hp,map_zero]
  exact h.mono fun k h v hv hn => ((C k).equations _).mpr ⟨hn,fun p hp => hv _ (h p hp)⟩

theorem Low.dimension_le_one (N : MaximalSystem I u z) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ (C k).base) :
    dimension N.s ≤ 1 := by
  obtain ⟨k,h,hz,h₀⟩ := ((D.prime N hu hz).and (hz.and N.system.zero)).exists
  let T := N.chart k
  have hv : z k ∈ T.regularOpen (C k).pole := by
    refine ⟨T.center_mem,?_⟩
    rw [map_mul,RingHom.map_det]
    exact mul_ne_zero (N.det k) (((C k).equations _).mp hz).1
  obtain ⟨ψ,q,hψ,_,hψ₀,hl,_⟩ := T.regularAt_open (C k).pole h₀ hv
  let f : Vec (dimension N.s) → Vec 1 := fun t _ => ψ t 0
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mp hψ _
  apply dim_le_of_isolated_fiber hf
  have ht' : Tendsto ψ (𝓝 0) (𝓝 (z k)) := hψ₀ ▸ hψ.continuousAt.tendsto
  let S := {v ∈ (C k).base | v 0 = z k 0} \ {z k}
  have hc : IsClosed S := (((C k).finite_fiber _).subset diff_subset).isClosed
  filter_upwards [hl,ht'.eventually (hc.isOpen_compl.eventually_mem (show z k ∉ S from fun h => h.2 rfl))]
    with t h' ht he
  have he' : ψ t 0 = z k 0 := (congrFun he 0).trans (congrFun hψ₀ 0)
  have hp := h'.1.2
  rw [map_mul,mul_ne_zero_iff] at hp
  have hh : ψ t = z k := not_not.mp (fun hn => ht ⟨⟨h _ h'.1.1 hp.2,he'⟩,hn⟩)
  exact (h'.2.symm.trans (congrArg q (hh.trans hψ₀.symm))).trans hl.self_of_nhds.2

end PrescribedCurve
end
end ZilberPink.Coordinates
