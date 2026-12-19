import ZilberPink.ADCDisk

/-!
# The projected locus along punctured disks

Lift all sheets after one power substitution. A finite
union of tests which stabilize also stabilizes.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

namespace CoverProjection

variable (F : M.CoverProjection d)

theorem holomorphicCurve_lift {s : ℂ → F.region} {z : ℂ} (hc : ContinuousAt s z)
    (ha : AnalyticAt ℂ (fun t => (F.proj (s t)).val) z) :
    M.HolomorphicCurveAt (fun t => M.value (s t).val) z := by
  obtain ⟨b,hb,hl⟩ := F.local_form (s z)
  exact ⟨F.j,.of_forall (fun t => F.coord_ne _ (s t).property),
    (hb.comp_of_eq ha rfl).congr ((hc.eventually hl).mono fun _ h => h.symm)⟩

private theorem disk_projection {g : ℂ → Vec d} {p : ℂ}
    (hS : ∀ b : ℂ → X, (∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt b t) →
      (MeromorphicAt g p → M.MeromorphicCurveAt b 0) →
      (∃ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ S) → ∀ᶠ t in 𝓝[≠] (0 : ℂ), b t ∈ S)
    (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ MvPolynomial.eval (g t) F.p ≠ 0) :
    (∀ᶠ t in 𝓝[≠] p, g t ∈ F.projection S) ∨ (∀ᶠ t in 𝓝[≠] p, g t ∉ F.projection S) := by
  classical
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hg)
  have hh (t) (ht : t ∈ finiteEnd p R) : AnalyticAt ℂ g t ∧ MvPolynomial.eval (g t) F.p ≠ 0 :=
    hU (by simpa only [Metric.mem_ball,dist_eq_norm] using ht.2) (sub_ne_zero.mp (norm_pos_iff.mp ht.1))
  let W := {v : Vec d | MvPolynomial.eval v F.p ≠ 0}
  obtain ⟨q,hq⟩ := (hg.mono fun _ h => h.2).exists
  let a : ℂ → W := fun t => if h : g t ∈ W then ⟨g t,h⟩ else ⟨g q,hq⟩
  have he (t) (ht : t ∈ finiteEnd p R) : (a t).val = g t := by
    unfold a
    rw [dif_pos (show g t ∈ W from (hh t ht).2)]
  have hc : ContinuousOn a (finiteEnd p R) := by
    intro t ht
    apply tendsto_subtype_rng.mpr
    rw [he _ ht]
    exact ((hh t ht).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun _ hu => (he _ hu).symm)
  obtain ⟨I,hI,m,L,hm,hL⟩ := exists_disk_lifts F.cover F.finite hR hc
  letI := hI
  let A := powerDisk p (R/2) m
  let B := fun i t => M.value (L i t).val
  have hval z (hn : z ≠ 0) (hz : ‖z‖ < 1) (y : F.region) :
      (F.proj y).val = g (A z) ↔ y ∈ range (fun i => L i z) := by
    obtain ⟨hu,_,hcov⟩ := hL z hn hz
    rw [← hcov,mem_preimage,mem_singleton_iff,← he _ hu]
    exact Subtype.val_inj
  have hb (i : I) t (ht : t ∈ finiteEnd 0 1) : M.HolomorphicCurveAt (B i) t := by
    have hn : t ≠ 0 := by simpa using ht.1
    have hu : ‖t‖ < 1 := by simpa using ht.2
    obtain ⟨hv,hc,_⟩ := hL t hn hu
    apply F.holomorphicCurve_lift (hc i)
    apply (((hh _ hv).1).comp (analytic_powerDisk ..)).congr
    filter_upwards [eventually_ne_nhds hn,continuousAt_id.norm.eventually_lt continuousAt_const hu] with w hw hw'
    exact ((hval w hw hw' _).mpr ⟨i,rfl⟩).symm
  have hmer (i : I) (h : MeromorphicAt g p) : M.MeromorphicCurveAt (B i) 0 := by
    have h₀ : A 0 = p := powerDisk_zero hm
    have hh : MeromorphicAt (g ∘ A) 0 := (h₀.symm ▸ h).comp_analyticAt (analytic_powerDisk ..)
    have hj (z) : M.rep (B i z) F.j ≠ 0 := F.coord_ne _ (L i z).property
    refine ⟨F.j,.of_forall hj,fun k => ?_⟩
    obtain ⟨q,hq,hroot⟩ := F.monic k
    apply Fuchsian.meromorphicAt_of_monic hq hh
    · filter_upwards [eventually_mem_unitDisk] with z hz
      exact (analyticAt_pi_iff.mp ((hb i z hz).analytic_chart (hj z)) k).differentiableAt
    filter_upwards [eventually_mem_unitDisk] with z hz
    have he' := (hval z (by simpa using hz.1) (by simpa using hz.2) (L i z)).mpr ⟨i,rfl⟩
    rw [Function.comp_apply,← he']
    exact hroot (L i z)
  by_cases h : ∃ i, ∃ᶠ z in 𝓝[≠] (0 : ℂ), B i z ∈ S
  · obtain ⟨i,hi⟩ := h
    left
    filter_upwards [eventually_powerDisk_image (p := p) (half_pos hR) hm (hS (B i) (hb i) (hmer i) hi)] with t ht
    obtain ⟨w,hw,hn,hv,rfl⟩ := ht
    exact ⟨L i w,hw,(hval w hn hv _).mpr ⟨i,rfl⟩⟩
  push Not at h
  right
  filter_upwards [eventually_powerDisk_image (p := p) (half_pos hR) hm (eventually_all.mpr h)] with t ht he
  obtain ⟨w,hw,hn,hv,rfl⟩ := ht
  obtain ⟨u,hu,hy⟩ := he
  obtain ⟨i,rfl⟩ := (hval w hn hv u).mp hy
  exact hw i hu

theorem diskTest_projection (hS : M.DiskTest S) {g : ℂ → Vec d} {p : ℂ}
    (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ MvPolynomial.eval (g t) F.p ≠ 0) :
    (∀ᶠ t in 𝓝[≠] p, g t ∈ F.projection S) ∨ (∀ᶠ t in 𝓝[≠] p, g t ∉ F.projection S) :=
  F.disk_projection (fun b hb _ => hS b hb) hg

theorem meromorphicDiskTest_projection (hS : M.MeromorphicDiskTest S) {g : ℂ → Vec d} {p : ℂ}
    (hm : MeromorphicAt g p)
    (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ MvPolynomial.eval (g t) F.p ≠ 0) :
    (∀ᶠ t in 𝓝[≠] p, g t ∈ F.projection S) ∨ (∀ᶠ t in 𝓝[≠] p, g t ∉ F.projection S) :=
  F.disk_projection (fun b hb h => hS b hb (h hm)) hg

end CoverProjection

end ZilberPink.Coordinates.ProjectiveModel
