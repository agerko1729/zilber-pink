import ZilberPink.ACBSupport
import ZilberPink.NAFrame
import ZilberPink.NGPotential
import ZilberPink.NFPencil
import ZilberPink.HorizontalRank
import ZilberPink.ShiftFrame

/-!
# A marked horizontal filtration in one complex parameter

Only the filtration needs holomorphic frames. The polarization
is fixed, and the splitting frames can vary discontinuously.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set FixedPart SplitAnalytic FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r} {x : ℂ}

def center (x : ℂ) (v : Vec 1) : ℂ := x + v 0

@[simp] theorem center_zero (x : ℂ) : center x 0 = x := add_zero _

theorem analytic_center (x : ℂ) : AnalyticAt ℂ (center x) 0 :=
  analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id _)

theorem tendsto_center (x : ℂ) : Tendsto (center x) (𝓝 0) (𝓝 x) := by
  simpa only [center_zero] using (analytic_center x).continuousAt.tendsto

def offset (x z : ℂ) : Vec 1 := fun _ => z - x

@[simp] theorem center_offset (x z : ℂ) : center x (offset x z) = z := by simp [center,offset]

@[simp] theorem offset_self (x : ℂ) : offset x x = 0 := funext fun _ => sub_self _

theorem analytic_offset (x : ℂ) : AnalyticAt ℂ (offset x) x :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_id.sub analyticAt_const

theorem tendsto_offset (x : ℂ) : Tendsto (offset x) (𝓝 x) (𝓝 0) := by
  simpa only [offset_self] using (analytic_offset x).continuousAt.tendsto

def HorizontalAt (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) (x : ℂ) : Prop :=
  Polarized w a Q (H x) ∧ ∃ F, HorizontalFrame a (H ∘ center x) F

def HorizontalDisk (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), HorizontalAt w a Q H z

theorem HorizontalDisk.near (h : HorizontalDisk w a Q H) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝 z, HorizontalAt w a Q H t := by
  have hh := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hn
  exact (eventually_ne_nhds hn).mp hz

variable (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q H z)

include h

theorem disk_frame :
    ∃ F, HorizontalFrame a (H ∘ center x) F ∧ F 0 = (H ∘ center x) 0 ∧
      ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun s => H (center x (t+s))) (fun s => F (t+s)) := by
  obtain ⟨hB,F,hF⟩ := h.self_of_nhds
  obtain ⟨G,h₀,hG,_⟩ := hF.normalized (by simpa using hB.basis)
  have hg : AnalyticAt ℂ G 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hG.analytic i)
  refine ⟨G,hG,h₀,?_⟩
  filter_upwards [(tendsto_center x).eventually h, hg.eventually_analyticAt, hG.flags.eventually_nhds] with t ht hg he
  obtain ⟨F,hF⟩ := ht.2
  have eh : H ∘ center (center x t) = fun s => H (center x (t+s)) := by
    ext s
    simp [center,add_assoc]
  rw [eh] at hF
  have hs : AnalyticAt ℂ (fun u : Vec 1 => t+u) 0 := analyticAt_const.fun_add analyticAt_id
  have ht : Tendsto (fun u : Vec 1 => t+u) (𝓝 0) (𝓝 t) := by simpa only [add_zero] using hs.continuousAt.tendsto
  exact hF.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hg.comp_of_eq hs (add_zero t)) i) j)
    (ht.eventually he)

theorem disk_projector (p : ℤ) : ContinuousAt (fun z => projector a (H z) p) x := by
  obtain ⟨_,F,hF⟩ := h.self_of_nhds
  have hh : ContinuousAt F 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hF.analytic i j).continuousAt
  have ht := continuousAt_projector hh hF.flags ((tendsto_center x).eventually (h.mono fun _ hz => hz.1)) p
  simpa only [Function.comp_def,center_offset,center_zero] using ht.tendsto.comp (tendsto_offset x)

theorem disk_potential {D : Pencil w a} (hD : D.Good) {v : Vec r} (hv : star v = v) (hn : v ≠ 0) :
    let f := fun z => D.potential Q (H z) v
    ContinuousAt f x ∧ MaximumGerm f x ∧ f x < 0 := by
  dsimp only
  have ht := (hD _ _ h.self_of_nhds.1 v hv hn).1
  have hc := D.continuousAt_total (Q := Q) (v := v) fun p _ => disk_projector h p
  refine ⟨(Real.hasDerivAt_rpow_const (p := -D.e) (Or.inl ht.ne')).neg.continuousAt.comp_of_eq hc rfl, ?_,
    neg_neg_of_pos (Real.rpow_pos_of_pos ht _)⟩
  intro b hb hm
  obtain ⟨F,hF,h₀,hF'⟩ := disk_frame h
  have he := hD.frame_stationary hF h₀ hF' ((tendsto_center x).eventually (h.mono fun _ hz => hz.1))
    hv hn (hb.comp_of_eq (analytic_center x) (center_zero x)) (by
      simpa only [IsLocalMax, IsMaxFilter, Function.comp_apply,center_zero,Pencil.potential] using
        (tendsto_center x).eventually hm)
  filter_upwards [(tendsto_offset x).eventually he] with z hz
  simp only [Function.comp_apply,center_offset,center_zero] at hz
  rw [D.potential_congr hz.1,hz.2]

theorem disk_support (v : Vec r) (p : ℤ) :
    HarmonicSupport (fun z => energy w p Q ((projector a (H z) p).mulVec v)) x := by
  obtain ⟨F,hF,h₀,hF'⟩ := disk_frame h
  obtain ⟨b,hb,hb₀,he⟩ := projection_support hF h₀ hF' ((tendsto_center x).eventually (h.mono fun _ hz => hz.1))
    v (fun _ => 1) p
  have ha : AnalyticAt ℂ (fun z : ℂ => z-x) x := analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun z : ℂ => z-x) (𝓝 x) (𝓝 0) := by simpa only [sub_self] using ha.continuousAt.tendsto
  refine ⟨fun z => b (z-x),hb.comp_of_eq ha (sub_self x),by simp [hb₀],?_⟩
  simpa [center] using ht.eventually he

theorem disk_mass (v : Vec r) (p : ℤ) :
    ContinuousAt (fun z => mass w a Q (H z) v p) x ∧ MaximumGerm (fun z => mass w a Q (H z) v p) x := by
  let u := fun p z => energy w p Q ((projector a (H z) p).mulVec v)
  have hc (q) : ContinuousAt (u q) x := continuous_energy.continuousAt.comp
    (continuousAt_mulVec (disk_projector h q) continuousAt_const)
  have he : (fun z => mass w a Q (H z) v p) =ᶠ[𝓝 x] u p + u (p+1) :=
    h.mono fun _ hz => energy_component hz.1 v p
  obtain ⟨b,hb,h₀,hs⟩ := (disk_support h v p).add (disk_support h v (p+1))
  refine ⟨((hc _).add (hc _)).congr_of_eventuallyEq he, HarmonicSupport.maximum ⟨b,hb,h₀,?_⟩⟩
  filter_upwards [he,hs] with z hz hh
  rw [hz,show mass w a Q (H x) v p = _ from he.self_of_nhds]
  exact hh

end ZilberPink.Coordinates.PuncturedLine
