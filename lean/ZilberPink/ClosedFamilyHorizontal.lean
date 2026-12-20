import ZilberPink.ClosedFamilySlice
import ZilberPink.ClosedFamilyDisk
import ZilberPink.ClosedFamilyUniform

/-! The local limit of bounded horizontal disks is polarized and horizontal. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α : Type} {l : Filter α} [l.NeBot] {H : α → ℂ → Mat r} {B : ℂ → Mat r} {x : ℂ} {U : Set ℂ}

theorem horizontal_limit (ho : IsOpen U) (hx : x ∈ U) (hH : ∀ᶠ i in l, ∀ z ∈ U, HorizontalAt w a Q (H i) z)
    (hb : ∀ z ∈ U, Bounded l w a Q (fun i => H i z))
    (hp : ∀ z ∈ U, Polarized w a Q (B z))
    (ht : ∀ z ∈ U, Tendsto (fun i => parts a (H i z)) l (𝓝 (parts a (B z)))) : HorizontalAt w a Q B x := by
  have hP := hp x hx
  have hu (z : ℂ) (hz : z ∈ U) :
      Tendsto (fun t : α × ℂ => parts a (H t.1 t.2)) (l ×ˢ 𝓝 z) (𝓝 (parts a (B z))) :=
    parts_local (ho.mem_nhds hz) hH (hb z hz) (hp z hz) (ht z hz)
  have hc : ContinuousAt (fun z => parts a (B z)) x :=
    continuous_limit ((ho.eventually_mem hx).mono fun z hz => ht z hz) (hu x hx)
  let G := fun z => read a (B x) (parts a (B z))
  let F := fun i z => read a (B x) (parts a (H i z))
  have hi := (Good.self hP).near
  obtain ⟨V,hV,hf⟩ := mem_prod_iff_right.mp ((hu x hx).eventually hi)
  obtain ⟨T,hT,ho',hx'⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and ((hc.eventually hi).and hV))
  have hv : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) T ∧ HorizontalFrame a (H i ∘ center x) (F i ∘ center x) := by
    filter_upwards [hH,hf] with i hH hf
    have hh (z : ℂ) (hz : z ∈ T) : Good a (B x) (parts a (H i z)) ∧ HorizontalAt w a Q (H i) z :=
      ⟨hf z (hT hz).2.2,hH z (hT hz).1⟩
    have ha : AnalyticOnNhd ℂ (F i) T := fun z hz => analytic_read hP ((ho'.eventually_mem hz).mono fun t ht => hh t ht)
    refine ⟨ha,?_⟩
    obtain ⟨A,hA⟩ := (hh x hx').2.2
    have he := (ha x hx').comp_of_eq (analytic_center x) (center_zero x)
    apply hA.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp he i) j)
    filter_upwards [(tendsto_center x).eventually (ho'.eventually_mem hx')] with t ht
    exact (hh _ ht).1.adapted hP (hh _ ht).2.1
  refine ⟨hP,G ∘ center x,frame_limit ho' hx' hv ?_ ?_ ?_⟩
  · filter_upwards [ho'.eventually_mem hx'] with t ht
    exact (hT ht).2.1.adapted hP (hp t (hT ht).1)
  · exact fun z hz => (hT hz).2.1.cont.tendsto.comp (ht z (hT hz).1)
  exact fun z hz => (hT hz).2.1.cont.tendsto.comp (hu z (hT hz).1)

end
end ZilberPink.Coordinates.ClosedFamily
