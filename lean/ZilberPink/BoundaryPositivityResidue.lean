import ZilberPink.BoundaryPositivityGaugeFamily

/-! The continued comparison intertwines the residues at the puncture. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set Fuchsian.DiskFlow
open scoped Topology
noncomputable section

variable {r : ℕ} {N M : Mat r}

open scoped Matrix.Norms.Frobenius in
theorem intertwines_residues {A B F G : ℂ → Mat r} {p : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] p, Between A B F z) (ha : AnalyticAt ℂ G p) (he : G =ᶠ[𝓝[≠] p] F)
    (hA : Tendsto (fun z => (z-p) • A z) (𝓝[≠] p) (𝓝 N))
    (hB : Tendsto (fun z => (z-p) • B z) (𝓝[≠] p) (𝓝 M)) : G p * N = M * G p := by
  have hh : ∀ᶠ z in 𝓝[≠] p, (z-p) • deriv G z = ((z-p) • B z)*G z - G z*((z-p) • A z) := by
    have he' := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
    filter_upwards [h,he'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h he hn
    have ht : G =ᶠ[𝓝 z] F := (he.and (eventually_ne_nhds (show z ≠ p from hn))).mono fun y hy => hy.1 hy.2
    have hk : deriv G z = B z * F z - F z * A z := (h.congr_of_eventuallyEq ht).deriv
    rw [hk,ht.self_of_nhds,smul_sub,smul_mul_assoc,mul_smul_comm]
  have hG := ha.continuousAt.tendsto.mono_left (show 𝓝[≠] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  have hz : Tendsto (fun z => (z-p) • deriv G z) (𝓝[≠] p) (𝓝 0) := by
    have hc := ((continuousAt_id.sub (continuousAt_const (y:=p))).smul ha.deriv.continuousAt)
    simpa only [Pi.smul_apply',Pi.sub_apply,id_eq,sub_self,zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (sub_eq_zero.mp (tendsto_nhds_unique ((hB.mul hG).sub (hG.mul hA)) (hz.congr' hh))).symm

open scoped Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {A B G : ℂ × E → Mat r}

def Residues (A : ℂ × E → Mat r) (s : E) (R : E → Mat r) : Prop :=
  ∀ᶠ y in 𝓝 s, Tendsto (fun z : ℂ => z • A (z,y)) (𝓝[≠] 0) (𝓝 (R y))

theorem Comparisons.residue_gauge (h : Comparisons s A B G)
    (ha : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → AnalyticAt ℂ G t) {R T : E → Mat r}
    (hA : Residues A s R) (hB : Residues B s T) :
    ∃ C : ℂ × E → Mat r, AnalyticAt ℂ C (0,s) ∧ (∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → C t = G t) ∧
      ∀ᶠ y in 𝓝 s, (C (0,y)).det ≠ 0 ∧ C (0,y) * R y = T y * C (0,y) := by
  obtain ⟨C,hC,hd,he⟩ := h.extends ha
  refine ⟨C,hC,he,?_⟩
  have ht : Tendsto (fun y : E => ((0:ℂ),y)) (𝓝 s) (𝓝 (0,s)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hu := (continuous_id.matrix_det.continuousAt.comp hC.continuousAt).eventually_ne hd
  filter_upwards [ht.eventually hu,ht.eventually hC.eventually_analyticAt,ht.eventually (eventually_eventually_nhds.mpr he),
    h,hA,hB] with y hd ha he hh hA hB
  have hk : AnalyticAt ℂ (fun z => C (z,y)) 0 := ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hm : (fun z => C (z,y)) =ᶠ[𝓝[≠] 0] fun z => G (z,y) := by
    have hp : Tendsto (fun z : ℂ => (z,y)) (𝓝[≠] 0) (𝓝 (0,y)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [hp.eventually he,self_mem_nhdsWithin] with z h₁ h₂
    exact h₁ h₂
  refine ⟨hd,intertwines_residues (hh.2.2.mono fun _ h => h.1) (PlaneVariation.frobenius_analytic hk) hm ?_ ?_⟩
  · simpa only [sub_zero] using hA
  · simpa only [sub_zero] using hB

end
end ZilberPink.Coordinates.BoundaryPositivity
