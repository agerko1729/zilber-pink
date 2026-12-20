import ZilberPink.RegularSingularGauge
import ZilberPink.MeridianLimitScale
import ZilberPink.BoundaryFamilyNormal

/-! Each meridian of a normalized logarithmic system is similar to the return for its constant residue. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PlaneVariation Energy.Hermitian.EndCover unitInterval RiemannCover RiemannCover.Inertia
  PathCover Physical Infinitesimal BoundaryFamily DiskFlow MeridianLimit

variable {P : Finset ℂ} {q : Pole P} {A : ℂ → Mat r} {x : punctured P} {g : Loops x} {L R : Mat r}

theorem constant_gauge (h : localResidue A q R) (hr : UnitSpectrum R) :
    ∃ J : ℂ → Mat r, ∀ᶠ z in 𝓝[≠] (0:ℂ), (J z).det ≠ 0 ∧
      Between (pull q.back A) (fun t => t⁻¹ • R) J z := by
  obtain ⟨B,K,hb,he,hk⟩ := h
  obtain ⟨Y,_,_,hy⟩ := exists_normalized_frame hb (he.symm ▸ hr)
  refine ⟨fun z => (Y z)⁻¹ * K z,?_⟩
  rw [he] at hy
  filter_upwards [hk,hy] with z h h'
  refine ⟨?_,between_comp h.2 (between_inv h'.2 h'.1)⟩
  rw [det_mul]
  exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr h'.1)).ne_zero h.1

theorem meridian_similar (ha : AnalyticOnNhd ℂ A (punctured P)) (hd : L.det ≠ 0)
    (hg : Meridian (place q) g) (hr : localResidue A q R) (hu : UnitSpectrum R) :
    Similar (returnRep ha x hd g) (returnMatrix (fun z => z⁻¹ • R) (circle q) 1) := by
  obtain ⟨K,hk⟩ := constant_gauge hr hu
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hk)
  obtain ⟨a,ha',hs⟩ := exists_circle_small q hε hg
  obtain ⟨y,η,δ,hδ,hη⟩ := PathCover.peripheralLoop_iff.mp ha'
  let s := q.u (Energy.Hermitian.around (center q) a 0)
  have hs' : s ≠ 0 := norm_pos_iff.mp hs.1
  change g = FundamentalGroup.fromPath (.mk ((η.trans δ).trans η.symm)) at hη
  rw [hη,returnRep_loop]
  refine (similar_around ha hd η δ).trans (Similar.symm ?_)
  let v := fun z : ℂ => s*z
  have hv (z) : AnalyticAt ℂ v z := analyticAt_const.fun_mul analyticAt_id
  have hi (t : I) : v (circle q t).val ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,show v _ = _ * _ from rfl,norm_mul,norm_circle,mul_one]
    exact hs.2
  have hj (t : I) : (circle q t).val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_circle];exact one_ne_zero)
  refine similar_change (circle q) δ (g:=q.back ∘ v) (K:=K ∘ v) ha ?_ ?_ ?_ ?_ ?_
  · exact fun t => (analyticAt_id.inv (hj t)).fun_smul analyticAt_const
  · exact fun t => (q.analytic_back (mul_ne_zero hs' (hj t))).comp (hv _)
  · exact fun t => (on_circle q a t).trans (hδ t).symm
  · intro t
    filter_upwards [(hv _).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hi t)),eventually_ne_nhds (hj t)] with z hz hz'
    exact scaled_between (B:=fun _ => R) hs' hz' (hU hz (mul_ne_zero hs' hz')).2
  simpa only [Function.comp_apply,v,start,mul_one] using (hU (mem_ball_zero_iff.mpr hs.2) hs').1

theorem similar_residue {U W : Mat r} (hs : Similar U W) :
    Similar (returnMatrix (fun z => z⁻¹ • W) (circle q) 1) (returnMatrix (fun z => z⁻¹ • U) (circle q) 1) := by
  obtain ⟨T,ht,he⟩ := hs
  have hu (J : Mat r) : AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹ • J) (punctured {0}) :=
    fun z hz => (analyticAt_id.inv (by simpa [punctured] using hz)).fun_smul analyticAt_const
  refine similar_change (circle q) (circle q) (g:=id) (K:=fun _ => T) (hu U)
    (fun t => hu W _ (circle q t).property) (fun _ => analyticAt_id) (fun _ => rfl) ?_ ht
  exact fun _ => Eventually.of_forall fun z =>
    (hasDerivAt_const z T).congr_deriv (by simp [pull,he])

end
end ZilberPink.Fuchsian.RegularSingular
