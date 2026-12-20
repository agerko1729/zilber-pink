import ZilberPink.BoundaryFamilyCentral
import ZilberPink.BoundaryFamilyOrbit

/-! Comparison of the ramified central gauge with any continued
frame from the reference lattice. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Energy.Hermitian.EndCover
open Matrix Filter Set Coordinates PlaneVariation HodgeMinors WeightEstimate NormedSpace PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
  {A F : ℂ → Mat r} {x : punctured P} {p : Pole P}

def axis (p : Pole P) (t : ℂ) : ℂ := p.back (p.scale*t)

theorem axis_disk (p : Pole P) (t : ℂ) : p.back (powerDisk 0 p.radius.r 1 t) = axis p t := by
  simp [axis,Pole.scale,powerDisk]

theorem axis_mem (p : Pole P) {t : ℂ} (ht : t ≠ 0) (hh : ‖t‖ ≤ 1) : axis p t ∉ P := by
  apply p.radius.avoid
  rw [Energy.Hermitian.finiteEnd,mem_setOf_eq,sub_zero,norm_mul,p.norm_scale]
  exact ⟨mul_pos p.radius.pos (norm_pos_iff.mpr ht),by nlinarith [p.radius.pos]⟩

theorem power_limit {m : ℕ} (hm : 0 < m) :
    Tendsto (fun t : ℂ => t^m) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono (fun _ h => pow_ne_zero _ h)⟩
  simpa [hm.ne'] using ((continuous_pow m).tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds

variable (J : V.EndBasis (line P) p) (R : Realization V A)

def logGauge (q : ℂ) := J.G.toLog q * (R.C (line P (axis p q)) (axis p q))⁻¹

def cyclicGauge (t : ℂ) := (J.G.D.P t)⁻¹ * logGauge J R (t^J.G.D.m)

theorem cyclic_isometry {t : ℂ} (ht : t ≠ 0) (hn : ‖t‖ ≤ 1) :
    ∃ e : RationalChange r,
      phase (-J.G.D.N) (logCoord t) * (J.G.D.P t)⁻¹ * J.G.toLog (t^J.G.D.m) = e.l ∧
      ∀ v u, pairing (V.Q J.x) (e.l.mulVec v) (e.l.mulVec u) =
        pairing (V.Q (line P (axis p (t^J.G.D.m)))) v u := by
  let G := J.G
  let l := turn * ((G.D.m:ℂ)*logCoord t)
  have he : Complex.exp l = t^G.D.m := by
    rw [show l = _ from mul_left_comm _ _ _,Complex.exp_nat_mul,exp_turn_logCoord ht]
  have hs : ‖Complex.exp l‖ ≤ 1 := by rw [he,norm_pow];exact pow_le_one₀ (norm_nonneg _) hn
  let u := logParameter G.k 1 l
  obtain ⟨γ,hγ⟩ := (G.flat u (logParameter_mem G.bounds.ramified.pos 1 hs)).1
  refine ⟨G.A u,?_,?_⟩
  · have hg := G.atLog_eq (pow_ne_zero _ ht) (he ▸ hs) he
    rw [Variation.LogPuncture.atLog,show turn⁻¹*l = _ from inv_mul_cancel_left₀ turn_ne _,
      G.D.phase_power,exp_turn_logCoord ht] at hg
    change phase (-G.D.N) _ * (G.D.P t)⁻¹ * G.toLog (t^G.D.m) = _
    rw [←hg,show phase (-G.D.N) (logCoord t) = phase G.D.N (-logCoord t) by simp [phase],
      mul_assoc,mul_assoc (G.D.P t),nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (G.D.P_det ht)),
      ←mul_assoc,phase_neg_mul,one_mul]
  have hh := V.transportChange_isometry γ
  rw [hγ] at hh
  simpa only [Function.comp_apply,u,param_logParameter _ _ G.bounds.ramified.pos.ne',he,axis_disk] using hh

theorem cyclic_mark {t : ℂ} (ht : t ≠ 0) (hn : ‖t‖ ≤ 1) {M : Mat r}
    (hm : Reach (punctured P) A x.val (mark R x) (axis p (t^J.G.D.m)) M) :
    ∃ e : RationalChange r, phase (-J.G.D.N) (logCoord t) * cyclicGauge J R t * M = e.l ∧
      ∀ v u, pairing (V.Q J.x) (e.l.mulVec v) (e.l.mulVec u) = pairing (form V x) v u := by
  let z := axis p (t^J.G.D.m)
  have hz : z ∉ P := hm.2.1
  obtain ⟨e,he,hQ⟩ := betti_change R hm hz
  obtain ⟨f,hf,hQ'⟩ := cyclic_isometry J ht hn
  have hl : line P z = AffineLine.of z hz := line_coord (AffineLine.of z hz)
  have hd : (R.C (line P z) z).det ≠ 0 := by simpa only [coord_line hz] using R.det (line P z)
  refine ⟨f*e,?_,fun v u => ?_⟩
  · rw [he,←hl,cyclicGauge,logGauge,←mul_assoc,←mul_assoc,←mul_assoc,hf,RationalChange.mul_l,
      mul_assoc f.l,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  rw [RationalChange.mul_l,←mulVec_mulVec,←mulVec_mulVec,hQ',hl,hQ]

theorem central_pencil (hF : FlatForm.Adapted R F) :
    ∃ S : LogPencil V.weight V.label (V.Q J.x), S.N = -J.G.D.N ∧
      (∀ σ : ℂ ≃+* ℂ, σ.mapMatrix S.N = S.N) ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i,
      step V.label (S.A t) i = step V.label (cyclicGauge J R t * F (axis p (t^J.G.D.m))) i := by
  obtain ⟨S,hN,hr,h⟩ := ramified_pencil J.G.D J.G.bounds
  refine ⟨S,hN,hr,?_⟩
  filter_upwards [h,(power_limit J.G.D.pos).eventually eventually_disk] with t ht hn i
  let q := t^J.G.D.m
  let z := axis p q
  have hz := axis_mem p hn.1 hn.2.le
  have hs := (hF.flat_steps (line P z)).self_of_nhds.2
  rw [coord_line hz] at hs
  have hu := J.G.toLog_flag hn.1
  simp only [Function.comp_apply,axis_disk] at hu
  rw [ht,←hu,cyclicGauge,logGauge,mul_assoc,mul_assoc]
  exact BoundaryPositivity.mul_steps _ (BoundaryPositivity.mul_steps _ fun j => (hs j).symm) i

end
end ZilberPink.Fuchsian.BoundaryFamily
