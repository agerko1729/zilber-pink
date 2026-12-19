import ZilberPink.ACULogRank
import ZilberPink.ACBDomain

/-!
# Actual period germs on every logarithmic branch

All logarithms of a disk parameter differ by peripheral loop
actions. Centering the power and exponential substitutions
at a nonzero parameter retains the entire image germ.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open HodgeMinors PuncturedLine Filter Matrix Energy.Hermitian.EndCover DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    (D : V.LogDisk p r f x T) {H : ℂ → Mat d}

def source (z : ℂ) (s : Vec 1) : ℂ := powerDisk p r D.m (Complex.exp (turn * center z s))

theorem map_source (hr : 0 < r) (z : ℂ) : map (D.source z) (𝓝 0) = 𝓝 (D.source z 0) := by
  let g := fun w => powerDisk p r D.m (Complex.exp (turn * w))
  have ha : AnalyticAt ℂ g z := (analytic_powerDisk ..).comp ((analyticAt_const.fun_mul analyticAt_id).cexp)
  have hd : deriv g z ≠ 0 := by
    have hh := (((((hasDerivAt_id z).const_mul turn).cexp.pow D.m).const_mul ((r:ℂ)*Complex.I)).const_add p)
    change HasDerivAt g _ z at hh
    rw [hh.deriv]
    simp [hr.ne',D.pos.ne',turn_ne]
  have hc : map (center z) (𝓝 0) = 𝓝 z := by
    refine le_antisymm (tendsto_center z) (fun A hA => ?_)
    have h : ∀ᶠ s in 𝓝 (0 : Vec 1), center z s ∈ A := hA
    exact ((tendsto_offset z).eventually h).mono fun t ht => by simpa only [center_offset] using ht
  change map (g ∘ center z) (𝓝 0) = 𝓝 (g (center z 0))
  rw [center_zero,← Filter.map_map,hc,ha.hasStrictDerivAt.map_nhds_eq hd]

theorem branch_change (hT : T ∈ V.monodromyGroup x) {t z : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1)
    (hz : Complex.exp (turn*z) = t) :
    ∃ e ∈ V.monodromyGroup x, phase D.N z = e.l * phase D.N (logCoord t) := by
  let P := fun u => ∃ e ∈ V.monodromyGroup x, phase D.N (turn⁻¹*u) = e.l * phase D.N (logCoord t)
  let a := T ^ D.m
  have ha : a ∈ V.monodromyGroup x := (V.monodromyGroup x).pow_mem hT _
  have hstep (w : ℂ) : a.l * phase D.N (w+1) = phase D.N w := by
    have he : a.l = phase D.N (-1) := by simp [a,RationalChange.pow_l,← D.peripheral,phase]
    rw [he,← phase_add]
    congr 1
    ring
  have hh (u : ℂ) (_ : ‖Complex.exp u‖ ≤ 1) : P (u+turn) = P u := by
    have he := hstep (turn⁻¹*u)
    rw [← inv_mul_cancel₀ turn_ne,← mul_add] at he
    apply propext
    constructor
    · rintro ⟨e,he',h⟩
      refine ⟨a * e,(V.monodromyGroup x).mul_mem ha he',?_⟩
      rw [RationalChange.mul_l,mul_assoc,← h,he]
    rintro ⟨e,he',h⟩
    refine ⟨a⁻¹ * e,(V.monodromyGroup x).mul_mem ((V.monodromyGroup x).inv_mem ha) he',?_⟩
    rw [RationalChange.mul_l,mul_assoc,← h,← he,← mul_assoc,← RationalChange.mul_l,
      inv_mul_cancel,RationalChange.one_l,one_mul]
  have h : P (Complex.log t) := ⟨1,(V.monodromyGroup x).one_mem,by simp [logCoord]⟩
  rw [← periodic_of_exp hh (hz.symm ▸ ht') (hz.trans (Complex.exp_log ht).symm)] at h
  simpa only [P,inv_mul_cancel_left₀ turn_ne] using h

variable {D} [IrreducibleSpace X] {Γ : Subgroup (RationalChange d)}

theorem Lift.period_branch (h : D.Lift H) (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)
    (hT : T ∈ V.monodromyGroup x) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t → ∃ C : V.hodgeDomain x,
      C.val.val = D.frame t z ∧ project C = V.hodgePeriodMap hΓ hs (M.point (f (powerDisk p r D.m t))) := by
  filter_upwards [h.marked,D.marked,h.branches,eventually_disk] with t ht hm hb hd z hz
  obtain ⟨e,⟨η,rfl⟩,he⟩ := D.branch_change hT hd.1 hd.2.le hz
  obtain ⟨γ,hγ⟩ := ht
  have hdet : (D.frame t z).det ≠ 0 := by
    rw [frame,det_mul]
    exact mul_ne_zero (phase_det D.N z) hm.1
  have hflag (j) : step V.label (D.frame t z) j = step V.label (V.transportedFrame (γ.trans η)).val j := by
    have hs (A B : Mat d) : step V.label (A * B) j = A.mulVec '' step V.label B j := columnSpace_mul ..
    rw [frame,he,mul_assoc,hs,← frame,hb _ (exp_turn_logCoord hd.1),← hγ,← hs]
    change _ = step _ ((V.transportChange (γ.trans η)).l * _) _
    rw [transportChange_trans_mul,RationalChange.mul_l,mul_assoc]
  obtain ⟨C,hC,hc⟩ := V.hodgeDomain_flagInvariant x _ ⟨_,V.transportedFrame_mem_hodgeDomain hs (γ.trans η),rfl⟩
    _ hdet hflag
  refine ⟨⟨C,hC⟩,hc,V.project_hodgeDomain_eq_of_step hs hΓ (γ.trans η) _ ?_⟩
  exact fun j => (congrArg (fun B => step V.label B j) hc).trans (hflag j)

theorem Lift.period_moving (h : D.Lift H) (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)
    (hT : T ∈ V.monodromyGroup x) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t → ∀ᶠ s in 𝓝 0, ∃ C : V.hodgeDomain x,
      C.val.val = D.moving t z s ∧ project C = V.hodgePeriodMap hΓ hs (M.point (f (D.source z s))) := by
  have hb := (eventually_nhdsWithin_iff.mp (h.period_branch hs hΓ hT)).eventually_nhds
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with t ht z hz
  have hf : Tendsto (fun s : Vec 1 => Complex.exp (turn * center z s)) (𝓝 0) (𝓝 t) := by
    simpa only [center_zero,hz] using
      (show ContinuousAt (fun s : Vec 1 => Complex.exp (turn * center z s)) 0 from
        ((analyticAt_const.mul (analytic_center z)).cexp).continuousAt).tendsto
  filter_upwards [hf.eventually ht] with s hs
  obtain ⟨C,hC,he⟩ := hs (Complex.exp_ne_zero _) (center z s) rfl
  exact ⟨C,hC.trans (D.frame_add t z s hz),he⟩

end
end ZilberPink.Coordinates.Variation.LogDisk
