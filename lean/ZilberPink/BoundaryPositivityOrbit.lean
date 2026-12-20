import ZilberPink.BoundaryPositivityFamily
import ZilberPink.FAProjector

/-! Eventual polarization of the one-variable nilpotent orbit itself.
Its isotropy follows by continuity from the central variation. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set WeightEstimate HodgeMinors SplitAnalytic
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem isotropic_of_polarized (h : B ∈ polarizedFrames w a Q) : Isotropic w a Q B := by
  obtain ⟨_,H,hH,he⟩ := h
  intro p v u hv hu
  rw [he] at hu hv
  have ht := FixedPart.projection_residual hH.basis a p (star u)
  rw [projector_kills a H hH p hu,sub_zero] at ht
  simpa only [star_star] using (FixedPart.opposite_orthogonal hH hv ht).2

theorem isClosed_isotropic (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    IsClosed {B : Mat r | Isotropic w a Q B} := by
  apply closure_subset_iff_isClosed.mp
  intro B hB p v u hv hu
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨y,hy,rfl⟩ := hu
  let f := fun A : Mat r => pairing Q (A.mulVec x) (A.mulVec y)
  have ht : Continuous f := by unfold f pairing mulVec dotProduct; fun_prop
  apply (isClosed_eq ht continuous_const).closure_subset
  refine closure_mono ?_ hB
  exact fun A hA => hA p _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

theorem pencil_isotropic (P : LogPencil w a Q) : Isotropic w a Q (P.A 0) := by
  have ht := P.analytic.continuousAt.tendsto.comp (axis_zero.mono_right nhdsWithin_le_nhds)
  apply (isClosed_isotropic w a Q).mem_of_tendsto ht
  filter_upwards [axis_zero.eventually P.branches] with n hn p v u hv hu
  have hp : 0 < (vertical n).im := by rw [vertical_im,height];exact pow_pos (radius_pos n) _
  have hH := (P.shift.horizontal _ hp).1
  have hi := isotropic_of_polarized (show P.H (vertical n) ∈ polarizedFrames w a Q from
    ⟨hH.basis,_,hH,fun _ => rfl⟩)
  have hk (k : ℤ) (t : Vec r) (ht : t ∈ step a (P.A (axis n)) k) :
      (phase P.N (vertical n)).mulVec t ∈ step a (P.H (vertical n)) k := by
    rw [←hn _ rfl,step,columnSpace_mul]
    exact ⟨t,ht,rfl⟩
  rw [←phase_isometry P.shift P.nilp (vertical n)]
  exact hi p _ _ (hk _ v hv) (hk _ u hu)

theorem nilpotent_orbit (P : LogPencil w a Q) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) :
    ∃ b : ℝ, ∀ z : ℂ, b ≤ z.im → phase P.N z * P.A 0 ∈ polarizedFrames w a Q := by
  obtain ⟨D⟩ := exists_chains hr P.nilp
  let l := comap Complex.im atTop
  have hy : Tendsto (fun z : ℂ => z.im) l atTop := tendsto_comap
  have he := pencil_eventually (z:=id) (F:=fun _ => P.A 0) P D hr P.det (fun _ => rfl)
    (tendsto_const_nhds (x:=P.A 0)) hy (by simp [Rapid,tendsto_const_nhds]) (Eventually.of_forall fun _ _ _ _ => le_rfl)
  obtain ⟨U,hU,h⟩ := mem_comap.mp he
  obtain ⟨b,hb⟩ := eventually_atTop.mp hU
  exact ⟨b,fun z hz => h (show z ∈ Complex.im ⁻¹' U from hb _ hz) (pencil_isotropic P)⟩

end
end ZilberPink.Coordinates.BoundaryPositivity
