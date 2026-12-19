import ZilberPink.ADEMatch

/-!
# Exact comparison of the limiting flags by correcting the analytic frames
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Matrix HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} (E F : GradedEnd w a)

def outChange (A : ℂ → Mat r) (t : ℂ) := A t * E.L⁻¹
def inChange (A : ℂ → Mat r) (t : ℂ) := E.L * (A t)⁻¹

def move (A B : ℂ → Mat r) (t s : ℂ) (T : Mat r) :=
  F.inChange B s * E.translated F t s T * E.outChange A t

variable {E F} {A B H K : ℂ → Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
  {t s : ℂ} {e : RationalChange r}

theorem Disk.near_det (h : E.Disk Q A H) : ∀ᶠ t in 𝓝 (0:ℂ), (A t).det ≠ 0 :=
  h.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne (h.center.symm ▸ E.det))

theorem move_mem {T : Mat r} (hb : (B s).det ≠ 0)
    (he : ∀ p, MapsTo T.mulVec (step a (phase E.N (logCoord t) * A t) p)
      (step a (phase F.N (logCoord s) * B s) p)) : E.move F A B t s T ∈ E.filt F 0 := by
  intro p v hv
  rw [add_zero]
  change _ ∈ step a F.L p
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨v,hv,he⟩ := he p (show (phase E.N (logCoord t) * A t).mulVec u ∈ _ from ⟨u,hu,rfl⟩)
  refine ⟨v,hv,?_⟩
  have ha : E.outChange A t * E.L = A t := by rw [outChange,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr E.det),mul_one]
  have hb' : F.inChange B s * B s = F.L := by rw [inChange,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),mul_one]
  unfold move translated
  rw [mulVec_mulVec,mul_assoc,ha,mul_assoc,mul_assoc,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← he]
  rw [mulVec_mulVec _ (phase F.N (-logCoord s)),← mul_assoc,phase_neg_mul,one_mul,mulVec_mulVec,hb']

theorem moves_mem (ha : (A t).det ≠ 0) (hb : (B s).det ≠ 0)
    (he : e ∈ integralFlagTransports a Q Q (phase E.N (logCoord t) * A t) (phase F.N (logCoord s) * B s)) :
    E.move F A B t s e.l ∈ E.filt F 0 ∧ F.move E B A s t e.v ∈ F.filt E 0 := by
  constructor
  · refine move_mem hb fun p v hv => ?_
    rw [← he.2.2 p]
    exact mem_image_of_mem _ hv
  refine move_mem ha fun p v hv => ?_
  rw [← he.2.2 p] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  rwa [mulVec_mulVec,e.vl,one_mulVec]

theorem return_mem (ha : (A t).det ≠ 0) (hb : (B s).det ≠ 0)
    (he : e ∈ integralFlagTransports a Q Q (phase E.N (logCoord t) * A t) (phase F.N (logCoord s) * B s)) :
    F.move E B A s t e.v * F.N * E.move F A B t s e.l ∈ E.filt E (-1) := by
  obtain ⟨hu,hv⟩ := moves_mem ha hb he
  simpa only [add_zero,zero_add] using E.filt_mul F (F.filt_mul F hv F.n_filt) hu

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
