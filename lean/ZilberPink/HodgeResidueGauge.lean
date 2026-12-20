import ZilberPink.HodgeResidueLift

/-! Coordinates of the single-valued logarithmic frame in the Betti fibers. -/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix NormedSpace HodgeMinors Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)

def patchMatrix (i y : X) : Mat d := (V.change i y y).map (Int.castRingHom ℂ)

@[simp] theorem patchMatrix_self (y : X) : V.patchMatrix y y = 1 := by
  simp [patchMatrix,V.id_change _ _ (V.covers y)]

theorem patchMatrix_det {i y : X} (h : y ∈ V.patch i) : (V.patchMatrix i y).det ≠ 0 :=
  (V.transition h (V.covers y)).det_left_ne_zero

namespace LogPuncture

variable {V} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    (G : V.LogPuncture p r f x T)

def atLog (z : ℂ) : Mat d := phase G.D.L (turn⁻¹*z) * (G.A (logParameter G.k 1 z)).l

def toLog (t : ℂ) : Mat d := G.atLog (Complex.log t)

def diskBasis (t : ℂ) : Mat d := (G.toLog t)⁻¹

theorem atLog_det (z : ℂ) : (G.atLog z).det ≠ 0 := by
  rw [atLog,det_mul]
  exact mul_ne_zero (phase_det _ _) (G.A _).det_left_ne_zero

theorem toLog_det (t : ℂ) : (G.toLog t).det ≠ 0 := G.atLog_det _

theorem diskBasis_det (t : ℂ) : (G.diskBasis t).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((G.toLog t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (G.toLog_det t)))

theorem inv_diskBasis (t : ℂ) : (G.diskBasis t)⁻¹ = G.toLog t :=
  nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.toLog_det t))

theorem atLog_eq {t z : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) (he : Complex.exp z = t) :
    G.atLog z = G.toLog t := by
  apply periodic_of_exp (F := G.atLog) _ (he.symm ▸ ht') (he.trans (Complex.exp_log ht).symm)
  intro s hs
  rw [atLog,atLog,mul_add,inv_mul_cancel₀ turn_ne,phase_add,show phase G.D.L 1 = T.l by simp [phase,G.D.exp_L],
    show logParameter G.k 1 (s+turn) = _ from logParameter_translate ..,Nat.cast_one,one_mul,G.shift _ (logParameter_mem G.bounds.ramified.pos 1 hs),
    RationalChange.mul_l,RationalChange.inv_l,← mul_assoc,mul_assoc _ T.l,T.lv,mul_one]

theorem toLog_flag {t : ℂ} (ht : t ≠ 0) :
    let y := f (powerDisk p r 1 t)
    G.toLog t * V.H y y = Residue.frame G.D (V.flatFrame (f ∘ param p r G.k) G.A) G.k t := by
  simp only [Residue.frame,diskFrame,Function.comp_apply,flatFrame,toLog,atLog,logCoord,mul_assoc,
    param_logParameter p r G.bounds.ramified.pos.ne',Complex.exp_log ht]

theorem extension :
    ∃ F : ℂ → Mat d, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      let y := f (powerDisk p r 1 t)
      (F t).det ≠ 0 ∧ ∀ l, step V.label (F t) l = step V.label ((G.diskBasis t)⁻¹ * V.H y y) l := by
  obtain ⟨F,hf,h₀,he⟩ := G.bounds.extension
  refine ⟨F,hf,h₀,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t hh ht
  dsimp only
  rw [G.inv_diskBasis,G.toLog_flag ht]
  exact hh

end LogPuncture
end
end ZilberPink.Coordinates.Variation
