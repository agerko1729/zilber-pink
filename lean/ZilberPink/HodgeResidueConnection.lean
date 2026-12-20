import ZilberPink.HodgeResidueGauge

/-! The logarithmic basis and its connection in an arbitrary disk parameter. -/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix NormedSpace HodgeMinors Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)

def localBasis (g : ℂ → X) (B : ℂ → Mat d) (z t : ℂ) : Mat d := V.patchMatrix (g z) (g t) * B t

@[simp] theorem localBasis_self (g : ℂ → X) (B : ℂ → Mat d) (z : ℂ) : V.localBasis g B z z = B z := by
  simp [localBasis]

namespace LogPuncture

variable {V} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    (G : V.LogPuncture p r f x T) {g : ℂ → X} {b : ℂ → ℂ} {z : ℂ}

theorem local_expression (hb : AnalyticAt ℂ b z) (hn : b z ≠ 0) (hs : ‖b z‖ < 1)
    (he : g =ᶠ[𝓝 z] f ∘ powerDisk p r 1 ∘ b) :
    ∃ (C : Mat d) (l : ℂ → ℂ), AnalyticAt ℂ l z ∧
      (∀ᶠ t in 𝓝 z, Complex.exp (l t) = b t) ∧
      V.localBasis g (G.diskBasis ∘ b) z =ᶠ[𝓝 z] (fun t => C * phase G.D.L (-(turn⁻¹ * l t))) := by
  obtain ⟨a,ha,hh⟩ := exists_logBranch hn hs
  let l := a ∘ b
  let u := logParameter G.k 1 ∘ l
  have hu : AnalyticAt ℂ u z := (analytic_logParameter ..).comp (ha.comp hb)
  have hlog : ∀ᶠ t in 𝓝 z, b t ≠ 0 ∧ ‖b t‖ ≤ 1 ∧ Complex.exp (l t) = b t := hb.continuousAt.eventually hh
  have hg : ∀ᶠ t in 𝓝 z, (f ∘ param p r G.k) (u t) = g t := by
    filter_upwards [hlog,he] with t ht he
    simp only [Function.comp_apply,u,param_logParameter p r G.bounds.ramified.pos.ne',ht.2.2,he]
  have hz : u z ∈ upper := logParameter_mem G.bounds.ramified.pos 1
    (by rw [hlog.self_of_nhds.2.2]; exact hs.le)
  let e := G.A (u z)
  refine ⟨e.v,l,ha.comp hb,hlog.mono fun _ ht => ht.2.2,?_⟩
  filter_upwards [hg,hlog,hu.continuousAt.eventually (G.flat _ hz).2] with t hgt ht hf
  obtain ⟨_,hf⟩ := hf
  have he' : (G.A (u t)).l = e.l * V.patchMatrix (g z) (g t) := by
    rw [← hg.self_of_nhds,← hgt,hf,RationalChange.mul_l]
    rfl
  have hv := G.atLog_eq ht.1 ht.2.1 ht.2.2
  change phase G.D.L (turn⁻¹*l t) * (G.A (u t)).l = G.toLog (b t) at hv
  have hw : V.patchMatrix (g z) (g t) = e.v * phase G.D.L (-(turn⁻¹*l t)) * G.toLog (b t) := by
    rw [← hv,he',← mul_assoc,mul_assoc e.v,phase_neg_mul,mul_one,← mul_assoc,e.vl,one_mul]
  rw [localBasis,hw,Function.comp_apply,diskBasis,mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.toLog_det _)),mul_one]

open scoped Matrix.Norms.Frobenius in
private theorem phase_derivative (A C : Mat d) {l : ℂ → ℂ} (hl : DifferentiableAt ℂ l z) :
    HasDerivAt (fun t => C * phase A (l t)) (deriv l z • (C * phase A (l z) * A)) z := by
  have h := ((hasDerivAt_exp_smul_const A (l z)).scomp z hl.hasDerivAt).const_mul C
  simpa only [phase,mul_smul_comm,mul_assoc,Function.comp_apply] using h

theorem local_connection (hb : AnalyticAt ℂ b z) (hn : b z ≠ 0) (hs : ‖b z‖ < 1)
    (he : g =ᶠ[𝓝 z] f ∘ powerDisk p r 1 ∘ b) :
    AnalyticAt ℂ (V.localBasis g (G.diskBasis ∘ b) z) z ∧
      HasDerivAt (V.localBasis g (G.diskBasis ∘ b) z)
        (-(deriv b z / (turn * b z)) • (G.diskBasis (b z) * G.D.L)) z := by
  obtain ⟨C,l,hl,hlog,h⟩ := G.local_expression hb hn hs he
  let c := fun t => -(turn⁻¹ * l t)
  have ha : AnalyticAt ℂ c z := (analyticAt_const.fun_mul hl).neg
  have hf : AnalyticAt ℂ (fun t => C * phase G.D.L (c t)) z :=
    analytic_matrix_mul analyticAt_const ((G.D.analytic_phase _).comp ha)
  have he' : G.diskBasis (b z) = C * phase G.D.L (c z) := by
    simpa only [localBasis_self,Function.comp_apply] using h.self_of_nhds
  have hd : deriv c z = -(deriv b z / (turn * b z)) := by
    have hv : deriv b z = b z * deriv l z := by
      have h' := hl.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq
        (show b =ᶠ[𝓝 z] (fun t => Complex.exp (l t)) from hlog.mono fun _ hx => hx.symm)
      rw [h'.deriv,hlog.self_of_nhds]
    have hh := (hl.differentiableAt.hasDerivAt.const_mul turn⁻¹).neg
    change HasDerivAt c _ z at hh
    rw [hh.deriv,hv]
    field_simp [turn_ne,hn]
  refine ⟨hf.congr h.symm,?_⟩
  rw [he',← hd]
  exact (phase_derivative G.D.L C ha.differentiableAt).congr_of_eventuallyEq h

end LogPuncture
end
end ZilberPink.Coordinates.Variation
