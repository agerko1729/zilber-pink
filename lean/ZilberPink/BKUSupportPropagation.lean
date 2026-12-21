import ZilberPink.BKUSupportFrame
import ZilberPink.BKUSupportPivot

/-!
# Propagation along a projected tangent line

The projected velocity controls tangency, and the adjusted connection
gives the exact equation on supported infinitesimal actions.
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P) (E : Mat r)

theorem projected_symmetry_of_bracket (hf : FlatForm.Adapted R (fun _ => 1))
    (he : E*E = E) (hE : ∀ U ∈ V.genericGroup x, Commute E U)
    (hn : R.projected x E (coord x) ∉ parabolicSpace V.label 1) (S₀ T₀ : Mat r)
    (hS : E*S₀*E ∈ R.projectedSymmetries x E)
    (hs : R.conjugation x (E*S₀*E) (coord x) ∉ parabolicSpace V.label 1)
    (ht : R.conjugation x (E*T₀*E) (coord x) ∈ parabolicSpace V.label 1)
    (hbr : (E*S₀*E)*(E*T₀*E) - (E*T₀*E)*(E*S₀*E) ∈ R.projectedSymmetries x E) :
    E*T₀*E ∈ R.projectedSymmetries x E := by
  let S := E*S₀*E
  let T := E*T₀*E
  let K := R.projected x E
  let X := R.conjugation x T
  let Y := R.conjugation x S
  let F := parabolicSpace V.label 1
  obtain ⟨p,hp,hy⟩ := R.projected_ratio x E hn hS
  obtain ⟨q,hq,hc⟩ := R.projected_ratio x E hn hbr
  have hp₀ : p (coord x) ≠ 0 := by
    intro he
    apply hs
    simpa only [he,zero_smul,sub_zero] using hy.self_of_nhds
  let u := fun t => (p t)⁻¹
  have hu : AnalyticAt ℂ u (coord x) := hp.inv hp₀
  have hb : ∀ᶠ t in 𝓝 (coord x), K t - u t • Y t ∈ F := by
    filter_upwards [hy,hp.continuousAt.eventually_ne hp₀] with t h hh
    have he : K t - u t • Y t = u t • (-(Y t - p t • K t)) := by
      rw [neg_sub,smul_sub,smul_smul,show u t * p t = 1 from inv_mul_cancel₀ hh,one_smul]
    rw [he]
    exact F.smul_mem _ (F.neg_mem h)
  have hw : ∀ᶠ t in 𝓝 (coord x), Y t * X t - X t * Y t - (q t * u t) • Y t ∈ F := by
    filter_upwards [hc,hb,R.commutator_conjugation x S T] with t hc hb he
    change R.conjugation x (S*T - T*S) t - q t • K t ∈ F at hc
    rw [he] at hc
    have h : Y t * X t - X t * Y t - (q t * u t) • Y t =
        (Y t * X t - X t * Y t - q t • K t) + q t • (K t - u t • Y t) := by module
    rw [h]
    exact F.add_mem hc (F.smul_mem _ hb)
  have hK : ∀ᶠ t in 𝓝 (coord x), R.supportConnection x E t - u t • Y t ∈ F := by
    filter_upwards [R.supportConnection_sub x E hf he hE,hb] with t h₁ h₂
    have hd : R.supportConnection x E t - u t • Y t =
        (R.supportConnection x E t - K t) + (K t - u t • Y t) := by abel
    rw [hd]
    exact F.add_mem h₁ h₂
  obtain ⟨g,_,_,hg⟩ := CurveSymmetry.line_equation V.label
    (R.analytic_conjugation x T) (R.analytic_conjugation x S) (R.analytic_supportConnection x E)
    hu (hq.fun_mul hu) ht (R.deriv_support x E he T₀) (R.deriv_support x E he S₀) hK hw
  change ∀ᶠ t in 𝓝 (coord x), CurveSymmetry.minors V.label (R.C x t) (K t) T = 0
  filter_upwards [hg,hy] with t h h'
  apply CurveSymmetry.zero_of_parabolic V.label (c := g t * p t)
  change X t - (g t * p t) • K t ∈ F
  have he : X t - (g t * p t) • K t = (X t - g t • Y t) + g t • (Y t - p t • K t) := by module
  rw [he]
  exact F.add_mem h (F.smul_mem _ h')

end
end ZilberPink.Fuchsian.Realization
