import ZilberPink.BKUSymmetryLine
import ZilberPink.BKUSymmetryPivot

/-!
# A parabolic matrix normalizing a tangent symmetry

If a constant symmetry moves the central flag, an initially parabolic
matrix whose bracket with it is tangent also acts tangentially along
the germ. Neither matrix has to preserve a rational lattice.
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P)

theorem symmetry_of_bracket (hn : A (coord x) ∉ parabolicSpace V.label 1) {S T : Mat r}
    (hS : S ∈ R.symmetries x) (hs : R.conjugation x S (coord x) ∉ parabolicSpace V.label 1)
    (ht : R.conjugation x T (coord x) ∈ parabolicSpace V.label 1)
    (hbr : S*T - T*S ∈ R.symmetries x) : T ∈ R.symmetries x := by
  let X := R.conjugation x T
  let Y := R.conjugation x S
  let F := parabolicSpace V.label 1
  obtain ⟨p,hp,hy⟩ := R.symmetry_ratio x hn hS
  obtain ⟨q,hq,hc⟩ := R.symmetry_ratio x hn hbr
  have hp₀ : p (coord x) ≠ 0 := by
    intro he
    apply hs
    simpa only [he,zero_smul,sub_zero] using hy.self_of_nhds
  let u := fun t => (p t)⁻¹
  have hu : AnalyticAt ℂ u (coord x) := hp.inv hp₀
  have hb : ∀ᶠ t in 𝓝 (coord x), A t - u t • Y t ∈ F := by
    filter_upwards [hy,hp.continuousAt.eventually_ne hp₀] with t h hh
    have he : A t - u t • Y t = u t • (-(Y t - p t • A t)) := by
      rw [neg_sub,smul_sub,smul_smul,show u t * p t = 1 from inv_mul_cancel₀ hh,one_smul]
    rw [he]
    exact F.smul_mem _ (F.neg_mem h)
  have hw : ∀ᶠ t in 𝓝 (coord x), Y t * X t - X t * Y t - (q t * u t) • Y t ∈ F := by
    filter_upwards [hc,hb,R.commutator_conjugation x S T] with t hc hb he
    rw [he] at hc
    have h : Y t * X t - X t * Y t - (q t * u t) • Y t =
        (Y t * X t - X t * Y t - q t • A t) + q t • (A t - u t • Y t) := by module
    rw [h]
    exact F.add_mem hc (F.smul_mem _ hb)
  obtain ⟨g,_,_,hg⟩ := CurveSymmetry.line_equation V.label
    (R.analytic_conjugation x T) (R.analytic_conjugation x S) (R.analytic_connection (coord_notMem x))
    hu (hq.fun_mul hu) ht (R.deriv_conjugation x T) (R.deriv_conjugation x S) hb hw
  change ∀ᶠ t in 𝓝 (coord x), CurveSymmetry.minors V.label (R.C x t) (A t) T = 0
  filter_upwards [hg,hy] with t h h'
  apply CurveSymmetry.zero_of_parabolic V.label (c := g t * p t)
  change X t - (g t * p t) • A t ∈ F
  have he : X t - (g t * p t) • A t = (X t - g t • Y t) + g t • (Y t - p t • A t) := by module
  rw [he]
  exact F.add_mem h (F.smul_mem _ h')

end
end ZilberPink.Fuchsian.Realization
