import ZilberPink.TraceEvidenceRect

/-!
# Horizontal direct summands inherit arithmetic corrections
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open Retract
variable {s : ℕ} (δ : ArithmeticDerivation) {x : ℂ}
    {D G : ℂ → Mat s} {K : ℂ → Rect s r} {W : ℂ → Rect r s}

theorem dot_horizontal (ha : DifferentiableAt ℂ A x) (hd : DifferentiableAt ℂ D x)
    (hk : ∀ᶠ t in 𝓝 x, HasDerivAt K (D t * K t - K t * A t) t)
    (hl : ∀ i j, AlgebraicGerm (fun t => K t i j) x) :
    HasDerivAt (dot δ K)
      (arithVel δ D x * K x + D x * dot δ K x - (dot δ K x * A x + K x * arithVel δ A x)) x := by
  have hv := dot_deriv δ hl
  have he : deriv K =ᶠ[𝓝 x] fun t => D t * K t - K t * A t := hk.mono fun _ ht => ht.deriv
  have h := hk.self_of_nhds.differentiableAt
  rw [dot_congr δ he,dot_sub δ (derivative_mul hd.hasDerivAt h.hasDerivAt).differentiableAt
    (derivative_mul h.hasDerivAt ha.hasDerivAt).differentiableAt,dot_mul δ hd h,dot_mul δ h ha] at hv
  exact hv

def projected (δ : ArithmeticDerivation) (W : ℂ → Rect r s) (G : ℂ → Mat s)
    (K : ℂ → Rect s r) (t : ℂ) : Mat r :=
  W t * (G t * K t - dot δ K t)

theorem project_correction (ha : DifferentiableAt ℂ A x) (hd : DifferentiableAt ℂ D x)
    (hk : ∀ᶠ t in 𝓝 x, HasDerivAt K (D t * K t - K t * A t) t)
    (hl : ∀ i j, AlgebraicGerm (fun t => K t i j) x)
    (hw : HasDerivAt W (A x * W x - W x * D x) x) (he : W x * K x = 1)
    (hg : SolvesAt D (arithVel δ D) G x) :
    SolvesAt A (arithVel δ A) (projected δ W G K) x := by
  have hn := dot_horizontal δ ha hd hk hl
  have hu := derivative_mul hg hk.self_of_nhds
  apply (derivative_mul hw (hu.fun_sub hn)).congr_deriv
  simp only [projected,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,
    he,Matrix.one_mul]
  abel

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
