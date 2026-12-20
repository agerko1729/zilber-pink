import ZilberPink.TraceEvidenceBranch
import ZilberPink.ArithmeticRetractHorizontal

/-!
# Velocities of algebraic inclusions
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open Retract
variable (δ : ArithmeticDerivation) {s m : ℕ} {x : ℂ} {H K : ℂ → Rect s r} {W : ℂ → Rect r m}

def dot (K : ℂ → Rect s r) (t : ℂ) := (K t).map δ - δ t • deriv K t

theorem dot_congr (h : H =ᶠ[𝓝 x] K) : dot δ H x = dot δ K x := by
  erw [dot,dot,h.self_of_nhds,h.deriv_eq]
  rfl

theorem dot_sub (h : DifferentiableAt ℂ H x) (k : DifferentiableAt ℂ K x) :
    dot δ (fun t => H t - K t) x = dot δ H x - dot δ K x := by
  erw [dot,dot,dot,(h.hasDerivAt.fun_sub k.hasDerivAt).deriv,smul_sub]
  ext i j
  simp only [Matrix.sub_apply,Matrix.map_apply,map_sub]
  abel

theorem dot_mul (k : DifferentiableAt ℂ K x) (w : DifferentiableAt ℂ W x) :
    dot δ (fun t => K t * W t) x = dot δ K x * W x + K x * dot δ W x := by
  have he : (K x * W x).map δ = (K x).map δ * W x + K x * (W x).map δ := by
    ext i j
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,map_sum,δ.leibniz,smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  erw [dot,dot,dot,(derivative_mul k.hasDerivAt w.hasDerivAt).deriv,he]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

theorem dot_deriv (h : ∀ i j, AlgebraicGerm (fun t => K t i j) x) :
    HasDerivAt (dot δ K) (dot δ (deriv K) x) x := by
  have he : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ K t := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).1.eventually_analyticAt] with t ht
    exact (derivative (T:=fun i j => deriv (fun u => K u i j) t)
      (fun i j => (ht i j).differentiableAt.hasDerivAt)).differentiableAt
  have hk (i j) : deriv (fun u => K u i j) =ᶠ[𝓝 x] fun t => deriv K t i j :=
    he.mono fun t ht => (derivative_entry ht.hasDerivAt i j).deriv
  have hl : DifferentiableAt ℂ (deriv K) x := by
    apply HasDerivAt.differentiableAt (f':=fun i j => deriv (deriv (fun u => K u i j)) x)
    exact derivative fun i j => (h i j).1.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq (hk i j).symm
  apply derivative
  intro i j
  have hg := (h i j).drift δ 2
  have hz : (fun t => dot δ K t i j) =ᶠ[𝓝 x] raw δ (fun t => K t i j) :=
    (hk i j).mono fun t ht => by simp only [dot,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,raw,ht]
  apply (hg.right.differentiableAt.hasDerivAt.congr_of_eventuallyEq hz).congr_deriv
  have hm := hg.derivative.value
  rw [(hk i j).self_of_nhds,(hk i j).deriv_eq,(derivative_entry hl.hasDerivAt i j).deriv] at hm
  exact eq_sub_of_add_eq hm.symm

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
