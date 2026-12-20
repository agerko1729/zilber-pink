import ZilberPink.MotionSpectrumWord

/-!
# Extending the split denominator and holomorphic equation to every admissible specialization
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open ArithmeticKernel FrameTuple GaugeFamily
variable {d : Fin r → ℤ} {h : ℕ} {p q : Vec (h+r*r)} {W : Slots d l → Ring h}
    {s : Fin l → Fin h} {V : Variation (model P) r}

theorem specializes_denominator_base {p q : Vec h} (hW : scalarPart (basis W p) = polePolynomial (Finset.univ.image (p ∘ s)))
    (hi : Injective (p ∘ s)) (hq : Injective (q ∘ s)) (hs : Specialization.Specializes p q) :
    scalarPart (basis W q) = polePolynomial (Finset.univ.image (q ∘ s)) := by
  let u : Fin l → Ring h := fun i => MvPolynomial.X (s i)
  have he (t : Vec h) : Specialization.value t ∘ u = t ∘ s := funext fun i => MvPolynomial.eval₂_X ..
  have ht : Equations.Specializes (Specialization.value p) (Specialization.value q) := hs
  have hp : (scalarPart W).map (Specialization.value p) =
      polePolynomial (roots u (Specialization.value p)) := by
    rw [scalar_basis,roots,he];exact hW
  have hh := ht.denominator (u:=u) (by rw [he];exact hi) (by rw [he];exact hq) hp
  rwa [scalar_basis,roots,he] at hh

theorem specializes_denominator (hW : scalarPart (basis W (base h r p)) = polePolynomial (Finset.univ.image (base h r p ∘ s)))
    (hi : Injective (base h r p ∘ s)) (hq : Injective (base h r q ∘ s)) (hs : Specialization.Specializes p q) :
    scalarPart (basis W (base h r q)) = polePolynomial (Finset.univ.image (base h r q ∘ s)) :=
  specializes_denominator_base hW hi hq (specializes_base hs)

theorem analytic_coefficient (hD : scalarPart (basis W (base h r p)) = polePolynomial P) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ (uncurry (coeff W ∘ base h r)) (p,z) := by
  have ha : AnalyticAt ℂ (basis W ∘ base h r) p := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun t => MvPolynomial.eval₂ _ (base h r t) (W i)) p
    simp only [MvPolynomial.eval₂_eq_eval_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_base h r p)) _
  exact (analytic_system hD hz).comp_of_eq ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl

theorem analytic_equation (hD : scalarPart (basis W (base h r p)) = polePolynomial P) :
    AnalyticOnNhd ℂ (coeff W (base h r p)) (punctured P) :=
  fun _ hz => (analytic_system hD hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

end
end ZilberPink.ScottMotion
