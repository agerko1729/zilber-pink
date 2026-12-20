import ZilberPink.DiskGaugePolynomials
import ZilberPink.GaugeLineJet
import ZilberPink.DiskGaugeAgreement

/-!
# Differentiating entries of a horizontal gauge with varying coefficients
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

namespace DifferentialTests

open MvPolynomial
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {x : ℂ} {u v : Y → ℂ → ℂ}

open DiskFlow
variable {r n : ℕ} {F : Y → ℂ → Mat r} {A B : Y → Data r} {P : Finset ℂ}
    {e : Option (Fin r) → ℕ} {c : Y → Idx (Option (Fin r)) r n → ℂ}

theorem gen_family (hx : x ∉ P) (hg : ∀ i, Generated L x (fun y _ => c y i))
    (hc : ∀ y i z, z ∉ P → A y i z = family P e (c y) i z) : DataGen L x A := by
  intro i j k
  have ht (l : Fin n) : AnalyticAt ℂ (term P e i l.val) x :=
    (analyticAt_id.pow _).div ((analyticAt_poles P x).pow _) (pow_ne_zero _ ((poles_ne_zero P x).mpr hx))
  refine (Generated.sum fun l => (hg (i,j,k,l)).mul (.known (ht l))).congr fun y => ?_
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with t h
  rw [hc y i t h,family_sum]

theorem between_analytic {U H W : ℂ → Mat r} (h : ∀ᶠ t in 𝓝 x, Between H W U t) : AnalyticAt ℂ U x :=
  (show DifferentiableOn ℂ U {z | Between H W U z} from
    fun _ hz => hz.differentiableAt.differentiableWithinAt).analyticAt h

theorem gen_derivative (ha : DataGen L x A) (hb : DataGen L x B) (hf : MatGen L x F)
    (hd : ∀ y, ∀ᶠ t in 𝓝 x, Between (A y none) (B y none) (F y) t) (i j : Fin r) :
    Generated L x (fun y => deriv (fun t => F y t i j)) := by
  refine (((hb none).mul hf i j).sub (hf.mul (ha none) i j)).congr fun y => ?_
  filter_upwards [hd y] with t ht
  let H : Mat r →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
  exact (H.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht).deriv.symm

end DifferentialTests

end FilteredLine
end
end ZilberPink.Fuchsian
