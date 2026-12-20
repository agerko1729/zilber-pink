import ZilberPink.InfinitesimalOrders
import ZilberPink.PlaneComparisonInfinity

/-!
# Behavior of a deformation in the splitting frame at infinity
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open Matrix
variable {P : Finset ℂ} {d : Fin r → ℤ}

def Solution (P : Finset ℂ) (A B F : ℂ → Mat r) :=
  ∀ t ∉ P, SolvesAt A B F t

def EndProfile (d : Fin r → ℤ) (B : ℂ → Mat r) :=
  ∃ C : ℂ → Mat r, AnalyticAt ℂ C 0 ∧
    ∀ i j, Leading (fun t => B t i j) (1+d j-d i) (fun t => C t i j)

private theorem scale_det (d : Fin r → ℤ) {t : ℂ} (ht : t ≠ 0) : (scale d t).det ≠ 0 := by
  rw [scale,det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ ht

private theorem atInfinity_scale {B : Mat r} {t : ℂ} (ht : t ≠ 0)
    (h : ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * B i j) :
    scale d t * atInfinity A t = -t⁻¹ • (B * scale d t) := by
  ext i j
  simp only [scale,atInfinity,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,h]
  rw [zpow_sub₀ ht,zpow_add₀ ht,zpow_one]
  field_simp [zpow_ne_zero _ ht]

theorem Solution.leading (h : Solution P A B F) (ha : NormalSplit P A d) (hb : EndProfile d B) :
    ∃ H : ℂ → Mat r, AnalyticAt ℂ H 0 ∧
      ∀ i j, Leading (fun t => F t i j) (d j-d i) (fun t => H t i j) := by
  obtain ⟨A',ha,ha'⟩ := ha.infinite
  let G := fun t => scale d t * F t⁻¹ * (scale d t)⁻¹
  let B' := fun t => scale d t * atInfinity B t * (scale d t)⁻¹
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), SolvesAt A' B' G t := by
    filter_upwards [ha',eventually_off_inv P,self_mem_nhdsWithin] with t ht hp hn
    exact ((h _ hp).infinity hn).transport ht (scale_det d hn)
  obtain ⟨C,hc,he⟩ := hb
  have hp : PoleLE 0 1 B' := by
    refine ⟨fun z => -C z,hc.neg,?_⟩
    have he' : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, B t⁻¹ i j = t^(1+d j-d i) * C t i j :=
      eventually_all.mpr fun i => eventually_all.mpr (he i)
    filter_upwards [he',self_mem_nhdsWithin] with t ht hn
    rw [weight,sub_zero,pow_one,show B' t = scale d t * atInfinity B t * (scale d t)⁻¹ from rfl,
      atInfinity_scale hn ht,smul_mul_assoc,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (scale_det d hn)),
      mul_one,smul_smul,mul_neg,mul_inv_cancel₀ (show t ≠ 0 from hn),neg_one_smul]
  obtain ⟨H,hH,he⟩ := pole_bound (e := 0) ha hp hh
  have he : H =ᶠ[𝓝[≠] 0] G := he.mono fun _ ht => by simpa only [weight,pow_zero,one_smul] using ht
  refine ⟨H,hH,fun i j => ?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hn
  have hk : scale d t * F t⁻¹ = H t * scale d t := by
    rw [ht,show G t = scale d t * F t⁻¹ * (scale d t)⁻¹ from rfl,
      mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (scale_det d hn)),mul_one]
  have hu := congrArg (fun C : Mat r => C i j) hk
  simp only [scale,diagonal_mul,mul_diagonal] at hu
  rw [zpow_sub₀ (show t ≠ 0 from hn),div_mul_eq_mul_div]
  exact (eq_div_iff (zpow_ne_zero _ hn)).mpr (by rw [mul_comm,hu,mul_comm])

end Infinitesimal
end
end ZilberPink.Fuchsian
