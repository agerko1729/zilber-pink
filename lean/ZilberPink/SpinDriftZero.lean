import ZilberPink.SpinJetIdentities

/-!
# Zeros persist when the field variation of the entire jet is scalar
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

theorem Drift.zero_germ {f : ℂ → ℂ} {c : ℂ} (h : ∀ n, Drift δ n x f (fun t => c * f t))
    (hd : δ x ≠ 0) (hf : f x = 0) : ∀ᶠ t in 𝓝 x, f t = 0 := by
  apply FilteredLine.DifferentialTests.germ_zero (h 0).left
  intro k
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hh := (h (k+1)).jet k (Nat.lt_succ_self k)
    rw [iteratedDeriv_const_mul_field,ih,map_zero,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hd

theorem Motion.mat_const (N : Mat r) : Motion δ n x (fun _ => N) (fun _ => δ.mat N) :=
  fun i j => Drift.const (N i j)

theorem Sample.times (h : Sample δ F (fun _ => 0) x) (N : Mat r) :
    Motion δ n x (fun t => F t * N) (fun t => F t * (discrepancy δ F (fun _ => 0) x * N + δ.mat N)) := by
  apply ((h.drift n).mul (Motion.mat_const N)).congr .rfl
  exact .of_forall fun t => by simp only [transportJet,zero_mul,zero_add,mul_assoc,mul_add]

theorem Sample.action (h : Sample δ F (fun _ => 0) x) (N : Mat r) :
    Motion δ n x (fun t => F t * N * (F t)⁻¹)
      (fun t => F t * (discrepancy δ F (fun _ => 0) x * N + δ.mat N -
        N * discrepancy δ F (fun _ => 0) x) * (F t)⁻¹) := by
  apply ((h.times N).mul ((h.drift n).inv h.det)).congr .rfl
  filter_upwards [(continuous_id.matrix_det.continuousAt.comp h.source.continuousAt).eventually_ne h.det] with t ht
  change (F t).det ≠ 0 at ht
  have he := (F t).nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht)
  simp only [transportJet,zero_mul,zero_add,←mul_assoc (F t)⁻¹,he,one_mul,mul_sub,sub_mul,mul_neg]
  simp only [mul_assoc,sub_eq_add_neg]
end
end ZilberPink.Fuchsian.SpinSquare
