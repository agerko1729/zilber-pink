import ZilberPink.SpinDriftPersist

/-!
# First variation of a step and persistence of an infinitesimally invariant vector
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

variable {a : Fin r → ℤ} {p : ℤ}

theorem step_inverse (h : (F x).det ≠ 0) (v : Vec r) :
    v ∈ step a (F x)⁻¹ p ↔ ∀ i, ¬ p ≤ a i → (F x).mulVec v i = 0 := by
  have hu := isUnit_iff_ne_zero.mpr h
  rw [mem_step_iff _ _ ((F x).isUnit_nonsing_inv_det hu),(F x).nonsing_inv_nonsing_inv hu]

theorem Sample.step_germ {v : Vec r} (h : Sample δ F (fun _ => 0) x) (hd : δ x ≠ 0)
    (he : ∃ c : ℂ, (discrepancy δ F (fun _ => 0) x).mulVec v + δ ∘ v = c • v)
    (hv : v ∈ step a (F x)⁻¹ p) : ∀ᶠ t in 𝓝 x, v ∈ step a (F t)⁻¹ p := by
  have hi (i : Fin r) : ∀ᶠ t in 𝓝 x, ¬ p ≤ a i → (F t).mulVec v i = 0 := by
    by_cases hh : p ≤ a i
    · exact .of_forall fun _ ht => (ht hh).elim
    exact (h.vec_zero hd he i ((step_inverse h.det v).mp hv i hh)).mono fun _ ht _ => ht
  filter_upwards [eventually_all.mpr hi,(continuous_id.matrix_det.continuousAt.comp h.source.continuousAt).eventually_ne h.det]
    with t ht hh
  exact (step_inverse (F:=F) (x:=t) hh v).mpr ht

theorem Sample.step_velocity {v : ℂ → Vec r} (h : Sample δ F (fun _ => 0) x)
    (ha : AnalyticAt ℂ v x) (hv : ∀ᶠ t in 𝓝 x, v t ∈ step a (F t)⁻¹ p) :
    (discrepancy δ F (fun _ => 0) x).mulVec (v x) + (δ ∘ v x - δ x • deriv v x) ∈ step a (F x)⁻¹ p := by
  let w := δ ∘ v x - δ x • deriv v x
  have hm (j) : Drift δ 1 x (fun t => v t j) (fun _ => w j) := by
    refine ⟨analyticAt_pi_iff.mp ha j,analyticAt_const,?_⟩
    intro k hk
    have h₀ : k = 0 := by omega
    subst k
    rw [zero_add,iteratedDeriv_zero,iteratedDeriv_zero,iteratedDeriv_one,(hasDerivAt_pi.mp ha.differentiableAt.hasDerivAt j).deriv]
    exact (sub_add_cancel _ _).symm
  apply (step_inverse h.det _).mpr
  intro i hi
  have hh := (Drift.sum Finset.univ (fun j _ => (h.drift 1 i j).mul (hm j))).value
  have he : (fun t => (F t).mulVec (v t) i) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hv,(continuous_id.matrix_det.continuousAt.comp h.source.continuousAt).eventually_ne h.det] with t ht hs
    exact (step_inverse (F:=F) (x:=t) hs _).mp ht i hi
  simp only [transportJet,zero_mul,zero_add,Finset.sum_add_distrib] at hh
  change δ ((F x).mulVec (v x) i) = ((F x * _).mulVec (v x) i + (F x).mulVec w i) +
    δ x * deriv (fun t => (F t).mulVec (v t) i) x at hh
  rw [he.eq_of_nhds,he.deriv_eq,deriv_const,map_zero,mul_zero,add_zero] at hh
  rw [mulVec_add,mulVec_mulVec]
  exact hh.symm
end
end ZilberPink.Fuchsian.SpinSquare
