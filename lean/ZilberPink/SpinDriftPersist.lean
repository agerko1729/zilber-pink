import ZilberPink.SpinDriftZero
import ZilberPink.PermutedSpinRestriction

/-!
# Persistence of filtered comparisons under a derivation moving the base point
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

theorem Sample.upper_germ (h : Sample δ F (fun _ => 0) x) (hd : δ x ≠ 0)
    (he : ∃ c : ℂ, discrepancy δ F (fun _ => 0) x * N + δ.mat N -
        N * discrepancy δ F (fun _ => 0) x = c • N)
    {a : Fin r → ℤ} (hx : FilteredLine.upper a (bridge F N x x)) :
    ∀ᶠ t in 𝓝 x, FilteredLine.upper a (bridge F N t t) := by
  obtain ⟨c,hc⟩ := he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hi : a i < a j
  · have hj (n : ℕ) : Drift δ n x (fun t => bridge F N t t i j) (fun t => c * bridge F N t t i j) := by
      have hh := h.action (n:=n) N i j
      simpa only [hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,bridge] using hh
    exact (Drift.zero_germ hj hd (hx i j hi)).mono fun _ ht _ => ht
  exact .of_forall fun _ ht => (hi ht).elim

theorem Sample.vec {v : Vec r} (h : Sample δ F (fun _ => 0) x) (i : Fin r) :
    Drift δ n x (fun t => (F t).mulVec v i)
      (fun t => (F t).mulVec ((discrepancy δ F (fun _ => 0) x).mulVec v + δ ∘ v) i) := by
  have hu := Drift.sum Finset.univ (fun j _ => (h.drift n i j).mul (Drift.const (v j)))
  simp only [mulVec_add,mulVec_mulVec]
  simpa only [transportJet,zero_mul,zero_add,mulVec,dotProduct,Pi.add_apply,Function.comp_apply,Finset.sum_add_distrib] using hu

theorem Sample.vec_zero {v : Vec r} (h : Sample δ F (fun _ => 0) x) (hd : δ x ≠ 0)
    (he : ∃ c : ℂ, (discrepancy δ F (fun _ => 0) x).mulVec v + δ ∘ v = c • v)
    (i : Fin r) (hx : (F x).mulVec v i = 0) : ∀ᶠ t in 𝓝 x, (F t).mulVec v i = 0 := by
  obtain ⟨c,hc⟩ := he
  refine Drift.zero_germ (c:=c) (fun n => ?_) hd hx
  simpa only [hc,mulVec_smul,Pi.smul_apply,smul_eq_mul] using h.vec (n:=n) (v:=v) i
end
end ZilberPink.Fuchsian.SpinSquare
