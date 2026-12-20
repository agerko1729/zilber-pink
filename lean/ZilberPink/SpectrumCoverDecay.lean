import ZilberPink.SpectrumCoverSpacing
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A spacing requirement that can decrease as the tested rank grows
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open Filter TubeModel
open scoped Topology

/-- At fixed cardinality the allowable ratio between positive sites
outweighs any exponential decay in the degree of the power map,
even for the moving adjoint of a direct image. -/
def Admissible (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (k r : ℕ) (u : ℝ), 0 ≤ u → u < 1 →
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ (n*r)^2, u^n < ε k s

def RankTargets (l : ℕ) (ε : ℕ → ℕ → ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  Targets l (fun k => ε k s) P

theorem InUnit.eventually_rankTargets {ε : ℕ → ℕ → ℝ} {l : ℕ} (h : InUnit P) (hl : ¬ RankBound P l)
    (hε : Admissible ε) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ (n*r)^2, RankTargets l ε (RealSites.raised P n) s := by
  have he (k : ℕ) (x : ℂ) (hx : x ∈ P) (y : ℂ) (hy : y ∈ P) :
      ∀ᶠ n : ℕ in atTop, ∀ s ≤ (n*r)^2, (x^n).re < (y^n).re → (x^n).re < ε k s * (y^n).re := by
    simp only [pow_re (h.1.2.2.1 _ hx),pow_re (h.1.2.2.1 _ hy)]
    by_cases ht : x.re < y.re
    · have hp := lt_of_le_of_lt (h.2 x hx).1 ht
      filter_upwards [hε k r _ (div_nonneg (h.2 x hx).1 hp.le) ((div_lt_one hp).mpr ht)] with n hn s hs _
      exact (div_lt_iff₀ (pow_pos hp n)).mp (by rw [←div_pow];exact hn s hs)
    exact Eventually.of_forall fun n _ _ hn => (ht (lt_of_pow_lt_pow_left₀ n (h.2 y hy).1 hn)).elim
  have ht (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s ≤ (n*r)^2, Spaced (ε k s) (RealSites.raised P n) := by
    filter_upwards [(eventually_all_finset P).mpr fun x hx => (eventually_all_finset P).mpr (he k x hx)]
      with n hn s hs x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact hn a ha b hb s hs
  filter_upwards [eventually_gt_atTop 0,(eventually_all_finset (Finset.range (P.card+1))).mpr (fun k _ => ht k)]
    with n hn hh s hs
  refine ⟨h.raised hn,?_,hh _ (Finset.mem_range.mpr (Nat.lt_succ_of_le Finset.card_image_le)) s hs⟩
  intro he
  apply hl
  intro a ha hi
  exact he _ (fun i => Finset.mem_image_of_mem _ (ha i)) (independent_power hi hn)

def inversePower (c : ℕ → ℝ) (d : ℕ) (k s : ℕ) : ℝ := c k / (1+(s:ℝ))^d

theorem admissible_inversePower {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (d : ℕ) :
    Admissible (inversePower c d) := by
  intro k r u hu hv
  have ht : Tendsto (fun n : ℕ => (1+(r:ℝ)^2)^d * ((n:ℝ)^(2*d) * u^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (2*d) hu hv).const_mul ((1+(r:ℝ)^2)^d)
  filter_upwards [ht.eventually_lt_const (hc k),eventually_ge_atTop 1] with n hn hn' s hs
  have hh : (s:ℝ) ≤ ((n:ℝ)*r)^2 := by exact_mod_cast hs
  have hh' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hi : 1 + (s:ℝ) ≤ (1+(r:ℝ)^2) * (n:ℝ)^2 := by nlinarith only [hh,hh']
  apply (lt_div_iff₀ (by positivity : 0 < (1+(s:ℝ))^d)).mpr
  calc
    u^n * (1+(s:ℝ))^d ≤ u^n * ((1+(r:ℝ)^2) * (n:ℝ)^2)^d := by gcongr
    _ = (1+(r:ℝ)^2)^d * ((n:ℝ)^(2*d) * u^n) := by rw [mul_pow,←pow_mul];ring
    _ < c k := hn

end RealSites
end
end ZilberPink.ScottMotion
