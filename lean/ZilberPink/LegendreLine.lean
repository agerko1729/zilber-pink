import ZilberPink.LegendreAtlas
import ZilberPink.YPLine

/-!
# Elliptic parameters on open subsets of the affine line
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

def shifted (F : Finset ℂ) (c : ℂ) (h₀ : c ∈ F) (h₁ : c+1 ∈ F) : Parameter (model F) where
  f x := coord x - c
  nonzero x h := coord_notMem x (by rwa [sub_eq_zero.mp h])
  ne_one x h := coord_notMem x (by rwa [show coord x = c+1 by linear_combination h])
  continuous := (continuous_subtype_val.comp (classicalLine F).symm.continuous).sub continuous_const
  analytic _ g hg := by
    have ha := analyticAt_pi_iff.mp (hg.analytic_chart (j := 0) (by simp)) 1
    have ht : AnalyticAt ℂ (coord ∘ g) 0 := by simpa [Function.comp_def] using ha
    exact ht.sub analyticAt_const

def twice : Finset ℂ := {0,1}
def triple : Finset ℂ := {0,1,2}

def usual : Parameter (model twice) := shifted twice 0 (by simp [twice]) (by simp [twice])
def first : Parameter (model triple) := shifted triple 0 (by simp [triple]) (by simp [triple])
def second : Parameter (model triple) := shifted triple 1 (by simp [triple]) (by norm_num [triple])
end
end ZilberPink.Legendre
