import ZilberPink.LowFamilyImages
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Real lines from a point through lower-dimensional analytic images
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LowerDimension

variable {d k n q : ℕ}

open Module

theorem dimension (n : ℕ) : finrank ℝ (Vec n) = 2*n := by
  rw [finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

def rays (x : Vec d) (S : Set (Vec d)) :=
  {z | ∃ y ∈ S, ∃ t : ℝ, z = x + t • (y - x)}

theorem ray_dimension {x : Vec d} {S : Set (Vec k)} {g : Vec k → Vec d}
    (hg : AnalyticOnNhd ℂ g S) : dimH (rays x (g '' S)) ≤ (2*k+1:ℕ) := by
  let f := fun u : Vec k × ℝ => x + u.2 • (g u.1 - x)
  let T : Set (Vec k × ℝ) := S ×ˢ univ
  have he : rays x (g '' S) ⊆ f '' T := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,t,rfl⟩
    exact ⟨(y,t),⟨hy,mem_univ _⟩,rfl⟩
  have h : dimH (f '' T) ≤ dimH T := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro u hu
    have ha : AnalyticAt ℝ g u.1 := (hg u.1 hu.1).restrictScalars
    have hf : ContDiffAt ℝ 1 f u := contDiffAt_const.add
      (contDiffAt_snd.smul ((ha.contDiffAt.comp u contDiffAt_fst).sub contDiffAt_const))
    obtain ⟨K,V,hV,hl⟩ := hf.exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hl⟩
  have hh := (dimH_mono he).trans (h.trans (dimH_mono (subset_univ T)))
  rw [Real.dimH_univ_eq_finrank,finrank_prod,finrank_self,dimension] at hh
  exact hh

theorem Small.ray_bound {S : Set (Vec d)} (h : Small d S) (x : Vec d) :
    dimH (rays x S) ≤ ↑(2*d-1:ℕ) := by
  induction h with
  | image hk hg => exact (ray_dimension hg).trans (Nat.cast_le.mpr (by omega))
  | subset _ hs ih =>
    refine (dimH_mono ?_).trans ih
    rintro z ⟨y,hy,ht⟩
    exact ⟨y,hs hy,ht⟩
  | @union ι inst A _ ih =>
    have hu : rays x (⋃ i, A i) ⊆ ⋃ i, rays x (A i) := by
      rintro _ ⟨y,hy,ht⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion_of_mem i ⟨y,hi,ht⟩
    refine (dimH_mono hu).trans ?_
    rw [dimH_iUnion]
    exact iSup_le ih

end LowerDimension
end
end ZilberPink.Coordinates
