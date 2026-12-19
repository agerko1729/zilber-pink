import ZilberPink.ACVProjects
import ZilberPink.IntegralSpan
import ZilberPink.ACDModel

/-!
# Integral tests for the weight filtration

Clear denominators on each rational projector.
The kernel cuts out exactly the preceding weights.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Set
noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N)

def cutoff (k : ℤ) : Mat r := D.graded (fun j => if k < j then 1 else 0)

theorem cutoff_zero (k : ℤ) (v : Vec r) : (D.cutoff k).mulVec v = 0 ↔ D.Below k v := by
  constructor
  · intro he s hs
    have hh := congrArg (D.B.coord s) he
    simpa only [cutoff,D.graded_coord,if_pos hs,one_mul,map_zero] using hh
  intro h
  apply D.coord_ext
  intro s
  rw [cutoff,D.graded_coord,map_zero]
  by_cases he : k < D.grade s
  · rw [if_pos he,h s he,mul_zero]
  rw [if_neg he,zero_mul]

theorem integral_cutoff (hN : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (k : ℤ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, WeightDescent.Integral v → WeightDescent.Integral ((a • D.cutoff k).mulVec v) := by
  classical
  have he (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.cutoff k) = D.cutoff k :=
    D.graded_fixed (hN σ) (fun j => by split <;> simp)
  obtain ⟨a,ha,hi⟩ := FixedSpan.clear (v := D.cutoff k) (fun i j =>
    rational_of_fixed fun σ => congrArg (fun T => T i j) (he σ))
  refine ⟨a,ha,fun v hv i => ?_⟩
  choose u hu using hi i
  choose b hb using hv
  exact ⟨∑ j, u j * b j,by simp [mulVec,dotProduct,hu,hb]⟩

def level (k : ℤ) := (D.cutoff k).mulVecLin.ker

theorem mem_level (k : ℤ) (v : Vec r) : v ∈ D.level k ↔ D.Below k v := D.cutoff_zero k v

theorem level_mono : Monotone D.level := fun k j he v hv =>
  (D.mem_level j v).mpr fun s hs => (D.mem_level k v).mp hv s (he.trans_lt hs)

theorem lowers_level (k : ℤ) {v : Vec r} (hv : v ∈ D.level k) : N.mulVec v ∈ D.level (k-2) :=
  (D.mem_level _ _).mpr (D.N_below ((D.mem_level _ _).mp hv))

theorem mem_prev (k : ℤ) {v : Vec r} (hv : v ∈ D.level k) (he : (D.project k).mulVec v = 0) :
    v ∈ D.level (k-1) := by
  apply (D.mem_level _ _).mpr
  apply D.below_of_project
  intro j hj
  rcases (show k ≤ j by omega).eq_or_lt with rfl | hh
  · exact he
  exact D.project_above ((D.mem_level k v).mp hv) hh

theorem exists_bottom : ∃ d : ℕ, D.level (-(d:ℤ)-1) = ⊥ := by
  obtain ⟨k,hk⟩ := (finite_range D.grade).bddBelow
  refine ⟨k.natAbs,bot_unique fun v hv => ?_⟩
  apply D.coord_ext
  intro s
  rw [map_zero]
  have hh := hk (mem_range_self s)
  exact (D.mem_level _ _).mp hv s (by omega)

end
end ZilberPink.Coordinates.WeightEstimate.Chains
