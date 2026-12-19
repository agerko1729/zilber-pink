import ZilberPink.RecordDenominators

/-!
# Rescaling the rational equation so the prescribed point survives
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Recording

variable {q : RatPol d} {hq : q ≠ 0} {Y : Subvariety (openObj q hq).X}
  (R : Recording (rationalMap d q) (rationalMap_ne hq) Y)

variable (K : R.amplifiers)

def scaled : RatPol R.dim :=
  if value (R.atPoint R.sample) (R.product K) = 1 then R.product K + R.product K else R.product K

theorem scaled_nonzero (u : Vec R.dim) :
    value u (R.scaled K) ≠ 0 ↔ value u (R.product K) ≠ 0 := by
  unfold scaled
  split
  · rw [map_add,← two_mul,mul_ne_zero_iff]
    simp
  rfl

theorem at_sample : value (R.atPoint R.sample) (R.scaled K) ≠ 0 ∧
    value (R.atPoint R.sample) (R.scaled K) ≠ 1 := by
  refine ⟨(R.scaled_nonzero K _).mpr (R.product_atPoint K R.good.choose_spec.1),?_⟩
  unfold scaled
  split
  · rename_i h
    rw [map_add,h]
    norm_num
  assumption

abbrev P := rationalMap R.dim (R.scaled K)

theorem nonzero : R.P K ≠ 0 := fun he => (R.at_sample K).1
  (show eval (R.atPoint R.sample) (R.P K) = 0 by rw [he,map_zero])

theorem scaled_ne : R.scaled K ≠ 0 := fun he => R.nonzero K (by rw [P,he,map_zero])

theorem sample_mem : R.atPoint R.sample ∈ region (Markers.cut (R.P K)) := by
  apply (Markers.mem_cut _ _).mpr
  rintro (_ | ⟨i,j⟩)
  · have hn : R.P K ≠ 1 := fun he => (R.at_sample K).2
      (show eval (R.atPoint R.sample) (R.P K) = 1 by rw [he,map_one])
    rw [Markers.marker,if_neg hn]
    exact R.at_sample K
  rw [Markers.marker_some]
  exact R.good.choose_spec.2 i j

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
