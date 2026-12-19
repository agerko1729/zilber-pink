import ZilberPink.CuspEquationsData
import ZilberPink.CuspEquationsCounts
import ZilberPink.CuspEquationsPowers

/-! # Equations for an actual variation after adjoining the coordinate divisors -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Filter JointCusp Set ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Vec k × Vec d → X} (P : V.PowerCusp f)

theorem filled_count (hw : V.weight = 0) (ho : P.Bounded) (K l : ℕ) :
    ZerosAt {x | divisor x = 0 ∨ l ≤ V.classCount K (f x)} 0 := by
  obtain ⟨A,hA,ha⟩ := (hw ▸ P.pencils).count_equations P.logs P.unwinds ho K l (P.counts hw K)
  apply descend_powers P.m P.positive
  refine ((ZerosAt.zero (analytic_divisor 0)).union hA).congr ?_
  filter_upwards [ha] with x ha
  change divisor x = 0 ∨ x ∈ A ↔ divisor (power P.m x.1,x.2) = 0 ∨ _
  have he : divisor (power P.m x.1,x.2) ≠ 0 ↔ divisor x ≠ 0 := by
    rw [divisor_ne,divisor_ne]
    refine forall_congr' fun i => ?_
    exact ⟨fun hn he => hn (by simp [power,he,(P.positive i).ne']),pow_ne_zero _⟩
  by_cases hx : divisor x = 0
  · have hh : divisor (power P.m x.1,x.2) = 0 := not_ne_iff.mp (fun hn => he.mp hn hx)
    simp only [hx,hh,true_or]
  simp only [hx,he.mpr hx,false_or]
  exact ha hx

end ZilberPink.Coordinates.Variation.PowerCusp
