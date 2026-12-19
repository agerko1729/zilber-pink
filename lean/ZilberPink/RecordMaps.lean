import ZilberPink.RecordScaling
import ZilberPink.AffineMarkerBase

/-!
# Algebraic projection and scalar tests on the marked affine open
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

abbrev big := Markers.base (R.P K) (R.nonzero K)

def vector (x : (R.big K).X) : Vec R.dim := (back (Markers.cut (R.P K)) x).val

theorem product_at_vector (x : (R.big K).X) : value (R.vector K x) (R.product K) ≠ 0 :=
  (R.scaled_nonzero K _).mp (Markers.subset (R.P K) (back _ x).property)

def projection (x : (R.big K).X) : (openObj q hq).X :=
  into _ ⟨read R.proj (R.vector K x),((R.product_ne K _).mp (R.product_at_vector K x)).1⟩

def detect (j : R.J) (x : (R.big K).X) : (K j).B.X :=
  into _ ⟨fun _ => value (R.vector K x) (R.scalar j),((R.product_ne K _).mp (R.product_at_vector K x)).2 j⟩

theorem back_proj (x : (R.big K).X) :
    (back _ (R.projection K x)).val = read R.proj (R.vector K x) := by rw [projection,back_into]

theorem back_detect (j : R.J) (x : (R.big K).X) :
    (back _ (R.detect K j x)).val = fun _ => value (R.vector K x) (R.scalar j) := by rw [detect,back_into]

theorem proj_regular : (R.big K).M.RegularInCharts (openObj q hq).M (R.projection K) := by
  refine polynomial_regular (fun i => rationalMap _ (R.proj i)) ?_
  intro x i
  exact congrFun (R.back_proj K x) i

theorem detect_regular (j : R.J) : (R.big K).M.RegularInCharts (K j).B.M (R.detect K j) := by
  refine polynomial_regular (fun _ => rationalMap _ (R.scalar j)) ?_
  intro x i
  exact congrFun (R.back_detect K j x) i

theorem detect_eq (j : R.J) (x : (R.big K).X) :
    R.detect K j x = (K j).center ↔ value (R.vector K x) (R.scalar j) = R.target j := by
  constructor
  · intro he
    have hh := R.back_detect K j x
    rw [he,Amplifier.center,back_into] at hh
    exact (congrFun hh 0).symm
  intro he
  unfold detect Amplifier.center
  exact congrArg _ (Subtype.ext (funext fun _ => he))

end Recording

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
