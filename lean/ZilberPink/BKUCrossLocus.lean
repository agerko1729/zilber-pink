import ZilberPink.BKUCrossGrowth
import ZilberPink.BKUAnchorArithmeticBound

/-!
# The union of all retained strict drops

Subvarieties exhibiting a strict loss need not themselves form
a finite set. Their maximal members are finite and give a
single bound on pair projector denominators throughout their
union, including any points there with further losses.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

def retained (P : Subvariety B.X → Prop) : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ Retains L Z Y ∧ P Z}

def drops : Set (Subvariety B.X) :=
  retained L Y (fun Z => (sum (systems L)).V.data.a Z < (sum (systems L)).V.data.a Y)

namespace FinitePairs

variable {L Y} (hf : FinitePairs L Y)
include hf

theorem finiteLocus {P : Subvariety B.X → Prop}
    (hp : ∀ Z T, Z ≤ T → T ≤ Y → (sum (systems L)).V.data.a Z = (sum (systems L)).V.data.a T → P Z → P T) :
    FiniteLocus (retained L Y P) := by
  apply finiteLocus_of_finite_max B.smooth.1
  apply hf.maxima_finite.subset
  rintro Z ⟨⟨hz, hr, h⟩, hm⟩
  refine ⟨hz, hr, fun T ht hlt => lt_of_le_of_ne ((sum (systems L)).V.domain_mono hlt.le) fun he => ?_⟩
  exact hm T ⟨ht, hr.enlarge L hlt.le ht, hp Z T hlt.le ht he h⟩ hlt

theorem finite_drops : FiniteLocus (drops L Y) :=
  hf.finiteLocus (fun _ _ _ _ he hd => he.symm.trans_lt hd)

theorem finite_defect_drops :
    FiniteLocus (retained L Y (fun Z => (sum (systems L)).V.data.e Z < (sum (systems L)).V.data.e Y)) := by
  apply hf.finiteLocus
  intro Z T hle _ he hd
  have hm := (sdim_strictMono B.smooth.1).monotone hle
  simp only [Variation.source_defect_sdim] at hd ⊢
  omega

theorem finite_period_defect_drops :
    FiniteLocus (retained L Y (fun Z => (sum (systems L)).V.data.δ Z < (sum (systems L)).V.data.δ Y)) := by
  apply hf.finiteLocus
  intro Z T hle _ he hd
  have hm := (sum (systems L)).V.period_mono hle
  unfold Data.δ at hd ⊢
  omega

theorem projector_bound : PairProjector.Bound (B := B) (systems L) Y (locus (drops L Y)) := by
  obtain ⟨hm, he, _⟩ := hf.finite_drops
  rw [he]
  exact PairProjector.Bound.biUnion hm fun Z hz => PairProjector.of_orbit_drop (B := B) hz.1.1 hz.1.2.2

theorem nonDense : ¬ (Y : Set B.X) ⊆ closure (locus (drops L Y)) := by
  apply hf.projector_bound.nonDense
  intro x hx
  obtain ⟨Z, hz, hxZ⟩ := mem_iUnion₂.mp hx
  exact hz.1 hxZ

end FinitePairs
end
end ZilberPink.Coordinates.LineProduct
