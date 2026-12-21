import ZilberPink.BKUCrossPowers
import ZilberPink.BKUCrossMixed
import ZilberPink.BKUCrossOptima
import ZilberPink.BKUCoupledFinite

/-!
# Unconditional finiteness in products of punctured lines

The loss of at least two on a dominant pair requires
no simplicity or arithmetic hypothesis. This controls
retaining divisors on products, and all retained relative
optima if at most two coordinate functions vary.
-/

namespace ZilberPink.Coordinates.LineProduct

open Set AffineLine WeightedVariation CodimensionTest
noncomputable section
open Classical

variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

theorem Axis.curvesTwo_finite (a b : Axis B w) : (a.curvesTwo b).Finite :=
  a.system.V.coupled_finite b.system.V (b.system.weight.trans a.system.weight.symm)

theorem finiteDoublePairs : FiniteDoublePairs L := fun a _ b _ => a.curvesTwo_finite b

theorem doubleDrops_finite :
    FiniteLocus (doubleDrops L Y) ∧ PairProjector.Bound (B := B) (systems L) Y (locus (doubleDrops L Y)) :=
  ⟨(finiteDoublePairs L).finiteLocus Y, (finiteDoublePairs L).projector_bound Y⟩

theorem divisors_finite {k : ℤ} (hf : FiberBound L.toFinset Y k) (hk : k + L.toFinset.card ≤ sdim Y) :
    (divisors L Y).Finite :=
  (finiteDoublePairs L).divisors_finite hf hk

theorem mixed_divisors_finite (T : List (LineSystem w)) :
    (divisors (axes T) (whole (ambient T).X)).Finite :=
  (finiteDoublePairs (axes T)).divisors_of_separates
    (fun x _ y _ h => axes_separate T x y h) (ambient_dimension T).ge

theorem power_divisors_finite (D : ModelObj) {P : Finset ℂ} (W : WeightedVariation (model P) w) (n : ℕ) :
    (divisors (slots D W n) (whole (D.power (base P) n).X)).Finite :=
  divisors_finite _ _ (slots_fiberBound D W n) (slots_dimension D W n)

/-- A strict drop for the period defect in codimension one
also gives a strict drop for the source defect. This holds
for any variation locally represented by the joint system. -/
theorem represented_period_divisors {r : ℕ} {V : Variation B.M r}
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z | Z ≤ Y ∧ Retains L Z Y ∧ sdim Y ≤ sdim Z + 1 ∧ V.data.δ Z < V.data.δ Y} ⊆ divisors L Y := by
  rintro Z ⟨hz, hr, hd, he⟩
  have hl : Z < Y := lt_of_le_of_ne hz fun h => he.ne (congrArg _ h)
  have hm := sdim_strictMono B.smooth.1
  have ho : Z ∈ optima V.data.δ (inside (Y : Set B.X)) := by
    refine ⟨hz, fun T ht hlt => ?_⟩
    have h₁ := hm hlt
    rcases (show T ≤ Y from ht).eq_or_lt with rfl | hh
    · exact he
    have h₂ := hm hh
    omega
  have hi := (period_optima_subset (A := B) V _ ho).2 Y Subset.rfl hl
  have hj := hv.increment B.smooth hz
  refine ⟨hz, hr, hd, ?_⟩
  simp only [Variation.source_defect_sdim] at hi ⊢
  omega

theorem retained_optima_of_two {a b : Axis B w} (h : ∀ c ∈ L, c.varies Y → c = a ∨ c = b) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  (exceptPair_of_varies h).optima_finite (a.curvesTwo_finite b)

variable {L Y} {a b : Axis B w} {r : ℕ} {V : Variation B.M r}

theorem ExceptPair.retained_optima (hf : ExceptPair L Y a b)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.represented_optima (a.curvesTwo_finite b) hv

theorem retained_finiteLocus {e : Subvariety B.X → ℤ}
    (h : {Z ∈ optima e (inside (Y : Set B.X)) | Retains L Z Y}.Finite) :
    FiniteLocus (retained L Y (fun Z => e Z < e Y)) := by
  apply finiteLocus_of_finite_max B.smooth.1
  apply h.subset
  rintro Z ⟨⟨hle, hr, he⟩, hm⟩
  refine ⟨⟨hle, fun T ht hlt => ?_⟩, hr⟩
  exact he.trans_le (le_of_not_gt fun hd => hm T ⟨ht, hr.enlarge L hlt.le ht, hd⟩ hlt)

theorem ExceptPair.retained_defects (hf : ExceptPair L Y a b)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    FiniteLocus (retained L Y (fun Z => V.data.e Z < V.data.e Y)) ∧
      FiniteLocus (retained L Y (fun Z => V.data.δ Z < V.data.δ Y)) := by
  have h := hf.retained_optima hv
  refine ⟨retained_finiteLocus h, retained_finiteLocus (h.subset ?_)⟩
  exact fun _ hz => ⟨period_optima_subset (A := B) V _ hz.1, hz.2⟩

end
end ZilberPink.Coordinates.LineProduct
