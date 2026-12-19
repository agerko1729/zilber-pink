import ZilberPink.DiskHeightField
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A single measure space for the lifted places

Distinct labels keep their multiplicities even when some absolute
values coincide. The complex sheets see the given probability measure.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
namespace Adelic
variable {n d : ℕ}
open scoped ENNReal

def Prime (n : ℕ) := Option (ZPoly n)

instance : MeasurableSpace (Prime n) := ⊤
open Cardinal in
instance countable_poly : Countable (ZPoly n) := mk_le_aleph0_iff.mp
  (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
instance : Countable (Prime n) := inferInstanceAs (Countable (Option (ZPoly n)))

abbrev Space (n d : ℕ) := (Vec n × Fin d) ⊕ (Prime n × Fin d)

def complexPlace (i : Fin d) (z : Vec n) : Space n d := .inl (z,i)
def discretePlace (v : Option (ZPoly n)) (i : Fin d) : Space n d := .inr (v,i)

theorem measurable_complexPlace (i : Fin d) : Measurable (complexPlace (n:=n) i) :=
  measurable_inl.comp (measurable_id.prodMk measurable_const)

variable {L : Type} [Field L] [Algebra (K n) L] {P : Distribution n} (S : System P L)

def induced (φ : L →+* ℂ) : AbsoluteValue L ℝ where
  toFun x := ‖φ x‖
  map_mul' _ _ := by simp
  eq_zero' _ := by simp
  nonneg' _ := norm_nonneg _
  add_le' _ _ := by rw [map_add]; exact norm_add_le _ _

open scoped Classical in
def absolute (v : Space n (Module.finrank (K n) L)) : AbsoluteValue L ℝ :=
  match v with
  | .inl (z,i) =>
    if h : Lists (fun x => arch x z) (S.σ z) then induced (h.toMap i) else (S.val none).value i
  | .inr (p,i) => (S.val p).value i

theorem at_complex {z : Vec n} (h : Lists (fun x => arch x z) (S.σ z)) (i) (x : L) :
    absolute S (complexPlace i z) x = ‖S.σ z i x‖ := by
  simp only [absolute,complexPlace,dif_pos h]
  rfl

variable [FiniteDimensional (K n) L]

theorem measurable_value (x : L) : Measurable (fun v => absolute S v x) := by
  classical
  have := countable_K n
  have : Countable L := (Module.finBasis (K n) L).equivFun.injective.countable
  have hh : MeasurableSet {z | Lists (fun y => arch y z) (S.σ z)} :=
    ((measurable_lists (fun z y => arch y z) arch_measurable).comp (measurable_id.prodMk S.measurable)).setOf
  refine measurable_fun_sum (measurable_from_prod_countable_left (fun i => ?_)) (measurable_of_countable _)
  have he : (fun z => absolute S (complexPlace i z) x) =
      (fun z => if Lists (fun y => arch y z) (S.σ z) then ‖S.σ z i x‖ else (S.val none).value i x) := by
    funext z
    simp only [absolute,complexPlace]
    split_ifs <;> rfl
  change Measurable (fun z => absolute S (complexPlace i z) x)
  rw [he]
  exact Measurable.ite hh (S.measurable_at i x).norm measurable_const

def archMeasure (P : Distribution n) (d : ℕ) : Measure (Space n d) :=
  Measure.sum (fun i : Fin d => P.μ.map (complexPlace i))

def atoms (v : Option (ZPoly n)) (d : ℕ) : Measure (Space n d) :=
  Measure.sum (fun i : Fin d => Measure.dirac (discretePlace v i))

def finiteMeasure (P : Distribution n) (d : ℕ) : Measure (Space n d) :=
  Measure.sum (fun p : ZPoly n => ENNReal.ofReal (P.weight p) • atoms (some p) d)

def measure (P : Distribution n) (d : ℕ) : Measure (Space n d) :=
  ENNReal.ofReal (d:ℝ)⁻¹ • (archMeasure P d + ENNReal.ofReal P.infinity • atoms none d + finiteMeasure P d)

end Adelic
end FieldCover
end
end ZilberPink.Precision.DiskMoments
