import ZilberPink.FreeChartLevels
import ZilberPink.FrameTuple
import ZilberPink.FramedReturnsConjugacy

/-!
# Choosing a free de Rham marking
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

def markingSlots (h r : ℕ) : Finset (Fin (h+r*r)) := Finset.univ.filter fun i => h ≤ i.val

theorem outside_mark (i : Fin h) : Fin.castAdd (r*r) i ∉ markingSlots h r := by
  simp [markingSlots,i.isLt.not_ge]

theorem inside_mark (i : Fin (r*r)) : Fin.natAdd h i ∈ markingSlots h r := by
  simp [markingSlots]

theorem same_iff_base (z y : Vec (h+r*r)) :
    Same (markingSlots h r) z y ↔ base h r z = base h r y := by
  constructor
  · exact fun ht => funext fun i => ht _ (outside_mark i)
  intro he i
  refine Fin.addCases (fun i _ => congrFun he i) (fun i hi => (hi (inside_mark i)).elim) i

theorem algebraic_off_mark {z : Vec (h+r*r)} (hz : ∀ i, IsAlgebraic ℚ (base h r z i)) :
    ∀ i, i ∉ markingSlots h r → IsAlgebraic ℚ (z i) := by
  intro i
  refine Fin.addCases (fun i _ => hz i) (fun i hi => (hi (inside_mark i)).elim) i

theorem continuous_mark (h r : ℕ) : Continuous (FrameTuple.matrix h r) :=
  continuous_pi fun i => continuous_pi fun j => continuous_apply (Fin.natAdd h (finProdFinEquiv (i,j)))

/-- All non-marking data are left as given. -/
theorem exists_free_mark (y : Vec h) (r : ℕ) :
    ∃ L : Mat r, L.det ≠ 0 ∧ Saturated (markingSlots h r) (pack y L) := by
  let z := pack y (1 : Mat r)
  let I := markingSlots h r
  have ht : ContinuousAt (fun t => (FrameTuple.matrix h r (fill I z t)).det) z :=
    (continuous_mark h r).matrix_det.continuousAt.comp (analytic_fill I z z).continuousAt
  have hn : (FrameTuple.matrix h r (fill I z z)).det ≠ 0 := by rw [fill_self,matrix_pack,det_one];exact one_ne_zero
  obtain ⟨t,hs,hn⟩ := ((frequently_saturated I z).and_eventually (ht.eventually_ne hn)).exists
  have he := (same_iff_base z (fill I z t)).mp (same_fill _ _)
  have hy : y = base h r (fill I z t) := (base_pack y 1).symm.trans he
  refine ⟨_,hn,?_⟩
  rw [hy,pack_base_matrix]
  exact hs

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
