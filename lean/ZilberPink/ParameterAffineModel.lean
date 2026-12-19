import ZilberPink.AffineTarget
import ZilberPink.AAGOpenClosed
import ZilberPink.AAKNeighborhood

/-!
# Projective coordinates on a principal open subset of an affine prime locus
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates
namespace Principal
variable {d : ℕ} (I : PrimeChart.Spec d) (p : PrimeChart.Pol d)

abbrev region : Set (Vec d) := {v | v ∈ PrimeChart.locus I ∧ MvPolynomial.eval v p ≠ 0}
abbrev A (d : ℕ) := Ambient.model (d+1)

def test (p : PrimeChart.Pol d) : Set (Ambient.Space (d+1)) :=
  {x | (A d).rep x 0 ≠ 0 → MvPolynomial.eval (Fin.tail ((A d).chart 0 x)) p = 0}

theorem closed_test : IsClosed (test p) := by
  have h := (A d).isClosed_chart_equation 0 (MvPolynomial.rename Fin.succ p)
  simp only [MvPolynomial.eval_rename] at h
  exact h

def closedPart : Set (Ambient.Space (d+1)) := ⋂ q : I.asIdeal, test q.val
theorem closed : IsClosed (closedPart I) := isClosed_iInter fun q => closed_test q.val

abbrev Space := ↥((test p)ᶜ ∩ closedPart I)
def model := (A d).onOpenClosed (closed_test p).isOpen_compl (closed I)

theorem nonzero (x : Space I p) : (model I p).rep x 0 ≠ 0 := by
  intro h
  exact x.property.1 (fun h' => (h' h).elim)

def into (v : region I p) : Space I p := ⟨Ambient.embed v.val,by
  obtain ⟨h,hc⟩ := Ambient.chart_embed v.val
  constructor
  · intro he
    have hz := he h
    rw [hc,Fin.tail_cons] at hz
    exact v.property.2 hz
  refine mem_iInter.mpr fun q _ => ?_
  rw [hc,Fin.tail_cons]
  exact v.property.1 q.val q.property⟩

theorem chart_into (v : region I p) : (model I p).chart 0 (into I p v) = Fin.cons 1 v.val :=
  (Ambient.chart_embed v.val).2

def back (x : Space I p) : region I p := ⟨Fin.tail ((model I p).chart 0 x),by
  constructor
  · intro f hf
    exact mem_iInter.mp x.property.2 ⟨f,hf⟩ (nonzero I p x)
  exact fun h => x.property.1 (fun _ => h)⟩

theorem inverse (x : Space I p) : into I p (back I p x) = x := by
  apply (model I p).eq_of_chart_eq (nonzero I p _) (nonzero I p x)
  rw [chart_into]
  have he : (model I p).chart 0 x 0 = 1 := div_self (nonzero I p x)
  exact he ▸ Fin.cons_self_tail ((model I p).chart 0 x)

end Principal
end Equation
end
end ZilberPink.Energy.Characters
