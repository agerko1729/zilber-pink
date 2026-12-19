import ZilberPink.ParameterTuple
import ZilberPink.ParameterBounds
import ZilberPink.ParameterRootHeight

/-!
# Clearing bounds for roots of a polynomial with controlled conjugates
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace CoeffBound
variable {L : CoeffField} [NumberField L] {N D H d : ℕ} {f : Poly} {p : Polynomial ℂ}

theorem height (h : ∀ i, CoeffBound L N H d (f.coeff i)) (hn : 0 < N) (ht : N ≤ 2^D) :
    Projective d (((D+H)*Module.finrank ℚ L:ℕ)*Real.log 2) f := by
  have hv (ij : Box d) : ∃ x : L, (x:ℂ) = (f.coeff ij.1).coeff ij.2 := by
    obtain ⟨x,hx,_⟩ := (h ij.1).coeff ij.2
    exact ⟨x,hx⟩
  choose x hx using hv
  refine ⟨L,inferInstance,inferInstance,algebraMap L ℂ,x,1,one_ne_zero,?_,?_⟩
  · rw [Height.logHeight_eq_log_mulHeight,← Real.log_pow]
    apply Real.log_le_log (Height.mulHeight_pos _)
    exact tuple_bound (fun i => (hx i).symm ▸ (h i.1).coeff i.2) hn ht
  intro ij
  rw [one_mul]
  exact (hx ij).symm

def rootCost (r d D H : ℕ) := 2*d+(D+H)*r*(d+1)

theorem root (h : CoeffBound L N H d p) (hn : 0 < N) (ht : N ≤ 2^D)
    {z : ℂ} (hz : z ∈ p.roots) :
    Clearing (Module.finrank ℚ L*d) (rootCost (Module.finrank ℚ L) d D H) z := by
  let σ := algebraMap L ℂ
  have hk : p ∈ lifts σ := (lifts_iff_coeff_lifts p).mpr fun i => by
    obtain ⟨x,hx,_⟩ := h.coeff i
    exact ⟨x,hx⟩
  obtain ⟨q,hq⟩ := (mem_lifts p).mp hk
  have hq₀ : q ≠ 0 := by
    intro he
    rw [← hq,he,Polynomial.map_zero,roots_zero] at hz
    simp at hz
  have hd := h.degree
  rw [← hq,natDegree_map_eq_of_injective σ.injective] at hd
  have hh (j : Fin (d+1)) : Clear L N H (q.coeff j.val : ℂ) := by
    change Clear L _ _ (σ (q.coeff j.val))
    rw [← coeff_map,hq]
    exact h.coeff _
  apply root_of_height hq₀ hd (tuple_bound hh hn ht)
  change q.eval₂ σ z = 0
  rw [← eval_map,hq]
  exact isRoot_of_mem_roots hz

end CoeffBound
end Equation
end
end ZilberPink.Energy.Characters
