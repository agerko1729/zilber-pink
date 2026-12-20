import ZilberPink.ParallelSlices
import ZilberPink.AffinePrincipalModel

/-!
# An open set covered by lines carrying the entire fundamental group
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen Set Function Topology
noncomputable section
variable {d : ℕ} {p : Poly (d+1)}

theorem exists_open_affineSlices (hp : p ≠ 0) :
    ∃ U : Set (AffinePrincipal.region p), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∃ L : AffineSlice p, x ∈ range L.inc := by
  obtain ⟨A⟩ := exists_parallelSlices hp
  let E := tilt A.v A.ne
  let t := fun x : AffinePrincipal.region p => E.symm x.val
  let U := {x | Fin.tail (t x) ∈ A.offsets}
  have ht : Continuous t := E.symm.continuous.comp continuous_subtype_val
  have hU : IsOpen U := (isOpen_ne_fun A.q.continuous_eval continuous_const).preimage
    (continuous_pi fun i : Fin d => (continuous_apply i.succ).comp ht)
  have hn : U.Nonempty := by
    obtain ⟨x,hx⟩ := AffinePrincipal.nonempty_part A.q A.nonzero
    let a : A.offsets := AffinePrincipal.back A.q ⟨x,hx⟩
    let y := atFiber A.monic a.val (fiberPoint A.monic a.val)
    refine ⟨⟨E y.val,(A.valid _).mpr y.property⟩,?_⟩
    change Fin.tail (E.symm (E y.val)) ∈ A.offsets
    rw [E.symm_apply_apply]
    exact a.property
  refine ⟨U,hU,hn,fun x hx => ?_⟩
  let a : A.offsets := ⟨Fin.tail (t x),hx⟩
  have he : E (Fin.cons (t x 0) a.val) = x.val := by
    rw [show Fin.cons (t x 0) a.val = t x from Fin.cons_self_tail _]
    exact E.apply_symm_apply _
  have hz : t x 0 ∉ roots A.f a.val := (mem_region A.monic).mp ((A.valid _).mp (he.symm ▸ x.property))
  exact ⟨A.line a,⟨t x 0,hz⟩,Subtype.ext he⟩

end
end ZilberPink.PathCover
