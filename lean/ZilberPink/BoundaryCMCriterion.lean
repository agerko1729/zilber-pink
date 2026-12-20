import ZilberPink.BoundaryCMIdentity
import ZilberPink.BoundarySliceIdentity
import ZilberPink.RealCMOptima

/-!
# A boundary criterion for CM finiteness in arbitrary Legendre powers
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {A : Set (Vec k)}

/-- On the chart inverting the slots in s, cover the boundary over
the jth infinity coordinate by finitely many coordinate slices.
None is an infinity divisor or meets the original set on this chart. -/
def Covered (A : Set (Vec k)) : Prop :=
  ∀ (s : Finset (Fin k)) (j : Fin k), j ∈ s → ∃ T : Finset (Fin k × ℂ),
    AvoidsSlices A s T ∧ ∀ x ∈ hull (chart s A), x j = 0 → ∃ t ∈ T, x t.1 = t.2

theorem sample_escapes {s : Finset (Fin k)} {j : Fin k} (v : ℕ → Sample A s j)
    (hm : Tendsto (fun n => (v n).m) atTop atTop) {T : Finset (Fin k × ℂ)} (hT : AvoidsSlices A s T) :
    ∃ y ∈ hull (chart s A), (∀ i, IsAlgebraic ℚ (y i)) ∧ y j = 0 ∧ ∀ t ∈ T, y t.1 ≠ t.2 := by
  classical
  by_contra! hx
  let U := range fun n => (v n).y
  have hu : U ⊆ chart s A := by rintro y ⟨n,rfl⟩; exact (v n).mem_chart
  have hg : ∀ x ∈ U, ∀ i, IsAlgebraic ℚ (x i) := by
    rintro _ ⟨n,rfl⟩ i
    have hh := exceptional_j_algebraic ((v n).mem.1 i)
    change IsAlgebraic ℚ (if i ∈ s then (jInvariant ((v n).u i))⁻¹ else jInvariant ((v n).u i))
    split_ifs
    · exact IsAlgebraic.inv_iff.mpr hh
    exact hh
  have hb : hull U ⊆ hull (chart s A) := fun _ hy p hp => hy p (fun y hY => hp y (hu hY))
  obtain ⟨S,d,q,hs,ha,hq,he⟩ := slice_identity_of_algebraic_points hg (fun y hy => hx y (hb hy))
  exact not_identity v hm ha (fun t ht => hT t (hs ht)) hq (fun n => he _ (mem_range_self n))

theorem Covered.finite (h : Covered A) : (simultaneous A).Finite := by
  by_contra hi
  obtain ⟨s,j,v,hm⟩ := sample_sequence hi
  obtain ⟨T,hT,hx⟩ := h s j (v 0).incident
  obtain ⟨y,hy,_,he,hn⟩ := sample_escapes v hm hT
  obtain ⟨t,ht,hv⟩ := hx y hy he
  exact hn t ht hv

open ModelObj Factors TriangleCusp
theorem Covered.finiteOptima (h : Covered A) {Y : Subvariety (power k).X}
    (hd : (joint k).V.data.e Y ≤ 1) (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ A) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_optima hd hi h.finite

end
end ZilberPink.Legendre.RealCM.Boundary
