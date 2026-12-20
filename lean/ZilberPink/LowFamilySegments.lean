import ZilberPink.LowFamilyRays
import Mathlib.Analysis.Convex.PathConnected

/-!
# Two straight segments avoiding countably many lower-dimensional complex images
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace LowerDimension

variable {d k n q : ℕ}

variable {U S : Set (Vec d)} {x y z : Vec d}

theorem Small.zero {S : Set (Vec q)} (h : Small 0 S) : S = ∅ := by
  induction h with
  | image hk _ => omega
  | subset _ hs ih => exact subset_empty_iff.mp (ih ▸ hs)
  | union _ ih => simp only [ih,iUnion_empty]

theorem Small.avoid_rays (h : Small d S) (x y : Vec d) : Dense (rays x S ∪ rays y S)ᶜ := by
  by_cases hd : d = 0
  · subst d
    rw [h.zero]
    simp [rays]
  apply dense_compl_of_dimH_lt_finrank
  rw [dimension,dimH_union]
  have hh : (↑(2*d-1:ℕ): ENNReal) < ↑(2*d:ℕ) := Nat.cast_lt.mpr (by omega)
  exact max_lt ((h.ray_bound x).trans_lt hh) ((h.ray_bound y).trans_lt hh)

theorem Small.dense_complement (h : Small d S) : Dense Sᶜ := by
  apply (h.avoid_rays 0 0).mono
  exact fun x hx hm => hx (Or.inl ⟨x,hm,1,by simp⟩)

theorem segment_avoids (hx : x ∉ S) (hy : y ∉ rays x S) : segment ℝ x y ⊆ Sᶜ := by
  rw [segment_eq_image']
  rintro z ⟨t,_,rfl⟩ hz
  by_cases ht : t = 0
  · exact hx (by simpa [ht] using hz)
  apply hy
  refine ⟨_,hz,t⁻¹,?_⟩
  simp [smul_smul,ht]

theorem Small.pathConnected (h : Small d S) (ho : IsOpen U) (hc : Convex ℝ U) (hu : U.Nonempty) :
    IsPathConnected (U \ S) := by
  obtain ⟨x,hx,hu'⟩ := h.dense_complement.exists_mem_open ho hu
  refine ⟨x,⟨hu',hx⟩,?_⟩
  intro y hy
  obtain ⟨z,hz,hzu⟩ := (h.avoid_rays x y).exists_mem_open ho hu
  have hh (a) (ha : a ∈ U \ S) (hb : z ∉ rays a S) : JoinedIn (U \ S) a z :=
    .of_segment_subset (fun _ hu => ⟨hc.segment_subset ha.1 hzu hu,segment_avoids ha.2 hb hu⟩)
  exact (hh x ⟨hu',hx⟩ (fun h => hz (Or.inl h))).trans (hh y hy (fun h => hz (Or.inr h))).symm

end LowerDimension
end
end ZilberPink.Coordinates
