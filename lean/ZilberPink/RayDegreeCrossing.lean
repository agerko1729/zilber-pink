import ZilberPink.RayDegreeFace

/-!
# The first face at which a degree exceeds its permitted weight
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} (ν : Index k → ℤ) (a : Ex k)

def crossing : List (Index k) → Option (Index k)
  | [] => if ν Finset.univ < deg a Finset.univ then some Finset.univ else none
  | I::T => if ν I < deg a I then some I else crossing T

variable {ν a} {I : Index k} {T : List (Index k)}

theorem crossing_spec (h : crossing ν a T = some I) : (I = Finset.univ ∨ I ∈ T) ∧ ν I < deg a I := by
  induction T with
  | nil =>
    rw [crossing] at h
    split at h
    · cases h; exact ⟨Or.inl rfl,by assumption⟩
    cases h
  | cons J T ih =>
    rw [crossing] at h
    split at h
    · cases h; exact ⟨Or.inr (List.mem_cons_self ..),by assumption⟩
    exact ⟨(ih h).1.imp_right (List.mem_cons_of_mem _),(ih h).2⟩

theorem crossing_eq {b : Ex k} (ht : T.Pairwise (· ⊆ ·)) (h : crossing ν a T = some I)
    (he : cut I a = cut I b) : crossing ν b T = some I := by
  induction T with
  | nil =>
    have hi := (crossing_spec h).1.resolve_right (by simp)
    subst I
    rwa [crossing,← cut_le he (Finset.Subset.refl _),← crossing]
  | cons J T ih =>
    obtain ⟨ht',ht⟩ := List.pairwise_cons.mp ht
    have hj : J ⊆ I := by
      rcases (crossing_spec h).1 with rfl | hi
      · exact Finset.subset_univ _
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Finset.Subset.refl _
      exact ht' _ hi
    simp only [crossing,← cut_le he hj] at h ⊢
    by_cases hq : ν J < deg a J
    · simpa only [if_pos hq] using h
    rw [if_neg hq] at h ⊢
    exact ih ht h
end
end ZilberPink.Coordinates.JointCusp.RayDegree
