import ZilberPink.GaugeLineIso

/-!
# Upper block matrices preserve precisely the coordinate filtration
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

theorem coordinate_step (p : ℤ) (u : Vec r) :
    u ∈ step a 1 p ↔ ∀ i, a i < p → u i = 0 := by
  simp [step,columnSpace]

theorem upper_iff (M : Mat r) : upper a M ↔ ∀ p, MapsTo M.mulVec (step a 1 p) (step a 1 p) := by
  constructor
  · intro h p u hu
    rw [coordinate_step] at hu ⊢
    intro i hi
    change (∑ j, M i j * u j) = 0
    apply Finset.sum_eq_zero
    intro j _
    rcases lt_or_ge (a j) p with hj | hj
    · rw [hu j hj,mul_zero]
    rw [h i j (hi.trans_le hj),zero_mul]
  intro h i j hij
  have hv : Pi.single j (1:ℂ) ∈ step a 1 (a j) := by
    rw [coordinate_step]
    intro t ht
    have he : t ≠ j := fun h => ht.ne (congrArg a h)
    simp [he]
  have hw := (coordinate_step _ _).mp (h (a j) hv) i hij
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hw

theorem Arrow.steps (h : Arrow P a A B F) (k : Arrow P a B A G) {z : ℂ} (hz : z ∉ P)
    (hi : F z * G z = 1) (p : ℤ) : (F z).mulVec '' step a 1 p = step a 1 p := by
  apply Subset.antisymm ((upper_iff _).mp (h.filtered z hz) p).image_subset
  intro v hv
  exact ⟨(G z).mulVec v,(upper_iff _).mp (k.filtered z hz) p hv,by rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]⟩

theorem iso_of_comparison (hf : Horizontal P (A none) (B none) F) (hg : Horizontal P (B none) (A none) G)
    (hr : Regular P F) (hs : Regular P G) (hi : ∀ z ∉ P, G z * F z = 1 ∧ F z * G z = 1)
    (hp : ∀ z ∉ P, ∀ p, (F z).mulVec '' step a 1 p = step a 1 p)
    (hb : ∀ z ∉ P, ∀ u v, (F z).mulVec (bracket A z u v) = bracket B z ((F z).mulVec u) ((F z).mulVec v)) :
    Iso P a A B := by
  refine ⟨F,G,⟨hr,hf,?_,hb⟩,⟨hs,hg,?_,?_⟩,hi⟩
  · exact fun z hz => (upper_iff _).mpr fun p v hv => (hp z hz p) ▸ mem_image_of_mem _ hv
  · intro z hz
    refine (upper_iff _).mpr fun p v hv => ?_
    rw [← hp z hz p] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    rwa [Matrix.mulVec_mulVec,(hi z hz).1,Matrix.one_mulVec]
  intro z hz u v
  have h := hb z hz ((G z).mulVec u) ((G z).mulVec v)
  simp only [Matrix.mulVec_mulVec,(hi z hz).2,Matrix.one_mulVec] at h
  rw [← h,Matrix.mulVec_mulVec,(hi z hz).1,Matrix.one_mulVec]

end FilteredLine
end
end ZilberPink.Fuchsian
