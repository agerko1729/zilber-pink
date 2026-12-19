import ZilberPink.CorrespondenceRankMatch
import ZilberPink.TransvectionCoincident

/-!
# A rational Möbius match identifies the Hodge filtrations
-/

namespace ZilberPink.Legendre

open Coordinates Set UpperCharts
noncomputable section

variable {T : Mat 2} {a b : ℂ}

private theorem maps_steps (h : Matches T a b) (ha : 0 < a.im) (hb : 0 < b.im) (p : ℤ) :
    MapsTo T.mulVec (step label (splitting a) p) (step label (splitting b) p) := by
  rcases lt_trichotomy p 1 with ht | rfl | ht
  · rw [step_full (polarized ha).basis (by omega),step_full (polarized hb).basis (by omega)]
    exact fun _ _ => mem_univ _
  · intro v hv
    rw [splitting,step_one] at hv ⊢
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv]
    unfold Matches at h
    linear_combination v 1 * h
  rw [step_high _ ht,step_high _ ht]
  rintro _ rfl
  simp

theorem Matches.intertwines {e : RationalChange 2} (h : Matches e.l a b)
    (ha : 0 < a.im) (hb : 0 < b.im) (z : ℂ) :
    e.l * torusOperator 1 label (splitting a) z = torusOperator 1 label (splitting b) z * e.l := by
  have ht : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [← hq]
  have hp (p : ℤ) : e.l.mulVec '' step label (splitting a) p = step label (splitting b) p := by
    refine Subset.antisymm (maps_steps h ha hb p).image_subset ?_
    have hu : Matches e.v b a := by simpa only [Matrix.inv_eq_right_inv e.lv] using h.inverse
    intro v hv
    refine ⟨e.v.mulVec v,maps_steps hu hb ha p hv,?_⟩
    rw [Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec]
  exact (intertwine_torusOperator (polarized ha) (polarized hb) ht hp z).symm

theorem Matches.orbit_eq {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {x : X} {A B : UpperCharts M} {e : RationalChange 2} (he : Matches e.l (A.value x x) (B.value x x)) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x = A.variation.pointOrbitRank x :=
  A.variation.directSum_orbit_of_intertwines B.variation rfl x e
    (fun t _ => he.intertwines (A.pos x x (A.covers x)) (B.pos x x (B.covers x)) t)

end
end ZilberPink.Legendre
