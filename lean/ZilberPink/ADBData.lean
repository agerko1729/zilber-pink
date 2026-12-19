import ZilberPink.ADBPieces
import ZilberPink.ACVLeading

/-!
# Weights and filtrations on maps between two disk limits

Use the rational nilpotent grading for matrix weights.
Use the untwisted filtration at the puncture for
filtration shifts.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}

structure GradedEnd (w : ℤ) (a : Fin r → ℤ) where
  N : Mat r
  nilp : IsNilpotent N
  rat : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N
  D : Chains N
  L : Mat r
  det : L.det ≠ 0
  Q : Matrix (Fin r) (Fin r) ℚ
  B : Mat r
  rel : Relations w a Q B N D.Y
  flag : D.LimitFlag a L B
  lower : ∀ p, MapsTo N.mulVec (step a L p) (step a L (p-1))

namespace GradedEnd

variable (E F : GradedEnd w a)

def maps (U W : ℤ → Submodule ℂ (Vec r)) (k : ℤ) : Submodule ℂ (Mat r) where
  carrier := {T | ∀ j, MapsTo T.mulVec (U j) (W (j+k))}
  zero_mem' := fun j v _ => by simp
  add_mem' := fun h h' j v hv => by rw [add_mulVec]; exact (W _).add_mem (h j hv) (h' j hv)
  smul_mem' := fun t _ h j v hv => by rw [smul_mulVec]; exact (W _).smul_mem t (h j hv)

def weight (k : ℤ) := maps E.D.level F.D.level k
def filt (k : ℤ) := maps (stepSpace a E.L) (stepSpace a F.L) k

theorem mono : Monotone (E.weight F) := fun _ _ hh _ h j _ hv => F.D.level_mono (by omega) (h j hv)

theorem anti : Antitone (E.filt F) := by
  intro p q he A h j v hv
  obtain ⟨u,hu,he'⟩ := h j hv
  exact ⟨u,fun i hi => hu i (fun hh => hi ((show j+p ≤ j+q by omega).trans hh)),he'⟩

theorem weight_mul {G : GradedEnd w a} {S T : Mat r} {k j : ℤ}
    (hs : S ∈ F.weight G j) (ht : T ∈ E.weight F k) : S*T ∈ E.weight G (k+j) := by
  intro d v hv
  rw [← mulVec_mulVec,← add_assoc]
  exact hs _ (ht _ hv)

theorem filt_mul {G : GradedEnd w a} {S T : Mat r} {k j : ℤ}
    (hs : S ∈ F.filt G j) (ht : T ∈ E.filt F k) : S*T ∈ E.filt G (k+j) := by
  intro d v hv
  rw [← mulVec_mulVec,← add_assoc]
  exact hs _ (ht _ hv)

theorem n_weight : E.N ∈ E.weight E (-2) := fun j _ h => by
  rw [← sub_eq_add_neg]
  exact E.D.lowers_level j h

theorem n_filt : E.N ∈ E.filt E (-1) := fun j _ h => by
  rw [← sub_eq_add_neg]
  exact E.lower j h

theorem star_map (T : Mat r) (u : Vec r) :
    star (T.mulVec u) = (T.map (starRingEnd ℂ)).mulVec (star u) :=
  funext fun i => (starRingEnd ℂ).map_mulVec T u i

theorem weight_star {T : Mat r} {k : ℤ} (h : T ∈ E.weight F k) :
    T.map (starRingEnd ℂ) ∈ E.weight F k := by
  intro j v hv
  have he := level_star F.D F.rel.n.1 (h j (level_star E.D E.rel.n.1 hv))
  rwa [star_map,star_star] at he

theorem project_level (k : ℤ) (v : Vec r) : (E.D.project k).mulVec v ∈ E.D.level k := by
  apply (E.D.mem_level _ _).mpr
  intro s hs
  rw [E.D.project_coord,if_neg hs.ne']

theorem sub_project {k : ℤ} {v : Vec r} (hv : v ∈ E.D.level k) :
    v - (E.D.project k).mulVec v ∈ E.D.level (k-1) := by
  apply (E.D.mem_level _ _).mpr
  intro s hs
  rw [map_sub,E.D.project_coord]
  by_cases he : E.D.grade s = k
  · rw [if_pos he,sub_self]
  rw [if_neg he,(E.D.mem_level _ _).mp hv s (by omega),sub_zero]

end GradedEnd

end
end ZilberPink.Coordinates.SplitLimit
