import ZilberPink.ClosedFamilyContinuityMoving
import ZilberPink.ClosedFamilyContinuityParts
import ZilberPink.ClosedFamilyContinuity

/-! Projectors of the moving adjoint read in the common reference lattice. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine PathCover EndHodge
variable {s : ℕ} {P : Finset ℂ} {x y : punctured P} {V : Variation (model P) r}

def movingParts (E : IntegralEmbedding (r*r) s) (a : Fin r → ℤ) (B : Mat r) (p : ℤ) : Mat s :=
  E.L * parts (label a) (action B) p * E.A

theorem movingParts_along (D : V.MonodromySplit (smooth P) (mark x)) (γ : Path x y) :
    parts D.moving.label (along D.moving.variation γ) = movingParts D.E V.label (along V γ) := by
  funext p
  exact weightZero_projectors D.E (moving_intertwines D γ)
    (D.moving.variation.polarized_weilFrame (route γ)).basis
    (action_det_ne (V.polarized_weilFrame (route γ)).basis) p

theorem moving_interpolation (E : IntegralEmbedding (r*r) s) (w : ℤ) (a : Fin r → ℤ) (p : ℤ) :
    ∃ n, ∃ z c : Fin n → ℂ, (∀ k, z k ≠ 0) ∧ ∀ B : Mat r, B.det ≠ 0 →
      movingParts E a B p = ∑ k, c k • E.Ad (torusOperator w a B (z k)) := by
  obtain ⟨n,z,c,hz,h⟩ := part_interpolation (label a) p
  refine ⟨n,z,c,hz,fun B hB => ?_⟩
  change E.coordinates.l (parts (label a) (action B) p) = _
  rw [h _ (action_det_ne hB),map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,←action_torusOperator w a hB (hz k)]
  rfl

theorem stable_movingParts (E : IntegralEmbedding (r*r) s) (hE : E.space ≤ V.monodromySpace (mark x)) :
    StableReading V x (movingParts E V.label) := by
  apply stableReading_of_limit
  intro α L u he hd q
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨n,z,c,hz,h⟩ := moving_interpolation E V.weight V.label p
  have hp (b : α × Surface x) := h _ ((u b.1).polarized b.2).basis
  rw [h _ (V.polarized_weilFrame q).basis]
  simp only [hp]
  exact tendsto_finsetSum _ fun k _ => (matrix_tendsto E hE (hz k) L u he hd q).const_smul (c k)

end
end ZilberPink.Coordinates.ClosedFamily

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {P : Finset ℂ} {x y : punctured P} {S : Set (Path x x)} {V : Variation (model P) r}
    {l : ℕ} {u : Fin l → ℂ}
    (hs : S.Finite) (hg : Generates S) (hi : Injective u) (he : Finset.univ.image u=P) (γ : Path x y)
    (E : IntegralEmbedding (r*r) s) (hE : E.space ≤ V.monodromySpace (ClosedFamily.mark x))

include hs hg hi he hE

theorem near_moving_torus {t : ℂ} (ht : t ≠ 0) :
    NearReading V S u γ (fun B => E.Ad (torusOperator V.weight V.label B t)) :=
  nearReading_of_stable hs hg hi he γ (stable_matrix E hE ht)

theorem near_moving_parts : NearReading V S u γ (movingParts E V.label) :=
  nearReading_of_stable hs hg hi he γ (stable_movingParts E hE)

end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
