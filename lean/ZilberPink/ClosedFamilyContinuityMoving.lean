import ZilberPink.ClosedFamilyContinuityStable
import ZilberPink.ClosedFamilyContinuityRoute
import ZilberPink.ASTransport

/-! Conjugation in an integral basis of the monodromy Lie algebra gives the marked torus of the moving adjoint. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine PathCover EndHodge

variable {s : ℕ} {P : Finset ℂ} {x y : punctured P} {V : Variation (model P) r}

private theorem Ad_column (E : IntegralEmbedding (r*r) s) (A : Mat r) (j : Fin s) :
    (E.Ad A).col j = E.L.mulVec (pack (A * unpack (E.A.col j) * A⁻¹)) := by
  rw [E.Ad_apply,←mulVec_single_one,←mulVec_mulVec,←mulVec_mulVec,mulVec_single_one,
    ←unpack_mulVec,pack_unpack]
  rfl

theorem matrix_tendsto (E : IntegralEmbedding (r*r) s) (hE : E.space ≤ V.monodromySpace (mark x))
    {t : ℂ} (ht : t ≠ 0) {α : Type} (L : Ultrafilter α) (u : α → Samples V x)
    (he : ∀ i, (u i).rep = V.integerPiMatrices (mark x))
    (hd : ∀ q, HasDisk coordinate (L:Filter α) V.weight V.label (V.Q (mark x)) (fun i => (u i).frame) q)
    (q : Surface x) :
    Tendsto (fun p : α × Surface x => E.Ad (torusOperator V.weight V.label ((u p.1).frame p.2) t))
      ((L:Filter α) ×ˢ 𝓝 q) (𝓝 (E.Ad (torusOperator V.weight V.label (V.weilFrame q) t))) := by
  have hx (j : Fin s) : unpack (E.A.col j) ∈ V.loopSpan (mark x) := by
    apply V.lie_le_loopSpan
    have h := hE (E.mem_space (Pi.single j 1))
    rw [mulVec_single_one] at h
    exact h
  have hh : Continuous (fun A : Mat r => E.L.mulVec (pack A)) :=
    continuous_const.matrix_mulVec (continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := ((continuous_apply i).comp hh).tendsto _ |>.comp (adjoint_tendsto ht (hx j) L u he hd q)
  simpa only [Function.comp_def,adjValue,←Ad_column,col_apply] using h

theorem stable_matrix (E : IntegralEmbedding (r*r) s) (hE : E.space ≤ V.monodromySpace (mark x))
    {t : ℂ} (ht : t ≠ 0) : StableReading V x (fun B => E.Ad (torusOperator V.weight V.label B t)) := by
  apply stableReading_of_limit
  intro α L u he hd q
  exact matrix_tendsto E hE ht L u he hd q

theorem moving_intertwines (D : V.MonodromySplit (smooth P) (mark x)) (γ : Path x y) :
    WeightZeroMap D.E.A D.moving.label (along D.moving.variation γ) (label V.label) (action (along V γ)) := by
  intro t ht
  rw [←action_torusOperator V.weight V.label (show (along V γ).det ≠ 0 from (V.polarized_weilFrame (route γ)).basis) ht,along_eq,along_eq]
  let δ : Path ((model P).point (mark y)) ((model P).point (mark x)) := (γ.map (classicalLine P).continuous).symm
  have h := Variation.Subsystem.end_transported_torus (V.based (smooth P) (mark x)) δ D.moving ht
  rw [V.based_transportedFrame δ (smooth P)] at h
  exact h

theorem moving_along (D : V.MonodromySplit (smooth P) (mark x)) {t : ℂ} (ht : t ≠ 0) (γ : Path x y) :
    torusOperator 0 D.moving.label (along D.moving.variation γ) t = D.E.Ad (torusOperator V.weight V.label (along V γ) t) := by
  have h := moving_intertwines D γ t ht
  rw [←action_torusOperator V.weight V.label (show (along V γ).det ≠ 0 from (V.polarized_weilFrame (route γ)).basis) ht] at h
  have he := congrArg (D.E.L * ·) h
  simp only [← Matrix.mul_assoc, D.E.LA, one_mul] at he
  exact he

end
end ZilberPink.Coordinates.ClosedFamily
