import ZilberPink.ArcSheet
import ZilberPink.FlagRankSemicontinuity

/-!
# A lower bound at a nearby, independently chosen flag

The rational group can vary with the point. Its Lie space
is invariant under the negative Hodge projector at the actual
flag. The image of this projector, even on the full matrix
algebra, remains transverse to the nearby parabolic.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H B : Mat r} {G : Set (Mat r)}

private def mixedLower (w : ℤ) (W : Weights a) (H B : Mat r) :=
  (LinearMap.id - negative w H W).prod (lowerCoordinates a B)

private theorem injective_mixedLower (W : Weights a) (hh : H.det ≠ 0) (hb : B.det ≠ 0)
    (he : ∀ p, step a B p = step a H p) : Function.Injective (mixedLower w W H B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  have hn : X = negative w H W X := sub_eq_zero.mp (congrArg Prod.fst hX)
  have hlow : X ∈ parabolicSpace a B :=
    (lowerCoordinates_eq_zero_iff a B X (isUnit_iff_ne_zero.mpr hb)).mp (congrArg Prod.snd hX)
  rw [parabolicSpace_eq_of_step_eq he,← negative_ker (w := w) W hh] at hlow
  exact hn.trans hlow

private theorem rank_le_of_mixedLower (W : Weights a) (hh : H.det ≠ 0) (hb : B.det ≠ 0)
    (hi : Function.Injective (mixedLower w W H B)) (hG : RationalGroup G) (hT : hodgeTorus w a H ⊆ G) :
    Filtered.rank (parabolicSpace a H) (lieSpace hG) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  let N := negative w H W
  let U := (lieSpace hG).map N
  have hU : U ≤ lieSpace hG := by
    rintro X ⟨Y,hY,rfl⟩
    exact negative_mem W hh hG hT hY
  have hz : U ⊓ parabolicSpace a B = ⊥ := by
    apply bot_unique
    rintro X ⟨⟨Y,_,rfl⟩,hY⟩
    change N Y = 0
    apply (injective_iff_map_eq_zero _).mp hi
    exact Prod.ext (sub_eq_zero.mpr (negative_idempotent w H W (isUnit_iff_ne_zero.mpr hh) Y).symm)
      ((lowerCoordinates_eq_zero_iff a B _ (isUnit_iff_ne_zero.mpr hb)).mpr hY)
  have hd := Filtered.map_add_kernel N (lieSpace hG)
  rw [show N.ker = _ from negative_ker W hh] at hd
  change finrank ℂ U + _ = _ at hd
  refine le_trans ?_ (Filtered.rank_mono (parabolicSpace a B) hU)
  unfold Filtered.rank
  rw [hz,finrank_bot]
  omega

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X}

private theorem continuousAt_negative (hs : M.Smooth) (hi : x ∈ V.patch i) (W : Weights V.label) (T : Mat r) :
    ContinuousAt (fun t => negative V.weight (V.H i (M.value t)) W T) (M.point x) := by
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro k
  simp only [negative_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,adjointAction,sandwich_entry]
  exact tendsto_finsetSum _ fun l _ => continuousAt_const.mul (tendsto_finsetSum _ fun s _ =>
    (tendsto_finsetSum _ fun t _ => (V.continuousAt_torusOperator hs hi _ _ _).mul continuousAt_const).mul
      (V.continuousAt_torusOperator hs hi _ _ _))

theorem eventually_rank_le_nearby (hs : M.Smooth) (hi : x ∈ V.patch i)
    (hB : B.det ≠ 0) (he : ∀ p, step V.label B p = step V.label (V.H i x) p) :
    ∀ᶠ t in 𝓝 (M.point x,B), ∀ (G : Set (Mat r)) (hG : RationalGroup G),
      hodgeTorus V.weight V.label (V.H i (M.value t.1)) ⊆ G →
      Filtered.rank (parabolicSpace V.label (V.H i (M.value t.1))) (lieSpace hG) ≤
        Filtered.rank (parabolicSpace V.label t.2) (lieSpace hG) := by
  obtain ⟨W⟩ := exists_weights V.label
  let A := fun t : M.Points × Mat r => mixedLower V.weight W (V.H i (M.value t.1)) t.2
  let b := finBasis ℂ (Mat r)
  have h : LinearIndependent ℂ (A (M.point x,B) ∘ b) :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (injective_mixedLower W (V.polarized i x hi).basis hB he))
  have hb : ContinuousAt (fun C : Mat r => C⁻¹) B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB
  have hc : ContinuousAt (fun t => A t ∘ b) (M.point x,B) := by
    apply continuousAt_pi.mpr
    intro j
    have hu : ContinuousAt (fun C : Mat r => lowerCoordinates V.label C (b j)) B := by
      have hk : ContinuousAt (fun C : Mat r => C⁻¹ * b j * C) B :=
        (hb.mul continuousAt_const).mul continuousAt_id
      exact continuousAt_pi.mpr fun k =>
        continuousAt_pi.mp (continuousAt_pi.mp hk k.val.1) k.val.2
    exact (continuousAt_const.sub ((V.continuousAt_negative hs hi W (b j)).comp_of_eq (show ContinuousAt Prod.fst (M.point x,B) from continuousAt_fst) rfl)).prodMk
      (hu.comp_of_eq (show ContinuousAt Prod.snd (M.point x,B) from continuousAt_snd) rfl)
  have hp : ∀ᶠ t in 𝓝 (M.point x), M.value t ∈ V.patch i := (M.eventually_point_iff x _).mpr (V.openPatch i x hi)
  filter_upwards [hc.tendsto.eventually (isOpen_setOf_linearIndependent.mem_nhds h),
    continuousAt_fst.tendsto.eventually hp,
    continuousAt_snd.tendsto.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hB)] with t ht hp hb G hG hT
  exact rank_le_of_mixedLower W (V.polarized _ _ hp).basis hb
    (LinearMap.injective_of_linearIndependent b.span_eq ht) hG hT

end Variation
end
end ZilberPink.Coordinates
