import ZilberPink.RealSamplingConstants
import ZilberPink.LevelReturnIdentity

/-!
# The zero-dimensional case of a maximal low system
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Set Filter Coordinates Separation Metric MvPolynomial RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n}

theorem dimension_zero_iff_small (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop) :
    dimension N.s = 0 ↔ Small L u x := by
  constructor
  · intro hd
    haveI : IsEmpty (Fin (dimension N.s)) := by rw [hd]; infer_instance
    apply small_of_singleton N hu
    refine .of_forall fun a v hv => funext fun i => ?_
    let p : JetRing n := X i - C (x a i)
    have hh : p ∈ (N.prime a).asIdeal := by
      change ∀ᶠ t in 𝓝 0, eval ((N.chart a).c t) p = 0
      refine .of_forall fun t => ?_
      rw [show t = 0 from Subsingleton.elim _ _,(N.chart a).center]
      simp [p]
    simpa only [p,map_sub,eval_X,eval_C,sub_eq_zero] using hv p hh
  intro hx
  have hs := hx.separated hu N
  obtain ⟨j,_,h⟩ := N.independent_fine_sheets ⟨le_rfl,hu⟩ hs.moderate hs.gap
  obtain ⟨a,⟨F⟩,hh⟩ := ((h 1 zero_lt_one).and (singleton_of_constants N hu hx.coeff)).exists
  by_contra! hd
  let t : ball (x a ∘ j) (fineRadius u 1 a) := ⟨_,mem_ball_self F.pos⟩
  obtain ⟨v,hv⟩ := (LevelReturn.ball_accumulates (Nat.pos_of_ne_zero hd) t).exists
  apply hv
  apply Subtype.ext
  change v.val = x a ∘ j
  rw [← F.projects _ v.property,hh _ (F.mem_locus v.property)]

end
end ZilberPink.Precision.Locus.MaximalSystem
