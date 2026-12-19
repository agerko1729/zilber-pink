import ZilberPink.ACVOperators
import ZilberPink.ACVPure
import ZilberPink.ACVRemainder
import ZilberPink.ACUTransverse
import ZilberPink.ACWEntries

/-!
# Polarized leading filtration of the logarithmic disk
-/

namespace ZilberPink.Coordinates

open Matrix Filter Set NormedSpace HodgeMinors WeightEstimate
open scoped Topology Matrix.Norms.Elementwise

namespace WeightEstimate.Chains

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H A : ℂ → Mat r}
  {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem exists_limitFlag (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hA : AnalyticAt ℂ A 0) (hd : (A 0).det ≠ 0)
    (he : ∀ᶠ n : ℕ in atTop, ∀ p, step a (phase N (vertical n) * A (axis n)) p = step a (H (vertical n)) p) :
    ∃ B, Polarized w a (D.gradedForm hr Q) B ∧ D.LimitFlag a (A 0) B := by
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨B,G,hB,hG,hg⟩ := D.exists_pure_limit hr h hn L hl
  let K := fun n => phase N Complex.I * D.correction hr A n
  have hk : Tendsto K (L:Filter ℕ) (𝓝 (phase N Complex.I)) := by
    have hc : Continuous (fun X : Mat r => phase N Complex.I * X) := continuous_const.matrix_mul continuous_id
    simpa only [Function.comp_def,mul_one] using (hc.tendsto _).comp ((D.correction_limit hr hA hd).mono_left hl)
  refine ⟨B,hB,D.limitFlag hr hl hk hG hB.basis ?_⟩
  filter_upwards [he.filter_mono hl,hg] with n he hg p
  have hh : K n * ((D.change hr n).l * A 0) = (D.change hr n).l * (phase N (vertical n) * A (axis n)) := by
    rw [show K n = _ * _ from rfl,mul_assoc,D.correction_eq hr hd,← mul_assoc,← D.change_flow hr hn,mul_assoc]
  have hs (T F : Mat r) : step a (T*F) p = T.mulVec '' step a F p := columnSpace_mul ..
  rw [hg,hh,rescaled,hs,hs,he]

end WeightEstimate.Chains

namespace Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {F : V.LogDisk p r f x T} {H : ℂ → Mat d}

theorem Lift.exists_leading (h : F.Lift H) (D : Chains F.N) :
    ∃ B, SplitLimit.Relations V.weight V.label (D.gradedForm F.rational (V.Q x)) B F.N D.Y ∧
      D.LimitFlag V.label (F.A 0) B := by
  have hr := F.rational (starRingAut (R := ℂ))
  obtain ⟨B,hB,hF⟩ := D.exists_limitFlag F.rational h.shift F.nilp F.analytic F.det
    ((axis_zero.eventually h.branches).mono fun n hn => hn (vertical n) rfl)
  exact ⟨B,⟨hB,⟨hr,D.skew_N F.rational h.shift F.nilp⟩,
    ⟨D.graded_fixed hr (fun k => map_intCast _ k),D.skew_Y F.rational⟩,D.Y_comm,
    fun p => hF.lowers p (h.lowers p),hF.preserves⟩,hF⟩

end Variation.LogDisk
end ZilberPink.Coordinates
