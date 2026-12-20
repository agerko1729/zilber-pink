import ZilberPink.SchneiderLocal
import ZilberPink.CuspFaceReduction

/-!
# Separation of periods suffices on the entire Legendre square
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open Legendre CM Delta CuspBalance UpperHalfPlane ModularGroup

theorem PeriodEstimates.avoids {c : ℂ} (h : PeriodEstimates c) : CuspFace.Avoids c := by
  intro k A
  choose U hU hu using fun τ => local_separation h τ k A
  obtain ⟨D,_,hd,_⟩ := CuspGeneral.estimate
  let Y := (‖c‖+D)/(2*Real.pi)
  obtain ⟨F,_,hF⟩ := (isCompact_truncatedFundamentalDomain Y).elim_nhds_subcover U (fun τ _ => hU τ)
  have hh := eventually_all.mpr (fun τ : F => hu τ.val)
  refine ⟨0,?_⟩
  filter_upwards [hh,principal_gain A 0 0] with n hh hn y hy _ hm
  let i := Patch.pick y
  have hi := Patch.covers hy.1 hy.2.1
  let w : ℍ := ⟨i.value y,i.positive_value hi⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd w
  let z := g • w
  have hz : (z:ℂ) ∈ Points (discIndex y) := by
    rw [show (z:ℂ) = frac g w from (frac_smul g w).symm]
    exact points_frac (primitivePoints_subset _ (mem_discIndex hy).2) g
  have he : Delta.J z+768 = jInvariant y := by
    rw [show Delta.J z = Delta.J w from modular_J.action g w]
    exact J_patch _ hi
  rw [← he]
  rcases le_total z.im Y with hl | hl
  · obtain ⟨τ,hτ,hz'⟩ := mem_iUnion₂.mp (hF ⟨hg,hl⟩)
    exact hh ⟨τ,hτ⟩ _ hm z hz' hg hz
  have hb : ‖c‖+D ≤ z.im*(2*Real.pi) := (div_le_iff₀ (by positivity)).mp hl
  have hp : 1 ≤ ‖Delta.J z+768-c‖ := by
    linarith only [(abs_le.mp (hd z hg)).1,Real.add_one_le_exp (2*Real.pi*z.im),hb,norm_sub_norm_le (Delta.J z+768) c]
  rw [pow_zero,mul_one] at hn
  exact hn.trans_le (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hp))

def EllipticEstimate : Prop := ∀ τ : ℂ, 0 < τ.im → IsAlgebraic ℚ (Delta.J τ+768) →
  ¬Coordinates.UpperCharts.QuadraticSlope τ → DegreeGap τ 2

theorem EllipticEstimate.nonCMSeparation (h : EllipticEstimate) : CuspFace.NonCMSeparation := by
  intro c hc hn
  apply PeriodEstimates.avoids
  intro τ he
  apply h τ τ.im_pos (he.symm ▸ hc)
  intro hτ
  obtain ⟨x,hx,hx',hh⟩ := exists_jInvariant c
  exact hn ⟨x,(exceptional_iff_singular_modulus hx hx').mpr ⟨τ,τ.im_pos,hτ,hh.trans he.symm⟩,hh⟩

theorem EllipticEstimate.zilberPink (h : EllipticEstimate) :
    Coordinates.Variation.PullbackZilberPink (A:=PeriodSquare.plane) PeriodSquare.pair :=
  PeriodSquare.zilberPink_of_nonCMSeparation h.nonCMSeparation

end
end ZilberPink.Schneider
