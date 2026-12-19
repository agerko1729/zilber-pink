import ZilberPink.ADEChanges
import ZilberPink.ADEWeights

/-!
# Comparing the transported nilpotent with a map of the initial filtrations

The error from the second end decays against powers of the larger height.
The first-end error is estimated on the transported logarithm itself,
whose growth is polynomial in the first height.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter Matrix HodgeMinors
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {E F : GradedEnd w a}
    {t s : α → ℂ} {e : α → RationalChange r}

private theorem phase_cancel (N : Mat r) (z : ℂ) : phase N z * N * phase N (-z) = N := by
  rw [← (WeightEstimate.Chains.phase_comm z).eq,mul_assoc,← phase_add,add_neg_cancel,phase,zero_smul,NormedSpace.exp_zero,mul_one]

theorem Match.return_error (h : E.Match F l t s e) {c : ℝ}
    (hr : Tendsto (fun b => y (t b) / y (s b)) l (𝓝 c)) :
    ∃ U : α → Mat r, (∀ᶠ b in l, U b ∈ E.filt E (-1)) ∧
      Tendsto (fun b => E.translated E (t b) (t b) (F.R (e b)) - U b) l (𝓝 0) := by
  obtain ⟨Q,A,H,B,K,ha,hb,he⟩ := h.disks
  let U := fun b => F.move E B A (s b) (t b) (e b).v * F.N * E.move F A B (t b) (s b) (e b).l
  refine ⟨U,?_,?_⟩
  · filter_upwards [he,(h.left.mono_right nhdsWithin_le_nhds).eventually ha.near_det,
      (h.right.mono_right nhdsWithin_le_nhds).eventually hb.near_det] with b he ht hs
    exact return_mem ht hs he
  let T := fun b => E.translated E (t b) (t b) (F.R (e b))
  let C := fun b => E.inChange A (t b) * T b * E.outChange A (t b)
  let X := fun b => E.inChange A (t b) * phase E.N (-logCoord (t b)) * (e b).v * phase F.N (logCoord (s b))
  let Y := fun b => phase F.N (-logCoord (s b)) * (e b).l * phase E.N (logCoord (t b)) * E.outChange A (t b)
  let Z := fun b => F.outChange B (s b) * F.N * F.inChange B (s b)
  have hU (b) : U b = X b * Z b * Y b := by simp only [U,move,translated,X,Y,Z,mul_assoc]
  have hC (b) : C b = X b * F.N * Y b := by
    have hp := phase_cancel F.N (logCoord (s b))
    unfold C T translated R X Y
    conv_lhs => rw [← hp]
    simp only [mul_assoc]
  have hx := y_large h.left
  have hy := y_large h.right
  have hE := E.moderate_phase h.left
  have hF := F.moderate_phase h.right
  have hA := ha.rapid h.left
  have hB := hb.rapid h.right
  have hT : ModerateM l (fun b => y (t b)) T := (hE.2.mul hx h.moderate_return).mul hx hE.1
  have h₁ : Tendsto (fun b => C b - T b) l (𝓝 0) := (RapidM.perturb hx hT (hA.1.moderate_one hx) hA.2 hA.1).zero
  have hZ : RapidM l (fun b => y (s b)) (fun b => Z b - F.N) :=
    RapidM.perturb hy (ModerateM.const hy F.N) (hB.2.moderate_one hy) hB.1 hB.2
  have hm := h.moderate hr
  have hX : ModerateM l (fun b => y (s b)) X :=
    ((((hA.2.moderate_one hx).mul hx hE.2).transfer hx hr).mul hy hm.2).mul hy hF.1
  have hY : ModerateM l (fun b => y (s b)) Y :=
    ((hF.2.mul hy hm.1).mul hy (hE.1.transfer hx hr)).mul hy ((hA.1.moderate_one hx).transfer hx hr)
  have h₂ : Tendsto (fun b => U b - C b) l (𝓝 0) := by
    simp only [hU,hC,← sub_mul,← mul_sub]
    exact ((hZ.left hy hX).mul hy hY).zero
  have hh := (h₂.add h₁).neg
  simpa only [sub_add_sub_cancel,zero_add,neg_zero,neg_sub,T] using hh

theorem Match.small_error (h : E.Match F l t s e)
    (hr : Tendsto (fun b => y (t b) / y (s b)) l (𝓝 0)) :
    ∃ U : α → Mat r, (∀ᶠ b in l, U b ∈ E.filt E (-1)) ∧
      Tendsto (fun b => E.translated E (t b) (t b) (F.R (e b)) - U b) l (𝓝 0) :=
  h.return_error hr

end ZilberPink.Coordinates.SplitLimit.GradedEnd
