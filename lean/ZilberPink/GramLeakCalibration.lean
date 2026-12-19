import ZilberPink.GramLeakCircle
import ZilberPink.GramLeakConversion

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

/-- Passing from the meromorphic operator in circle modes to
Cauchy transport costs only scalar changes of coordinates. -/
theorem calibration {R : ℝ} {s t : ℂ} (hR : 1 ≤ R)
    (hs : s ≠ 0) (ht : t ≠ 0) (hs' : ‖s⁻¹‖ ≤ R) (ht' : ‖t⁻¹‖ ≤ R)
    (hp : (M.π y).val ≠ (M.π x).val) (hq : ‖(M.π y).val-(M.π x).val‖ ≤ R) (hd : d ≤ l)
    (X Y : Frame I) :
    leak (A.cauchyTransport ρ x y d l) (copies d X) (copies d Y) ≤
      leak (circle A ρ x y d l s t) (copies d X) (copies l Y) + 4*allowance I R l := by
  let p := (M.π x).val
  let q := (M.π y).val
  let H := shift I q p l d
  let B := mult I (fun z => (q-p+z)^d) l
  let E := extension A ρ x y d l
  let C := circle A ρ x y d l s t
  let T := taylor I t⁻¹ l
  let S := principal I s⁻¹ d
  let U := copies d X
  let V := copies l Y
  let W := copies d Y
  let β := allowance I R l
  have hH : leak H V W ≤ β := shift_bound Y hR (by rwa [norm_sub_rev]) hd le_rfl
  have hB : leak B V V ≤ β := mult_bound Y hR hq hd
  have hT : leak T V V ≤ β := scale_bound Y hR ht' le_rfl _ fun j => j.isLt.le
  have hS : leak S U U ≤ β := scale_bound X hR hs' hd _ fun j => Nat.sub_le _ _
  have hE : leak E U V ≤ leak C U V + 2*β := by
    rw [show E = T*C*S from circle_recover _ _ _ _ _ _ _ _ hs ht]
    linarith only [leak_mul (T*C) S U U V,leak_mul T C U V V,hS,hT]
  rw [transport_extension _ _ _ _ _ _ hp]
  change leak (H*(B*E)) U W ≤ leak C U V + 4*β
  linarith only [leak_mul H (B*E) U V W,leak_mul B E U V V,hH,hB,hE]

end
end ZilberPink.GramLeak
