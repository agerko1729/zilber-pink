import ZilberPink.Spectrum.Presentations.Families
import ZilberPink.Spectrum.Presentations.Shifts
import ZilberPink.Spectrum.Presentations.Component
import ZilberPink.VolumeLawsComplete

/-!
# Distance between bounded presentations

At the scale of the output dimension, multiplying the output
by exp(a/τ) increases the normalized volume by a. Between
shifts of a common reference presentation, original volume
differences have real ultralimits. These are the threshold
tests of the relative probability laws. See §B3 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
open scoped Topology
noncomputable section
variable {α : Type*} {l : Filter α} (M : Scales l) (V : α → Type) [∀ i, Fintype (V i)]

namespace Scales

def increment (a : ℝ) := Asymptotic.mk l (fun i => (Fintype.card (V i) : ℝ)*a / M.s i)

def action : (M.calculus V).Action (M.increment V) where
  sh a x := x.shift a
  zero x := by
    apply Family.ext
    funext i
    simp only [Family.shift,zero_div,System.scale_zero]
  add a b x := by
    apply Family.ext
    funext i
    simp only [Family.shift,add_div,System.scale_add]
  order h x := Eventually.of_forall fun i =>
    System.Literal.scale_order (x.sys i) (div_le_div_of_nonneg_right h (M.P i).positive.le)
  mono h a := h.mono fun _ hi => hi.scale _
  unit a x := by
    change (x.shift a).value = x.value + _
    rw [Family.value_eq,Family.value_eq,increment,← map_add]
    apply congrArg
    funext i
    simp only [Pi.add_apply,Family.corrected,Family.shift,Data.volume_scale,add_div]

variable {L : Ultrafilter α} (P : Scales (L : Filter α))
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, P.s i = Fintype.card (V i) * R)

include hs in
theorem increment_unit (a : ℝ) : P.increment V (R*a) = Asymptotic.const (L : Filter α) a := by
  unfold increment
  apply congrArg (Asymptotic.mk (L : Filter α))
  funext i
  rw [← mul_assoc,← hs,mul_div_cancel_left₀ _ (P.pos i).ne']

/-- Express volume per output dimension in positive signal units R.
Take R = 1 for the original metric of §B3. -/
def shifted : Shifted L (P.calculus V).Space where
  v := (P.calculus V).value
  mono := (P.calculus V).value_strictMono.monotone
  val := (P.calculus V).value_add
  sh a := (P.action V).iso (R*a)
  zero x := by rw [mul_zero,Calculus.Action.iso_zero]
  add a b x := by rw [mul_add,Calculus.Action.iso_add]
  order x _ _ h := (P.action V).iso_order x (mul_le_mul_of_nonneg_left h hR.le)
  unit a x := by rw [(P.action V).iso_unit,increment_unit V P hs]

variable (O : (P.calculus V).Space)
local notation "T" => P.shifted V hR hs
local notation "𝒱" => Shifted.volume (P.shifted V hR hs) O

theorem volume_limit (x : (T).Bounded O) (A A₀ : Family P V)
    (hx : x.val = (P.calculus V).point A) (ho : O = (P.calculus V).point A₀) :
    Tendsto (fun i => A.original i - A₀.original i) (L : Filter α) (𝓝 ((𝒱).v x)) := by
  apply (Asymptotic.mk_eq_const (L : Filter α) _ _).mp
  have hh := (P.shifted V hR hs).const_volume O x
  rw [hx] at hh
  change _ = A.value - (P.calculus V).value O at hh
  rw [show (P.calculus V).value O = A₀.value from congrArg _ ho] at hh
  exact (map_sub _ A.original A₀.original).trans hh.symm

/-- The directed call function is the limit of finite-cloud differences.
The sign of the shift is negative on the second system. -/
theorem test_limit {x y : (P.calculus V).Space}
    (H : (T).Tails O x) (J : (T).Tails O y) (A B : Family P V)
    (hx : x = (P.calculus V).point A) (hy : y = (P.calculus V).point B) (a : ℝ) :
    Tendsto (fun i => (A.join (B.shift (R*(-a)))).original i - A.original i) (L : Filter α)
      (𝓝 ((((T).laws O).law H.point J.point).test false a)) := by
  apply (Asymptotic.mk_eq_const (L : Filter α) _ _).mp
  have hh := H.call_eq J a
  rw [Shifted.call_neg] at hh
  rw [← hh,hx,hy]
  change _ = (P.calculus V).value ((P.calculus V).point A ⊔ (P.action V).iso _ ((P.calculus V).point B))
    - (P.calculus V).value ((P.calculus V).point A)
  rw [Calculus.Action.iso_point]
  exact map_sub _ (A.join (B.shift (R*(-a)))).original A.original

end Scales
end
end ZilberPink.Spectrum.Presentation
