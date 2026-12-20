import ZilberPink.FirstMonodromyLocal
import ZilberPink.FirstMonodromyGerms

/-! Trivializations of the two differential equations by a local fundamental matrix. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Matrix Metric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B : ℂ → Mat r} {D : Set ℂ}

private def leftChange (U : Mat r) : Mat r ≃ Mat r :=
  if h : U.det ≠ 0 then
    { toFun := (U * ·)
      invFun := (U⁻¹ * ·)
      left_inv := fun M => U.nonsing_inv_mul_cancel_left M (isUnit_iff_ne_zero.mpr h)
      right_inv := fun M => U.mul_nonsing_inv_cancel_left M (isUnit_iff_ne_zero.mpr h) }
  else Equiv.refl _

private def affineChange (U F : Mat r) : Mat r ≃ Mat r :=
  if h : U.det ≠ 0 then
    { toFun := fun M => F + U * M * U⁻¹
      invFun := fun M => U⁻¹ * (M - F) * U
      left_inv := by
        intro M
        simp [mul_assoc,U.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr h),U.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h)]
      right_inv := by
        intro M
        simp [mul_assoc,U.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr h),U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h)] }
  else Equiv.refl _

private theorem local_congr {F G : ℂ → Mat r} {x : ℂ} (h : F =ᶠ[𝓝 x] G) (hg : SolvesAt A B G x) :
    SolvesAt A B F x := by
  unfold SolvesAt
  rw [h.self_of_nhds]
  exact hg.congr_of_eventuallyEq h

def linearTable (ha : AnalyticOnNhd ℂ A D) : Table D (LinearAt A) := by
  choose U h₀ h using fun x : D => exists_fundamental (ha _ x.property)
  choose s hs hr using fun x : D => Metric.mem_nhds_iff.mp (h x)
  refine ⟨fun x => ball x.val (s x),fun _ => isOpen_ball,fun x => mem_ball_self (hs x),
    fun x t => leftChange (U x t),fun x a => by simp [leftChange,h₀],?_,?_⟩
  · intro x M z hz
    filter_upwards [isOpen_ball.eventually_mem hz] with t ht
    have he : (fun w => leftChange (U x w) M) =ᶠ[𝓝 t] fun w => U x w * M := by
      filter_upwards [isOpen_ball.eventually_mem ht] with w hw
      simp [leftChange,(hr x hw).1]
    unfold LinearAt
    rw [he.self_of_nhds,← mul_assoc]
    exact ((hr x ht).2.mul_const M).congr_of_eventuallyEq he
  intro x F G hF hG he
  exact linear_eq_germ (ha _ x.property) hF hG he

def solutionTable (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) : Table D (SolvesAt A B) := by
  choose U F h₀ h₁ h using fun x : D => exists_normalized (ha _ x.property) (hb _ x.property)
  choose s hs hr using fun x : D => Metric.mem_nhds_iff.mp (h x)
  refine ⟨fun x => ball x.val (s x),fun _ => isOpen_ball,fun x => mem_ball_self (hs x),
    fun x t => affineChange (U x t) (F x t),fun x a => by simp [affineChange,h₀,h₁],?_,?_⟩
  · intro x M z hz
    filter_upwards [isOpen_ball.eventually_mem hz] with t ht
    have he : (fun w => affineChange (U x w) (F x w) M) =ᶠ[𝓝 t]
        fun w => F x w + connect (U x) (U x) M w := by
      filter_upwards [isOpen_ball.eventually_mem ht] with w hw
      simp [affineChange,(hr x hw).1.1,connect]
    apply local_congr he
    obtain ⟨hu,hf⟩ := hr x ht
    apply (hf.add (hu.connects hu M)).congr_deriv
    simp only [mul_add,add_mul]
    abel
  intro x F G hF hG he
  exact solution_eq_germ (ha _ x.property) hF hG he

end
end ZilberPink.Fuchsian.Infinitesimal
