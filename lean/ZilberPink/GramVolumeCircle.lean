import ZilberPink.GramLeakCircleGrowth
import ZilberPink.GramLeakParallel

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open GramLeak RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] [Finite G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

open scoped Kronecker

private theorem interpolate {i j k : ℕ} (Z : Frame I)
    {F : Matrix (Modes I i) (Modes I j) ℂ} {H : Matrix (Modes I j) (Modes I k) ℂ}
    (hf : F * gram (copies j Z) = gram (copies i Z) * F)
    (hh : H * gram (copies k Z) = gram (copies j Z) * H) :
    (F*H) * gram (copies k Z) = gram (copies i Z) * (F*H) := by
  rw [Matrix.mul_assoc,hh,← Matrix.mul_assoc,hf,Matrix.mul_assoc]

private theorem commute_modes {i j : ℕ} (Z : Frame I) (F : Matrix (Fin i) (Fin j) ℂ) :
    onModes I F * gram (copies j Z) = gram (copies i Z) * onModes I F := by
  simp only [onModes,gram_copies,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem commute_circle (s t : ℂ) (Z : Frame I) (hZ : Parallel ρ Z) :
    circle A ρ x y d l s t * gram (copies d Z) = gram (copies l Z) * circle A ρ x y d l s t := by
  letI := Fintype.ofFinite G
  have he (z : M.Ω) (k : ℕ) (b : Bool) :
      series (A.jet ρ z b) k * gram (copies k Z) = gram (copies k Z) * series (A.jet ρ z b) k := by
    rw [← operator_series]
    exact hZ.intertwine _
  unfold circle extension raw
  rw [shift_modes]
  exact interpolate Z (interpolate Z (commute_modes Z _)
    (interpolate Z (commute_modes Z _) (interpolate Z (interpolate Z (he _ _ _) (commute_modes Z _)) (he _ _ _))))
    (commute_modes Z _)

end
end ZilberPink.GramVolume
