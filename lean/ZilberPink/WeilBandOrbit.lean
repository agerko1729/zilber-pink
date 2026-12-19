import ZilberPink.WeilBandWeil
import ZilberPink.WeilBandSolve

/-! # The grading and Weil operator along the deformed splitting -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix WeightEstimate SplitLimit Filter
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {g : Scale r}
    {B N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    {U V : Family r}

theorem Band.inverse (hu : Band g N U) (h : Tendsto U atTop (𝓝 1)) :
    ∃ V : Family r, Band g N V ∧ ∀ᶠ n in atTop, U n * V n = 1 := by
  obtain ⟨V,hv,_,he⟩ := solve (T := fun n => LinearMap.mulLeft ℂ (U n))
    (fun A L ha => by simpa only [LinearMap.mulLeft_apply,one_mul] using h.mul ha) (fun _ ha => hu.mul ha)
  exact ⟨V,hv,he⟩

def orbit (g : Scale r) (U : Family r) (B : Mat r) : Family r := fun n => (g n).v * U n * B

theorem grade_orbit {n : ℕ} (h : U n*V n = 1) :
    grade w a (orbit g U B n) = recover g (fun i => U i * grade w a B * V i) n := by
  simp only [orbit,grade,recover,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv (g n).vl,Matrix.inv_eq_right_inv h,mul_assoc]

theorem weil_orbit {n : ℕ} (h : U n*V n = 1) :
    weil w a (orbit g U B n) = recover g (fun i => U i * weil w a B * V i) n := by
  simp only [orbit,weil,torusOperator,recover,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv (g n).vl,Matrix.inv_eq_right_inv h,mul_assoc]

variable (h : Relations w a Q B N D.Y) (hu : Band (D.change hr) N U) (hv : Band (D.change hr) N V)
    (he : ∀ᶠ n in atTop, U n * V n = 1)
include h hu hv he

theorem grade_limit : Limit (fun n => grade w a (orbit (D.change hr) U B n) - vertical n • N) := by
  let G := grade w a B
  have hi := (limit_upper D hr (h.triangular D)).sub (((graded D hr h).closed hu).mul hv).limit
  refine hi.congr (he.mono fun n hn => ?_)
  dsimp only
  rw [grade_orbit hn]
  let e := D.change hr n
  have hg : e.v * (Complex.I • N) * e.l = vertical n • N := by
    rw [mul_smul_comm,smul_mul_assoc,recover_n,smul_smul,mul_comm]
    rfl
  change e.v*(G-Complex.I • N)*e.l - e.v*((G*U n-U n*G)*V n)*e.l = e.v*(U n*G*V n)*e.l - _
  rw [← hg,sub_mul (G*U n),mul_assoc G,hn,mul_one]
  simp only [mul_sub,sub_mul]
  abel

theorem weil_deformation : ∃ Z : Family r, Limit Z ∧ ∀ᶠ n in atTop,
    weil w a (orbit (D.change hr) U B n) = Z n * ((D.change hr n).l * (D.change hr n).l) := by
  let f := mask a B (factor 0)
  let C := weil w a B
  let Z := recover (D.change hr) (U*(fun n => f (V n))) * (fun _ => C)
  have hZ : Limit Z := (hu.mul ((graded D hr h).mask h.pol.basis hv _)).limit.mul (limit_const _)
  refine ⟨Z,hZ,he.mono fun n hn => ?_⟩
  rw [weil_orbit hn]
  let e := D.change hr n
  have hh : e.v * C = C * e.l := weil_change D hr h n
  have hh' : f (V n)*C = C*V n := weil_mask h.pol.basis _
  change e.v*(U n*C*V n)*e.l = (e.v*(U n*f (V n))*e.l*C)*(e.l*e.l)
  rw [mul_assoc (U n),← hh']
  simp only [mul_assoc,← mul_assoc C,← hh,← mul_assoc e.l e.v,e.lv,one_mul]

end
end ZilberPink.Coordinates.WeilBand
