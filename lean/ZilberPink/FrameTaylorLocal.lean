import ZilberPink.FrameTaylorRoot
import ZilberPink.FrameTaylorImplicit
import ZilberPink.FrameTaylorInverse
import ZilberPink.ArithmeticFrameConstants
import ZilberPink.ArithmeticFrameInverse

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open PathCover RiemannCover FrameTaylor
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {h : M.IsArithmetic} {f : M.Ω → ℂ}

/-- Centered expression in the inverse branch through x. -/
def along (M : Model P n) (x : M.Ω) (f : M.Ω → ℂ) (t : ℂ) :=
  f ((M.S.A.chart x).lift ((M.π x).val + t))

@[simp] theorem along_zero (M : Model P n) (x : M.Ω) (f : M.Ω → ℂ) : along M x f 0 = f x := by
  unfold along
  rw [add_zero]
  exact congrArg f ((M.S.A.chart x).recover (M.S.A.mem x))

theorem Good.along (hf : Good h f) (x : M.Ω) : AnalyticAt ℂ (ArithmeticFrame.along M x f) 0 :=
  (hf.controlled.analytic x).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)

private theorem separated (hf : Good h f) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val)
    (he : Separates M f x) : Eisenstein (along M x f) := by
  obtain ⟨q,hq,hq'⟩ := hf.equation he
  let a : K := ⟨_,mem_algebraicClosure_iff.mpr ha⟩
  let b : K := ⟨_,mem_algebraicClosure_iff.mpr (hf.regular.algebraic h ha)⟩
  refine eisenstein_of_simple_root q a b (hf.along x) (along_zero ..) ?_ hq'
  let T := M.S.A.chart x
  have ht : Tendsto (fun t : ℂ => (M.π x).val + t) (𝓝 0) (𝓝 (M.π x).val) := by
    simpa using ((continuous_const (y := (M.π x).val)).add continuous_id).tendsto (0:ℂ)
  filter_upwards [ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem x)))] with t ht
  have hu := hq (T.lift ((M.π x).val+t))
  rw [show (M.π (T.lift ((M.π x).val+t))).val = (M.π x).val+t from T.proj _ ht] at hu
  exact hu

theorem Good.eisenstein (hf : Good h f) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) :
    Eisenstein (ArithmeticFrame.along M x f) := by
  obtain ⟨g,hg,h₁,h₂⟩ := perturb h f x ha
  have he := (separated (hf.add hg) x ha h₂).sub (separated hg x ha h₁)
  simpa only [ArithmeticFrame.along,add_sub_cancel_right] using he

/-- No normality or connectedness of the cover is needed. -/
theorem Regular.eisenstein (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω)
    (ha : IsAlgebraic ℚ (M.π x).val) : Eisenstein (along M x f) := by
  obtain ⟨p,q,hq,hp⟩ := hf x
  let a := fun y => ev M y p
  let b := fun y => ev M y q
  have h₁ : Eisenstein (along M x a) := (Good.polynomial (Good.coord h) p).eisenstein x ha
  have h₂ : Eisenstein (along M x b) := (Good.polynomial (Good.coord h) q).eisenstein x ha
  have hb : along M x b 0 ≠ 0 := (along_zero M x b).trans_ne hq
  refine (h₁.mul (h₂.inv hb)).congr ?_
  filter_upwards [h₂.1.continuousAt.eventually_ne hb] with t ht
  rw [show along M x a t = along M x f t * along M x b t from hp _,mul_inv_cancel_right₀ ht]

end
end ZilberPink.ArithmeticFrame
