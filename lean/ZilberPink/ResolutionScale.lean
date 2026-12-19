import ZilberPink.ResolutionStretch
import ZilberPink.ResolutionShift

/-!
# Two substitutions in the prepared polynomial
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

open Weierstrass
variable {d m n : ℕ} {b : Vec d → ℂ} {F : Filter (Pair d)}

theorem Normal.pull {g : Vec n → Vec d} (hb : Normal b)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (hn : ∀ i, Normal (fun t => g t i)) :
    Normal (b ∘ g) := by
  obtain ⟨a,v,hv,hv',he⟩ := hb
  have h : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
  exact ((Normal.mon_comp hn a).mul
    (Normal.unit (hv.comp_of_eq hg h₀) (by simpa [h₀] using hv'))).congr (EventuallyEq.symm (h.eventually he))

theorem monic_scale {c g : Vec m} (x z : ℂ) (h : ∀ i : Fin m, c i = x ^ (m-i.val) * g i) :
    monic c (x*z) = x ^ m * monic g z := by
  unfold monic lower
  rw [mul_add,Finset.mul_sum,mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,mul_pow,show x ^ m = x ^ (m-i.val) * x ^ i.val by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]]
  ring

theorem monic_inverse {c g : Vec m} (x z : ℂ) (h : ∀ i : Fin m, c i = (z*x) ^ (m-i.val) * g i) :
    monic c z = z ^ m * ((∑ i : Fin m, x ^ (m-i.val) * g i) + 1) := by
  unfold monic lower
  rw [mul_add,Finset.mul_sum,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,mul_pow,show z ^ m = z ^ (m-i.val) * z ^ i.val by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]]
  ring

def prepared (b : Vec d → ℂ) (c : Vec d → Vec m) (x : Pair d) : ℂ :=
  b x.1 * monic (c x.1) x.2

theorem prepared_inverse {a : Ex d} {g c : Vec d → Vec m} (hb : Normal b) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ x in 𝓝 0, ∀ i : Fin m, c x i = mon a x ^ (m-i.val) * g x i)
    (hi : InverseChart a F 0) : Solved (d+1) F (0,0) (prepared b c) := by
  obtain ⟨C,v,hc,hs,hv,h₀,hm⟩ := hi
  let f := Prod.fst ∘ C.g
  have hf : AnalyticAt ℂ f 0 := analyticAt_fst.comp C.analytic
  have hf' : f 0 = 0 := congrArg Prod.fst C.center
  let w := fun t => (∑ i : Fin m, v t ^ (m-i.val) * g (f t) i) + 1
  have hw : AnalyticAt ℂ w 0 := (Finset.analyticAt_fun_sum _ (fun i _ =>
    (hv.fun_pow _).fun_mul (analyticAt_pi_iff.mp (hg.comp_of_eq hf hf') i))).fun_add analyticAt_const
  have hw' : w 0 = 1 := by
    have h (i : Fin m) : v 0 ^ (m-i.val) = 0 := by rw [h₀,zero_pow (Nat.sub_pos_of_lt i.isLt).ne']
    simp [w,h]
  refine ⟨C,((hb.pull hf hf' hc).mul ((hs.pow m).mul (Normal.unit hw (hw'.trans_ne one_ne_zero)))).congr ?_⟩
  have ht := hf.continuousAt.tendsto
  rw [hf'] at ht
  filter_upwards [ht.eventually he,hm] with t he hm
  change _ = b (f t) * monic (c (f t)) (C.g t).2
  have hm' : mon a (f t) = (C.g t).2 * v t := hm
  rw [hm'] at he
  exact congrArg (b (f t) * ·) (monic_inverse _ _ he).symm

end
end ZilberPink.ComplexGerms.Resolution
