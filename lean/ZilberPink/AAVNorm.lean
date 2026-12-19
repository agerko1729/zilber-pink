import ZilberPink.AARClose
import ZilberPink.AAKScale

/-!
# Norm estimates for finite-precision analytic correction
-/

namespace ZilberPink.Precision

open Filter Coordinates
open scoped Topology

variable {E F H : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

def ModerateNorm (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → E) : Prop :=
  Moderate l u g (fun a => (‖x a‖ : ℂ))

def NegligibleNorm (l : Filter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → E) : Prop :=
  Negligible l u g (fun a => (‖x a‖ : ℂ))

theorem NegligibleNorm.of_le {x : ℕ → E} {y : ℕ → F} (hy : NegligibleNorm l u g y)
    (he : ∀ᶠ a in l, ‖x a‖ ≤ ‖y a‖) : NegligibleNorm l u g x :=
  Negligible.of_norm_le hy (he.mono fun _ h => by simpa using h)

theorem ModerateNorm.of_le {x : ℕ → E} {y : ℕ → F} (hy : ModerateNorm l u g y)
    (he : ∀ᶠ a in l, ‖x a‖ ≤ ‖y a‖) : ModerateNorm l u g x :=
  Moderate.of_norm_le hy (he.mono fun _ h => by simpa using h)

theorem NegligibleNorm.congr {x y : ℕ → E} (h : NegligibleNorm l u g x) (he : x =ᶠ[l] y) :
    NegligibleNorm l u g y := h.of_le (he.mono fun _ h => (congrArg norm h).ge)

variable (hu : 0 ≤ g ∧ Tendsto u l atTop)
include hu

theorem ModerateNorm.of_tendsto {x : ℕ → E} {v : E} (h : Tendsto x l (𝓝 v)) : ModerateNorm l u g x :=
  Sampling.moderate_of_limit hu (Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm)

theorem NegligibleNorm.tendsto_zero {x : ℕ → E} (h : NegligibleNorm l u g x) : Tendsto x l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact Complex.continuous_re.continuousAt.tendsto.comp (Negligible.tendsto_zero hu h)

theorem NegligibleNorm.of_mul {x : ℕ → E} {y : ℕ → F} {z : ℕ → H}
    (hy : ModerateNorm l u g y) (hz : NegligibleNorm l u g z) (h : ∀ᶠ a in l, ‖x a‖ ≤ ‖y a‖ * ‖z a‖) :
    NegligibleNorm l u g x :=
  (Moderate.mul_negligible hu hy hz).of_norm_le (h.mono fun _ h => by simpa using h)

theorem NegligibleNorm.add {x y : ℕ → E} (hx : NegligibleNorm l u g x) (hy : NegligibleNorm l u g y) :
    NegligibleNorm l u g (fun a => x a + y a) := by
  apply (Negligible.add hu hx hy).of_norm_le
  refine .of_forall fun a => ?_
  simpa only [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ‖x a‖ + ‖y a‖ by positivity),abs_norm] using norm_add_le (x a) (y a)

theorem NegligibleNorm.sub {x y : ℕ → E} (hx : NegligibleNorm l u g x) (hy : NegligibleNorm l u g y) :
    NegligibleNorm l u g (fun a => x a - y a) := by
  have ht : NegligibleNorm l u g (fun a => - y a) := hy.of_le (.of_forall fun _ => (norm_neg _).le)
  simpa only [sub_eq_add_neg] using hx.add hu ht

theorem negligibleNorm_pi {I : Type} [Fintype I] {x : ℕ → I → E}
    (h : ∀ i, NegligibleNorm l u g (fun a => x a i)) : NegligibleNorm l u g x := by
  apply (Negligible.sum hu Finset.univ (fun i _ => h i)).of_norm_le
  refine .of_forall fun a => ?_
  have hd : ‖x a‖ ≤ ∑ i, ‖x a i‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ ∑ i, ‖x a i‖ by positivity),abs_norm] using hd

theorem negligibleNorm_vec {n : ℕ} {x : ℕ → Vec n} :
    NegligibleNorm l u g x ↔ ∀ i, Negligible l u g (fun a => x a i) := by
  refine ⟨fun h i => Negligible.of_norm_le h (.of_forall fun a => ?_),fun h => negligibleNorm_pi hu (fun i => (h i).norm)⟩
  simpa using norm_le_pi_norm (x a) i

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ H]

theorem ModerateNorm.apply_small {B : ℕ → E →L[ℂ] F} {x : ℕ → E}
    (hb : ModerateNorm l u g B) (hx : NegligibleNorm l u g x) :
    NegligibleNorm l u g (fun a => B a (x a)) :=
  NegligibleNorm.of_mul hu hb hx (.of_forall fun a => (B a).le_opNorm _)

theorem ModerateNorm.comp_small {B : ℕ → F →L[ℂ] H} {D : ℕ → E →L[ℂ] F}
    (hb : ModerateNorm l u g B) (hd : NegligibleNorm l u g D) :
    NegligibleNorm l u g (fun a => (B a).comp (D a)) :=
  NegligibleNorm.of_mul hu hb hd (.of_forall fun a => (B a).opNorm_comp_le _)

theorem negligibleNorm_analytic {x y : ℕ → E} {p : E} (hx : Tendsto x l (𝓝 p))
    (he : NegligibleNorm l u g (fun a => x a - y a)) {f : E → F} (hf : AnalyticAt ℂ f p) :
    NegligibleNorm l u g (fun a => f (x a) - f (y a)) := by
  have hy : Tendsto y l (𝓝 p) := by simpa using hx.sub (he.tendsto_zero hu)
  obtain ⟨K,U,hU,hK⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  apply NegligibleNorm.of_mul hu (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := (K : ℝ)))) he
  filter_upwards [hx.eventually hU,hy.eventually hU] with a ha hb
  simpa only [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg K.coe_nonneg] using hK.dist_le_mul _ ha _ hb

end ZilberPink.Precision
