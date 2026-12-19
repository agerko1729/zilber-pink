import ZilberPink.DirichletComplex

/-!
# Variation of a Beltrami energy density

The coefficient vanishes at the center. Only its holomorphic
first derivative survives in the mixed derivative.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {a b c μ : E → ℂ} {v : E × E}

def deformed (μ a b c : E → ℂ) : E → ℂ :=
  (a - μ*b - star μ*c + μ*star μ*a) * (1 - μ*star μ)⁻¹

structure Centered (μ : E → ℂ) (x : E) (v : E × E) : Prop where
  smooth : Smooth μ x
  zero : μ x = 0
  holo : W (bar v) μ =ᶠ[𝓝 x] fun _ => 0

variable (h : Centered μ x v) (ha : Smooth a x) (hb : Smooth b x) (hc : Smooth c x)

include h in
theorem Centered.deformed_eq : deformed μ a b c x = a x := by simp [deformed,h.zero]

include h ha hb hc in
theorem Centered.smooth_deformed : Smooth (deformed μ a b c) x := by
  have hm := h.smooth
  have hq := hm.mul hm.conj
  exact (((ha.sub (hm.mul hb)).sub (hm.conj.mul hc)).add (hq.mul ha)).mul
    (((Smooth.const 1).sub hq).inv (by simp [h.zero]))

include h in
theorem Centered.expansion :
    deformed μ a b c =ᶠ[𝓝 x] a - μ*b - star μ*c + μ*star μ*(a + deformed μ a b c) := by
  have hz : (1 - μ*star μ) x ≠ 0 := by simp [h.zero]
  have hs : Smooth (1 - μ*star μ) x := (Smooth.const 1).sub (h.smooth.mul h.smooth.conj)
  filter_upwards [hs.at.continuousAt.eventually_ne hz] with y hy
  change 1 - μ y * star (μ y) ≠ 0 at hy
  simp only [Dirichlet.deformed,Pi.one_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.inv_apply,Pi.star_apply]
  field_simp
  ring

def mixed (v : E × E) (a : E → ℂ) := W (bar v) (W v a)

theorem mixed_congr (he : a =ᶠ[𝓝 x] b) : mixed v a x = mixed v b x :=
  W_congr _ ((eventually_eventually_nhds.mpr he).mono fun _ hh => W_congr _ hh)

include ha hb in
theorem mixed_add : mixed v (a+b) x = mixed v a x + mixed v b x := by
  have he : W v (a+b) =ᶠ[𝓝 x] W v a + W v b :=
    (ha.near.and hb.near).mono fun _ hh => W_add v hh.1 hh.2
  exact (W_congr _ he).trans (W_add _ (ha.W v) (hb.W v))

include ha hb in
theorem mixed_sub : mixed v (a-b) x = mixed v a x - mixed v b x := by
  have he : W v (a-b) =ᶠ[𝓝 x] W v a - W v b :=
    (ha.near.and hb.near).mono fun _ hh => W_sub v hh.1 hh.2
  exact (W_congr _ he).trans (W_sub _ (ha.W v) (hb.W v))

include ha hb in
theorem mixed_mul : mixed v (a*b) x =
    mixed v a x * b x + W v a x * W (bar v) b x + W (bar v) a x * W v b x + a x * mixed v b x := by
  have he : W v (a*b) =ᶠ[𝓝 x] W v a*b + a*W v b :=
    (ha.near.and hb.near).mono fun _ hh => W_mul v hh.1 hh.2
  simp only [mixed,W_congr _ he,W_add _ ((ha.W v).mul hb) (ha.mul (hb.W v)),W_mul _ (ha.W v) hb,
    W_mul _ ha (hb.W v),add_assoc]

include h in
theorem Centered.mixed_zero : mixed v μ x = 0 ∧ mixed v (star μ) x = 0 := by
  have ht : W v (star μ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.smooth.near,h.holo] with y hy hz
    rw [W_conj v hy,hz,star_zero]
  simp only [mixed,W_comm (bar v) v h.smooth,W_congr _ h.holo,W_congr _ ht,W_const,and_self]

include h ha hb hc in
theorem W_deformed : W v (deformed μ a b c) x = W v a x - W v μ x * b x := by
  have hm := h.smooth
  have hn := hm.conj
  have hd := ha.add (h.smooth_deformed ha hb hc)
  have hs := ha.sub (hm.mul hb)
  rw [W_congr _ h.expansion,W_add _ (hs.sub (hn.mul hc)) ((hm.mul hn).mul hd),
    W_sub _ hs (hn.mul hc),W_sub _ ha (hm.mul hb),W_mul _ hm hb,W_mul _ hn hc,
    W_mul _ (hm.mul hn) hd,W_mul _ hm hn,W_conj v hm]
  simp [h.zero,h.holo.eq_of_nhds]

include h ha hb hc in
theorem mixed_deformed : mixed v (deformed μ a b c) x = mixed v a x -
    W v μ x * W (bar v) b x - star (W v μ x) * W v c x + 2 * W v μ x * star (W v μ x) * a x := by
  have hm := h.smooth
  have hn := hm.conj
  have hd := ha.add (h.smooth_deformed ha hb hc)
  have hs := ha.sub (hm.mul hb)
  rw [mixed_congr h.expansion,mixed_add (hs.sub (hn.mul hc)) ((hm.mul hn).mul hd),
    mixed_sub hs (hn.mul hc),mixed_sub ha (hm.mul hb),mixed_mul hm hb,mixed_mul hn hc,
    mixed_mul (hm.mul hn) hd,mixed_mul hm hn,W_mul _ hm hn,W_mul _ hm hn]
  simp only [W_conj _ hm,bar_bar,h.mixed_zero.1,h.mixed_zero.2,Pi.mul_apply,Pi.star_apply,Pi.add_apply,
    h.deformed_eq,h.zero,h.holo.eq_of_nhds,star_zero,zero_mul,mul_zero,add_zero,zero_add]
  ring

end
end ZilberPink.Energy.Dirichlet
