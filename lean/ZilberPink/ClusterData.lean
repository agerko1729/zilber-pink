import ZilberPink.ClusterBands
import ZilberPink.KummerStrict

/-!
# Coprime approximations with a saving in degree and logarithmic size
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

def Data (m : ℕ) (t : ℂ) (r A : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ Majorant (m+2) t A ∧ (2:ℝ)^(m+2) ≤ A ∧
    ∃ f g : Polynomial ℤ, IsCoprime (realPoly f) (realPoly g) ∧ g.natDegree ≠ 0 ∧
      f.natDegree + g.natDegree ≤ m ∧ Near m A t r (poly f) ∧ Near m A t r (poly g)

theorem data_at_depth {m : ℕ} {t : ℂ} {D : ℝ} (hD : ((m:ℝ)+3)*(8+‖t‖) ≤ D)
    {B L : ℝ} (hB : 0 ≤ B) (hm : 2*B ≤ m) (hL : 10*D ≤ L)
    (ht : Real.exp (-D) ≤ ‖t‖)
    (h : ∀ s : ℂ, dist t s ≤ Real.exp (-(4*L)) → ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧
      f.natDegree ≠ 0 ∧ size f ≤ B ∧ (poly f).eval z = 0 ∧ ‖s-z‖ < Real.exp (-(8*L))) :
    Data m t (Real.exp (-L)) (Real.exp D) := by
  have hv := degree_le_D hD
  have hd : 0 < D := by linarith
  let δ := Real.exp (-(4*L))
  have hδ : (2*B+1)*Real.exp (-(8*L)) ≤ δ := calc
    _ ≤ Real.exp (4*L) * Real.exp (-(8*L)) := by gcongr; linarith [Real.add_one_le_exp (4*L)]
    _ = _ := by rw [← Real.exp_add]; unfold δ; congr 1; ring
  obtain ⟨f,g,hf,hg,hc⟩ := exists_coprime_pair t (Real.exp_pos _) hB hδ h
  have hd' : f.natDegree + g.natDegree ≤ m := by
    have he : (f.natDegree:ℝ)+g.natDegree ≤ m := by
      linarith [degree_le_size hf.1.ne_zero,degree_le_size hg.1.ne_zero,hf.2.2.1,hg.2.2.1]
    exact_mod_cast he
  have hb (f : Polynomial ℤ) (hf : GoodFactor t δ B f) : Bounds (Real.exp D) 1 (poly f) := by
    intro i
    rw [pow_one]
    exact (coeff_le_exp hf.1.ne_zero i).trans (Real.exp_le_exp.mpr (by linarith [hf.2.2.1]))
  have hdisk : δ ≤ Real.exp (-L)/8 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    calc
      _ ≤ δ*Real.exp (3*L) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (3*L)]
      _ = _ := by unfold δ; rw [← Real.exp_add]; congr 1; ring
  have near (f : Polynomial ℤ) (hf : GoodFactor t δ B f) (hm : f.natDegree ≤ m) :
      Near m (Real.exp D) t (Real.exp (-L)) (poly f) := by
    obtain ⟨z,hz,hz'⟩ := hf.2.2.2
    exact ⟨by rw [degree_poly]; omega,hb f hf,z,hz,by rw [norm_sub_rev]; exact hz'.trans hdisk⟩
  have h₂ : (2:ℝ)^(m+2) ≤ Real.exp D := calc
    _ ≤ (Real.exp 1)^(m+2) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; push_cast; linarith
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith),exists_majorant hD ht,h₂,f,g,hc,hg.2.1,hd',
    near f hf (by omega),near g hg (by omega)⟩

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_data (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ e : ℝ, 0 < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (m : ℕ) (D : ℝ),
      0 < D ∧ (m+2:ℕ) + 17*D ≤ fineScale u e a ∧ Data m (x a 0) (fineRadius u κ a) (Real.exp D) := by
  obtain ⟨b,hb,hb',h⟩ := exists_deeper hu hm hi hk
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  obtain ⟨e,he,he'⟩ := exists_between hc'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  have hκ := tendsto_fineScale hu.2 (hu.1.trans_lt hk)
  refine ⟨e,hb.trans (hc.trans he),he',?_⟩
  filter_upwards [h,hx,hv.eventually (eventually_ge_atTop 1),hv.eventually (scale_loss (13*(8+C)) hc),
    hv.eventually (scale_loss 10 hc'),hv.eventually (scale_loss 18 he),
    (Real.tendsto_log_atTop.comp hκ).eventually (eventually_ge_atTop 1)] with a h hx hu hb' hd he' hk'
  let B := fineScale u b a
  let D := fineScale u c a
  let k := fineScale u κ a
  have hB : 1 ≤ B := Real.one_le_rpow hu hb.le
  have hBD : B ≤ D := Real.rpow_le_rpow_of_exponent_le hu hc.le
  have hk₀ : 0 ≤ k := Real.rpow_nonneg (zero_le_one.trans hu) _
  have hL : 10*D ≤ fineDepth u κ a := hd.trans (le_mul_of_one_le_right hk₀ hk')
  let m := ⌈2*B⌉₊
  have hm : 2*B ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 10*B := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*B by positivity)
    unfold m
    linarith
  have hm'' : ((m:ℝ)+3)*(8+‖x a 0‖) ≤ D := calc
    _ ≤ (13*B)*(8+C) := by
      refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
      linarith
    _ ≤ D := by rw [mul_right_comm]; exact hb'
  have ht := (Real.exp_le_exp.mpr (neg_le_neg hBD)).trans h.1
  refine ⟨m,D,by linarith,?_,?_⟩
  · change 18*D ≤ fineScale u e a at he'
    push_cast
    linarith [degree_le_D hm'']
  simpa only [fineDepth,fineRadius,neg_mul] using data_at_depth hm'' (zero_le_one.trans hB) hm hL ht h.2

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
