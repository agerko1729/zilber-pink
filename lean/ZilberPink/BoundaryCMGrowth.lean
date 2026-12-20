import ZilberPink.RealCMUnboundedSamples

/-!
# Subpower growth compared with the principal modulus of largest index
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

variable {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {f g : ℕ → ℂ}

def Small (m : ℕ → ℕ) (f : ℕ → ℂ) : Prop := ∀ d : ℕ, ∀ᶠ n in atTop, ‖f n‖^d ≤ ‖modulus (m n)‖

theorem large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < ‖modulus n‖ := by
  simpa only [pow_zero,mul_one] using Delta.principal_large 768 a 0

include hm in
theorem Small.bounded {a : ℝ} (h : ∀ n, ‖f n‖ ≤ a) : Small m f := by
  intro d
  filter_upwards [hm.eventually (large (a^d))] with n hn
  exact (pow_le_pow_left₀ (norm_nonneg _) (h n) d).trans hn.le

include hm in
theorem Small.const (z : ℂ) : Small m (fun _ => z) := Small.bounded hm (fun _ => le_rfl)

theorem Small.mul (h : Small m f) (hg : Small m g) : Small m (fun n => f n * g n) := by
  intro d
  filter_upwards [h (d+d),hg (d+d)] with n ha hb
  rw [norm_mul,mul_pow]
  rw [pow_add] at ha hb
  rcases le_total (‖f n‖^d) (‖g n‖^d) with ht|ht
  · exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans hb
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans ha

include hm in
theorem Small.add (h : Small m f) (hg : Small m g) : Small m (fun n => f n + g n) := by
  intro d
  filter_upwards [((Small.const hm (2:ℂ)).mul h) d,((Small.const hm (2:ℂ)).mul hg) d] with n ha hb
  simp only [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ha hb
  have hs := norm_add_le (f n) (g n)
  rcases le_total ‖f n‖ ‖g n‖ with ht|ht
  · exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) d).trans hb
  exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) d).trans ha

theorem Small.pow (h : Small m f) (e : ℕ) : Small m (fun n => f n ^ e) := by
  intro d
  simpa only [norm_pow,←pow_mul] using h (e*d)

include hm in
theorem Small.prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ i ∈ s, Small m (f i)) :
    Small m (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Small.const hm 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

include hm in
theorem not_small : ¬ Small m (modulus ∘ m) := by
  intro h
  obtain ⟨n,hn,hb⟩ := ((h 2).and (hm.eventually (large 1))).exists
  change ‖modulus (m n)‖^2 ≤ _ at hn
  nlinarith

end
end ZilberPink.Legendre.RealCM.Boundary
