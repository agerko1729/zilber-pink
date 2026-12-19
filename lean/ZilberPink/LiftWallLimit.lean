import ZilberPink.LiftWallCover

/-!
# A horizontal limit on the wall from the first logarithmic coordinate
-/

namespace ZilberPink.Coordinates

open Set Function Filter ComplexGerms WeightEstimate PuncturedLine HorizontalExtension
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

namespace JointCusp

open HodgeMinors HalfplaneProduct
variable {H : Vec (d+1) × Vec 0 → Mat r} {T : Fin (d+1) → Mat r}

namespace Wall

def sample (H : Vec (d+1) × Vec 0 → Mat r) (z : Vec d) (y : ℝ) := H (Fin.cons ((y:ℂ)*Complex.I) z,0)

def radial (y : ℝ) := Complex.exp (turn*((y:ℂ)*Complex.I))

theorem radial_zero : Tendsto radial atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hm := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi)))
  simpa [comp_def,radial,Complex.norm_exp,turn,Complex.mul_re,Complex.mul_im] using hm

end Wall

open Wall

theorem Pencils.exists_wall_splitting (h : Pencils w a Q H T) (h₀ : T 0 = 1) :
    ∃ B : Vec d → Mat r, ∀ z ∈ upper d, MarkedSource w a Q B z ∧
      Tendsto (fun y => parts a (sample H z y)) atTop (𝓝 (parts a (B z))) := by
  obtain ⟨G,hG,ha⟩ := exists_wall_extension open_domain 0 (fun _ hx hn => h.marked_head h₀ hx hn)
  let u : Vec d → Vec (d+1) := fun z => Fin.cons 0 z
  have hu (z) : AnalyticAt ℂ u z := analytic_cons analyticAt_const analyticAt_id
  refine ⟨G ∘ u,fun z hz => ?_⟩
  have hh := ha (u z) ⟨by simp [u],hz⟩
  refine ⟨hh.1.comp (hu z),?_⟩
  let v : ℂ → Vec (d+1) := fun t => Fin.cons t z
  have hv : AnalyticAt ℂ v 0 := analytic_cons analyticAt_id analyticAt_const
  have he : ∀ᶠ y in (atTop : Filter ℝ), G (v (radial y)) = sample H z y := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have hn : radial y ≠ 0 := Complex.exp_ne_zero _
    rw [hG _ hn]
    exact (h.agree_head h₀ hz (s := (y:ℂ)*Complex.I) (by simpa using hy) (exp_turn_logCoord hn).symm).symm
  have ht : Tendsto (v ∘ radial) atTop (𝓝 (u z)) := hv.continuousAt.tendsto.comp radial_zero
  exact (hh.2.tendsto.comp ht).congr' (he.mono fun _ h => congrArg (parts a) h)

theorem Pencils.shift_sample (h : Pencils w a Q H T) {z : Vec d} (hz : z ∈ upper d)
    (i : Fin d) {y : ℝ} (hy : 0 < y) :
    sample H (z + Pi.single i 1) y = T i.succ * sample H z y := by
  unfold sample
  rw [cons_shift_tail,h.shift _ (cons_upper hz (s := (y:ℂ)*Complex.I) (by simpa using hy)) i.succ]

theorem Pencils.polarized_sample (h : Pencils w a Q H T) {z : Vec d} (hz : z ∈ upper d)
    {y : ℝ} (hy : 0 < y) : Polarized w a Q (sample H z y) :=
  (h.marked _ (cons_upper hz (s := (y:ℂ)*Complex.I) (by simpa using hy))).1

end JointCusp
end
end ZilberPink.Coordinates
