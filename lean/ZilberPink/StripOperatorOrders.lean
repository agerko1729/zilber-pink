import ZilberPink.StripOperatorConclusion

/-!
# The two operator estimates hold uniformly for finitely many ordered profiles
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame StripOperator Tower Module
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)}
  {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H F : Vec k × Vec d → Mat r}
  (h : Pencils w a Q H (fun i => NormedSpace.exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
  {D : FaceSystem N} (hτ : ∀ i, a (τ i) = w-a i)
  {e : ℤ → Tower.Index k → ℤ} {T : List (Tower.Index k)}

variable {ι : Type*} [Finite ι] {t : ι → List (Index k)}
    {b : ι → Basis (Fin r) ℂ (Vec r)} {m : ι → Fin r → Index k → ℤ} {R : ℝ}
include h hn hF

theorem uniform_operators (ht : ∀ i, (t i).Pairwise (· ⊆ ·))
    (hb : ∀ i, D.Adapted (t i ++ [Finset.univ]) (b i) (m i))
    (hr : ∀ i j, star (b i j) = b i j) (he : ∀ i I, I ∈ t i ++ [Finset.univ] → I.Nonempty) (hR : 0 ≤ R) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ i z y, down z = x.1 →
      admissible y B (t i) → InStrip z y (t i) R → ‖grade w a (H (z,x.2)) - generator N z‖ ≤ C ∧
      ∀ j, ‖(torusOperator w a (H (z,x.2)) Complex.I).mulVec (b i j)‖ ≤ C * factor y (m i j) (t i) := by
  choose B C hB hC hh using fun i => h.strip_operators hn hF (ht i) (hb i) (hr i) (he i) hR
  obtain ⟨L,hL⟩ := (finite_range B).bddAbove
  obtain ⟨M,hM⟩ := (finite_range C).bddAbove
  refine ⟨max L 2,max M 1,lt_of_lt_of_le (by norm_num) (le_max_right ..),one_pos.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_all.mpr hh] with x hx
  intro i z y hz hy hs
  have ha := admissible_mono hy ((hL (mem_range_self i)).trans (le_max_left ..))
  obtain ⟨h₁,h₂⟩ := hx i z y hz ha hs
  have hm : C i ≤ max M 1 := (hM (mem_range_self i)).trans (le_max_left ..)
  exact ⟨h₁.trans hm,fun j => (h₂ j).trans (mul_le_mul_of_nonneg_right hm (factor_pos _ ha (zero_lt_one.trans (hB i))).le)⟩
end
end ZilberPink.Coordinates.JointCusp.Pencils
