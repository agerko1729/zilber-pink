import ZilberPink.StripOperatorActual

/-!
# Dividing the uniform estimate by the determinant lower bound
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)}
  {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H F : Vec k × Vec d → Mat r}
  (h : Pencils w a Q H (fun i => NormedSpace.exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
  (D : FaceSystem N) (hτ : ∀ i, a (τ i) = w-a i)
  {e : ℤ → Tower.Index k → ℤ} {T : List (Tower.Index k)}
open Tower

def Entry (f : Vec k → Vec d → ℝ) (j : Index k → ℤ) (T : List (Index k)) (R : ℝ) : Prop :=
  ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z y, down z = x.1 →
    admissible y B T → InStrip z y T R → f z x.2 ≤ C * factor y j T

include h hn hF hτ

theorem entry (hg : Upper a τ N F e) {R : ℝ} (hR : 0 ≤ R) (ht : T.Pairwise (· ⊆ ·))
    (he : ∀ I ∈ T ++ [Finset.univ], I.Nonempty)
    (hl : Lower T R (fun z x => denominator a τ (action N z * F x)) (total a e))
    (q : Bool) (v : Vec r) (j : Index k → ℤ)
    (hj : ∀ I ∈ T ++ [Finset.univ], if q then v ∈ (D.chains I).level (j I) else j I = 0)
    (i : Fin r) :
    Entry (fun z u => ‖(test w a q (H (z,u)) N z).mulVec v i‖) j T R := by
  obtain ⟨B,C,ε,hB,hC,hε,hc⟩ := scalar_bound h hn hF D hτ hg hR q v j hj i
  obtain ⟨K,L,hK,hL,hh⟩ := hl
  refine ⟨max B K,C*L,hB.trans_le (le_max_left ..),mul_pos hC hL,?_⟩
  have hu : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ‖x.2‖ ≤ ε :=
    (continuousAt_snd.norm.eventually (gt_mem_nhds (by simpa using hε))).mono fun _ hx => hx.le
  filter_upwards [hu,hh,actual h hF hτ] with x hu hlow ha
  intro z y hz hy hs
  have hy' := admissible_mono hy (hB.le.trans (le_max_left ..))
  have hh : ∀ I, I = Finset.univ ∨ I ∈ T → I ∈ T ++ [Finset.univ] := by simp [or_comm]
  have hp := hc T ht (Or.inr fun I hi => he I (hh I hi)) hh y
    (admissible_mono hy (le_max_left ..)) z hs x.2 hu
  have hd := hlow z y hz (admissible_mono hy (le_max_right ..)) hs
  obtain ⟨hn',he'⟩ := ha z hz fun i => by rw [hs.heights]; exact zero_lt_one.trans_le (height_ge hy' i)
  rw [he',norm_mul,factor_product hy'] at hp
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn')
  refine hp.trans ?_
  calc
    _ ≤ C * ((L * ‖denominator a τ (action N z * F x)‖) * factor y j T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (factor_pos _ hy' zero_lt_one).le) hC.le
    _ = _ := by ring
end
end ZilberPink.Coordinates.JointCusp.StripOperator
