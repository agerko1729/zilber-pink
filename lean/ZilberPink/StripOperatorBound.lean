import ZilberPink.StripOperatorFamily

/-!
# Simultaneous bounds for the grading and all weighted Weil columns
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
open Tower Module
variable {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Index k → ℤ} {R : ℝ}

def Operators (w : ℤ) (a : Fin r → ℤ) (H : Vec k × Vec d → Mat r) (N : Fin k → Mat r)
    (T : List (Index k)) (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Index k → ℤ) (R : ℝ) :=
  ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z y, down z = x.1 →
    admissible y B T → InStrip z y T R → ‖grade w a (H (z,x.2)) - generator N z‖ ≤ C ∧
      ∀ j, ‖(torusOperator w a (H (z,x.2)) Complex.I).mulVec (b j)‖ ≤ C * factor y (m j) T

include h hn hF hτ

theorem operators (hg : Upper a τ N F e) (hR : 0 ≤ R) (ht : T.Pairwise (· ⊆ ·))
    (he : ∀ I ∈ T ++ [Finset.univ], I.Nonempty) (hb : D.Adapted (T ++ [Finset.univ]) b m)
    (hl : Lower T R (fun z x => denominator a τ (action N z * F x)) (total a e)) :
    Operators w a H N T b m R := by
  let V (q : Bool) (j : Fin r) := if q then b j else Pi.single j 1
  let J (q : Bool) (j : Fin r) := if q then m j else fun _ => 0
  let f := fun (s : Bool × Fin r × Fin r) z u => ‖(test w a s.1 (H (z,u)) N z).mulVec (V s.1 s.2.1) s.2.2‖
  have hf (t : Bool × Fin r × Fin r) : Entry (f t) (J t.1 t.2.1) T R := by
    obtain ⟨q,j,i⟩ := t
    refine entry h hn hF D hτ hg hR ht he hl q (V q j) (J q j) ?_ i
    intro I hI
    cases q
    · rfl
    exact (hb I hI).column j
  obtain ⟨B,C,hB,hC,hh⟩ := entry_family hf
  refine ⟨B,C,hB,hC,hh.mono fun x hx z y hz hy hs => ?_⟩
  have hg' := hx z y hz hy hs
  constructor
  · refine (pi_norm_le_iff_of_nonneg hC.le).mpr fun i => (pi_norm_le_iff_of_nonneg hC.le).mpr fun j => ?_
    simpa only [f,V,J,test_grade,Bool.false_eq_true,if_false,mulVec_single_one,col_apply,zero_factor,mul_one]
      using hg' (false,j,i)
  intro j
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (factor_pos _ hy (zero_lt_one.trans hB)).le)).mpr fun i => ?_
  simpa only [f,V,J,test_weil,if_true] using hg' (true,j,i)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
