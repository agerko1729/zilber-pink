import ZilberPink.StripOperatorBound
import ZilberPink.StepFrameSymmetry
import ZilberPink.CornerStepLower
import ZilberPink.CornerStepUpper

/-!
# Upper and lower determinant estimates give the two unconditional strip bounds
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

variable {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Index k → ℤ} {R : ℝ}

include h hn hF

theorem strip_operators (ht : T.Pairwise (· ⊆ ·)) (hb : D.Adapted (T ++ [Finset.univ]) b m)
    (hr : ∀ i, star (b i) = b i) (he : ∀ I ∈ T ++ [Finset.univ], I.Nonempty) (hR : 0 ≤ R) :
    Operators w a H N T b m R := by
  obtain ⟨τ,hτ⟩ := complementary a (h.marked _ (base k d).property).1
  let e := fun p => Corner.degree D w a p (F 0)
  have hg : Upper a τ N F e := h.corner_upper hn hF D hτ
  refine operators h hn hF D hτ hg hR ht he hb ?_
  apply Lower.prod (levels a)
  intro p _
  obtain ⟨B,C,hB,hC,hh⟩ := h.corner_lower hn hF hτ ht hb hr R p
  refine ⟨B,C,hB,hC,hh.mono fun x hx z y hz hy hs => ?_⟩
  rw [norm_pow]
  exact hx _ _ hz hy hs
end
end ZilberPink.Coordinates.JointCusp.Pencils
