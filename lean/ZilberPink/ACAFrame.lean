import ZilberPink.ACAForm
import ZilberPink.ABSFiltered
import ZilberPink.RealLieArc

/-!
# Logarithmic frames and tensor equations

Clearing the determinant gives polynomial equations in the
auxiliary parameter, including for nilpotent exponential twists.
-/

namespace ZilberPink.Coordinates.LogPolynomial

open Filter NormedSpace Tensor
open scoped Matrix.Norms.Frobenius Topology

variable {m k r : ℕ} {F H : ℂ → ℂ → Mat r}

def Frame (F : ℂ → ℂ → Mat r) : Prop := ∀ i j, Form (fun t z => F t z i j)

theorem Frame.analytic {A : ℂ → Mat r} (h : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) :
    Frame (fun t _ => A t) := fun i j => Form.of_analytic (h i j)

theorem Frame.mul (hF : Frame F) (hH : Frame H) : Frame (fun t z => F t z * H t z) :=
  fun i j => Form.sum Finset.univ fun l => (hF i l).mul (hH l j)

theorem Frame.exp_nilpotent {N : Mat r} (h : IsNilpotent N) : Frame (fun _ z : ℂ => exp (z • N)) := by
  obtain ⟨n,hn⟩ := h
  have he (z : ℂ) : exp (z • N) = ∑ t ∈ Finset.range n, (t.factorial : ℂ)⁻¹ • (z ^ t • N ^ t) := by
    rw [exp_eq_tsum ℂ]
    simp only [smul_pow]
    apply tsum_eq_sum
    intro t ht
    rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr ht)) hn,smul_zero,smul_zero]
  intro i j
  simp_rw [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Form.sum _ fun t => (Form.const _).mul ((Form.arg.pow t).mul (Form.const _))

theorem Frame.adjugate (hF : Frame F) : Frame (fun t z => (F t z).adjugate) := by
  intro i j
  simp_rw [Matrix.adjugate_apply,Matrix.det_apply']
  refine Form.sum _ fun σ => (Form.const _).mul (Form.prod _ fun p => ?_)
  simp_rw [Matrix.updateRow_apply]
  split
  · exact Form.const _
  · exact hF _ _

theorem Frame.rho (hF : Frame F) (s t : Word r m k) : Form (fun u z => Tensor.rho m k (F u z) s t) := by
  have hp (i j : Option (Fin r)) : Form (fun u z => pad (F u z) i j) := by
    cases i <;> cases j
    · exact Form.const _
    · exact Form.const _
    · exact Form.const _
    · exact hF _ _
  unfold Tensor.rho Plucker.power
  refine Form.prod _ fun i => ?_
  unfold Stack.block
  split
  · exact Form.prod _ fun j => hp _ _
  · exact Form.const _

theorem Frame.eventually_filtered {α : Type*} {l : Filter α} {t L : α → ℂ}
    (hF : Frame F) (h : Growth l t L) {w : ℤ} {a : Fin r → ℤ} {v : Word r m k → ℂ}
    (hv : ∃ᶠ x in l, ∀ s, weight w a s < 0 → (Tensor.rho m k (F (t x) (L x)).adjugate).mulVec v s = 0) :
    ∀ᶠ u in 𝓝 0, ∀ z s, weight w a s < 0 → (Tensor.rho m k (F u z).adjugate).mulVec v s = 0 := by
  have hs (s : Word r m k) : ∀ᶠ u in 𝓝 0, ∀ z, weight w a s < 0 →
      (Tensor.rho m k (F u z).adjugate).mulVec v s = 0 := by
    by_cases hw : weight w a s < 0
    · have hf : Form (fun u z => (Tensor.rho m k (F u z).adjugate).mulVec v s) :=
        Form.sum _ fun j => (hF.adjugate.rho s j).mul (Form.const (v j))
      exact (hf.eventually_zero h (hv.mono fun _ hx => hx s hw)).mono fun _ hu z _ => hu z
    · exact Eventually.of_forall fun _ _ h => (hw h).elim
  exact (eventually_all.mpr hs).mono fun _ hu z s => hu s z

end ZilberPink.Coordinates.LogPolynomial
