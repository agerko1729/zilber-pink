import ZilberPink.RiemannCoverDual

/-!
# Absorbing a bounded perturbation in a weighted derivative estimate
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

variable {ι E V : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

def lifts (q : E →ₗ[ℂ] V) : (ι → E) →ₗ[ℂ] (ι → V) where
  toFun f i := q (f i)
  map_add' f g := funext fun i => q.map_add (f i) (g i)
  map_smul' c f := funext fun i => q.map_smul c (f i)

theorem absorb (q : ℕ → E →ₗ[ℂ] V) (L : E →ₗ[ℂ] E) (D : (ι → E) →ₗ[ℂ] (ι → E))
    (h : ∀ (n : ℕ) x, (n:ℝ)*‖q n x‖^2 ≤ ‖q (n+1) (L x)‖^2)
    {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ n f i, ‖q (n+1) (L (f i) - D f i)‖ ≤ c*‖lifts (q n) f‖) :
    ∃ n, ∀ f, ‖lifts (q n) f‖ ≤ ‖lifts (q (n+1)) (D f)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((c+1)^2)
  refine ⟨n,fun f => ?_⟩
  have hs (i) : (c+1)*‖q n (f i)‖ ≤ ‖q (n+1) (L (f i))‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)).trans (h n _)

  let b := ‖lifts (q (n+1)) (D f)‖ + c*‖lifts (q n) f‖
  have hb (i) : ‖q (n+1) (L (f i))‖ ≤ b := calc
    _ = ‖q (n+1) (D f i) + q (n+1) (L (f i) - D f i)‖ := by rw [map_sub,add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm (lifts (q (n+1)) (D f)) i) (ht n f i))
  have hd : 0 < c+1 := by positivity
  have ha : ‖lifts (q n) f‖ ≤ b/(c+1) := by
    refine (pi_norm_le_iff_of_nonneg (by unfold b; positivity)).mpr fun i => ?_
    exact (le_div_iff₀ hd).mpr ((mul_comm _ _).le.trans ((hs i).trans (hb i)))
  have he := (le_div_iff₀ hd).mp ha
  dsimp only [b] at he
  linarith only [he]

end CauchySystem
end
end ZilberPink.RiemannCover
