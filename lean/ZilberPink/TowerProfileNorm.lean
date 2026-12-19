import ZilberPink.TowerProfileSort
import ZilberPink.TowerGrowthNorm

/-! # A uniform comparison for every point above a fixed height -/

namespace ZilberPink.Coordinates.JointCusp

open Module NormedSpace WeightDescent Tower DiskMetric

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

theorem Tower.normSq_nonneg {T : List (Tower.Index k)} (b : Basis (Fin r) ℂ (Vec r))
    (m : Fin r → Tower.Index k → ℤ) {y : Tower.Index k → ℝ} {B : ℝ}
    (hy : admissible y B T) (hB : 0 < B) (v : Vec r) : 0 ≤ normSq b m y T v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (factor_pos _ hy hB).le (by positivity)

theorem Pencils.strip_norm (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hk : 0 < k) :
    ∃ (D : FaceSystem N) (b : Tower.Order k → Basis (Fin r) ℂ (Vec r))
      (m : Tower.Order k → Fin r → Tower.Index k → ℤ),
      (∀ T, D.Adapted (T.val.val++[Finset.univ]) (b T) (m T)) ∧
      (∀ T i, Integral (b T i)) ∧ ∀ R : ℝ, ∃ B C : ℝ, 1 < B ∧ 0 < C ∧
      ∀ z : Vec k, (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) →
        let y := minimum (fun i => (z i).im)
        ∃ T : Tower.Order k, admissible y B T.val.val ∧ InStrip z y T.val.val R ∧
          ∀ u, ‖u‖ ≤ 1/2 → ∀ v, normSq (b T) (m T) y T.val.val v ≤ C * sq w a Q (H (z,u)) v ∧
            sq w a Q (H (z,u)) v ≤ C * normSq (b T) (m T) y T.val.val v := by
  obtain ⟨D⟩ := h.exists_faceSystem hn hk
  choose b m hb hi using fun T : Tower.Order k => D.exists_integral_adapted hn (pairwise T.property)
  refine ⟨D,b,m,hb,hi,fun R => ?_⟩
  choose B C hB hC he using fun T : Tower.Order k => h.tower_norm hn T.property (hb T) (fun i => (hi T i).real) R
  obtain ⟨L,hL⟩ := (Set.finite_range B).bddAbove
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max L 2,max M 1,lt_of_lt_of_le (by norm_num) (le_max_right ..),by positivity,fun z hz hr => ?_⟩
  let y := minimum (fun i => (z i).im)
  obtain ⟨T,ht,hh⟩ := exists_order (fun i => (z i).im)
  have hl : max L 2 ≤ y Finset.univ := by
    rw [show y _ = minimum _ _ from rfl,minimum,dif_pos ⟨⟨0,hk⟩,Finset.mem_univ _⟩]
    exact Finset.le_inf' _ _ fun i _ => hz i
  have hy := admissible_mono ht hl
  have hs : InStrip z y T.val.val R := ⟨fun i => (congrFun hh i).symm,hr⟩
  refine ⟨T,hy,hs,fun u hu v => ?_⟩
  have hm : C T ≤ max M 1 := (hM (Set.mem_range_self _)).trans (le_max_left ..)
  obtain ⟨h₁,h₂⟩ := he T y (admissible_mono hy ((hL (Set.mem_range_self _)).trans (le_max_left ..))) z hs u hu v
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hm (DiskMetric.sq_nonneg (h.marked _ (hs.inside hy (by positivity) hu)).1 v)),
    h₂.trans (mul_le_mul_of_nonneg_right hm (normSq_nonneg _ _ hy (by positivity) v))⟩

end ZilberPink.Coordinates.JointCusp
