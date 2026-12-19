import ZilberPink.TowerGrowthUpper
import ZilberPink.TowerGrowthFrame

/-!
# Two-sided Hodge norm estimates in an integral adapted basis

The heights may approach infinity at arbitrarily different rates.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix NormedSpace Module WeightEstimate DiskMetric Tower

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    {D : FaceSystem N} {T : List (Tower.Index k)}
    {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Tower.Index k → ℤ}

include h hn

theorem tower_norm (ht : T.Pairwise (· ⊆ ·)) (hb : D.Adapted (T++[Finset.univ]) b m)
    (hr : ∀ i, star (b i) = b i) (R : ℝ) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ y, admissible y B T → ∀ z, InStrip z y T R →
      ∀ u, ‖u‖ ≤ 1/2 → ∀ v, normSq b m y T v ≤ C * sq w a Q (H (z,u)) v ∧
        sq w a Q (H (z,u)) v ≤ C * normSq b m y T v := by
  obtain ⟨L,P,hL,hP,hp⟩ := h.control_finite T R b m fun i =>
    h.tower_upper hn D ht _ R ((D.mem_intersection ..).mpr fun I hI => (hb I hI).column i)
  choose f hf hg he using h.tower_dual hn hb hr
  obtain ⟨M,Q',hM,hQ,hq⟩ := h.control_finite T R f (fun i => -m i) fun i => h.tower_upper hn D ht _ R (hf i)
  let C := max (r*Q') (2^r*P)+1
  refine ⟨max L M,C,hL.trans_le (le_max_left ..),by dsimp [C];positivity,fun y hy z hz u hu v => ?_⟩
  have hB := (h.marked _ (hz.inside hy (by positivity) hu)).1
  have hi (i) := factor_pos (m i) hy (by positivity)
  have hq' (i) : factor y (m i) T * ‖b.coord i v‖^2 ≤ Q' * sq w a Q (H (z,u)) v := by
    have ha := hq i y (admissible_mono hy (le_max_right ..)) z hz u hu
    rw [factor_neg] at ha
    have hh := (pairing_bound hB v (hg i)).trans (mul_le_mul_of_nonneg_left ha (DiskMetric.sq_nonneg hB _))
    rw [he] at hh
    rw [mul_comm]
    exact (le_div_iff₀ (hi i)).mp (hh.trans_eq (by rw [div_eq_mul_inv];ring))
  constructor
  · calc
      normSq b m y T v ≤ ∑ _ : Fin r, Q' * sq w a Q (H (z,u)) v := Finset.sum_le_sum fun i _ => hq' i
      _ = r * Q' * sq w a Q (H (z,u)) v := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_add_of_nonneg_right zero_le_one))
        (DiskMetric.sq_nonneg hB _)
  have ha := sq_finite_sum hB (fun i => b.repr v i • b i) Finset.univ
  rw [b.sum_repr,Finset.card_fin] at ha
  calc
    sq w a Q (H (z,u)) v ≤ 2^r * ∑ i, sq w a Q (H (z,u)) (b.repr v i • b i) := ha
    _ ≤ 2^r * P * normSq b m y T v := by
      rw [mul_assoc,normSq,Finset.mul_sum _ _ P]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [sq_smul,Basis.coord_apply]
      exact (mul_le_mul_of_nonneg_left (hp i y (admissible_mono hy (le_max_left ..)) z hz u hu) (by positivity)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_add_of_nonneg_right zero_le_one))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hi i).le (by positivity))

theorem exists_tower_norm (hk : 0 < k) (ht : T.Pairwise (· ⊆ ·)) :
    ∃ (D : FaceSystem N) (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Tower.Index k → ℤ),
      D.Adapted (T++[Finset.univ]) b m ∧ (∀ i, WeightDescent.Integral (b i)) ∧
      ∀ R, ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ y, admissible y B T → ∀ z, InStrip z y T R →
        ∀ u, ‖u‖ ≤ 1/2 → ∀ v, normSq b m y T v ≤ C * sq w a Q (H (z,u)) v ∧
          sq w a Q (H (z,u)) v ≤ C * normSq b m y T v := by
  obtain ⟨D⟩ := h.exists_faceSystem hn hk
  obtain ⟨b,m,hb,hi⟩ := D.exists_integral_adapted hn (pairwise ht)
  exact ⟨D,b,m,hb,hi,h.tower_norm hn ht hb fun i => (hi i).real⟩

end ZilberPink.Coordinates.JointCusp.Pencils
