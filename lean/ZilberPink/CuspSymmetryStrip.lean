import ZilberPink.UniformClassStrip
import ZilberPink.CuspSymmetryBound

/-!
# A joint bound for the grading error and all integral isometries on a strip
-/
namespace ZilberPink.Coordinates.JointCusp

open Matrix Module WeightDescent DiskMetric NormedSpace Filter Tower
open scoped Topology Matrix.Norms.Elementwise
variable {r k d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

private theorem admissible_top {y : Index k → ℝ} {B : ℝ} {T : List (Index k)}
    (h : admissible y B T) : admissible y (y Finset.univ) T := by
  induction T with
  | nil => exact le_rfl
  | cons I T ih => exact ⟨h.1,ih h.2⟩

theorem Pencils.bound_isometries (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (B E L : ℝ), ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 →
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) →
      Polarized w a Q (H (z,x.2)) ∧ ‖grade w a (H (z,x.2)) - generator N z‖ ≤ E ∧
        ∀ e ∈ integralFlagTransports a Q Q (H (z,x.2)) (H (z,x.2)), ‖e.l‖ ≤ L := by
  obtain ⟨D,b,m,hb,hi,hc⟩ := h.strip_norm hn hk
  obtain ⟨B,C,hB,hC,hc⟩ := hc R
  let J := {T : Tower.Order k // ∀ I ∈ T.val.val ++ [Finset.univ], I.Nonempty}
  obtain ⟨A,E,hA,hE,he⟩ := h.uniform_operators hn hF (fun i : J => i.val.property)
    (fun i => hb i.val) (fun i j => (hi i.val j).real) (fun i => i.property) hR
  choose M hM using fun T : Tower.Order k => CuspSymmetry.bound w a Q (hi T) hE.le hC.le
  obtain ⟨M',hm⟩ := (Set.finite_range M).bddAbove
  have hu : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ‖x.2‖ ≤ 1/2 :=
    continuousAt_snd.norm.eventually (eventually_le_nhds (by simp))
  refine ⟨max B A,E,M',?_⟩
  filter_upwards [he,hu] with x he hu z hz hz' hr
  let y := minimum (fun i => (z i).im)
  obtain ⟨T,hy,ht,hq⟩ := hc z (fun i => (le_max_left ..).trans (hz' i)) hr
  have hy' : admissible y A T.val.val := by
    refine admissible_mono ?_ (show A ≤ y Finset.univ from ?_)
    · exact admissible_top hy
    rw [show y _ = minimum _ _ from rfl,minimum,dif_pos ⟨⟨0,hk⟩,Finset.mem_univ _⟩]
    exact Finset.le_inf' _ _ fun i _ => (le_max_right ..).trans (hz' i)
  let j : J := ⟨T,StepFrame.nonempty_faces (zero_lt_one.trans hB) hy⟩
  obtain ⟨hg,hd⟩ := he j z y hz hy' ht
  have hp := (h.marked _ (ht.inside hy (zero_lt_one.trans hB) hu)).1
  refine ⟨hp,hg,fun e hfix => le_trans ?_ (hm (Set.mem_range_self T))⟩
  refine hM T _ (fun i => factor y (m T i) T.val.val) hp (fun i => factor_pos _ hy (zero_lt_one.trans hB))
    (Corner.total_product (hb T) (admissible_mono hy hB.le)) hd ?_ e hfix
  intro i
  have hh := (hq x.2 hu (b T i)).2
  rwa [Tower.normSq_basis] at hh

end ZilberPink.Coordinates.JointCusp
