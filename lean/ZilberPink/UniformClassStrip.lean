import ZilberPink.UniformClassBound
import ZilberPink.UniformClassOffsets
import ZilberPink.TowerProfileNorm
import ZilberPink.StripOperatorOrders

/-! # Integral Hodge classes on a strip at a normal crossing -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix Module WeightDescent DiskMetric NormedSpace Filter Tower
open scoped Topology Matrix.Norms.Elementwise
variable {r k d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

private theorem admissible_full {y : Index k → ℝ} {B : ℝ} {T : List (Index k)}
    (h : admissible y B T) : admissible y (y Finset.univ) T := by
  induction T with
  | nil => exact le_rfl
  | cons I T ih => exact ⟨h.1,ih h.2⟩

theorem Tower.normSq_basis (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Index k → ℤ)
    (y : Index k → ℝ) (T : List (Index k)) (i : Fin r) :
    normSq b m y T (b i) = factor y (m i) T := by
  simp only [normSq,Basis.coord_apply,Basis.repr_self_apply]
  simp [apply_ite norm,ite_pow]

theorem Pencils.finite_strip (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (hw : w = 2*p) (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (K : ℝ) :
    ∃ (B L : ℝ) (S : Finset (Vec r)), ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 →
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) →
      ∀ v, Integral v → v ∈ step a (H (z,x.2)) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ ∃ c : Vec k, ‖c‖ ≤ L ∧ direction N v (z-c) = 0 := by
  obtain ⟨D,b,m,hb,hi,hc⟩ := h.strip_norm hn hk
  obtain ⟨B,C,hB,hC,hc⟩ := hc R
  let J := {T : Tower.Order k // ∀ I ∈ T.val.val ++ [Finset.univ], I.Nonempty}
  obtain ⟨A,E,hA,hE,he⟩ := h.uniform_operators hn hF (fun i : J => i.val.property)
    (fun i => hb i.val) (fun i j => (hi i.val j).real) (fun i => i.property) hR
  choose M hM using fun T : Tower.Order k => UniformClass.bound hw a Q (hi T) hE.le hC.le K
  obtain ⟨M',hm⟩ := (Set.finite_range M).bddAbove
  obtain ⟨L,S,hL⟩ := grading_offsets (a := a) (Q := Q) N hw E M'
  have hu : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ‖x.2‖ ≤ 1/2 :=
    continuousAt_snd.norm.eventually (eventually_le_nhds (by simp))
  refine ⟨max B A,L,S,?_⟩
  filter_upwards [he,hu] with x he hu z hz hz' hr v hv hs hv'
  let y := minimum (fun i => (z i).im)
  obtain ⟨T,hy,ht,hq⟩ := hc z (fun i => (le_max_left ..).trans (hz' i)) hr
  have hy' : admissible y A T.val.val := by
    refine admissible_mono ?_ (show A ≤ y Finset.univ from ?_)
    · exact admissible_full hy
    rw [show y _ = minimum _ _ from rfl,minimum,dif_pos ⟨⟨0,hk⟩,Finset.mem_univ _⟩]
    exact Finset.le_inf' _ _ fun i _ => (le_max_right ..).trans (hz' i)
  let j : J := ⟨T,StepFrame.nonempty_faces (zero_lt_one.trans hB) hy⟩
  obtain ⟨hg,hd⟩ := he j z y hz hy' ht
  have hp := (h.marked _ (ht.inside hy (zero_lt_one.trans hB) hu)).1
  refine hL z _ hp hg v hv hs (le_trans ?_ (hm (Set.mem_range_self T)))
  refine hM T _ (fun i => factor y (m T i) T.val.val) hp (fun i => factor_pos _ hy (zero_lt_one.trans hB))
    (Corner.total_product (hb T) (admissible_mono hy hB.le)) hd ?_ v hv hs hv'
  intro i
  have hh := (hq x.2 hu (b T i)).2
  rwa [Tower.normSq_basis] at hh

end ZilberPink.Coordinates.JointCusp
