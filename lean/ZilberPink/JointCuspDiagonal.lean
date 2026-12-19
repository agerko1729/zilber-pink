import ZilberPink.JointCuspPencils

/-!
# Joint Weil diagonal bound in the parallel marking

As in ABMSector and ACHDiagonal, compare potentials with a compact
set of interior points. Only the filtration must be continuous.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Set Filter HalfplaneProduct FixedPart PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Elementwise Topology

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {T : Fin k → Mat r} (h : Pencils w a Q H T)

include h

private theorem total {D : Pencil w a} (hD : D.Good) {v : Vec r} (hv : star v = v) (hn : v ≠ 0) :
    ∃ C N : ℕ, ∀ y ∈ Metric.closedBall (0:Vec d) (1/2), ∀ z : Vec k, (∀ i, 1 ≤ (z i).im) →
      D.total Q (H (z,y)) v ≤ (C:ℝ) * (1+‖z‖)^N := by
  let K := Metric.closedBall (0:Vec d) (1/2)
  let u := fun (p : K) (z : Vec k) => D.potential Q (H (z,p.val)) v
  have hmem (p : K) (z : Vec k) (hz : z ∈ upper k) : (z,p.val) ∈ region k d :=
    ⟨hz,Metric.closedBall_subset_ball (by norm_num) p.property⟩
  have hc (x : Vec k × Vec d) (hx : x ∈ region k d) :
      ContinuousAt (fun t => D.potential Q (H t) v) x := by
    obtain ⟨F,hF,he⟩ := (h.marked _ hx).frame
    have ht := (isOpen_region.eventually_mem hx).mono fun y hy => (h.marked y hy).1
    have ha : ContinuousAt (fun t => D.total Q (H t) v) x :=
      D.continuousAt_total fun p _ => continuousAt_projector hF.continuousAt he ht p
    have hp := (hD _ _ (h.marked x hx).1 v hv hn).1
    exact (Real.hasDerivAt_rpow_const (p := -D.e) (Or.inl hp.ne')).neg.continuousAt.comp_of_eq ha rfl
  have hu : ContinuousOn (Function.uncurry u) (univ ×ˢ anchors k) := by
    intro x hx
    have hg : Continuous (fun t : K × Vec k => (t.2,t.1.val)) := by fun_prop
    exact ((hc _ (hmem x.1 x.2 (anchors_upper hx.2))).comp_of_eq hg.continuousAt rfl).continuousWithinAt
  have hneg (p : K) (z) (hz : z ∈ upper k) : u p z < 0 := by
    have hp := (hD _ _ (h.marked _ (hmem p z hz)).1 v hv hn).1
    exact neg_neg_of_pos (Real.rpow_pos_of_pos hp _)
  have hh (p : K) (z) (hz : z ∈ upper k) (i) (t : ℂ) (ht : 0 < t.im) :
      ContinuousAt (u p ∘ Function.update z i) t ∧ MaximumGerm (u p ∘ Function.update z i) t := by
    have hs := (h.restrict (hmem p z hz) i).horizontal
    have hp := disk_potential ((Complex.continuous_im.continuousAt.eventually (lt_mem_nhds ht)).mono hs) hD hv hn
    exact ⟨hp.1,hp.2.1⟩
  obtain ⟨c,hc',hh⟩ := family_bound hu hneg hh
  obtain ⟨C,N,hb⟩ := power_bound D.e_pos hc' k
  refine ⟨C,N,fun y hy z hz => hb _ _ (le_add_of_nonneg_right (norm_nonneg _)) ?_ (hh ⟨y,hy⟩ z hz)⟩
  exact (hD _ _ (h.marked _ (hmem ⟨y,hy⟩ z (fun i => zero_lt_one.trans_le (hz i)))).1 v hv hn).1

theorem diagonal :
    ∃ C N : ℕ, ∀ y ∈ Metric.closedBall (0:Vec d) (1/2), ∀ z : Vec k, (∀ i, 1 ≤ (z i).im) →
      ∀ i, (weilForm w a Q (H (z,y)) i i).re ≤ (C:ℝ) * (1+‖z‖)^N := by
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,he,hD⟩ := J.exists_good_pencil
  have hv (i : Fin r) : star (Pi.single i 1 : Vec r) = Pi.single i 1 := by simp
  have hn (i : Fin r) : (Pi.single i 1 : Vec r) ≠ 0 := by intro hh; simpa using congrFun hh i
  choose C N hb using fun i => total h hD (hv i) (hn i)
  refine ⟨Finset.univ.sup C,Finset.univ.sup N,fun y hy z hz i => ?_⟩
  have hx : (z,y) ∈ region k d := ⟨fun i => zero_lt_one.trans_le (hz i),Metric.closedBall_subset_ball (by norm_num) hy⟩
  rw [← J.total_single he (h.marked _ hx).1]
  refine (hb i y hy z hz).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.le_sup (Finset.mem_univ _))

end ZilberPink.Coordinates.JointCusp.Pencils
