import ZilberPink.CauchyJetPatch
import ZilberPink.CauchyJetRead
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor CauchyJet
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {F : ℂ → Matrix I I ℂ} {r R B : ℝ}

structure MatrixDisk (F : ℂ → Matrix I I ℂ) (r B : ℝ) : Prop where
  analytic : ∀ z, ‖z‖ ≤ r → ∀ i j, AnalyticAt ℂ (fun t => F t i j) z
  bound : ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ B

theorem MatrixDisk.read_bound (h : MatrixDisk F r B) (hr : 0 < r) (hR : 1 ≤ R) (hu : r⁻¹ ≤ R)
    {s : ℂ} (hs : ‖s‖+r ≤ R) {d : ℕ} (v : Modes I d → ℂ) (l : ℕ) :
    ‖eu (read l (fun t => (F t).mulVec (polynomial v (s+t))))‖ ≤
      B*(2*R)^(l+d)*‖eu v‖ := by
  have hb := (norm_nonneg (F 0)).trans (h.bound 0 (by simpa using hr.le))
  have hd : DiskBound (fun t => eu ((F t).mulVec (polynomial v (s+t)))) r (B*((2*R)^d*‖eu v‖)) := by
    refine ⟨hr,fun t ht => analytic_eu (analytic_mulVec (h.analytic t ht) (poly_analytic v s t)),?_⟩
    intro t ht
    have hv : ‖s+t‖ ≤ R := (norm_add_le _ _).trans ((add_le_add_right ht _).trans hs)
    refine ((F t).l2_opNorm_mulVec (eu (polynomial v (s+t)))).trans ?_
    exact mul_le_mul (h.bound t ht) (polynomial_bound hR v hv) (norm_nonneg _) hb
  refine (CauchyJet.read_bound hd hR hu l).trans_eq ?_
  rw [pow_add]
  ring

/-- Two independent disks suffice for an exponential upper bound.
The germs at the two centers need not continue to each other. -/
theorem transport_bound {p q : ℂ} {H : ℂ → Matrix I I ℂ}
    (ha : MatrixDisk F r B) (hb : MatrixDisk H r B) (hr : 0 < r) (hR : 1 ≤ R) (hu : r⁻¹ ≤ R)
    (hpq : ‖p-q‖+r ≤ R) (d l : ℕ) :
    ‖transport p q (jets F) (jets H) d l‖ ≤ B^2*(2*R)^(4*d+2*l) := by
  have hz : ‖(0:ℂ)‖ ≤ r := by simpa using hr.le
  have hB := (norm_nonneg (F 0)).trans (ha.bound _ hz)
  have h1 : MatrixDisk (fun _ => (1 : Matrix I I ℂ)) r 1 := by
    refine ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => ?_⟩
    simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let V := read d (fun z => (F z).mulVec (polynomial v.ofLp z))
  let W := read l (fun z => (H z).mulVec (polynomial V (q-p+z)))
  change ‖eu ((transport p q (jets F) (jets H) d l).mulVec v.ofLp)‖ ≤ _
  have he : (transport p q (jets F) (jets H) d l).mulVec v.ofLp =
      read d (fun z => polynomial W (p-q+z)) :=
    transport_read p q F H (ha.analytic _ hz) (hb.analytic _ hz) v.ofLp l
  have hv : ‖eu V‖ ≤ B*(2*R)^(d+d)*‖v‖ := by
    have hs : ‖(0:ℂ)‖+r ≤ R := by rw [norm_zero]; linarith [norm_nonneg (p-q)]
    simpa only [zero_add] using ha.read_bound hr hR hu hs v.ofLp d
  have hw := hb.read_bound hr hR hu (s := q-p) (by rw [norm_sub_rev];exact hpq) V l
  rw [he]
  calc
    _ ≤ (2*R)^(d+l)*‖eu W‖ := by
      simpa only [Matrix.one_mulVec,one_mul] using h1.read_bound hr hR hu hpq W d
    _ ≤ (2*R)^(d+l)*(B*(2*R)^(l+d)*‖eu V‖) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ (2*R)^(d+l)*(B*(2*R)^(l+d)*(B*(2*R)^(d+d)*‖v‖)) := by gcongr
    _ = _ := by rw [show 4*d+2*l = (d+l)+(l+d)+(d+d) by omega,pow_add,pow_add]; ring

end
end ZilberPink.CauchyGate
