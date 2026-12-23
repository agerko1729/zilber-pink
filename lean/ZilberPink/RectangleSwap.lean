import ZilberPink.RectangleAnchored
import ZilberPink.RectangleMidpoint

/-!
# ADC swap inequality from relative laws and the midpoint inequality
-/

/-!
## Limiting equality of the two sides in the ADC swap lemma
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Filter I} {S : I → Law}

theorem second_vanish (ht : SmallTails l S) (hg : Tendsto (fun i => (S i).firstAbove 0) l (𝓝 0)) :
    Tendsto (fun i => (S i).second) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := ht (ε/2) (by positivity)
  have hs : ∀ᶠ i in l, 2*(L:ℝ)*(S i).firstAbove 0 < ε/2 :=
    (hg.const_mul (2*(L:ℝ))).eventually (gt_mem_nhds (by simpa using (show 0 < ε/2 by positivity)))
  filter_upwards [hL,hs] with i hi hi'
  have h := ((S i).secondAbove_step (s := 0) (t := L) le_rfl (by positivity)).1
  rw [secondAbove_zero,sub_zero] at h
  have hz := (S i).secondAbove_nonneg 0
  rw [secondAbove_zero] at hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz]
  linarith only [hi,hi',h,(S i).secondAbove_le_tail (s := L) (by positivity)]

variable {P Q P' Q' R : I → Law} {x y x' y' : ℝ} [l.NeBot]

/-- Distances of the four sides converge. No uniform tail assumption
    on any of these four laws is used. -/
theorem anchored_eq (ht : SmallTails l R) (hg : Tendsto (fun i => (S i).firstAbove 0) l (𝓝 0))
    (htri : ∀ᶠ i in l, Through (P i) (P' i) (S i) ∧ Through (Q i) (Q' i) (S i) ∧
      Through (P i) (Q i) (R i) ∧ Through (P' i) (Q' i) (R i))
    (hp : Tendsto (fun i => (P i).second) l (𝓝 x))
    (hq : Tendsto (fun i => (Q i).second) l (𝓝 y))
    (hp' : Tendsto (fun i => (P' i).second) l (𝓝 x'))
    (hq' : Tendsto (fun i => (Q' i).second) l (𝓝 y')) :
    x-y = x'-y' := by
  let C := |x| + |x'| + |y| + |y'| + 1
  have hc : x < C ∧ x' < C ∧ y < C ∧ y' < C := by
    refine ⟨?_,?_,?_,?_⟩ <;> unfold C <;>
      linarith only [le_abs_self x,le_abs_self x',le_abs_self y,le_abs_self y',
        abs_nonneg x,abs_nonneg x',abs_nonneg y,abs_nonneg y']
  have h := anchored_limit ht hg htri (C := C) (by
    filter_upwards [hp.eventually (gt_mem_nhds hc.1), hp'.eventually (gt_mem_nhds hc.2.1),
      hq.eventually (gt_mem_nhds hc.2.2.1), hq'.eventually (gt_mem_nhds hc.2.2.2)] with i hi hi' hj hj'
    exact ⟨hi.le,hi'.le,hj.le,hj'.le⟩)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hp.sub hq).sub (hp'.sub hq')) h)

end
end ZilberPink.Transport.Law

/-! ## The swap inequality -/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section


open Transport

variable {X I : Type*} [PseudoMetricSpace X] {l : Filter I} [l.NeBot]
  (L : X → X → I → Law) (U : X → X) (b e p : X)

/-- The limit pseudometric may identify distinct labels. Only the comparison
    between the two reference states and the baseline motion need small tails. -/
theorem swap_of_laws (h : HasMidpoints X) (hi : Isometry U)
    (hd : ∀ x y, Tendsto (fun i => (L x y i).second) l (𝓝 (dist x y ^ 2)))
    (ht : SmallTails l (L b (U e))) (htb : SmallTails l (L b (U b)))
    (hb : Tendsto (fun i => (L b (U b) i).firstAbove 0) l (𝓝 0))
    (hp : Tendsto (fun i => (L p (U p) i).firstAbove 0) l (𝓝 0))
    (htri : ∀ᶠ i in l,
      Law.Through (L p (U e) i) (L (U p) (U e) i) (L p (U p) i) ∧
      Law.Through (L p b i) (L (U p) b i) (L p (U p) i) ∧
      Law.Through (L p (U e) i) (L p b i) (L b (U e) i) ∧
      Law.Through (L (U p) (U e) i) (L (U p) b i) (L b (U e) i))
    (hbpe : dist b p ^ 2 = dist b e ^ 2 + dist p e ^ 2)
    (heu : 2 * dist b e ^ 2 ≤ dist e (U e) ^ 2) :
    dist b (U e) = dist b e ∧ dist p (U e) = dist p e ∧ dist b e ≤ dist p e ∧
      (dist b e = dist p e → dist e (U e) ^ 2 = 2 * dist b e ^ 2) := by
  have hh := tendsto_nhds_unique (hd b (U b)) (Law.second_vanish htb hb)
  have hz : dist b (U b) = 0 := by nlinarith only [hh]
  have hfix (x : X) : dist b (U x) = dist b x := by
    have h₁ := dist_triangle b (U b) (U x)
    have h₂ := dist_triangle (U b) b (U x)
    rw [dist_comm (U b) b,hz,hi.dist_eq] at h₂
    rw [hz,hi.dist_eq] at h₁
    linarith only [h₁,h₂]
  have he := Law.anchored_eq ht hp htri (hd p (U e)) (hd p b) (hd (U p) (U e)) (hd (U p) b)
  rw [hi.dist_eq,dist_comm (U p) b,hfix p,dist_comm b p] at he
  have hside : dist p (U e) = dist p e :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_left_inj.mp he)
  exact ⟨hfix e,hside,swap h rfl (hfix e) rfl hside hbpe heu⟩

end
end ZilberPink.Trace.Rectangle
