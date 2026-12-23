import ZilberPink.RelativeLaws
import ZilberPink.VolumeLawTriangle
import ZilberPink.VolumeCompletion

/-!
# Distance laws and midpoints on the completion of a shifted lattice
-/

/-!
## Uniform integrability along two Cauchy families
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

open MeasureTheory
variable {I : Type*} {l : Filter I} {a b : I → X}

theorem tail_le_second (A : Law) (u : ℝ) : A.quadraticTail u ≤ A.second :=
  integral_mono (A.tail_integrable u) A.sq_integrable (fun x => by
    change (if u < |x| then x^2 else 0) ≤ x^2
    split_ifs
    · exact le_rfl
    exact sq_nonneg _)

theorem uniform (h : ∀ ε : ℝ, 0 < ε → ∃ c d : X,
    ∀ᶠ i in l, dist (a i) c ^ 2 < ε ∧ dist (b i) d ^ 2 < ε) :
    SmallTails l (fun i => P.law (a i) (b i)) := by
  intro ε hε
  let r := ε/136
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨c,d,hc⟩ := h r hr
  obtain ⟨L,hd⟩ := (P.law c d).smallTails_const (l := l) r hr
  refine ⟨16*L,?_⟩
  filter_upwards [hc,hd] with i hi hj
  have h₁ := (P.split (a i) c (b i)).tail _ _ _ (s := 4*L) (by positivity)
  have h₂ := (P.split c d (b i)).tail _ _ _ (s := L) (by positivity)
  have h₃ := tail_le_second (P.law (a i) c) (4*L)
  have h₄ := tail_le_second (P.law d (b i)) L
  rw [P.second] at h₃ h₄
  rw [dist_comm d] at h₄
  rw [Nat.cast_mul,Nat.cast_ofNat,show 16*(L:ℝ) = 4*(4*L) by ring]
  unfold r at hi hj
  linarith only [h₁,h₂,h₃,h₄,hi.1,hi.2,hj]

end RelativeLaws

end
end ZilberPink.Transport

/-!
## Recovering both tests and the second moment along a dense isometry
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f)

include hf hd in
theorem along {I : Type*} {l : Ultrafilter I} {a b : I → X} {x y : Y}
    (ha : Tendsto (fun i => f (a i)) l (𝓝 x)) (hb : Tendsto (fun i => f (b i)) l (𝓝 y)) :
    ∃ Q : Law, Q.second = dist x y ^ 2 ∧
      ∀ u s, Tendsto (fun i => (P.law (a i) (b i)).test u s) l (𝓝 (Q.test u s)) := by
  have he : Tendsto (fun i => (P.law (a i) (b i)).second) l (𝓝 (dist x y ^ 2)) := by
    simpa only [P.second,hf.dist_eq] using (ha.dist hb).pow 2
  refine Law.no_loss he (P.uniform ?_)
  intro ε hε
  have h (x : Y) (u : I → X) (hu : Tendsto (fun i => f (u i)) l (𝓝 x)) :
      ∃ c, ∀ᶠ i in (l:Filter I), dist (u i) c ^ 2 < ε := by
    obtain ⟨c,hc⟩ := hd.exists_dist_lt x (Real.sqrt_pos.mpr hε)
    have he' : dist x (f c)^2 < ε := by
      nlinarith only [hc,Real.sq_sqrt hε.le,dist_nonneg (x := x) (y := f c)]
    have hlim : Tendsto (fun i => dist (u i) c ^ 2) l (𝓝 (dist x (f c)^2)) := by
      simpa only [hf.dist_eq] using (hu.dist (tendsto_const_nhds (x := f c))).pow 2
    exact ⟨c,hlim.eventually (gt_mem_nhds he')⟩
  obtain ⟨c,hc⟩ := h x a ha
  obtain ⟨d,hd'⟩ := h y b hb
  exact ⟨c,d,hc.and hd'⟩

end RelativeLaws

end
end ZilberPink.Transport

/-!
## Uniqueness and continuity of the extended directed tests
-/

/-!
## Extension of directed distance laws across any dense isometry
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f)

include hf hd in
theorem exists_extension :
    ∃ Q : RelativeLaws Y, ∀ x y, Q.law (f x) (f y) = P.law x y := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let r (n : ℕ) := (1/2:ℝ)^n
  have ht : Tendsto r l (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mono_left hl
  choose u hu using fun (x : Y) (n : ℕ) => hd.exists_dist_lt x (show 0 < r n by unfold r; positivity)
  have he (x : Y) : Tendsto (fun n => f (u x n)) l (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    exact (hu x n).trans hn
  choose Q hQ htest using fun x y => P.along hf hd (he x) (he y)
  have hr (x y : Y) (s : ℝ) : (Q x y).test true s = (Q y x).test false s :=
    tendsto_nhds_unique (htest x y true s)
      ((htest y x false s).congr' (.of_forall fun _ => (P.reverse _ _ _).symm))
  have htri (x y z : Y) (s t : ℝ) :
      (Q x z).test false (s+t) ≤ (Q x y).test false s + (Q y z).test false t :=
    le_of_tendsto_of_tendsto' (htest x z false (s+t))
      ((htest x y false s).add (htest y z false t)) (fun _ => P.triangle _ _ _ s t)
  refine ⟨⟨Q,hQ,hr,htri⟩,fun x y => Law.ext_test fun s => ?_⟩
  have hc := le_of_tendsto_of_tendsto' ((htest (f x) (f y) false s).sub_const ((P.law x y).test false s)).abs
    (ht.add ht) (fun n => (P.compare _ _ x y s).trans (by
      rw [← hf.dist_eq,← hf.dist_eq,dist_comm _ (f x),dist_comm _ (f y)]
      exact add_le_add (hu (f x) n).le (hu (f y) n).le))
  rw [zero_add] at hc
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hc)

end RelativeLaws

end
end ZilberPink.Transport

/-! ## Uniqueness and continuity -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

theorem continuous_test (s : ℝ) : Continuous (fun p : X × X => (P.law p.1 p.2).test false s) := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  refine ⟨ε/2,half_pos hε,fun q h => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at h
  rw [Real.dist_eq]
  exact (P.compare q.1 q.2 p.1 p.2 s).trans_lt (by linarith only [h.1,h.2])

theorem eq_of_dense {Z : Type*} {f : Z → X} (Q : RelativeLaws X) (h : DenseRange f)
    (he : ∀ a b, P.law (f a) (f b) = Q.law (f a) (f b)) : P = Q := by
  have hl : P.law = Q.law := by
    funext a b
    refine Law.ext_test fun t => ?_
    refine h.induction_on₂ (p := fun x y => (P.law x y).test false t = (Q.law x y).test false t)
      (isClosed_eq (P.continuous_test t) (Q.continuous_test t)) (fun x y => ?_) a b
    exact congrArg (fun R : Law => R.test false t) (he x y)
  cases P
  cases Q
  cases hl
  rfl

theorem unique_extension {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f) :
    ∃! Q : RelativeLaws Y, ∀ x y, Q.law (f x) (f y) = P.law x y := by
  obtain ⟨Q,hQ⟩ := P.exists_extension hf hd
  exact ⟨Q,hQ,fun T hT => T.eq_of_dense Q hd (fun x y => (hT x y).trans (hQ x y).symm)⟩

end RelativeLaws

end
end ZilberPink.Transport

/-! ## The laws on the completion -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open UniformSpace Trace.Rectangle

def relative :
    letI := V.metric
    RelativeLaws X := by
  letI := V.metric
  exact ⟨V.law,fun x y => (V.second x y).trans (V.dist_sq x y).symm,
    fun x y s => (V.reverse x y s).trans (V.test y x s).symm,fun x y z s t => by
      rw [V.test,V.test,V.test]
      exact V.F_triangle x y z s t⟩

/-- The extension has the exact second moment, directed triangle
    inequalities and continuous tests. No topology on the laws themselves
    is required to state the result. -/
theorem completed_laws :
    letI := V.metric
    HasMidpoints (Completion X) ∧ ∃! Q : RelativeLaws (Completion X),
      ∀ x y : X, Q.law (x : Completion X) (y : Completion X) = V.law x y := by
  letI := V.metric
  exact ⟨V.completion,V.relative.unique_extension Completion.coe_isometry Completion.denseRange_coe⟩

end Volume

end
end ZilberPink.Transport
