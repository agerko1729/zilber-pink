import ZilberPink.YGCovering
import ZilberPink.YWVariation

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Metric MeasureTheory
variable {Ω : Type} [TopologicalSpace Ω] {U : Set ℂ} {π : Ω → U}

structure Patch (π : Ω → U) where
  disk : Disk
  chart : DiskLift π disk

def Patch.inside (A : Patch π) := A.chart.lift '' ball A.disk.center A.disk.radius

theorem Patch.open_inside (A : Patch π) (hc : IsCoveringMap π) : IsOpen A.inside := (A.chart.chart hc).open_image

theorem Patch.base (A : Patch π) : A.disk.region ⊆ U := by
  intro z hz
  rw [← A.chart.proj z hz]
  exact (π _).property

theorem exists_patch (hc : IsCoveringMap π) (hu : IsOpen U) {p : Ω} {V : Set Ω} (hV : V ∈ 𝓝 p) :
    ∃ A : Patch π, p ∈ A.inside ∧ A.chart.region ⊆ V := by
  obtain ⟨T,hT⟩ := exists_planeChart hu hc p
  have hm : T.domain ∩ T.lift ⁻¹' V ∈ 𝓝 (π p).val :=
    inter_mem (T.open_domain.mem_nhds (T.project hT)) (T.cont.continuousAt (by rwa [T.recover hT]))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hm
  let D : Disk := ⟨(π p).val,r/2,half_pos hr⟩
  have hD : D.region ⊆ T.domain ∩ T.lift ⁻¹' V := (closedBall_subset_ball (half_lt_self hr)).trans hs
  let A : Patch π := ⟨D,T.lift,T.cont,fun z hz => T.proj z (hD hz).1⟩
  exact ⟨A,⟨D.center,mem_ball_self D.pos,T.recover hT⟩,image_subset_iff.mpr fun _ hz => (hD hz).2⟩

def Bounded (π : Ω → U) (f : Ω → ℝ) (E : ℝ) :=
  ∀ A : Patch π, Integrable (f ∘ A.chart.lift) A.disk.prob ∧ A.disk.deviation (f ∘ A.chart.lift) ≤ E

def Patch.mean (A : Patch π) (f : Ω → ℝ) := ∫ z, f (A.chart.lift z) ∂A.disk.prob

def Link (A B : Patch π) := ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Ω → ℝ) (E : ℝ),
  Bounded π f E → |A.mean f - B.mean f| ≤ L*E

theorem Link.refl (A : Patch π) : Link A A := ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem Link.trans {A B C : Patch π} (h : Link A B) (h' : Link B C) : Link A C := by
  obtain ⟨M,hm,h⟩ := h
  obtain ⟨N,hn,h'⟩ := h'
  refine ⟨M+N,add_nonneg hm hn,fun f E hf => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ (B.mean f) _).trans (add_le_add (h f E hf) (h' f E hf))

theorem Link.of_overlap (hc : IsCoveringMap π) {A B : Patch π} {p : Ω}
    (hp : p ∈ A.inside) (hq : p ∈ B.inside) : Link A B := by
  let T := A.chart.chart hc
  let V := B.chart.chart hc
  have ht : (π p).val ∈ T.domain ∩ V.domain := ⟨T.project hp,V.project hq⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((T.open_domain.inter V.open_domain).mem_nhds ht)
  let D : Disk := ⟨(π p).val,r/2,half_pos hr⟩
  have hD : D.region ⊆ A.disk.region ∩ B.disk.region :=
    ((closedBall_subset_ball (half_lt_self hr)).trans hs).trans
      (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
  have he := A.chart.agree B.chart hc (hD (mem_closedBall_self D.pos.le)) ((T.recover hp).trans (V.recover hq).symm)
  let c := fun Q : Patch π => Q.disk.area/D.area
  have hm (Q : Patch π) : 0 ≤ c Q := (div_pos Q.disk.area_pos D.area_pos).le
  refine ⟨c A+c B,add_nonneg (hm A) (hm B),fun f E hf => ?_⟩
  let m := fun Q : Patch π => ∫ z, f (Q.chart.lift z) ∂D.prob
  have ha (Q : Patch π) (hd : D.region ⊆ Q.disk.region) : |m Q-Q.mean f| ≤ c Q*E :=
    (lens_deviation (hm Q) (Disk.subprob hd (hm Q) (div_mul_cancel₀ _ D.area_pos.ne').symm.le) (hf Q).1).trans
      (mul_le_mul_of_nonneg_left (hf Q).2 (hm Q))
  have he' : m A = m B := integral_congr_ae (D.carried.mono fun _ hv => congrArg f (he (hD hv)))
  have h₁ := ha A (hD.trans inter_subset_left)
  rw [he',abs_sub_comm] at h₁
  rw [add_mul]
  exact (abs_sub_le _ (m B) _).trans (add_le_add h₁ (ha B (hD.trans inter_subset_right)))

end
end ZilberPink.GramField
