import ZilberPink.GramRadiusParallel
import ZilberPink.GramRadiusWords

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover
open scoped ComplexOrder
variable {P : Finset ℂ} {w w' : punctured P} {A B : Disk}

def centerCost (j k r : ℕ) (L E c b : ℝ) :=
  (L+64*(Real.sqrt (j+1)+Real.sqrt (k+1)))*Real.sqrt (r*E)+c+b

theorem center_bound (ha : A.region ⊆ punctured P) (hw : A.center = w.val)
    (hb : B.region ⊆ punctured P) (hw' : B.center = w'.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G]
        (D : ArithmeticFrame.Deck M G) (r : ℕ) (ρ : G →* Equiv.Perm (Fin r))
        (H : FlatMetric (flat D) (rep ρ)), IntegrableOn H.baseDensity (flat D).base →
        ∀ (x : M.layer w) (y : M.layer w') (Z : Frame (Fin r)), Parallel ρ Z →
        ∀ (j k : ℕ) (c b : ℝ), Control H A j c → Control H B k b →
          |potential H (metric Z) x.val - potential H (metric Z) y.val| ≤
            centerCost j k r L (H.total (flat D).base) c b := by
  let C := puncturedCover P w
  obtain ⟨T,rfl,hT⟩ := exists_centered ha hw
  obtain ⟨p,hp⟩ := C.onto w'
  obtain ⟨F,hF⟩ := exists_diskLift C.cover hb (p := p) ((congrArg Subtype.val hp).trans hw'.symm)
  let S : Patch C.proj := ⟨B,F⟩
  obtain ⟨L,hL,hu⟩ := linked C.cover (isOpen_punctured P) T S
  refine ⟨8*L,by positivity,fun n M _ G _ D r ρ H hi x y Z hz j k c b hA hB => ?_⟩
  let E := H.total (flat D).base
  let f := potential H (metric Z)
  let u := transport M.S.cover x
  have huc : Continuous u := continuous_transport _ _ (isOpen_punctured P)
  have hup (z : Total w) : M.π (u z) = z.proj := transport_proj ..
  have hh : Bounded C.proj (f ∘ u) (8*Real.sqrt (r*E)) :=
    bounded_comp huc hup (bounded_field _ H hi (metric_pos Z).posSemidef)
  have hv (Q : Patch C.proj) (i : ℕ) (a : ℝ) (h : Control H Q.disk i a) :
      |Q.mean (f ∘ u) - f (u (Q.chart.lift Q.disk.center))| ≤ 64*Real.sqrt (i+1)*Real.sqrt (r*E)+a := by
    let N : DiskLift (flat D).proj Q.disk := ⟨u ∘ Q.chart.lift,huc.comp Q.chart.cont,
      fun z h => (congrArg Subtype.val (hup _)).trans (Q.chart.proj z h)⟩
    have he := mean_control H N hi h (metric_pos Z).posSemidef
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ i+1),← mul_assoc] at he
    exact he
  have he := hu _ _ hh
  have hx := hv T j c hA
  have hy := hv S k b hB
  rw [hT,show u (PathCover.point w) = x.val from transport_point ..] at hx
  have hys : f (u (S.chart.lift S.disk.center)) = f y.val := by
    refine potential_eq H hz ?_
    exact (hup _).trans ((congrArg C.proj hF).trans (hp.trans y.property.symm))
  rw [hys] at hy
  change |f x.val - f y.val| ≤ centerCost j k r (8*L) E c b
  unfold centerCost
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,(abs_le.mp hx).2,(abs_le.mp hy).1],
    by linarith only [(abs_le.mp he).2,(abs_le.mp hx).1,(abs_le.mp hy).2]⟩

end
end ZilberPink.GramRadius
