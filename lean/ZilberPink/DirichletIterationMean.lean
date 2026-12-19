import ZilberPink.DirichletIterationFour
import ZilberPink.DirichletIterationPacket

/-!
# A four-point step on metrics of a covering
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Matrix Filter Set Hermitian Cut MeasureTheory Function
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {n : ℕ∞ω} {r : ℕ} {c : ℂ} {s : E → ℝ} {H : Fin 4 → E → Mat r}

theorem contDiffAt_inverse {f : E → Mat r} (hf : ContDiffAt ℝ n f x) (hi : IsUnit (f x)) :
    ContDiffAt ℝ n f⁻¹ x := by
  rw [show f⁻¹ = Ring.inverse ∘ f from funext fun _ => nonsing_inv_eq_ringInverse _]
  exact (contDiffAt_ringInverse ℝ hi.unit).comp x hf

theorem contDiffAt_combine {f g : E → Mat r} (hs : ContDiffAt ℝ n s x)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun p => combine (s p) (f p) (g p)) x :=
  (((contDiffAt_const.add hs).div_const 2).smul hf).add (((contDiffAt_const.sub hs).div_const 2).smul hg)

theorem contDiffAt_four (hs : ContDiffAt ℝ n s x) (hf : ∀ i, ContDiffAt ℝ n (H i) x) :
    ContDiffAt ℝ n (fun p => four c (s p) (fun i => H i p)) x :=
  contDiffAt_combine contDiffAt_const (contDiffAt_combine (hs.mul contDiffAt_const) (hf 0) (hf 1))
    (contDiffAt_combine (hs.neg.mul contDiffAt_const) (hf 2) (hf 3))

theorem contDiffAt_mean (hs : ContDiffAt ℝ n s x) (hf : ∀ i, ContDiffAt ℝ n (H i) x)
    (ha : ∀ i, IsUnit (H i x)) (hb : IsUnit (four c (s x) (fun i => (H i x)⁻¹))) :
    ContDiffAt ℝ n (fun p => mean c (s p) (fun i => H i p)) x :=
  contDiffAt_combine contDiffAt_const (contDiffAt_four hs hf)
    (contDiffAt_inverse (contDiffAt_four hs (fun i => contDiffAt_inverse (hf i) (ha i))) hb)

theorem metric_mean (hs : Smooth s x) (hf : ∀ i, MetricGerm (H i) x) (ht : Small c (s x)) :
    MetricGerm (fun p => mean c (s p) (fun i => H i p)) x := by
  have he : ∀ᶠ y in 𝓝 x, Small c (s y) :=
    (((hs.at.continuousAt.mul continuousAt_const).abs.eventually (gt_mem_nhds ht.1)).and
      ((hs.at.continuousAt.mul continuousAt_const).abs.eventually (gt_mem_nhds ht.2)))
  have hk := eventually_all.mpr fun i => (hf i).near
  refine .of_smooth ?_ ?_
  · filter_upwards [hs,hk,he] with y hy hq hh
    have hp (i : Fin 4) := (hq i).positive.self_of_nhds
    exact contDiffAt_mean hy (fun i => (hq i).smooth.at) (fun i => (hp i).isUnit)
      (four_pos hh (fun i => (hp i).inv)).isUnit
  filter_upwards [hk,he] with y hq hh
  exact mean_pos hh (fun i => (hq i).positive.self_of_nhds)

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {ρ : F →* Mat r} {K : Set ℂ} {d : ℝ}

def meanMetric (h : Small c d) (L : Fin 4 → FlatMetric X ρ) : FlatMetric X ρ where
  value := fun p => mean c d (fun i => (L i).value p)
  pos := fun p => mean_pos h fun i => (L i).pos p
  localForm := fun p z => mean c d (fun i => (L i).localForm p z)
  smooth := by
    intro p
    apply (flatSmooth_iff _ _).mpr
    exact contDiffAt_mean contDiffAt_const (fun i => (flatSmooth_iff _ _).mp ((L i).smooth p))
      (fun i => ((L i).local_pos p).isUnit) (four_pos h (fun i => ((L i).local_pos p).inv)).isUnit
  agrees := by
    intro p
    filter_upwards [eventually_all.mpr (fun i => (L i).agrees p)] with y hy
    exact congrArg (mean c d) (funext hy)
  equivariant := by
    intro a p
    simp only [FlatMetric.equivariant]
    exact mean_change (by simpa [det_conjTranspose] using unit_rep ρ a) (unit_rep ρ a) _ c d

namespace Packet

variable (P : Packet X ρ K)

theorem mean_fixed (h : Small c d) (t : ℂ) {p : Ω} (hp : X.z p ∉ interior K) :
    (meanMetric h (fun i => P.metric (t+d • direction i))).value p = (P.metric 0).value p := by
  change mean c d _ = _
  simp only [P.fixed _ _ hp,mean_same ((P.metric 0).pos p)]

def next (h : Small c d) : Packet X ρ K where
  metric t := meanMetric h fun i => P.metric (t+d • direction i)
  smooth := by
    intro t S z hz hs
    let L (i : Fin 4) (p : Point) := (p.1+d • direction i,p.2)
    have he (i : Fin 4) : ContDiff ℝ ∞ (L i) := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have hp (i : Fin 4) : MetricGerm (P.field S ∘ L i) (t,z) :=
      (show MetricGerm (P.field S) (L i (t,z)) from P.smooth _ S z hz hs).reparam (he i)
    exact metric_mean (Smooth.const d) hp h
  fixed := fun t p hp => (P.mean_fixed h t hp).trans (P.mean_fixed h 0 hp).symm

def iterate (h : Small c d) : ℕ → Packet X ρ K
  | 0 => P
  | n+1 => (iterate h n).next h

theorem iterate_fixed (h : Small c d) (j : ℕ) {p : Ω} (hp : X.z p ∉ interior K) (t : ℂ) :
    ((P.iterate h j).metric t).value p = (P.metric 0).value p := by
  induction j generalizing t with
  | zero => exact P.fixed _ _ hp
  | succ j ih => exact ((P.iterate h j).mean_fixed h t hp).trans (ih 0)

end Packet
end
end ZilberPink.Energy.Dirichlet.Weighted
