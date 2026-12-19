import ZilberPink.DirichletIterationComparison
import ZilberPink.DirichletIterationLoad
import ZilberPink.DirichletIterationAdvance

/-!
# Local and intrinsic integrands of the mesh comparison
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Function Matrix Filter Set MeasureTheory Hermitian Cut
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U : Set ℂ}
    (P : Packet X ρ K) (B : Deformation U) (c t : ℂ)

def kernel (p : Point) : ℝ := by
  classical
  let s := p.1.re
  exact step c (fun y => B.load (P.metric y) y p.2) (s,t) -
    if h : Small c s then B.load ((P.next h).metric t) t p.2 else 0

def moving (S : Sheet X) (j : Fin 4) := P.field S ∘ advance t (direction j)

def mixedField (S : Sheet X) (p : Point) := mean c p.1.re (fun j => P.moving t S j p)

def localKernel (S : Sheet X) (p : Point) :=
  (∑ j, mass c p.1.re j * (Dirichlet.density (P.moving t S j) (B.ratio ∘ advance t (direction j)) Z p).re) -
    (Dirichlet.density (P.mixedField c t S) (B.ratio ∘ advance t 0) Z p).re

theorem kernel_eq (ho : IsOpen U) {S : Sheet X} {u z : ℂ} (hb : InBand U c t u.re)
    (hz : z ∈ K) (hS : z ∈ S.region) :
    P.kernel B c t =ᶠ[𝓝 (u,z)] P.localKernel B c t S := by
  have hm (j : Fin 4) : MetricGerm (P.moving t S j) (u,z) :=
    (show MetricGerm (P.field S) (advance t (direction j) (u,z)) from
      P.smooth _ S z hz hS).reparam (advance_smooth _ _)
  have hs : Smooth (fun y : Point => y.1.re) (u,z) :=
    .of_forall fun _ => (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  have hA : MetricGerm (P.mixedField c t S) (u,z) := metric_mean hs hm hb.2.1
  filter_upwards [eventually_all.mpr (fun j => (hm j).near),hA.near,
    hs.at.continuousAt.tendsto.eventually (inBand_near ho hb),
    (continuous_snd.tendsto (u,z)).eventually (S.open_region.eventually_mem hS)] with p hm' hA' hb' hz'
  have h (j : Fin 4) := B.load_field (P.metric (t+p.1.re • direction j)) _ (hb'.2.2.2 j) hz'
    (hm' j) (fun _ => rfl) (μ := B.ratio ∘ advance t (direction j)) rfl
  have ha := B.load_field ((P.next hb'.2.1).metric t) t hb'.2.2.1 hz' hA' (fun _ => rfl)
    (μ := B.ratio ∘ advance t 0) (by simp [advance])
  simp only [kernel,localKernel,step_sum,dif_pos hb'.2.1,h,ha]

theorem integrable_load [Nonempty Ω] (hc : IsCompact K) (hk : K ⊆ X.base) :
    IntegrableOn (B.load (P.metric t) t) K := by
  have h : IntegrableOn (B.reference (P.metric t) t).baseDensity (B.domains K t) :=
    ContinuousOn.integrableOn_compact (hc.image (B.e t).continuous)
      ((B.reference (P.metric t) t).continuousOn_density.mono (image_mono hk))
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hc.isClosed.measurableSet
    (fun z _ => ((B.smooth t).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (B.e t).injective.injOn _).mp h

theorem margin_total [Nonempty Ω] (hc : IsCompact K) (hk : K ⊆ X.base) {s : ℝ} (hs : Small c s) :
    P.margin B c t s = total K (P.kernel B c t) s := by
  have hi (j : Fin 4) := (P.integrable_load B (t+s • direction j) hc hk).const_mul (mass c s j)
  dsimp only [total,kernel,Complex.ofReal_re]
  simp only [margin,nextPrice,dif_pos hs,step_sum,price,B.total_load _ _ hc.isClosed.measurableSet]
  rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) ((P.next hs).integrable_load B t hc hk),
    integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul]

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet
