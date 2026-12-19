import ZilberPink.DirichletCriterionSolutions
import ZilberPink.DirichletCriterionLimit

/-!
# From a smooth family on the reference cover to the reciprocal sign
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian Cut MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} {B : Deformation U}
    {K : FlatMetric X ρ} {D : Set ℂ} {t : ℂ}

namespace SmoothSolutions

variable (L : SmoothSolutions B K D t) (S : ℂ → Sheet X) (hS : ∀ z ∈ X.base, z ∈ (S z).region)

include hS in
theorem represents (hs : D ⊆ X.base) {s : ℂ} {M : Trial (B.covers X s) ρ (B.domains D s)}
    (hM : ∀ p, X.z p ∈ D → M.value p = L.H s p)
    (hL : ∀ (T : Sheet X) z, z ∈ D → z ∈ T.region → MetricGerm (fun p : Point => L.H p.1 (T.lift p.2)) (s,z))
    {z : ℂ} (hz : z ∈ interior (B.domains D t)) :
    ∃ T : Sheet (B.covers X s), B.centeredMap t s z ∈ T.region ∧
      MetricGerm (M.value ∘ T.lift) (B.centeredMap t s z) ∧
        (fun w => L.field S z (s,w)) =ᶠ[𝓝 z] (M.value ∘ T.lift) ∘ B.centeredMap t s := by
  let x := (B.e t).symm z
  have hx : x ∈ interior D := by
    rw [Deformation.domains,← (B.e t).image_interior] at hz
    obtain ⟨w,hw,h⟩ := hz
    simpa only [x,← h,Homeomorph.symm_apply_apply] using hw
  let T := S x
  have hh : x ∈ T.region := hS x (hs (interior_subset hx))
  let Q := moveSheet T (B.e s)
  have hq : M.value ∘ Q.lift =ᶠ[𝓝 (B.e s x)] fun y => L.H s (T.lift ((B.e s).symm y)) := by
    have he : Tendsto (B.e s).symm (𝓝 (B.e s x)) (𝓝 x) := by
      simpa using (B.e s).symm.continuous.tendsto (B.e s x)
    filter_upwards [he.eventually (T.open_region.eventually_mem hh),
      he.eventually (isOpen_interior.eventually_mem hx)] with y hy hi
    exact hM _ ((T.proj _ hy).symm ▸ interior_subset hi)
  have hpos := (hL T x (interior_subset hx) hh).spa
  have hpos' : MetricGerm (fun w => L.H s (T.lift w)) ((B.e s).symm (B.e s x)) := by
    rwa [(B.e s).symm_apply_apply]
  refine ⟨Q,mem_image_of_mem _ hh,(hpos'.reparam (B.inv s)).congr hq,?_⟩
  filter_upwards [((B.centeredMap t s).continuous.tendsto z).eventually hq] with y hy
  change L.H s (T.lift ((B.e t).symm y)) = (M.value ∘ Q.lift) (B.centeredMap t s y)
  rw [hy,Deformation.centeredMap,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]

include L in
theorem motion [Nonempty Ω] (ho : IsOpen U) (ht : t ∈ U) (hc : IsClosed D) (hs : D ⊆ X.base) :
    Nonempty (MinimizingMotion (B.reference K) (B.domains D) t) := by
  obtain ⟨S,hS⟩ := exists_center_sheets X
  refine ⟨⟨B.centeredMap t,L.field S,fun z _ => B.centered ho ht z,
    fun _ hz => L.metric S hS hs hz,?_,fun _ hz => L.fixed S hS hc hs hz,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact L.transition S hS (by rw [(B.e t).symm_apply_apply]; exact hs hz)
  filter_upwards [L.minimum,L.smooth] with s hM hl
  obtain ⟨M,hb,hm,hh⟩ := hM
  exact ⟨B.map_domains D t s,M,hb,hm,fun _ hz => L.represents S hS hs hh hl hz⟩

end SmoothSolutions

namespace Deformation

variable (B : Deformation U) (K : FlatMetric X ρ) (P : Finset ℂ) (R ε : ℝ)

def RoundSolutions : Prop :=
  ∀ t ∈ U, ∀ n, Nonempty (SmoothSolutions B K (round P R ε n) t)

variable {B K P R ε}

theorem RoundSolutions.minimizingExhaustion [Nonempty Ω] (h : B.RoundSolutions K P R ε)
    (ho : IsOpen U) (hp : X.base = (P : Set ℂ)ᶜ) (hi : IntegrableOn K.baseDensity X.base) (hε : 0 < ε) :
    MinimizingExhaustion (B.covers X) ρ U := by
  have he : Exhausts (round P R ε) X.base := hp.symm ▸ round_exhausts P R hε
  refine ⟨B.reference K,fun n => B.domains (round P R ε n),fun t ht =>
    ⟨B.integrable hi t,he.image (B.e t),fun n => ?_⟩⟩
  obtain ⟨L⟩ := h t ht n
  exact ⟨image_null _ ((B.smooth t).differentiable (by simp)) (core_null _ _ _),
    L.motion ho ht (he.compact n).isClosed (he.inside n)⟩

end Deformation

end
end ZilberPink.Energy.Dirichlet
