import ZilberPink.DirichletIterationPacket

/-!
# Compact energies in local and moving coordinates
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Matrix Filter Set Hermitian Cut MeasureTheory Function Dilatation
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
  {X : FlatCover F Ω} {ρ : F →* Mat r} {K U : Set ℂ}
  (P : Packet X ρ K) (B : Deformation U) (S : ℂ → Sheet X)
  (hS : ∀ z ∈ X.base, z ∈ (S z).region) (t : ℂ) {z : ℂ}

theorem density_at (s : ℂ) (L : Sheet X) (hz : z ∈ L.region) :
    (B.reference (P.metric t) s).baseDensity (B.e s z) =
      Hermitian.density (fun y => P.field L (t,(B.e s).symm y)) (B.e s z) := by
  let T := moveSheet L (B.e s)
  have ht : B.e s z ∈ T.region := mem_image_of_mem _ hz
  exact ((B.reference (P.metric t) s).local_lift T.lift ((T.cont _ ht).continuousAt (T.open_region.mem_nhds ht))
    ((T.open_region.eventually_mem ht).mono T.proj)).2.symm

variable (ho : IsOpen U) (ht : t ∈ U) (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0)

theorem price_eq : P.price B =ᶠ[𝓝 t] (P.trials B S hS t ho ht hc hk hn).energy := by
  let R := P.trials B S hS t ho ht hc hk hn
  have he : ∀ᶠ s in 𝓝 t, ∀ z ∈ B.domains K t,
      let L := fderiv ℝ (B.centeredMap t s) z
      DifferentiableAt ℝ (B.centeredMap t s) z ∧ 0 < L.det ∧ antiCoeff L = R.μ (s,z) * linearCoeff L := by
    apply R.compact.eventually_forall_of_forall_eventually
    exact fun z _ => (B.centered ho ht z).geometry
  filter_upwards [he,R.value_smooth.near R.compact] with s hs hv
  have hi : R.energy s = ∫ z in B.domains K t, (R.value (s,z)).re :=
    (Complex.reCLM.integral_comp_comm (hv.integrable R.compact)).symm
  let g := B.centeredMap t s
  have hg : ∀ z ∈ B.domains K t, HasFDerivWithinAt g (fderiv ℝ g z) (B.domains K t) z :=
    fun z hz => (hs z hz).1.hasFDerivAt.hasFDerivWithinAt
  change P.price B s = R.energy s
  rw [price,FlatMetric.total,← B.map_domains K t s,hi,
    integral_image_eq_integral_abs_det_fderiv_smul volume R.compact.isClosed.measurableSet hg g.injective.injOn]
  symm
  refine setIntegral_congr_fun R.compact.isClosed.measurableSet fun z hz => ?_
  have hm := P.reframe_metric B S hS t hk hz s
  obtain ⟨hgd,hp,hμ⟩ := hs z hz
  let x := (B.e t).symm z
  have hx : x ∈ K := by obtain ⟨w,hw,rfl⟩ := hz; simpa [x] using hw
  let L := S x
  have hl : x ∈ L.region := hS x (hk hx)
  let A := fun y => P.field L (s,(B.e s).symm y)
  have hA : MetricGerm A (g z) := by
    have hu : MetricGerm (fun w => P.field L (s,w)) ((B.e s).symm (B.e s x)) := by
      rw [(B.e s).symm_apply_apply]
      exact (P.smooth s L x hx hl).spa
    exact hu.reparam (B.inv s)
  have he' : (fun y => P.reframe B S t z (s,y)) = A ∘ g := by
    funext y
    simp only [A,g,Function.comp_apply,Deformation.centeredMap,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    rfl
  change (density (P.reframe B S t z) R.μ (spa hol) (s,z)).re =
    |(fderiv ℝ g z).det| * (B.reference (P.metric s) s).baseDensity (B.e s x)
  rw [density_slice hm.smooth,he',abs_of_pos hp,P.density_at B s s L hl]
  exact density_comp hA hgd hμ

include ho hc hk hn in
theorem smooth_price [Nonempty Ω] (ht : t ∈ U) : Smooth (P.price B) t := by
  obtain ⟨S,hS⟩ := exists_center_sheets X
  have hy := P.price_eq B S hS t ho ht hc hk hn
  exact ((eventually_eventually_nhds.mpr hy).and (P.trials B S hS t ho ht hc hk hn).energy_smooth).mono
    fun _ h => h.2.congr_of_eventuallyEq h.1

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet
