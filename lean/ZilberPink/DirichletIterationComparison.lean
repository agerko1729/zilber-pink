import ZilberPink.DirichletIterationPrice
import ZilberPink.DirichletIterationMean

/-!
# Quadratic comparison of actual moved compact energies at mesh size zero
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Matrix Filter Set Hermitian Cut MeasureTheory Function
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
  {X : FlatCover F Ω} {ρ : F →* Mat r} {K U : Set ℂ}
  (P : Packet X ρ K) (B : Deformation U) (c : ℂ) (t : ℂ)

def nextPrice (s : ℝ) : ℝ := by
  classical
  exact if h : Small c s then (P.next h).price B t else 0

def margin (s : ℝ) := step c (P.price B) (s,t) - P.nextPrice B c t s

variable (S : ℂ → Sheet X) (hS : ∀ z ∈ X.base, z ∈ (S z).region)
  (ho : IsOpen U) (ht : t ∈ U) (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0)

private theorem sampled_repr {s : ℝ} (hs : Small c s) (z y : ℂ) :
    sampledMean c t (P.reframe B S t z) (s,y) = (P.next hs).reframe B S t z (t,y) := by
  change average c T _ (s,t,y) = _
  rw [average_mean]
  rfl

theorem nextPrice_eq :
    let R := P.trials B S hS t ho ht hc hk hn
    let Q := R.sampled (P.fixedTransitions B S hS t ho ht hc hk hn) c
    P.nextPrice B c t =ᶠ[𝓝 0] fun s : ℝ => Q.energy s := by
  let R := P.trials B S hS t ho ht hc hk hn
  let Q := R.sampled (P.fixedTransitions B S hS t ho ht hc hk hn) c
  have hQ : ∀ᶠ s in 𝓝 (0:ℂ), ∀ z ∈ B.domains K t, Smooth (Q.H z) (s,z) := by
    apply Q.compact.eventually_forall_of_forall_eventually
    intro z hz
    filter_upwards [(Q.metric z hz).smooth.near,Q.transition z hz] with y hy he
    obtain ⟨A,C,_,_,ha⟩ := he
    have hs : Smooth (change A C (Q.H z)) y := ((Smooth.const A).mul hy).mul (Smooth.const C)
    exact ((eventually_eventually_nhds.mpr ha).and hs).mono fun _ h => h.2.congr_of_eventuallyEq h.1
  have hu : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto 0
  filter_upwards [small_near c,hu.eventually hQ,hu.eventually (Q.value_smooth.near Q.compact)] with s hs hm hi
  let L := P.next hs
  have he : Q.energy s = ∫ z in B.domains K t, (Q.value (s,z)).re :=
    (Complex.reCLM.integral_comp_comm (hi.integrable Q.compact)).symm
  change P.nextPrice B c t s = Q.energy s
  rw [nextPrice,dif_pos hs,price,FlatMetric.total,he]
  refine setIntegral_congr_fun Q.compact.isClosed.measurableSet fun z hz => ?_
  have hh := L.reframe_metric B S hS t hk hz t
  let x := (B.e t).symm z
  have hx : x ∈ K := by obtain ⟨w,hw,rfl⟩ := hz; simpa [x] using hw
  have hv : (B.reference (L.metric t) t).baseDensity z = Hermitian.density (fun y => L.reframe B S t z (t,y)) z := by
    have h := L.density_at B t t (S x) (hS x (hk hx))
    simpa only [reframe,x,Homeomorph.apply_symm_apply] using h
  have hf : (fun y => Q.H z (s,y)) = (fun y => L.reframe B S t z (t,y)) :=
    funext (P.sampled_repr B c t S hs z)
  change (B.reference (L.metric t) t).baseDensity z = (density (Q.H z) (fun _ => 0) (spa hol) (s,z)).re
  rw [hv,density_slice (hm z hz),hf]
  simpa only [density,deformed,Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,Pi.star_apply,Pi.add_apply,Pi.one_apply,
    star_zero,zero_mul,sub_zero,add_zero,inv_one,mul_one] using (area_eq_density hh.spa).symm

theorem margin_eq : P.margin B c t =ᶠ[𝓝 0]
    (P.trials B S hS t ho ht hc hk hn).margin (P.fixedTransitions B S hS t ho ht hc hk hn) c := by
  have hh (i : Fin 4) : Tendsto (fun s : ℝ => t+s • direction i) (𝓝 0) (𝓝 t) := by
    simpa only [zero_smul,add_zero] using (show Continuous (fun s : ℝ => t+s • direction i) by fun_prop).tendsto 0
  filter_upwards [eventually_all.mpr (fun i => (hh i).eventually (P.price_eq B S hS t ho ht hc hk hn)),
    P.nextPrice_eq B c t S hS ho ht hc hk hn] with s he hn'
  simp only [margin,Trials.margin,step_sum,he,hn']

include ho ht hc hk hn in
theorem comparison [Nonempty Ω] {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hd : Small c s)
    (hb : ∀ u ∈ Icc 0 s, DifferentiableAt ℝ (P.margin B c t) u ∧
      DifferentiableAt ℝ (deriv (P.margin B c t)) u ∧
      DifferentiableAt ℝ (deriv (deriv (P.margin B c t))) u ∧ |deriv (deriv (deriv (P.margin B c t))) u| ≤ C) :
    (P.next hd).price B t ≤ step c (P.price B) (s,t) + C*s^3 := by
  obtain ⟨S,hS⟩ := exists_center_sheets X
  have he := (P.trials B S hS t ho ht hc hk hn).comparison _ c (P.margin_eq B c t S hS ho ht hc hk hn) hs hC hb
  rw [margin,nextPrice,dif_pos hd] at he
  linarith only [he]

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet
