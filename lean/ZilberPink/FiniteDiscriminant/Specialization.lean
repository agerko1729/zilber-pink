import ZilberPink.FiniteDiscriminant.Theta
import ZilberPink.SchneiderScaled

/-! Removing the common analytic denominator inside a jet. -/

namespace ZilberPink.Schneider.Tate

open Filter RatioLog
open scoped Topology
noncomputable section

variable {N B X : ℂ → ℂ} {h : ℂ} (he : N =ᶠ[𝓝 0] fun z => X z * B z)
    (hx : AnalyticAt ℂ X 0) (hb : AnalyticAt ℂ B 0)
include he hx hb

theorem accel_value (hz : deriv X 0 = 0) (hX : iteratedDeriv 2 X 0 = 6*X 0^2+h) :
    accel N B = B 0^2*h := by
  have hh := (he.iteratedDeriv 2).eq_of_nhds
  rw [iteratedDeriv_fun_mul hx.contDiffAt hb.contDiffAt] at hh
  simp [Finset.sum_range_succ,hz,hX] at hh
  rw [accel,hh,he.eq_of_nhds]
  ring

theorem jet_value (ha : accel N B = B 0^2*h)
    (hu : ∀ n i j, ExpPeriod.flow (B 0) (B 0^2*h) 1 1 (B 0) (B 0*X 0) 0 n i j 0 =
      B 0^(n+i+j)*iteratedDeriv n (fun t => Complex.exp t ^ i * X t ^ j) 0)
    {L : ℕ} (i : Grid L) (r : ℕ) :
    B 0^(r+2*L)*iteratedDeriv r (termFn N B i) 0 = convolution N B (accel N B) i r := by
  let f := fun t => Complex.exp t ^ i.1.val * X t ^ i.2.val
  have hf : AnalyticAt ℂ f 0 := (analyticAt_cexp.pow _).mul (hx.pow _)
  have ht : termFn N B i =ᶠ[𝓝 0] fun t => f t * B t ^ L := by
    filter_upwards [he] with t ht
    rw [termFn,ht,mul_pow,←mul_assoc,mul_assoc _ (B t ^ i.2.val),←pow_add,Nat.add_sub_of_le i.2.isLt.le]
  have hb' : AnalyticAt ℂ (fun z => B z^L) 0 := hb.pow L
  rw [(ht.iteratedDeriv r).eq_of_nhds,iteratedDeriv_fun_mul hf.contDiffAt hb'.contDiffAt,
    Finset.mul_sum,convolution,ha,he.eq_of_nhds,mul_comm (X 0) (B 0)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ExpPeriod.datum,hu]
  have him := i.1.isLt
  have hjm := i.2.isLt
  have hvm := Finset.mem_range.mp hv
  rw [show r+2*L = (r-v) + (2*L-(i.1.val+i.2.val)) + (v+i.1.val+i.2.val) by omega,pow_add,pow_add]
  unfold f
  ring

end
end ZilberPink.Schneider.Tate

/-!
# The geometric identity for the Tate numerator

At the half-period the first derivative vanishes. The common
denominator clears the cubic invariants and all derivatives
of the exponential and elliptic monomials.
-/

namespace ZilberPink.Schneider.Tate

open Filter Legendre Legendre.CM UpperHalfPlane RatioLog
open scoped Topology
noncomputable section

private def half (τ : ℍ) : ExpPeriod.ScaledLattice :=
  ⟨normalizedPair τ,turn⁻¹,1/2,inv_ne_zero turn_ne,(normalizedPair τ).ω₁_div_two_notMem_lattice⟩

private theorem stationary (τ : ℍ) : (normalizedPair τ).derivWeierstrassP (1/2) = 0 := by
  let L := normalizedPair τ
  have h := L.derivWeierstrassP_add_coe (-(1/2)) ⟨1,L.ω₁_mem_lattice⟩
  change L.derivWeierstrassP (-(1/2)+1) = L.derivWeierstrassP (-(1/2)) at h
  rw [show -(1/2:ℂ)+1=1/2 by ring,L.derivWeierstrassP_neg] at h
  change L.derivWeierstrassP (1/2) = 0
  linear_combination h/2

private theorem cleared {τ : ℍ} (hq : ‖E τ‖ ≤ 1/100) :
    den τ 0 ≠ 0 ∧ num τ =ᶠ[𝓝 0] fun z => (half τ).x z * den τ z := by
  have ht : ∀ᶠ z in 𝓝 (0:ℂ), den τ z ≠ 0 ∧ num τ z = (half τ).x z * den τ z := by
    filter_upwards [ExpPeriod.regular (normalizedPair τ) (half τ).regular turn⁻¹] with z hz
    change 1/2 + turn⁻¹*z ∉ (normalizedPair τ).lattice at hz
    rw [inv_mul_eq_div] at hz
    obtain ⟨ha,hb,h⟩ := weierstrass τ hq _ hz
    rw [E_offset] at hb h
    simp only [num,den,top,bottom,harmonics]
    refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) (pow_ne_zero _ hb),?_⟩
    have he : (half τ).x z = (normalizedPair τ).weierstrassP (1/2+z/turn) / turn^2 := by
      simp only [ExpPeriod.ScaledLattice.x,half,inv_pow,inv_mul_eq_div]
    rw [he,h]
    field_simp
    ring
  exact ⟨ht.self_of_nhds.1,ht.mono fun _ h => h.2⟩

private theorem den_analytic {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : AnalyticAt ℂ (den τ) z :=
  analyticAt_const.mul ((harmonics_analytic hτ 0 z).pow 2)

private theorem invariants (τ : ℍ) :
    1728*(-2*(half τ).h)^3 = (Delta.J τ+768)*Node.disc τ ∧
    46656*(4*(half τ).x 0^3+2*(half τ).h*(half τ).x 0)^2 = (Delta.J τ-960)*Node.disc τ := by
  have hn := Node.disc_ne τ.im_pos
  obtain ⟨he,hf⟩ := eisen_quotients τ τ.im_pos
  rw [div_eq_iff hn] at he hf
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : turn^12 = 4096*(Real.pi:ℂ)^12 := by
    rw [turn,mul_pow,mul_pow,show Complex.I^12 = 1 by
      rw [show 12=2*6 by decide,pow_mul,Complex.I_sq];norm_num]
    ring
  let L := normalizedPair τ
  have hG : -2*(half τ).h = L.g₂/turn^4 := by
    unfold ExpPeriod.ScaledLattice.h half L
    ring
  have hH : 4*(half τ).x 0^3+2*(half τ).h*(half τ).x 0 = L.g₃/turn^6 := by
    have h := L.derivWeierstrassP_sq (1/2) (half τ).regular
    rw [stationary τ] at h
    simp only [ExpPeriod.ScaledLattice.h,ExpPeriod.ScaledLattice.x,half,mul_zero,add_zero]
    change 4*(turn⁻¹^2 * L.weierstrassP (1/2))^3 +
      2*(-(L.g₂*turn⁻¹^4)/2)*(turn⁻¹^2 * L.weierstrassP (1/2)) = L.g₃/turn^6
    linear_combination -turn⁻¹^6 * h
  constructor
  · rw [hG,div_pow,←pow_mul turn,show 4*3=12 from rfl,hp,normalizedPair_g₂,←he]
    field_simp
    ring
  rw [hH,div_pow,←pow_mul turn,show 6*2=12 from rfl,hp,normalizedPair_g₃,←hf]
  field_simp
  ring

theorem true_jets : ∀ᶠ τ in cusp,
    let N := num τ
    let B := den τ
    let a := accel N B
    let b := B 0
    let x := N 0
    1728*(-2*a)^3 = b^6*(Delta.J τ+768)*Node.disc τ ∧
    46656*(4*x^3+2*a*x)^2 = b^6*(Delta.J τ-960)*Node.disc τ ∧
    ∀ {L : ℕ} (i : Grid L) (r : ℕ),
      b^(r+2*L)*iteratedDeriv r (termFn N B i) 0 = convolution N B a i r := by
  have hE : E = Node.q := by
    funext z
    rw [E,Node.q,Delta.nome,←Complex.exp_nat_mul,turn]
    congr 1
    push_cast
    ring
  have ht : ∀ᶠ z in cusp, ‖E z‖ ≤ 1/100 := by
    rw [hE]
    exact Node.q_limit.norm.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [im_cusp.eventually (eventually_gt_atTop 0),ht] with τ hp hq
  let z : ℍ := ⟨τ,hp⟩
  let A := half z
  obtain ⟨hn,he⟩ := cleared (τ:=z) hq
  have hreg : A.u+A.w*0 ∉ A.L.lattice := by simpa using A.regular
  have hv := A.x_analytic hreg
  have hb := den_analytic hp 0
  have hv' : deriv A.x 0 = 0 := by
    rw [(A.x_deriv hreg).deriv,ExpPeriod.ScaledLattice.y,mul_zero,add_zero]
    change _ * (normalizedPair z).derivWeierstrassP (1/2) = _
    rw [stationary,mul_zero]
  obtain ⟨h₂,h₃⟩ := ExpPeriod.half_period_jets A.L A.hw A.regular (stationary z) hn
  have ha : accel (num τ) (den τ) = (den τ 0)^2*A.h := accel_value he hv hb hv' h₂
  have hx : num τ 0 = A.x 0 * den τ 0 := he.eq_of_nhds
  obtain ⟨hG,hH⟩ := invariants z
  change 1728*(-2*A.h)^3 = (Delta.J τ+768)*Node.disc τ at hG
  change 46656*(4*A.x 0^3+2*A.h*A.x 0)^2 = (Delta.J τ-960)*Node.disc τ at hH
  refine ⟨?_,?_,fun {_} i r => jet_value he hv hb ha h₃ i r⟩
  · rw [ha];linear_combination (den τ 0)^6*hG
  rw [hx,ha];linear_combination (den τ 0)^6*hH

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Legendre Legendre.CM Filter RatioLog
open scoped Topology
noncomputable section

theorem tracks_q {d : Disk} {n : ℕ} {q : ℂ} (h : Models d n E q) (hq : d.At 1 q) :
    Tracks d n num (sampleN (n+1) q) ∧ Tracks d n den (sampleB (n+1) q) := by
  have hv (r : ℕ) := Tracks.constant (h.theta (Z:=1) r (.inl rfl))
  have hu (r : ℕ) := Tracks.theta h hq r
  have ha := (Tracks.nat 12).mul ((hv 1).pow 2)
  have hb := (((Tracks.nat 4).mul (hv 1)).mul (hv 3)).sub ((Tracks.nat 3).mul ((hv 2).pow 2))
  have hx := ((hu 1).pow 2).sub ((hu 2).mul (hu 0))
  exact ⟨(ha.mul hx).add (hb.mul ((hu 0).pow 2)),ha.mul ((hu 0).pow 2)⟩

/-- The modular equations include an inverse invariant so every
quantity specialized on the right is integral in the local ring. -/
structure Sample (d : Disk) (n : ℕ) where
  N : ℂ → ℂ
  B : ℂ → ℂ
  A : ℂ
  numer : ∀ s : ℕ, Band d s (2*((s:ℤ)+1)^2) N
  denom : ∀ s : ℕ, Band d s (2*((s:ℤ)+1)^2) B
  numer_int : Band d 0 0 N
  denom_int : Band d 0 0 B
  intA : A ∈ d.V
  intN : N 0 ∈ d.V
  intB : B 0 ∈ d.V
  ne : B 0 ≠ 0
  inv : (48:ℂ)/B 0 ∈ d.V
  e₄ : d.At n (1728*(-2*A)^3*d.t⁻¹ - B 0^6*(1+768*d.t⁻¹)*(DiscPart.part n d.t/d.t))
  e₆ : d.At n (46656*(4*N 0^3+2*A*N 0)^2*d.t⁻¹ - B 0^6*(1-960*d.t⁻¹)*(DiscPart.part n d.t/d.t))
  jets : ∀ {L : ℕ} (i : Grid L) (r : ℕ), d.At n
    ((B 0)^(r+2*L) * iteratedDeriv r (termFn N B i) 0 - convolution N B A i r)

theorem sample_exists (d : Disk) (n : ℕ) : Nonempty (Sample d n) := by
  have he := true_jets
  obtain ⟨q,hq,h⟩ := Models.nome d n
  let N := sampleN (n+1) q
  let B := sampleB (n+1) q
  have hc (r : ℕ) := (h.theta (Z:=1) r (.inl rfl)).mem
  have hb (s : ℕ) := sample_band hc (sampling_band hq s (n+1))
  have hd := sample_band hc (sampling_int hq (n+1))
  obtain ⟨hN,hB⟩ := tracks_q h hq
  let a := accel N B
  have ha := hN.accel hB
  obtain ⟨h₀,h₀'⟩ := bottom_unit hq (n+1)
  refine ⟨⟨N,B,a,fun s => (hb s).1,fun s => (hb s).2,hd.1,hd.2,ha.mem,hN.value.mem,hB.value.mem,h₀,h₀',?_,?_,?_⟩⟩
  · have hg := ((Models.nat 1728).mul ((((Models.nat 2).neg).mul ha).pow 3)).mul Models.param
    have hv := ((hB.value.pow 6).mul (Models.one.add ((Models.nat 768).mul Models.param))).mul Models.disc
    refine hg.compare hv ?_
    filter_upwards [he,eventually_regular] with z hz hr
    change 1728*(-2*accel (num z) (den z))^3*(Delta.J z)⁻¹ =
      den z 0^6*(1+768*(Delta.J z)⁻¹)*Node.disc z
    rw [hz.1]
    field_simp
  · have hh := ((Models.nat 4).mul (hN.value.pow 3)).add (((Models.nat 2).mul ha).mul hN.value)
    have hg := ((Models.nat 46656).mul (hh.pow 2)).mul Models.param
    have hv := ((hB.value.pow 6).mul (Models.one.sub ((Models.nat 960).mul Models.param))).mul Models.disc
    refine hg.compare hv ?_
    filter_upwards [he,eventually_regular] with z hz hr
    change 46656*(4*num z 0^3+2*accel (num z) (den z)*num z 0)^2*(Delta.J z)⁻¹ =
      den z 0^6*(1-960*(Delta.J z)⁻¹)*Node.disc z
    rw [hz.2.1]
    field_simp
  intro L i r
  exact ((hB.value.pow _).mul ((hN.termFn hB i).coeff r)).compare (hN.convolution hB i r)
    (he.mono fun z hz => hz.2.2 i r)

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Legendre Legendre.CM DiscPart
noncomputable section

variable {d : Disk} {p n l : ℕ} {β b : ℂ}

private theorem cancel_clearance {u : ℕ} {X v y : ℂ} (hv : v∈d.V)
    (h : d.At n (X*d.t⁻¹-b^6*(1+v*d.t⁻¹)*y)) (hβ : d.At n (β-y))
    (hb : b≠0) (hb' : d.At (-(l:ℤ)) b⁻¹) (hu : u+6*l+1 ≤ n) :
    d.At u (X/b^6-(d.t+v)*β) := by
  have ht : d.At (-1) d.t := by simpa only [neg_neg,zpow_one] using d.gain (-1)
  have ht' := ht.add ((d.at_of_mem hv).mono (by decide : (-1:ℤ)≤0))
  have hh := (ht.mul (hb'.pow 6)).mul h
  have hj := ht'.mul hβ
  have he := (hh.mono (l:=(u:ℤ)) (by omega)).sub (hj.mono (l:=(u:ℤ)) (by omega))
  convert he using 1
  field_simp [d.ne]
  ring

theorem Sample.packet {t g h : ℂ} (ht : IsAlgebraic ℚ t)
    (hg : g^3=(4/3:ℂ)^3*(t+768)) (hh : h^2=(8/27:ℂ)^2*(t-960)) :
    ∃ A C : ℕ, 0 < C ∧ ∀ {d : Disk} {p n l : ℕ} {β : ℂ}, d.t = t →
      C ≤ l → A*(l+p+1) + 2 ≤ n → Sample d n → d.At n (β-part n t/t) →
      ∃ ν x : ℂ, (2*ν)^12=β ∧ 4*x^3=g*x+h ∧ Nonempty (Packet d p l ν x (-g/2)) := by
  obtain ⟨D,hD,hd⟩ := Disk.clear ht
  obtain ⟨U,hu⟩ := compatible ht hg hh
  refine ⟨2*U+6,6*D,by omega,fun {d p n l β} he hl hn S hβ => ?_⟩
  subst t
  let b := S.B 0
  let W := S.N 0/b
  let G := -2*S.A/b^2
  let H := (4*S.N 0^3+2*S.A*S.N 0)/b^3
  let u := U*(1+l+(p+l))
  have hb : b ≠ 0 := S.ne
  have hb' : d.At (-(l:ℤ)) b⁻¹ := by
    have he := (hd d rfl (a:=48) (m:=6) (by decide) (by decide)).scale S.inv
    convert he.mono (l:=-(l:ℤ)) (by omega) using 1
    unfold b
    ring
  have hW : W / d.t^l ∈ d.V := by
    have hv := hb'.scale S.intN
    simpa only [W,Disk.At,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_comm] using hv
  have hu' : u+6*l+1 ≤ n := by
    unfold u
    nlinarith only [hn,Nat.zero_le (U*p)]
  have hG : d.t^u*(1728*G^3-(d.t+768)*β) ∈ d.V := by
    have h₄ := cancel_clearance (natCast_mem d.V.toSubring 768) S.e₄ hβ hb hb' hu'
    rw [Disk.At,zpow_natCast] at h₄
    convert h₄ using 1
    unfold G b
    ring
  have hH : d.t^u*(46656*H^2-(d.t-960)*β) ∈ d.V := by
    have h₆ := S.e₆
    rw [sub_eq_add_neg 1,←neg_mul] at h₆
    have h₆ := cancel_clearance (d.V.toSubring.neg_mem (natCast_mem d.V.toSubring 960)) h₆ hβ hb hb' hu'
    rw [Disk.At,zpow_natCast] at h₆
    convert h₆ using 1
    unfold H b
    ring
  have hc : d.t^u*(4*W^3-G*W-H) ∈ d.V := by
    rw [show 4*W^3-G*W-H=0 by unfold W G H;ring,mul_zero]
    exact d.V.zero_mem
  obtain ⟨ν,x,hν,hx,ha,hx'⟩ := hu d.V d.pole (p+l) l β G H W (Disk.unit_at_disc (by omega) hβ).1 hW hG hH hc
  have he := Disk.frequency (by omega) hβ hν
  have hv : d.At (p+l:ℕ) (W-ν^2*x) := by simpa only [Disk.At,zpow_natCast] using hx'
  have hv' : d.At (p+l:ℕ) (G-ν^4*g) := by simpa only [Disk.At,zpow_natCast] using ha
  refine ⟨ν,x,hν,hx,⟨⟨S.N,S.B,S.A,S.numer,S.denom,S.numer_int,S.denom_int,S.intA,S.ne,hb',he.1,
    he.2.mono (by omega),?_,?_,fun i r => (S.jets i r).mono (by
      have hp : p ≤ n := by nlinarith only [hn,Nat.zero_le (U*(l+p+1))]
      omega)⟩⟩⟩
  · have he := (hv.scale S.intB).mono (l:=(p:ℤ)) (by omega)
    convert he using 1
    change S.N 0-b*ν^2*x = b*(W-ν^2*x)
    unfold W
    field_simp
  have h₁ : d.At (-(l:ℤ)) (2:ℂ)⁻¹ := (hd d rfl (a:=2) (m:=1) (by decide) (by decide)).mono (by omega)
  have he := ((hv'.scale (d.V.toSubring.pow_mem S.intB 2)).mul h₁.neg).mono (l:=(p:ℤ)) (by omega)
  convert he using 1
  change S.A - b^2*ν^4*(-g/2) = b^2*(G-ν^4*g)*(-(2:ℂ)⁻¹)
  unfold G
  field_simp
  ring

end
end ZilberPink.Schneider.Tate
