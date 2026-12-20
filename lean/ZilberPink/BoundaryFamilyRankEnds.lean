import ZilberPink.BoundaryFamilyNormal
import ZilberPink.InfinitesimalNormal

/-! Residues read directly from a split presentation. The gauges
are defined on the entire punctured end, even when the logarithmic
representative at zero is only known for each parameter separately. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneFlag PlaneVariation LogDegree DiskFlow Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {N : PolMat r} {A : ℂ → Mat r} {R : Mat r} {p c : ℂ} {d : Fin r → ℤ}

def AtZero (A : ℂ → Mat r) (R : Mat r) := NormalAt A 0 ∧ Tendsto (fun z => z • A z) (𝓝[≠] 0) (𝓝 R)

theorem atZero {G : ℂ → Mat r} (ha : AnalyticAt ℂ G 0) (hu : UnitSpectrum (G 0))
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z • A z = G z) : AtZero A (G 0) :=
  ⟨⟨G,ha,hu,by simpa only [sub_zero] using he⟩,
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.symm)⟩

theorem AtZero.rescale (h : AtZero A R) (hc : c ≠ 0) : AtZero (fun z => c • A (c*z)) R := by
  obtain ⟨⟨U,ha,hu,he⟩,ht⟩ := h
  simp only [sub_zero] at he
  have h₀ := tendsto_nhds_unique (ht.congr' he) (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hk : AnalyticAt ℂ (fun z => c*z) 0 := analyticAt_const.fun_mul analyticAt_id
  have h' : Tendsto (fun z => c*z) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => mul_ne_zero hc h⟩
  rw [h₀,←mul_zero c]
  apply atZero (G:=fun z => U (c*z)) (ha.comp_of_eq hk (mul_zero _)) (by simpa using hu)
  filter_upwards [h'.eventually he] with z hz
  rw [smul_smul,mul_comm z,hz]

theorem finite_residue (h : Clears P 1 N A) (hp : p ∈ P) (hn : NormalAt A p) :
    AtZero (fun z => A (p+z)) (Infinitesimal.residue P N p) := by
  let G := fun z => (poles (P.erase p) z)⁻¹ • evaluate N z
  have hg := (poles_ne_zero (P.erase p) p).mpr (Finset.notMem_erase _ _)
  have ha : AnalyticAt ℂ G p := ((analyticAt_poles _ _).inv hg).fun_smul (frobenius_analytic (analytic_evaluate N p))
  have hk : AnalyticAt ℂ (fun z : ℂ => p+z) 0 := analyticAt_const.add analyticAt_id
  have h₀ : G (p+0) = Infinitesimal.residue P N p := by rw [add_zero];rfl
  rw [←h₀]
  apply atZero (G:=fun z => G (p+z)) (ha.comp_of_eq hk (add_zero _)) (by change UnitSpectrum (G (p+0)); rw [h₀];exact (normalAt_iff h hp).mp hn)
  have ht : Tendsto (fun z : ℂ => p+z) (𝓝[≠] 0) (𝓝 p) := by
    simpa using hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually ((P.erase p).finite_toSet.isClosed.isOpen_compl.eventually_mem
    (Finset.notMem_erase _ _)),self_mem_nhdsWithin] with z hz hn
  have hne : p+z ≠ p := fun he => hn (add_eq_left.mp he)
  have hu : p+z ∉ P := fun h => hz (Finset.mem_erase.mpr ⟨hne,h⟩)
  dsimp only [G]
  rw [h _ hu,pow_one,smul_smul,
    ←show poles (P.erase p) (p+z) * (p+z-p) = poles P (p+z) from Finset.prod_erase_mul _ _ hp,
    inv_mul_cancel_left₀ ((poles_ne_zero _ _).mpr hz),add_sub_cancel_left]

theorem scale_basis (d : Fin r → ℤ) {z : ℂ} (hz : z ≠ 0) : (scale d z).det ≠ 0 := by
  rw [scale,det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ hz

theorem scale_analytic (d : Fin r → ℤ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (scale d) z :=
  (show DifferentiableOn ℂ (scale d) {0}ᶜ from fun _ h => (deriv_scale _ h).differentiableAt.differentiableWithinAt).analyticAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)

def endSystem (d : Fin r → ℤ) (A : ℂ → Mat r) (z : ℂ) :=
  z⁻¹ • indices d + scale d z * atInfinity A z * (scale d z)⁻¹

theorem endEquation {z : ℂ} (hz : z ≠ 0) : Between (atInfinity A) (endSystem d A) (scale d) z := by
  apply (deriv_scale d hz).congr_deriv
  rw [endSystem,add_mul,smul_mul_assoc,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (scale_basis d hz)),
    mul_one,add_sub_cancel_right]

theorem last_residue (h : Clears P 1 N A) (hd : Profile d ((P.card:ℤ)-1) N) (hn : NormalSplit P A d) :
    AtZero (endSystem d A) (indices d - topMatrix d P.card N) := by
  obtain ⟨B,hb,hs,he⟩ := hn.endValue
  rw [←hd.end_eq h hb he]
  apply atZero (G:=fun t => indices d - B t) (analyticAt_const.sub hb) hs
  have hu : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * B t i j :=
    eventually_all.mpr fun i => eventually_all.mpr (he i)
  filter_upwards [self_mem_nhdsWithin,hu] with t ht hu
  have hz : t ≠ 0 := ht
  have he : scale d t * atInfinity A t = -t⁻¹ • (B t * scale d t) := by
    ext i j
    simp only [scale,atInfinity,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,hu]
    rw [zpow_sub₀ hz,zpow_add₀ hz,zpow_one]
    field_simp [zpow_ne_zero _ hz]
  rw [endSystem,he,smul_mul_assoc,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (scale_basis d hz)),mul_one,
    neg_smul,←sub_eq_add_neg,←smul_sub,smul_inv_smul₀ hz]

end
end ZilberPink.Fuchsian.BoundaryFamily
