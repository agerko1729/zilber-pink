import ZilberPink.LegendrePeriod
import ZilberPink.AffinePowerFlag
import ZilberPink.ENPeriod
import ZilberPink.MXSlots
import ZilberPink.EALow

/-! A Legendre parameter with nonzero derivative on the flag kernel increases the rank. -/

namespace ZilberPink.Coordinates.Variation

open Filter Set Function Module
open scoped Topology

noncomputable section
variable {B : ModelObj} {x : B.X} {d r s : ℕ} (L : B.M.LocalPlot univ x d)

private theorem legendre_gain (A : Legendre.Parameter B.M) {v : Vec d}
    (hv : fderiv ℂ (A.f ∘ L.g) 0 v ≠ 0) :
    ∃ K : Vec d → Mat 4, HorizontalFrame A.variation.endomorphisms.label
      (A.variation.endomorphisms.H x ∘ L.g) K ∧ v ∉ flagKernel A.variation.endomorphisms.label K := by
  have hi : L.g 0 ∈ A.charts.patch x := by rw [L.center]; exact A.charts.covers x
  let F := fun t => UpperCharts.frame (A.charts.value x (L.g t)) 0
  have hF : HorizontalFrame A.variation.label (A.variation.H x ∘ L.g) F := A.charts.horizontal_chart L.plot hi
  have hp := L.plot.eventually_of_near (A.variation.openPatch x _ hi)
  refine ⟨_,EndHodge.horizontalFrame hF (hp.mono fun _ h => (A.variation.polarized _ _ h).basis),?_⟩
  change v ∉ flagKernel (EndHodge.label A.variation.label) (fun t => EndHodge.action (F t))
  rw [EndHodge.flagKernel_action _ hF.analytic hF.flags.self_of_nhds.1]
  intro h
  have he := (UpperCharts.step_one _ _ _).mp (h 0)
  change fderiv ℂ ((A.sheet x).value ∘ (A.f ∘ L.g)) 0 v =
    A.charts.value x (L.g 0) * fderiv ℂ (fun _ : Vec d => (1 : ℂ)) 0 v at he
  rw [fderiv_const_apply,ContinuousLinearMap.zero_apply,mul_zero,
    fderiv_comp (f := A.f ∘ L.g) 0 ((A.sheet x).analytic_value hi).differentiableAt (A.analytic d _ L.plot).differentiableAt,
    ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv,smul_eq_mul] at he
  exact mul_ne_zero hv ((A.sheet x).deriv_value_ne hi) he

private theorem rank_gain {a : Fin r → ℤ} {b : Fin s → ℤ} {F : Vec d → Mat r} {G : Vec d → Mat s}
    (hF : (F 0).det ≠ 0) (hG : (G 0).det ≠ 0) {v : Vec d} (hv : v ∈ flagKernel a F)
    (hn : v ∉ flagKernel b G) :
    flagRank a F < flagRank (Fin.append a b) (fun t => HodgeSum.block (F t) (G t)) := by
  let Z := flagDerivative (Fin.append a b) (fun t => HodgeSum.block (F t) (G t))
  have hZ : (HodgeSum.block (F 0) (G 0)).det ≠ 0 := by rw [HodgeSum.block_det]; exact mul_ne_zero hF hG
  have hk (u) : u ∈ Z.ker ↔ u ∈ (flagDerivative a F).ker ∧ u ∈ flagKernel b G := by
    rw [LinearMap.mem_ker,LinearMap.mem_ker,flagDerivative_eq_zero_iff hF]
    unfold Z
    rw [flagDerivative_eq_zero_iff (B := fun t => HodgeSum.block (F t) (G t)) hZ,HodgeSum.flagKernel_block]
    rfl
  have hl : Z.ker < (flagDerivative a F).ker := lt_of_le_of_ne (fun u hu => ((hk u).mp hu).1)
    (fun he => hn ((hk v).mp (he.symm ▸ (show v ∈ (flagDerivative a F).ker from
      (flagDerivative_eq_zero_iff hF v).mpr hv))).2)
  have hh := Submodule.finrank_lt_finrank_of_lt hl
  have h := Z.finrank_range_add_finrank_ker
  have h' := (flagDerivative a F).finrank_range_add_finrank_ker
  change finrank ℂ (flagDerivative a F).range < finrank ℂ Z.range
  omega

/-- Add at most `m` Legendre endomorphism systems to separate every tangent direction. -/
theorem complete_flag_rank (h : ∀ v : Vec d, v ≠ 0 → ∃ A : Legendre.Parameter B.M,
    fderiv ℂ (A.f ∘ L.g) 0 v ≠ 0) (m : ℕ) (V : Variation B.M r) (hw : V.weight = 0)
    {F : Vec d → Mat r} (hF : HorizontalFrame V.label (V.H x ∘ L.g) F)
    (hd : d ≤ flagRank V.label F + m) :
    ∃ (s : ℕ) (W : Variation B.M s) (K : Vec d → Mat s),
      HorizontalFrame W.label (W.H x ∘ L.g) K ∧ flagRank W.label K = d ∧
      (∀ Z, V.data.a Z ≤ W.data.a Z) ∧ ∀ Z, W.data.a Z ≤ V.data.a Z + m := by
  induction m generalizing r with
  | zero =>
    have ht := (flagDerivative V.label F).finrank_range_add_finrank_ker
    simp only [Vec,finrank_pi,Fintype.card_fin] at ht
    exact ⟨r,V,F,hF,by unfold flagRank at hd ⊢; omega,fun _ => le_rfl,fun _ => by simp⟩
  | succ m ih =>
    by_cases ht : flagKernel V.label F ⊆ {0}
    · exact ⟨r,V,F,hF,flagRank_eq_dim hF.flags.self_of_nhds.1 ht,fun _ => le_rfl,fun _ => by omega⟩
    obtain ⟨v,hv,hn⟩ := not_subset.mp ht
    obtain ⟨A,hA⟩ := h v hn
    obtain ⟨G,hG,hv'⟩ := legendre_gain L A hA
    have he : V.weight = A.variation.endomorphisms.weight := hw
    let S := V.directSum A.variation.endomorphisms he
    let J := fun t => HodgeSum.block (F t) (G t)
    have hg : flagRank V.label F < flagRank S.label J := rank_gain hF.flags.self_of_nhds.1 hG.flags.self_of_nhds.1 hv hv'
    have hj : HorizontalFrame S.label (S.H x ∘ L.g) J := hF.block hG
    obtain ⟨s,W,K,hK,hr,hlo,hz⟩ := ih S hw hj (by omega)
    refine ⟨s,W,K,hK,hr,fun Z => ((V.directSum_quotient_left _ he).orbit_le Z).trans (hlo Z),fun Z => ?_⟩
    have hh : S.data.a Z ≤ V.data.a Z + A.variation.endomorphisms.data.a Z := V.directSum_domain_le _ he Z
    rw [endomorphisms_orbit] at hh
    have ha := A.variation.domain_le_one Z
    have hl := hz Z
    omega

end
end ZilberPink.Coordinates.Variation
