import ZilberPink.FirstMonodromyComparisonChart
import ZilberPink.FirstMonodromyGenerators
import ZilberPink.ACXEnds
import ZilberPink.ACXInverse

/-! Intertwiners of the return matrices extend to horizontal morphisms on
the punctured line. With logarithmic ends these morphisms are regular. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Matrix PathCover
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B F : ℂ → Mat r} {L N : Mat r}
  {x y : punctured P} {S : Set (Path x x)}

theorem transported_det {D : Set ℂ} {u v : D} (ha : AnalyticOnNhd ℂ A D)
    (γ : Path u v) (hL : L.det ≠ 0) : ((linearTable ha).transport.move γ L).det ≠ 0 := by
  obtain ⟨f,h,h₀,h₁⟩ := (linearTable ha).transport.continuation γ L
  rw [←h₁]
  exact h.linear_det ha (h₀.symm ▸ hL) 1

theorem horizontal_endpoint (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) (h : Horizontal P A B F) (γ : Path x y) :
    (comparisonTable ha hb).transport.move γ (F x.val) = F y.val := by
  have he : Along (Between A B) γ (fun s => F (γ s).val) := fun t =>
    ⟨F,((isOpen_punctured P).eventually_mem (γ t).property).mono h,Eventually.of_forall fun _ => rfl⟩
  simpa only [γ.source,γ.target] using (comparisonTable ha hb).endpoint he

private theorem fixed_iff_intertwines (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) (hL : L.det ≠ 0) (hN : N.det ≠ 0) (M : Mat r)
    (γ : Path x x) :
    (comparisonTable ha hb).transport.move γ (N * M * L⁻¹) = N * M * L⁻¹ ↔
      returnMatrix B γ N * M = M * returnMatrix A γ L := by
  rw [comparison_transport ha hb γ L M N hL,returnMatrix_eq_transport ha,returnMatrix_eq_transport hb]
  let U := (linearTable ha).transport.move γ L
  let V := (linearTable hb).transport.move γ N
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr (transported_det ha γ hL)
  have hn := isUnit_iff_ne_zero.mpr hN
  change V * M * U⁻¹ = N * M * L⁻¹ ↔ N⁻¹ * V * M = M * (L⁻¹ * U)
  constructor
  · intro h
    have hh := congrArg (fun X => N⁻¹ * X * U) h
    simpa only [mul_assoc,U.nonsing_inv_mul hU,mul_one,N.nonsing_inv_mul_cancel_left _ hn] using hh
  intro h
  have hh := congrArg (fun X => N * X * U⁻¹) h
  simpa only [mul_assoc,U.mul_nonsing_inv hU,mul_one,N.mul_nonsing_inv_cancel_left _ hn] using hh

theorem Generates.intertwines_iff_horizontal (hs : Generates S)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (hL : L.det ≠ 0) (hN : N.det ≠ 0) (M : Mat r) :
    (∀ γ ∈ S, returnMatrix B γ N * M = M * returnMatrix A γ L) ↔
      ∃ F, Horizontal P A B F ∧ F x.val = N * M * L⁻¹ := by
  letI := pathConnected_punctured P
  let C := comparisonTable ha hb
  constructor
  · intro h
    have he := (hs.fixed C (N * M * L⁻¹)).mpr fun γ hγ =>
      (fixed_iff_intertwines ha hb hL hN M γ).mpr (h γ hγ)
    refine C.global (isOpen_punctured P) _ he fun z _ U V hUV hg => ?_
    unfold Between
    rw [hUV.self_of_nhds]
    exact hg.congr_of_eventuallyEq hUV
  rintro ⟨F,hF,h₀⟩ γ _
  apply (fixed_iff_intertwines ha hb hL hN M γ).mp
  rw [←h₀]
  exact horizontal_endpoint ha hb hF γ

theorem horizontal_det (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) (hF : Horizontal P A B F)
    (x : punctured P) (hd : (F x.val).det ≠ 0) : ∀ z ∉ P, (F z).det ≠ 0 := by
  letI := pathConnected_punctured P
  intro z hz
  let γ := PathConnectedSpace.somePath x (⟨z,hz⟩ : punctured P)
  have h₁ : (1 : Mat r).det ≠ 0 := by simp
  have he := comparison_transport ha hb γ 1 (F x.val) 1 h₁
  rw [one_mul,inv_one,mul_one,horizontal_endpoint ha hb hF] at he
  rw [he,det_mul,det_mul]
  exact mul_ne_zero (mul_ne_zero (transported_det hb γ h₁) hd)
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (transported_det ha γ h₁))).ne_zero

theorem Generates.return_eq_iff_comparison (hs : Generates S)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (hL : L.det ≠ 0) (hN : N.det ≠ 0) :
    (∀ γ ∈ S, returnMatrix A γ L = returnMatrix B γ N) ↔
      ∃ F, Horizontal P A B F ∧ F x.val = N * L⁻¹ ∧ ∀ z ∉ P, (F z).det ≠ 0 := by
  have hh := hs.intertwines_iff_horizontal ha hb hL hN 1
  simp only [mul_one,one_mul] at hh
  constructor
  · intro h
    obtain ⟨F,hF,h₀⟩ := hh.mp fun γ hγ => (h γ hγ).symm
    refine ⟨F,hF,h₀,horizontal_det ha hb hF x ?_⟩
    rw [h₀,det_mul]
    exact mul_ne_zero hN (L.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hL)).ne_zero
  rintro ⟨F,hF,h₀,_⟩ γ hγ
  exact (hh.mpr ⟨F,hF,h₀⟩ γ hγ).symm

theorem Generates.return_eq_iff_regular (hs : Generates S)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P))
    (hA : LogarithmicEnds P A) (hB : LogarithmicEnds P B) (hL : L.det ≠ 0) (hN : N.det ≠ 0) :
    (∀ γ ∈ S, returnMatrix A γ L = returnMatrix B γ N) ↔
      ∃ F, Horizontal P A B F ∧ F x.val = N * L⁻¹ ∧ (∀ z ∉ P, (F z).det ≠ 0) ∧
        Regular P F ∧ Regular P (fun z => (F z)⁻¹) := by
  rw [hs.return_eq_iff_comparison ha hb hL hN]
  constructor
  · rintro ⟨F,hF,h₀,hd⟩
    exact ⟨F,hF,h₀,hd,hF.regular_of_logarithmicEnds hA hB,
      (hF.inverse hd).regular_of_logarithmicEnds hB hA⟩
  rintro ⟨F,hF,h₀,hd,_⟩
  exact ⟨F,hF,h₀,hd⟩

end
end ZilberPink.Fuchsian.Infinitesimal
