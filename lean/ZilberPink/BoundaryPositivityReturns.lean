import ZilberPink.FirstMonodromyComparison

/-! Intertwining a generating system of returns suffices on an arbitrary
open path-connected region, in particular on a punctured disk. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set Fuchsian.DiskFlow Fuchsian.Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {D : Set ℂ} {x : D} {S : Set (Path x x)} {A B G H : ℂ → Mat r} {M : Mat r}

private theorem between_endpoint (ho : IsOpen D) (ha : AnalyticOnNhd ℂ A D)
    (hb : AnalyticOnNhd ℂ B D) (hg : ∀ z ∈ D, Between A B G z) {y : D} (γ : Path x y) :
    (comparisonTable ha hb).transport.move γ (G x.val) = G y.val := by
  have he : Along (Between A B) γ (fun s => G (γ s).val) := fun t =>
    ⟨G,(ho.eventually_mem (γ t).property).mono hg,Eventually.of_forall fun _ => rfl⟩
  simpa only [γ.source,γ.target] using (comparisonTable ha hb).endpoint he

theorem eqOn_of_mark [PathConnectedSpace D] (ho : IsOpen D) (ha : AnalyticOnNhd ℂ A D)
    (hb : AnalyticOnNhd ℂ B D) (hg : ∀ z ∈ D, Between A B G z)
    (hh : ∀ z ∈ D, Between A B H z) (he : G x.val = H x.val) : EqOn G H D := by
  intro z hz
  let γ := PathConnectedSpace.somePath x (⟨z,hz⟩ : D)
  exact (between_endpoint ho ha hb hg γ).symm.trans (he ▸ between_endpoint ho ha hb hh γ)

theorem exists_between [PathConnectedSpace D] (ho : IsOpen D) (hs : Generates S)
    (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) (hd : M.det ≠ 0)
    (he : ∀ γ ∈ S, returnMatrix B γ 1 * M = M * returnMatrix A γ 1) :
    ∃ G, G x.val = M ∧ ∀ z ∈ D, Between A B G z ∧ (G z).det ≠ 0 := by
  let C := comparisonTable ha hb
  have h₁ : (1 : Mat r).det ≠ 0 := by simp
  have ht (y : D) (γ : Path x y) :
      C.transport.move γ M = (linearTable hb).transport.move γ 1 * M *
        ((linearTable ha).transport.move γ 1)⁻¹ := by
    simpa only [one_mul,inv_one,mul_one] using comparison_transport ha hb γ 1 M 1 h₁
  have hf : ∀ γ : Path x x, C.transport.move γ M = M := by
    apply (hs.fixed C M).mpr
    intro γ hγ
    have h := he γ hγ
    simp only [returnMatrix_eq_transport ha,returnMatrix_eq_transport hb,inv_one,one_mul] at h
    rw [ht,h,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (transported_det ha γ h₁)),mul_one]
  obtain ⟨G,hG,h₀⟩ := C.global ho M hf fun z _ U V hUV hg => by
    unfold Between
    rw [hUV.self_of_nhds]
    exact hg.congr_of_eventuallyEq hUV
  refine ⟨G,h₀,fun z hz => ⟨hG z hz,?_⟩⟩
  let γ := PathConnectedSpace.somePath x (⟨z,hz⟩ : D)
  have hh : G z = C.transport.move γ M := by rw [← h₀];exact (between_endpoint ho ha hb hG γ).symm
  rw [hh,ht,det_mul,det_mul]
  exact mul_ne_zero (mul_ne_zero (transported_det hb γ h₁) hd)
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (transported_det ha γ h₁))).ne_zero

end
end ZilberPink.Coordinates.BoundaryPositivity
