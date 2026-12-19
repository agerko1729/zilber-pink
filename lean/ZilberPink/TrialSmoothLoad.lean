import ZilberPink.TrialSmoothDistortion
import ZilberPink.TrialSmoothCartan

/-!
# Writing the moved density in two bounded directions on the fixed sheet
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

variable {U : Set ℂ} (Q : Deformation U) (t : ℂ) (L : Sheet X) {z : ℂ}

theorem load_sheet (hz : z ∈ L.region) :
    Q.load H t z = |(fderiv ℝ (Q.e t) z).det| *
      (cost H L z (direction Q t z 1) + cost H L z (direction Q t z Complex.I)) := by
  let f := Q.e t
  let M := H.value ∘ L.lift
  let T := moveSheet L f
  have ht : f z ∈ T.region := mem_image_of_mem _ hz
  have hh := ((Q.reference H t).local_lift T.lift ((T.cont _ ht).continuousAt (T.open_region.mem_nhds ht))
    ((T.open_region.eventually_mem ht).mono T.proj)).2.symm
  have hk : (Q.reference H t).value ∘ T.lift = M ∘ f.symm := rfl
  have hg : DifferentiableAt ℝ M (f.symm (f z)) := by
    rw [f.symm_apply_apply]
    exact (sheet_smooth H L hz).differentiableAt one_ne_zero
  have hd := fderiv_comp (f z) hg ((Q.inv t).differentiable (by simp) _)
  rw [f.symm_apply_apply] at hd
  unfold Deformation.load
  rw [hh,hk]
  apply congrArg (fun a : ℝ => |(fderiv ℝ f z).det| * a)
  change cartanSq (M (f.symm (f z))) (fderiv ℝ (M ∘ f.symm) (f z) 1) +
    cartanSq (M (f.symm (f z))) (fderiv ℝ (M ∘ f.symm) (f z) Complex.I) = _
  rw [f.symm_apply_apply]
  have h (v : ℂ) : cartanSq (M z) (fderiv ℝ (M ∘ f.symm) (f z) v) =
      cost H L z (direction Q t z v) :=
    congrArg (cartanSq (M z)) (DFunLike.congr_fun hd v)
  exact congrArg₂ (· + ·) (h 1) (h Complex.I)


theorem load_off (n : ℕ) (hz : z ∈ X.base) (hb : z ∉ tsupport B.f) :
    Q.load (approx H B n) t z = Q.load H t z := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  obtain ⟨T,ht,_⟩ := exists_sheet_at (X := X) p
  have he : z ∈ T.region := (show X.z p = z from congrArg Subtype.val hp) ▸ ht
  have h : (approx H B n).value ∘ T.lift =ᶠ[𝓝 z] H.value ∘ T.lift := by
    filter_upwards [T.open_region.eventually_mem he,(isClosed_tsupport _).isOpen_compl.eventually_mem hb] with y hy hv
    exact approx_off H B n _ (by rwa [T.proj y hy])
  have h₀ : (approx H B n).value (T.lift z) = H.value (T.lift z) := h.eq_of_nhds
  rw [load_sheet _ Q t T he,load_sheet _ Q t T he]
  simp only [cost,h₀,h.fderiv_eq]

theorem load_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (U : Set ℂ) (Q : Deformation U) t z,
      z ∈ tsupport B.f → Q.load (approx H B n) t z - Q.load H t z ≤ ε := by
  filter_upwards [cost_uniform H B B.compact B.inside (show 0 < ε/16 by positivity)] with n hn V R s y hy
  obtain ⟨T,ht,h⟩ := hn y hy
  rw [load_sheet _ R s T ht,load_sheet _ R s T ht,← mul_sub]

  have h₁ := h _ (direction_mem R s y 1 norm_one)
  have h₂ := h _ (direction_mem R s y Complex.I Complex.norm_I)
  calc
    _ ≤ |(fderiv ℝ (R.e s) y).det| * (ε/8) := mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (abs_nonneg _)
    _ ≤ 8*(ε/8) := mul_le_mul_of_nonneg_right (jacobian_le R s y) (by positivity)
    _ = ε := by ring

end
end ZilberPink.Energy.TrialSmooth
