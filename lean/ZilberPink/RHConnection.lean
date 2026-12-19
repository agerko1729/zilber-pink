import ZilberPink.RHProduct
import ZilberPink.RHLattice

/-!
# The flat gauge equation suffices for reconstruction

Assume the isomorphisms to the rotated connections already act
as a circle grading in each fiber. Their differential equation
then implies both grading shifts and parallelism for the
connection obtained by subtracting the two one-forms.
-/

namespace ZilberPink.Coordinates

open HodgeRotation Filter
open scoped Matrix.Norms.Elementwise Topology

variable {d r : ℕ} {a : Fin r → ℤ} {H : Vec d → Mat r}
    {θ : Vec d → Vec d →ₗ[ℂ] Mat r} {η : Vec d → Vec d → Mat r}

/-- The equation in a flat marking for a gauge from the original
connection to its rotation by `z`. -/
def TwistedDifferential (a : Fin r → ℤ) (H : Vec d → Mat r)
    (θ : Vec d → Vec d →ₗ[ℂ] Mat r) (η : Vec d → Vec d → Mat r) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ z : Circle, let U := fun s => matrix a (H s) z
    DifferentiableAt ℝ U t ∧ ∀ v, fderiv ℝ U t v = difference z (θ t v) (η t v) * U t

theorem TwistedDifferential.rotation (h : TwistedDifferential a H θ η)
    (hb : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0) : RotationDifferential a H θ η := by
  let U := fun z t => matrix a (H t) z
  have hw : ∀ᶠ t in 𝓝 0, ∀ v (z : Circle),
      U z t * θ t v = (z : ℂ) • (θ t v * U z t) ∧
      U z t * η t v = (z : ℂ)⁻¹ • (η t v * U z t) := by
    filter_upwards [h, hb.eventually_nhds] with t hd ht v z
    refine weights_of_product (fun u => U u t) (θ t v) (η t v) ?_ z
    intro u w
    have he : U (u*w) =ᶠ[𝓝 t] (fun s => U u s * U w s) :=
      ht.mono fun s hs => HodgeRotation.mul a hs u w
    have hf := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
    rw [real_derivative_product (hd u).1 (hd w).1] at hf
    have hg (s : Circle) : fderiv ℝ (U s) t v = difference s (θ t v) (η t v) * U s t := (hd s).2 v
    change fderiv ℝ (U (u*w)) t v = U u t * fderiv ℝ (U w) t v + fderiv ℝ (U u) t v * U w t at hf
    rw [hg, hg, hg, he.self_of_nhds, ← mul_assoc, ← mul_assoc, ← add_mul] at hf
    have hi : U w t * U w⁻¹ t = 1 := by
      simp only [U, ← HodgeRotation.mul a ht.self_of_nhds, mul_inv_cancel, HodgeRotation.one a ht.self_of_nhds]
    simpa only [mul_assoc, hi, mul_one] using congrArg (· * U w⁻¹ t) hf
  refine ⟨hb, ?_, hw.mono (fun _ ht v z => (ht v z).1), hw.mono (fun _ ht v z => (ht v z).2)⟩
  intro z
  filter_upwards [h, hw] with t ht hw
  refine ⟨(ht z).1, fun v => ?_⟩
  rw [(ht z).2 v]
  change difference z (θ t v) (η t v) * U z t = (θ t v + η t v) * U z t - U z t * (θ t v + η t v)
  rw [difference, add_mul, add_mul, mul_add, (hw v z).1, (hw v z).2,
    smul_mul_assoc, smul_mul_assoc, sub_smul, sub_smul, one_smul, one_smul]
  abel

namespace LatticeAtlas.PointData

open Bundle

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {E : M.Points → Type*} [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] {L : LatticeAtlas M r E} (D : L.PointData)

theorem rotationCharts_of_twistedDifferential
    (h : ∀ x, ∃ (P : M.LocalPlot Set.univ x d) (θ : Vec d → Vec d →ₗ[ℂ] Mat r) (η : Vec d → Vec d → Mat r),
      TwistedDifferential D.label (D.H x ∘ P.g) θ η) : D.RotationCharts d := by
  intro x
  obtain ⟨P, θ, η, hh⟩ := h x
  refine ⟨P, θ, η, hh.rotation ?_⟩
  have hi : P.g 0 ∈ L.patch x := by rw [P.center]; exact L.covers x
  exact (P.plot.eventually_of_near (L.openPatch x _ hi)).mono fun _ hu => (D.polarized x _ hu).basis

end LatticeAtlas.PointData
end ZilberPink.Coordinates
