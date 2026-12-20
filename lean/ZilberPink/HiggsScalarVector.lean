import ZilberPink.HiggsScalarTame
import ZilberPink.HiggsScalarInvariant
import ZilberPink.GaugeCorrectionVector

/-!
# Filtered comparisons from unfiltered arithmetic models
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation AffineLine FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {F : Global V (line_curve P)}
    {B G : ℂ → Mat r} (h : ArithmeticComparison F B G) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (ha : F.Adapted) (hv : HiggsGerm.EndVanishing V)

include h hp ha hv in
theorem ArithmeticComparison.upper_at {t : ℂ} (ht : t ∉ P) (hu : IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    upper V.label (conjugate σ G t * (G t)⁻¹) := by
  rw [conjugate,ArithmeticAut.fix σ.symm hu]
  refine invariant_upper (h.det _ ht) (fun δ => ?_) σ
  obtain ⟨H,hh⟩ := exists_fieldComparison F δ ha h
  have he := F.realization.preserves_of_infinitesimal hv (fun _ hz => (hh.analytic _ hz).differentiableAt)
    hh.lowers (fun q => hh.tame q hp ha h) (of t ht)
  rw [← hh.logarithm t ht hu]
  refine (upper_iff _).mpr fun p => ?_
  specialize he p
  rw [F.adapted_filtration ha] at he
  exact he

include h hp in
theorem ArithmeticComparison.conjugated (σ : ArithmeticAut) :
    Horizontal P B (conjugate σ F.connection) (conjugate σ G) := by
  intro t ht
  have he := h.ode.conjugated h.regular hp σ t ht
  have hb : conjugate σ B t = B t := by
    rw [conjugate,← h.arithmetic σ _ (off_arithmetic hp σ.symm ht),σ.apply_symm_apply]
  rwa [hb] at he

include h hp ha hv in
theorem ArithmeticComparison.vector (σ : ArithmeticAut) :
    VectorIso P V.label F.connection (conjugate σ F.connection) := by
  let K := fun t => conjugate σ G t * (G t)⁻¹
  have hk : Horizontal P F.connection (conjugate σ F.connection) K :=
    (h.conjugated hp σ).comp (h.ode.inverse h.det)
  refine ⟨K,hk,?_,?_⟩
  · intro t ht
    have hi := h.det (σ.symm t) (off_arithmetic hp σ.symm ht)
    have he : (conjugate σ G t).det = σ (G (σ.symm t)).det := (σ.toRingHom.map_det _).symm
    rw [show K t = _ from rfl,det_mul,he]
    exact mul_ne_zero ((map_ne_zero σ).mpr hi) ((isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (h.det t ht))).ne_zero)
  intro t ht i j hij
  exact eq_of_dense ((LogDegree.entry i j).continuous.continuousAt.comp (hk t ht).continuousAt) continuousAt_const
    ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun _ hz hu => h.upper_at hp ha hv hz hu σ i j hij)

end
end ZilberPink.ArithmeticDerivation
