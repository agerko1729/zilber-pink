import ZilberPink.FlatFormTransverse
import ZilberPink.BoundaryPositivityOrbit

/-!
# Orthogonality of the filtration in de Rham coordinates
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FlatForm

open Matrix LogDegree AffineLine
variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {z : ℂ}

open PlaneVariation PuncturedLine PlaneFlag
variable {V : Variation (model P) r} {R : Realization V A} {T : ℂ → Mat r}

theorem isotropic_entry {a : Fin r → ℤ} {w : ℤ} {B : Mat r} {U : Matrix (Fin r) (Fin r) ℚ}
    (h : BoundaryPositivity.Isotropic w a U B) {i j : Fin r} (hi : w < a i + a j) :
    (B.transpose * U.map (algebraMap ℚ ℂ) * B) i j = 0 := by
  have ht : B.col j ∈ step a B (w+1-a i) := by
    obtain ⟨v,hv,he⟩ := column_mem_step a B j
    refine ⟨v,fun k hk => hv k ?_,he⟩
    change ¬ w+1-a i ≤ a k at hk
    change ¬ a j ≤ a k
    omega
  have he := h (a i) _ _ (column_mem_step a B i) ht
  rw [pairing_eq_dotProduct] at he
  rw [mul_assoc]
  exact he

theorem Adapted.isotropic (h : Adapted R T) (hz : z ∉ P) {i j : Fin r}
    (hi : V.weight < V.label i + V.label j) :
    ((T z).transpose * form R z * T z) i j = 0 := by
  let x := of z hz
  let B := flat R T x z
  have hk : ∀ p, step V.label B p = step V.label (V.H x x) p := by
    have ht := (h.flat_steps x).self_of_nhds.2
    rw [line_coord] at ht
    exact ht
  have hs : BoundaryPositivity.Isotropic V.weight V.label (V.Q x) B := by
    intro p v u hv hu
    rw [hk] at hv hu
    exact BoundaryPositivity.isotropic_of_polarized (V.polarized _ _ (V.covers x)).mem_polarizedFrames p v u hv hu
  have he := isotropic_entry hs hi
  rw [form_of R hz]
  simpa only [B,flat,transform,Q,transpose_mul,mul_assoc] using he

end FlatForm
end
end ZilberPink.Fuchsian
