import ZilberPink.PunctureAlignIntegral
import ZilberPink.PunctureMarksFinite

/-!
# Sufficient local alignment on the tuple chart for adjusting the integral frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open GaugeFamily

def ChartAligned (C : Specialization.Chart p n) (W : Slots d l → Ring h) (S : Set (Path x x)) : Prop :=
  let A := coeff W ∘ source C
  let L := FrameTuple.matrix h r ∘ C.g
  ∀ U ∈ 𝓝 (1 : Mat r), ∀ᶠ t in 𝓝 0, ∃ M ∈ U, M.det ≠ 0 ∧
    ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0)

variable (hp : BasedPresentation W v V x p) (hs : S.Finite) (hg : Generates S)
    (hv : ∀ σ : ArithmeticAut, punctures v (σ ∘ base h r p) = P.image σ)
    (hu : ContinuousAt (v ∘ base h r) p)

include hp hs hg hv hu in
theorem BasedPresentation.adjustable_of_chart (hC : ChartAligned C W S) : Adjustable W v x.val p := by
  obtain ⟨R,he⟩ := hp.realized
  have hJ : Tendsto (retract C) (𝓝 p) (𝓝 0) := by
    have h₀ : retract C p = 0 := sub_self _
    exact h₀ ▸ (retract_continuous C).tendsto p
  intro U hU
  obtain ⟨T,hT,hf⟩ := nearby_frames hU
  filter_upwards [hf,hJ.eventually (hC T hT),C.recover,
    hu.eventually (hg.moving hs hp.distinct hp.poles)] with y hf ha hr hm hy
  obtain ⟨M,hM,hdet,ha⟩ := ha
  obtain ⟨σ,rfl⟩ := hy
  have hb : C.g (retract C (σ ∘ p)) = σ ∘ p := hr (specializes_act σ p)
  simp only [source,Function.comp_apply,hb,C.center] at ha
  let L := FrameTuple.matrix h r (σ ∘ p)
  let b := base h r (σ ∘ p)
  have hL : L.det ≠ 0 := by
    change (σ.toRingHom.mapMatrix (FrameTuple.matrix h r p)).det ≠ 0
    rw [← he]
    exact ConjugateReturn.initial_map_det x R σ
  have hA : AnalyticOnNhd ℂ (coeff W b) (punctured (punctures v b)) := by
    change AnalyticOnNhd ℂ (coeff W (σ ∘ base h r p)) (punctured (punctures v (σ ∘ base h r p)))
    rw [hv,coeff_act]
    exact analytic_coeff_act σ W _ hp.denominator
  refine ⟨pack b (L*M),hf M hM,base_pack _ _,?_⟩
  rw [IntegralAt,base_pack,matrix_pack]
  apply integral_of_intertwiner (V:=V) hm hA hL hdet
  intro γ hγ
  rw [← R.returnMatrix_eq_betti γ]
  change _ = M * returnMatrix _ γ (ConjugateReturn.initial x R)
  rw [he]
  exact ha γ hγ


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
