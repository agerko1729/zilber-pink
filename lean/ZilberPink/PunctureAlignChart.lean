import ZilberPink.PunctureAlignCriterion

/-!
# Analytic variation of the unmarked equation and actual frame on a tuple chart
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

def MotionAligns (V : Variation (AffineLine.model P) r) (x : punctured P) : Prop :=
  ∀ {k n l : ℕ} {p : Vec k} (C : Specialization.Chart p n) (A : Vec n → ℂ → Mat r)
    (L : Vec n → Mat r) (u : Vec n → Vec l) (d : Fin r → ℤ) (R : Realization V (A 0)),
    NormalSplit P (A 0) d → ConjugateReturn.initial x R = L 0 → AnalyticAt ℂ L 0 →
    ContinuousAt u 0 → Injective (u 0) → Finset.univ.image (u 0) = P →
    (∀ z ∉ P, AnalyticAt ℂ (Function.uncurry A) (0,z)) →
    (∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ p = C.g t →
      A t = conjugate σ (A 0) ∧ u t = σ ∘ u 0 ∧ L t = σ.toRingHom.mapMatrix (L 0)) →
    ∀ (S : Set (Path x x)), S.Finite → ∀ U ∈ 𝓝 (1 : Mat r), ∀ᶠ t in 𝓝 0,
      ∃ M ∈ U, M.det ≠ 0 ∧ ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0)

theorem BasedPresentation.chart_aligned (hp : BasedPresentation W v V x p)
    (hv : ∀ σ : ArithmeticAut, v (σ ∘ base h r p) = σ ∘ v (base h r p))
    (hu : ContinuousAt (v ∘ base h r) p) (hm : MotionAligns V x) (hs : S.Finite) : ChartAligned C W S := by
  let A := coeff W ∘ source C
  let L := FrameTuple.matrix h r ∘ C.g
  let u := v ∘ source C
  have ha : A 0 = coeff W (base h r p) := by simp only [A,source,Function.comp_apply,C.center]
  have he : L 0 = FrameTuple.matrix h r p := by simp only [L,Function.comp_apply,C.center]
  have h₀ : u 0 = v (base h r p) := by simp only [u,source,Function.comp_apply,C.center]
  have hR : ∃ R : Realization V (A 0), ConjugateReturn.initial x R = L 0 := by
    rw [ha,he];exact hp.realized
  obtain ⟨R,hR⟩ := hR
  have hL : AnalyticAt ℂ L 0 := (analytic_frame _).comp (active_analytic C W)
  have hU : ContinuousAt u 0 := hu.comp_of_eq C.analytic.continuousAt C.center
  have hd : scalarPart (active C (basis W) 0) = polePolynomial P := by
    change scalarPart (basis W (base h r (C.g 0))) = _
    rw [C.center];exact hp.denominator
  have hA (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ (Function.uncurry A) (0,z) := by
    have hf : AnalyticAt ℂ (fun t : Vec n × ℂ => (active C (basis W) t.1,t.2)) (0,z) :=
      ((active_analytic C W).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    have hb : AnalyticAt ℂ (fun t : Vec n × ℂ => system d l (active C (basis W) t.1,t.2)) (0,z) :=
      (analytic_system hd hz).comp_of_eq hf rfl
    have heq : (fun t : Vec n × ℂ => system d l (active C (basis W) t.1,t.2)) = Function.uncurry A :=
      funext fun t => system_mark _ _ _
    rwa [heq] at hb
  apply hm C A L u d R (ha.symm ▸ hp.normal) hR hL hU (h₀.symm ▸ hp.distinct) (by rw [h₀];exact hp.poles) hA _ S hs
  refine Eventually.of_forall fun t σ ht => ?_
  rw [ha,h₀,he]
  simp only [A,L,u,source,Function.comp_apply,← ht]
  exact ⟨coeff_act σ W _,hv σ,rfl⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
