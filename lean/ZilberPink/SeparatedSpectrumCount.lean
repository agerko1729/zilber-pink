import ZilberPink.SeparatedSpectrumGlobal

/-!
# Countably many tested arithmetic return values across all complex centers
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

local notation "k₀" => algebraicClosure ℚ ℂ

private def packetValues (d : Fin r → ℤ) (l b : ℕ) (v : Fin (size d l b 0) → k₀) (n : ℕ) : Set ℂ :=
  let a := fun i => (v i:ℂ)
  let P := Finset.univ.image (polesOf d l b 0 a)
  let W := primary d l b 0
  {t | (n:ℂ) ∉ P ∧ scalarPart (basis W a) = polePolynomial P ∧ t ∈ spectrumAt P n (coeff W a)}

private theorem packet_countable (d : Fin r → ℤ) (l b : ℕ) (v : Fin (size d l b 0) → k₀) (n : ℕ) :
    (packetValues d l b v n).Countable := by
  rcases (packetValues d l b v n).eq_empty_or_nonempty with he|⟨t,hn,hd,_⟩
  · rw [he];exact countable_empty
  let a := fun i => (v i:ℂ)
  let P := Finset.univ.image (polesOf d l b 0 a)
  have ha : AnalyticOnNhd ℂ (coeff (primary d l b 0) a) (punctured P) :=
    fun _ hz => (analytic_system hd hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact (spectrumAt_countable ha ⟨n,hn⟩).mono (fun _ h => h.2.2)

theorem countable_arithmeticValues : arithmeticValues.Countable := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {z | IsAlgebraic ℚ z} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  have hc : (⋃ (r : ℕ) (d : Fin r → ℤ) (l : ℕ) (b : ℕ) (v : Fin (size d l b 0) → k₀) (n : ℕ),
      packetValues d l b v n).Countable :=
    countable_iUnion fun r => countable_iUnion fun d => countable_iUnion fun l =>
      countable_iUnion fun b => countable_iUnion fun v => countable_iUnion fun n => packet_countable d l b v n
  apply hc.mono
  rintro z ⟨P,_,_,_,r,V,_,d,b,p,hp,M,t,ha,hz⟩
  let v := fun i => (⟨M.tuple t i,mem_algebraicClosure_iff.mpr (ha i)⟩ : k₀)
  obtain ⟨n,_,hn⟩ := defaultMark_spec P
  simp only [mem_iUnion]
  refine ⟨r,d,P.card,b,v,n,?_⟩
  change (n:ℂ) ∉ M.sites t ∧ scalarPart (basis (primary d P.card b 0) (M.tuple t)) = polePolynomial (M.sites t) ∧
    z ∈ spectrumAt (M.sites t) n (coeff (primary d P.card b 0) (M.tuple t))
  rw [← hn]
  exact ⟨M.ordinary t,model_denominator M hp.distinct hp.poles hp.denominator t,hz⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
