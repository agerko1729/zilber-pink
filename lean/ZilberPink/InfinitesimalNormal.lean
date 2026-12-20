import ZilberPink.InfinitesimalResidues

/-!
# A finite spectral criterion on the splitting stratum
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

variable {q : Polynomial ℂ} {m : ℤ} {f g : ℂ → ℂ}

def topMatrix (d : Fin r → ℤ) (m : ℤ) (N : PolMat r) : Mat r :=
  fun i j => topValue (m-1+d i-d j) (N i j)

theorem Profile.fitted (hd : Profile d ((P.card:ℤ)-1) N) (ha : Clears P 1 N A) : Fitted P A d := by
  refine fun i j => ⟨N i j,fun t ht => ?_,fun hn => by have := hd i j hn;omega⟩
  change evaluate N t i j = _
  rw [ha t ht,pow_one,Matrix.smul_apply,smul_eq_mul]

theorem Profile.end_eq (hd : Profile d ((P.card:ℤ)-1) N) (ha : Clears P 1 N A)
    (hB : AnalyticAt ℂ B 0) (he : ∀ i j, Leading (fun t => A t i j) (1+d j-d i) (fun t => B t i j)) :
    B 0 = topMatrix d P.card N := by
  ext i j
  unfold topMatrix
  rw [show (P.card:ℤ)-1+d i-d j = P.card-(1+d j-d i) by omega]
  refine leading_value (P := P) (q := N i j) (fun t ht => ?_) (fun hn => by have := hd i j hn;omega)
    (analytic_entry hB i j) (he i j)
  change evaluate N t i j = _
  rw [ha t ht,pow_one,Matrix.smul_apply,smul_eq_mul]

/-- In the convention Y'=AY the residue at infinity is the
diagonal splitting degree minus the matrix of top coefficients. -/
theorem normal_iff (hd : Profile d ((P.card:ℤ)-1) N) (ha : Clears P 1 N A) :
    NormalSplit P A d ↔ (∀ p ∈ P, UnitSpectrum (residue P N p)) ∧
      UnitSpectrum (indices d - topMatrix d P.card N) := by
  constructor
  · intro h
    obtain ⟨B,hb,he,hk⟩ := h.endValue
    exact ⟨fun p hp => (normalAt_iff ha hp).mp (h.finite p hp),hd.end_eq ha hb hk ▸ he⟩
  rintro ⟨hf,hi⟩
  have h := hd.fitted ha
  refine ⟨h,fun p hp => (normalAt_iff ha hp).mpr (hf p hp),?_⟩
  choose b he hb using fun i j => (h i j).leading
  let B : ℂ → Mat r := fun t i j => b i j t
  have hh : AnalyticAt ℂ B 0 := analytic_entries hb
  exact ⟨B,hh,by rw [hd.end_eq ha hh he]; exact hi,he⟩

theorem normal_congr (h : NormalSplit P A d) (he : ∀ t ∉ P, A t = B t) : NormalSplit P B d := by
  obtain ⟨N,hn,hd⟩ := exists_clears h.fitted
  have hb : Clears P 1 N B := fun t ht => by rw [hn t ht,he t ht]
  exact (normal_iff hd hb).mpr ((normal_iff hd hn).mp h)

end Infinitesimal
end
end ZilberPink.Fuchsian
