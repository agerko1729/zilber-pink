import ZilberPink.SpectraSpecialPath
import ZilberPink.TupleOrbitClosure

/-!
# Loop traces at every specialization, including singular and collision parameters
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

namespace IntegerCertificate
open ArithmeticDerivation.IntegerRelations

open ScottMotion ScottMotion.SeparatedSpectrum GaugeFamily ConjugateReturn
variable {s t : Vec h} {D : Finset ℂ}

theorem Avoids.act (hD : Avoids (basis W t) D) (σ : ArithmeticAut) :
    Avoids (basis W (σ ∘ t)) (D.image σ) := by
  intro z hz
  obtain ⟨v,rfl⟩ := σ.surjective z
  have hv : v ∉ D := fun hv => hz (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  rw [scalar_act]
  exact (Polynomial.eval_map_apply σ.toRingHom v).trans_ne (map_ne_zero σ.toRingHom |>.mpr (hD v hv))

theorem spectra_subset {K : Set ℂ} (hc : IsClosed K) (hs : scalarPart (basis W s) = polePolynomial P)
    (hz : ∀ (σ : ArithmeticAut) (y : punctured (P.image σ)),
      spectrumAt (P.image σ) y.val (conjugate σ (coeff W s)) ⊆ K)
    (ht : Specialization.Specializes s t) (hd : Avoids (basis W t) D) (x : punctured D) :
    spectrumAt D x.val (coeff W t) ⊆ K := by
  rintro _ ⟨y,γ,_,rfl⟩
  change reading W γ t ∈ K
  by_contra hn
  have hh := (hd.analytic γ).continuousAt.eventually (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨u,⟨hu,hv⟩,σ,rfl⟩ := mem_closure_iff_nhds.mp (TupleOrbit.mem_closure ht) _ (hh.and (hd.near γ))
  obtain ⟨z,hz'⟩ := hv (P.image σ) (by rw [scalar_act,hs,map_polePolynomial])
  rw [coeff_act] at hz'
  exact hu (hz σ z hz')

theorem integral_limit (hs : scalarPart (basis W s) = polePolynomial P)
    (hi : IntegralSpectra P (coeff W s)) (ht : Specialization.Specializes s t)
    (hd : Avoids (basis W t) D) : IntegralSpectra D (coeff W t) := by
  intro σ y
  rw [← coeff_act]
  have hm : Specialization.Specializes s (σ ∘ t) := fun p hp => specializes_act σ t p (ht p hp)
  exact spectra_subset Complex.isClosed_range_intCast hs hi hm (hd.act σ) y
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
