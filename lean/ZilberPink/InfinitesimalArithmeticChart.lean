import ZilberPink.InfinitesimalJacobian
import ZilberPink.InfinitesimalRingStratum

/-!
# Ranks and spectra on the arithmetic locus of a coefficient tuple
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


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open Module
variable (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (hu : ∀ i, RegularOverAlgebraics C.g (fun t => u t i)) (hx : IsAlgebraic ℚ x)

include hc hg hu hx in
/-- On this chart the spectral and rank conditions are consequences
of the central presentation. -/
theorem chart_conditions (h : OnProfile g u 0) :
    ∀ᶠ a in 𝓝 (0 : Vec n), OnProfile g u a ∧
      finrank ℂ (tangentMap g x a).range ≤ finrank ℂ (tangentMap g x 0).range := by
  let R := MvPolynomial (Sample d l n) k₀
  let e := fun t => MvPolynomial.eval₂Hom (algebraMap k₀ ℂ) (packed g u x t)
  let w : Slots d l → R := fun i => MvPolynomial.X (.inl i)
  let q : Fin l → R := fun i => MvPolynomial.X (.inr (.inl i))
  let v : Parameters d l → R := fun i => MvPolynomial.X (.inr (.inr (.inl i)))
  let J : Matrix (Slots d l) (Fin n) R := fun i j => MvPolynomial.X (.inr (.inr (.inr (i,j))))
  have he t i : e t (MvPolynomial.X i) = packed g u x t i := MvPolynomial.eval₂_X ..
  have hw t : e t ∘ w = g t := funext fun _ => he _ _
  have hq t : e t ∘ q = u t := funext fun _ => he _ _
  have hv t : e t ∘ v = point (g t) x := funext fun _ => he _ _
  have hJ t : J.map (e t) = jacobian g t := Matrix.ext fun _ _ => he _ _
  have ha : AnalyticAt ℂ g 0 := analyticAt_pi_iff.mpr fun i => (hg i).analyticAt C.analytic
  have hb : AnalyticAt ℂ u 0 := analyticAt_pi_iff.mpr fun i => (hu i).analyticAt C.analytic
  have hj := C.relations.of_regular (packed_regular hc hg hu hx h.frame)
  filter_upwards [hj.simultaneous,eventually_open h ha.continuousAt hb.continuousAt] with t ht hh
  have h' : Specializes (e 0) (e t) := ht
  exact ⟨h'.onProfile h (hw 0) (hw t) (hq 0) (hq t) hh.1 hh.2,
    rank_specialization _ h' (hv 0) (hv t) (hJ 0) (hJ t)⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
