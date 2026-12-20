import ZilberPink.InfinitesimalRingRank
import ZilberPink.TranscendentalDerivative
import ZilberPink.RegularMatrix

/-!
# Arithmetic chart coordinates including the inverse frame and the Jacobian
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

abbrev Sample (d : Fin r → ℤ) (l n : ℕ) :=
  Slots d l ⊕ Fin l ⊕ Parameters d l ⊕ (Slots d l × Fin n)

def packed (g : Vec n → Space d l) (u : Vec n → Fin l → ℂ) (x : ℂ) (a : Vec n) : Sample d l n → ℂ :=
  Sum.elim (g a) (Sum.elim (u a) (Sum.elim (point (g a) x) fun t => jacobian g a t.1 t.2))

theorem jacobian_regular (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (i : Slots d l) (j : Fin n) : RegularOverAlgebraics C.g (fun t => jacobian g t i j) := by
  have ha : AnalyticAt ℂ g 0 := analyticAt_pi_iff.mpr fun i => (hg i).analyticAt C.analytic
  obtain ⟨p,q,h⟩ := hc.partial_of_regular (hg i) j
  refine ⟨p,q,?_⟩
  filter_upwards [h,ha.eventually_analyticAt] with t ht hk
  let L : Space d l →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have he : fderiv ℂ (fun t => g t i) t = L.comp (fderiv ℂ g t) :=
    (L.hasFDerivAt.comp t hk.differentiableAt.hasFDerivAt).fderiv
  refine ⟨ht.1,?_⟩
  rw [← ht.2,he,jacobian,LinearMap.toMatrix'_apply]
  rfl

theorem packed_regular (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (hu : ∀ i, RegularOverAlgebraics C.g (fun t => u t i)) (hx : IsAlgebraic ℚ x)
    (hd : (framePart (g 0)).det ≠ 0) (i : Sample d l n) :
    RegularOverAlgebraics C.g (fun t => packed g u x t i) := by
  rcases i with i | i | i | ⟨i,j⟩
  · exact hg i
  · exact hu i
  · cases i with
    | none =>
      let y : k₀ := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
      change RegularOverAlgebraics C.g (fun _ => (algebraMap k₀ ℂ) y)
      simpa only [MvPolynomial.eval₂_C] using RegularOverAlgebraics.polynomial (z := C.g) (MvPolynomial.C y)
    | some k =>
      rcases k with k | k | ⟨i,j⟩
      · exact hg (.inl k)
      · exact hg (.inr (.inl k))
      exact RegularOverAlgebraics.matrix_inv (A := fun t => framePart (g t))
        (fun i j => hg (.inr (.inr (i,j)))) C.analytic.continuousAt hd i j
  exact jacobian_regular hc hg i j

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
