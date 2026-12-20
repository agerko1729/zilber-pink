import ZilberPink.HodgeExceptionValues
import ZilberPink.HodgeExceptionJoint
import ZilberPink.GaugeFamilyCurve

/-!
# Only countably many values can occur at chart centers of projected rank zero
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

variable {f : Vec h → Vec q}

/-- Use one normalization for the marking and no uniform choice
of loops. Even the variations and their original deleted points
may vary. -/
def centers (W : Slots d l → Ring h) (Q B : FamilyMatrix h r) (v : Vec h → Fin l → ℂ)
    (e : ℕ) (z : ℂ) (f : Vec h → Vec q) : Set (Vec (h+r*r)) :=
  {y | ∃ (P : Finset ℂ) (x : punctured P) (V : Variation (AffineLine.model P) r)
    (p : Vec (h+r*r)) (n : ℕ) (C : Specialization.Chart p n) (N : Mat r)
    (S : Set (Path x x)) (_ : Fintype S) (H : HodgeChart C W Q B v e V x N S),
      x.val = z ∧ unmark N p = y ∧ (∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) ∧ H.rank f = 0}

theorem centers_rational (hy : y ∈ centers W Q B v e z f) : RationalAt W v Q e z y := by
  obtain ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,_,_⟩ := hy
  letI := hS
  exact rational_at H

theorem local_countable [Fintype S] (H : HodgeChart C W Q B v e V x N S)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) (hr : H.rank f = 0) :
    ∃ T : Set (Vec q), T.Countable ∧ ∀ᶠ y in 𝓝 (unmark N p),
      RationalAt W v Q e x.val y → Specialization.Specializes (unmark N p) y → f (base h r y) ∈ T := by
  obtain ⟨L,hL,ht⟩ := unmark_recover C H.marking H.mark
  obtain ⟨T,hT,hg⟩ := H.separation.1.countable_of_zero (f := f ∘ source C) hf hr
    (observed_countable (S := S) (N := N))
  refine ⟨T,hT,?_⟩
  filter_upwards [ht,hL.eventually H.nearby,hL.eventually hg] with y ht hd hg hy he
  obtain ⟨ht,hb⟩ := ht he
  rw [← hb]
  exact hg (hy.values H.mark ht hd.1 hd.2.1)

theorem countable_centers : ((f ∘ base h r) '' centers W Q B v e z f).Countable := by
  apply Exceptions.countable_of_specialization
  rintro y ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,hf,hr⟩
  letI := hS
  obtain ⟨T,hT,hg⟩ := local_countable H hf hr
  exact ⟨T,hT,hg.mono fun _ h hy he => h (centers_rational hy) he⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
