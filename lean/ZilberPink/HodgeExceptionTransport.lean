import ZilberPink.HodgePatchesMarking

/-!
# Transported integral monodromy on the actual generators of both fibers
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

def Carries (V : Variation (AffineLine.model P) r) (x : punctured P) (S : Set (Path x x)) (D : Finset ℂ) :=
  ∃ (U : Variation (AffineLine.model D) r) (y : punctured D) (f : Path x x → Path y y),
    Transported V x S U y f

theorem carries_of_realized {D : Finset ℂ} {A T : ℂ → Mat r} {L : Mat r}
    (h : PolarizedRealization D A T x.val L V.weight V.label (form V x))
    (hS : MovingTests D x S) (hm : Matches V x S A L) : Carries V x S D := by
  obtain ⟨U,y,f,_,h⟩ := transported_of_realized h hS hm
  exact ⟨U,y,f,h⟩

theorem generates_center (h : MovingTests P x S) : Generates S := by
  obtain ⟨y,f,he,hg,hf⟩ := h
  have h₀ : y = x := Subtype.ext he
  subst y
  have hi : EqOn f id S := fun γ hγ => Path.ext (funext fun t => Subtype.ext (hf γ hγ t))
  rwa [hi.image_eq,image_id] at hg

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.generates : Generates S := by
  have hg := H.nearby.self_of_nhds.2.1
  rw [H.central] at hg
  exact generates_center hg

theorem HodgeChart.carries : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → Carries V x S (H.deleted t) := by
  filter_upwards [H.supports_near,H.nearby,H.regular_family] with t hv ht hr hl
  exact carries_of_realized (hv hl) ht.2.1 (hl.matches H.mark ht.2.1 hr.fibers.self_of_nhds.1)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
