import ZilberPink.FreeMarkingReturns

/-!
# Separation starting at an arithmetic presentation with arbitrary marking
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

variable {S : Set (Path x x)} [Fintype S] {u : Vec n → Fin l → ℂ}

def UnmarkedSeparation (M : Vec n → (S → Mat r)) (C : Specialization.Chart p n) :=
  ∀ (q : ℕ) (f : Vec h → Vec q), (∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) →
    ∀ᶠ a in 𝓝 0, (∀ i, IsAlgebraic ℚ (source C a i)) →
      ∃ᶠ t in 𝓝 a, M t = M a ∧ Separation.SeparatedOn (levelClosure M (f ∘ source C) a) (f (source C t))

/-- The projected levels are unchanged by a constant change of
marking on a saturated locus. All unmarked entries must be
algebraic at the starting point. The marking is unrestricted. -/
theorem unmarked_separation (H : Saturated (markingSlots h r) p)
    (hm : ArithmeticLeaves C (returns S (active C w)))
    (hp : ∀ᶠ t in 𝓝 0, OnProfile (active C w) u t ∧ MovingTests (punctures u t) x S) :
    UnmarkedSeparation (returns S (active C w)) C := by
  intro q f hf
  have hu := (good C).and (eventually_eventually_nhds.mpr hp)
  have ht := hm.off (I := markingSlots h r) (f := f ∘ source C) hf hu fun _ ha _ hb he =>
    move_mark H ha.1 hb.1 ha.2 hb.2.self_of_nhds.1 he
  filter_upwards [ht] with t ht ha
  exact ht (algebraic_off_mark ha)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
