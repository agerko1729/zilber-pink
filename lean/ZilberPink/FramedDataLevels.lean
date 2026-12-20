import ZilberPink.FramedDataMove

/-!
# Projected levels keeping monodromy and auxiliary tensors fixed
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

variable {e : ℕ} {S : Set (Path x x)} [Fintype S] {u : Vec n → Fin l → ℂ}
    {F : Vec (h+r*r) → Vec e}

def ObservedSeparation (S : Set (Path x x)) [Fintype S] (C : Specialization.Chart p n)
    (w : Vec h → Space d l) (F : Vec (h+r*r) → Vec e) :=
  let M := observed S C w F
  ArithmeticLeaves C M ∧ ∀ (q : ℕ) (f : Vec h → Vec q), (∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) →
    ∀ᶠ a in 𝓝 0, (∀ i, IsAlgebraic ℚ (source C a i)) →
      ∃ᶠ t in 𝓝 a, M t = M a ∧ Separation.SeparatedOn (levelClosure M (f ∘ source C) a) (f (source C t))

theorem observed_separation (hc : C.Regular) (hI : Saturated (markingSlots h r) p)
    (hw : ∀ i, RegularOverAlgebraics C.g (fun t => w (source C t) i))
    (hv : ∀ i, RegularOverAlgebraics C.g (fun t => u t i)) (hx : IsAlgebraic ℚ x.val)
    (hm : ∀ᶠ t in 𝓝 0, OnProfile (active C w) u t ∧ MovingTests (punctures u t) x S ∧
      AnalyticAt ℂ (returns S (active C w)) t ∧
      (fderiv ℂ (returns S (active C w)) t).toLinearMap.ker = (tangentMap (active C w) x.val t).ker)
    (hF : Covariant F) (hr : ∀ i, RegularOverAlgebraics C.g (fun t => F (C.g t) i)) :
    ObservedSeparation S C w F := by
  have h₀ := hm.self_of_nhds
  obtain ⟨A,hA,hid⟩ := regular_tangent (g := active C w) hc (marked_regular hw) hv hx h₀.1.frame
  have he : ∀ᶠ t in 𝓝 0, (fderiv ℂ (returns S (active C w)) t).toLinearMap.ker = (A t).mulVecLin.ker := by
    filter_upwards [hm] with t ht
    rw [hid]
    exact ht.2.2.2
  have H : ArithmeticLeaves C (observed S C w F) := augmented_leaves hc h₀.2.2.1 hA he hr
  refine ⟨H,?_⟩
  intro q f hf
  have ht : ∀ᶠ t in 𝓝 0, OnProfile (active C w) u t ∧ MovingTests (punctures u t) x S :=
    hm.mono fun _ h => ⟨h.1,h.2.1⟩
  have hu := (good C).and (eventually_eventually_nhds.mpr ht)
  have hl := H.off (I := markingSlots h r) (f := f ∘ source C) hf hu fun _ ha _ hb he =>
    move_observed hI ha.1 hb.1 ha.2 hb.2.self_of_nhds.1 he hF
  filter_upwards [hl] with t ht ha
  exact ht (algebraic_off_mark ha)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
