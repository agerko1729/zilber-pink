import ZilberPink.RealizedFamilyLevel
import ZilberPink.RealizedFamilyCriterion

/-!
# Testing the existence of the desired variation along the joint Betti level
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

def realized (H : BoundaryFamily.Data (Vec n) r) (T : Vec n × ℂ → Mat r) (poles : Vec n → Finset ℂ)
    (V : Variation (AffineLine.model P) r) (x : punctured P) (t : Vec n) :=
  PolarizedRealization (poles t) (H.coeff t) (fun z => T (t,z)) H.x (H.L t) V.weight V.label (form V x)

theorem BettiLevel.admissible (H : BettiLevel S C W Q e V N t) (hN : N.det ≠ 0)
    (hs : MovingTests (punctures (v ∘ source C) t) x S)
    (hd : OnProfile (active C (basis W)) (v ∘ source C) t)
    (ha : (family C W v x.val N).Regular t) (hf : data C W Q B v V.label V.weight e t) :
    (family C W v x.val N).Admissible V.weight V.label (form V x) (flags C B) t := by
  have ha' := ha.fibers.self_of_nhds.1
  have hm := H.matches hN hs ha'
  constructor
  · intro Y hY
    obtain ⟨e,he,he'⟩ := hm.returns hs ha' ha.det Y hY
    exact ⟨e,group_isometry V x he,he'⟩
  intro z M hM
  have hz : z ∉ punctures (v ∘ source C) t := hM.choose_spec.choose
  exact Reach.isotropic (punctures (v ∘ source C) t).finite_toSet.isClosed.isOpen_compl ha' ha.det
    hf.horizontal (H.gram hN hd) (hf.orthogonal _ hz) hM

/-- For a point on the level carrying the transverse isotropic data,
the missing fiberwise condition is exactly positivity for the
analytically continued frames. -/
theorem BettiLevel.realized_iff (H : BettiLevel S C W Q e V N t) (hN : N.det ≠ 0)
    (hs : MovingTests (punctures (v ∘ source C) t) x S)
    (ha : (family C W v x.val N).Regular t) (hf : data C W Q B v V.label V.weight e t) :
    realized (family C W v x.val N) (flags C B) (punctures (v ∘ source C)) V x t ↔
      ∀ z, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) t z := by
  have ha' := ha.fibers.self_of_nhds.1
  let K := family C W v x.val N
  have hr := (H.matches hN hs ha').criterion (T := atBase B (source C t)) (U := atBase Q (source C t))
    (e := e) hs ha.det ha' hf
  unfold realized
  change PolarizedRealization _ (K.coeff t) (evaluate (atBase B (source C t))) x.val (K.L t) _ _ _ ↔ _
  rw [hr]
  rfl

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
