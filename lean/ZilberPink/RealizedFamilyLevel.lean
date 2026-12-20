import ZilberPink.RealizedFamilyAnalytic
import ZilberPink.RealizedFamilyTransfer

/-!
# The joint level determined by an integral local system and its polarization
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

def returnsAndForm (S : Set (Path x x)) (C : Specialization.Chart p n) (W : Slots d l → Ring h)
    (Q : FamilyMatrix h r) (e : ℕ) := observed S C (basis W) (gramData (atMark W Q e x.val))

def BettiLevel (S : Set (Path x x)) (C : Specialization.Chart p n) (W : Slots d l → Ring h)
    (Q : FamilyMatrix h r) (e : ℕ) (V : Variation (AffineLine.model P) r) (N : Mat r) (t : Vec n) :=
  (∀ γ : S, returns S (active C (basis W)) t γ =
    N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ.val)) * N) ∧
    gramValue (atMark W Q e x.val) (C.g t) = N.transpose * FlatForm.Q V (AffineLine.of x.val x.property) * N

theorem BettiLevel.eq_iff (H : BettiLevel S C W Q e V N t) (z : Vec n) :
    returnsAndForm S C W Q e z = returnsAndForm S C W Q e t ↔ BettiLevel S C W Q e V N z := by
  constructor
  · intro he
    have h₁ : returns S (active C (basis W)) z = returns S (active C (basis W)) t := congrArg Prod.fst he
    exact ⟨fun γ => (congrFun h₁ γ).trans (H.1 γ),(gram_inj (congrArg Prod.snd he)).trans H.2⟩
  intro h
  refine Prod.ext (funext fun γ => (h.1 γ).trans (H.1 γ).symm) ?_
  change gramData _ _ = gramData _ _
  funext j
  rw [gramData,gramData,h.2,H.2]

theorem BettiLevel.matches (H : BettiLevel S C W Q e V N t) (hN : N.det ≠ 0)
    (hs : MovingTests (punctures (v ∘ source C) t) x S)
    (ha : AnalyticOnNhd ℂ ((family C W v x.val N).coeff t) ((family C W v x.val N).D t)) :
    Matches V x S ((family C W v x.val N).coeff t) ((family C W v x.val N).L t) :=
  tilted_match hs ha hN (fun γ hγ => H.1 ⟨γ,hγ⟩)

theorem BettiLevel.gram (H : BettiLevel S C W Q e V N t) (hN : N.det ≠ 0)
    (hd : OnProfile (active C (basis W)) (v ∘ source C) t) :
    let L := (family C W v x.val N).L t
    L.transpose * overPoles (punctures (v ∘ source C) t) e (atBase Q (source C t)) x.val * L =
      FlatForm.Q V (AffineLine.of x.val x.property) := by
  rw [← atMark_eq C W Q hd x.val]
  exact gram_cancel hN H.2

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
