import ZilberPink.HodgeExceptionRational
import ZilberPink.MarkedImage

/-!
# Comparing observations in a fixed free marking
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

abbrev RationalData (S : Set (Path x x)) (r : ℕ) :=
  (S → RationalChange r) × Matrix (Fin r) (Fin r) ℚ

def observedValues (S : Set (Path x x)) (N : Mat r) (b : RationalData S r) : (S → Mat r) × Vec (r*r) :=
  (fun γ => N⁻¹*(b.1 γ).l*N,
    fun i => (N.transpose*(b.2.map (algebraMap ℚ ℂ))*N) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

theorem observed_countable [Fintype S] : (range (observedValues S N)).Countable := by
  haveI : Countable (Matrix (Fin r) (Fin r) ℚ) := inferInstanceAs (Countable (Fin r → Fin r → ℚ))
  exact countable_range _

theorem RationalAt.values (h : RationalAt W v Q e x.val y) (hN : N.det ≠ 0)
    (ht : C.g t = changeMark N y) (hp : OnProfile (active C (basis W)) (v ∘ source C) t)
    (hs : MovingTests (punctures (v ∘ source C) t) x S) :
    returnsAndForm S C W Q e t ∈ range (observedValues S N) := by
  have h₀ : source C t = base _ _ y := (congrArg (base _ _) ht).trans (preserves_base _ _)
  have hD : punctures (v ∘ source C) t = punctures v (base _ _ y) := by
    simp only [punctures,Function.comp_apply,h₀]
  let A := GaugeFamily.coeff W (base _ _ y)
  let L := FrameTuple.matrix _ _ y
  have ha : (fun z => system d l (active C (basis W) t,z)) = A := by
    funext z
    change system d l (basis W (source C t),z) = _
    rw [h₀];rfl
  have hL : framePart (active C (basis W) t) = L*N := by
    change FrameTuple.matrix _ _ (C.g t) = _
    rw [ht,changeMark,matrix_pack]
  have hA : AnalyticOnNhd ℂ A (punctured (punctures v (base _ _ y))) := by
    rw [← ha,← hD]
    exact fun _ hz => (analytic_system hp.denominator hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hD] at hs
  choose u hu using fun γ : S => observed_return hA h.1 h.2.1 hs hN γ
  obtain ⟨T,hT⟩ := h.2.2
  refine ⟨(u,T),Prod.ext (funext fun γ => ?_) (funext fun i => ?_)⟩
  · change N⁻¹*(u γ).l*N = returnMatrix (fun z => system d l (active C (basis W) t,z)) γ.val (framePart (active C (basis W) t))
    rw [ha,hL,hu]
  change _ = gramData (atMark W Q e x.val) (C.g t) i
  rw [gramData,ht,gram_change,hT]
  rfl

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
