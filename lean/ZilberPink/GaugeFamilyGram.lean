import ZilberPink.GaugeFamilyParity
import ZilberPink.GaugeFamilyMetric
import ZilberPink.RealizedFamilySeparation

/-!
# Gram matrices have one symmetry type and all tests are isometries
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

open FormCorrection
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

def HodgeChart.metric (_H : HodgeChart C W Q B v e V x N S) :=
  gramValue (atMark W Q e x.val) ∘ C.g

def HodgeChart.loops (_H : HodgeChart C W Q B v e V x N S) := returns S (active C (basis W))

theorem HodgeChart.level_iff (t : Vec n) :
    BettiLevel S C W Q e V N t ↔ H.loops t = H.loops 0 ∧ H.metric t = H.metric 0 := by
  constructor
  · intro ht
    exact ⟨funext (fun i => (ht.1 i).trans (H.level.1 i).symm),ht.2.trans H.level.2.symm⟩
  rintro ⟨h,h'⟩
  exact ⟨fun i => (congrFun h i).trans (H.level.1 i),h'.trans H.level.2⟩

theorem HodgeChart.metric_spec : (H.metric 0).det ≠ 0 ∧ parity (H.metric 0) (H.metric 0) := by
  obtain ⟨hd,hp⟩ := FormCorrection.polarized V (AffineLine.of x.val x.property)
  have he : H.metric 0 = FormCorrection.gram N (FlatForm.Q V (AffineLine.of x.val x.property)) := H.level.2
  rw [he]
  refine ⟨?_,hp.congr N N⟩
  rw [FormCorrection.gram,det_mul,det_mul,det_transpose]
  exact mul_ne_zero (mul_ne_zero H.mark hd) H.mark

theorem HodgeChart.regular_metric (hx : IsAlgebraic ℚ x.val) : ArithmeticKernel.Regular C H.metric := by
  have hd : (scalarPart (basis W (source C 0))).eval x.val ≠ 0 := by
    change (scalarPart (active C (basis W) 0)).eval _ ≠ 0
    rw [H.nearby.self_of_nhds.1.denominator,H.central,eval_polePolynomial]
    exact (poles_ne_zero _ _).mpr x.property
  have hG := gram_regular (atMark_regular C W Q (e := e) hx hd)
  intro i j
  simpa only [gramData,Equiv.symm_apply_apply,HodgeChart.metric,Function.comp_apply] using hG (finProdFinEquiv (i,j))

theorem HodgeChart.isometric : ∀ᶠ t in 𝓝 0, ∀ γ : S,
    (H.loops t γ).transpose * H.metric t * H.loops t γ = H.metric t := by
  filter_upwards [H.nearby,H.regular_family] with t ht hr γ
  have hp := ht.2.1.isometry hr.fibers.self_of_nhds.1 ht.1.frame ht.2.2.horizontal γ γ.property
  have he : H.metric t = (framePart (active C (basis W) t)).transpose *
      overPoles (punctures (v ∘ source C) t) e (atBase Q (source C t)) x.val * framePart (active C (basis W) t) := by
    rw [← atMark_eq C W Q ht.1]
    rfl
  rw [he]
  exact hp

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
