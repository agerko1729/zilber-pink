import ZilberPink.RealizedFamilySystem
import ZilberPink.FilteredPolynomialLevels
import ZilberPink.BoundaryFamilyInterior

/-!
# The varying normalized connection with a fixed Betti marking convention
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

def family (C : Specialization.Chart p n) (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ)
    (x : ℂ) (N : Mat r) : BoundaryFamily.Data (Vec n) r where
  D t := punctured (punctures (v ∘ source C) t)
  A t := system d l (active C (basis W) t.1,t.2)
  x := x
  L t := framePart (active C (basis W) t) * N⁻¹

def flags (C : Specialization.Chart p n) (B : FamilyMatrix h r) (t : Vec n × ℂ) :=
  evaluate (atBase B (source C t.1)) t.2

theorem open_complement {q : Vec n → Fin l → ℂ} (hq : ContinuousAt q t) {z : ℂ}
    (hz : z ∉ punctures q t) : ∀ᶠ p in 𝓝 (t,z), p.2 ∉ punctures q p.1 := by
  have he (i : Fin l) : ∀ᶠ p in 𝓝 (t,z), q p.1 i ≠ p.2 := by
    have hn : q t i ≠ z := fun h => hz (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
    have h₁ : ContinuousAt (Prod.fst : Vec n × ℂ → Vec n) (t,z) := continuousAt_fst
    have ht : ContinuousAt (fun p : Vec n × ℂ => q p.1 i - p.2) (t,z) :=
      (((continuous_apply i).continuousAt.comp hq).comp_of_eq h₁ rfl).sub continuousAt_snd
    exact (ht.eventually_ne (sub_ne_zero.mpr hn)).mono fun _ h => sub_ne_zero.mp h
  filter_upwards [eventually_all.mpr he] with p hp he
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
  exact hp i hi

theorem family_regular (hw : AnalyticAt ℂ (active C (basis W)) t) (hv : ContinuousAt (v ∘ source C) t)
    (hN : N.det ≠ 0) (hm : ∀ᶠ s in 𝓝 t, OnProfile (active C (basis W)) (v ∘ source C) s)
    (hx : x.val ∉ punctures (v ∘ source C) t) : (family C W v x.val N).Regular t := by
  refine ⟨fun _ h => open_complement hv h,?_,?_,?_,hx⟩
  · filter_upwards [hw.eventually_analyticAt,hm] with s hs hm z hz
    have h₁ : AnalyticAt ℂ (Prod.fst : Vec n × ℂ → Vec n) (s,z) := analyticAt_fst
    exact (analytic_system hm.denominator hz).comp_of_eq ((hs.comp_of_eq h₁ rfl).prod analyticAt_snd) rfl
  · exact ((analytic_frame _).comp hw).fun_mul analyticAt_const
  change (framePart (active C (basis W) t) * N⁻¹).det ≠ 0
  rw [det_mul]
  exact mul_ne_zero hm.self_of_nhds.frame (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hN)).ne_zero

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
