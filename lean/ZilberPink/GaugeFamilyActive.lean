import ZilberPink.GaugeFamilyTransfer

/-!
# Specialized returns computed in a common arithmetic model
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

namespace GaugeFamily

variable {g k : ℕ} {s t : Vec k}

variable {S : Set (Path x x)} {W : Slots d l → Ring h}
    {K : Vec k → Mat r} {π : Fin (h+r*r) → Fin k} {D : Finset ℂ} {Y : Mat r} {z : Vec n}

theorem active_embed (h : C.g z = reframe π K t) :
    active C (basis W) z = setMark (basis (embed π W) t) (K t) := by
  simp only [active,Function.comp_apply,h,marked,reframe,base_pack,matrix_pack,basis_embed]

theorem return_embed (h : C.g z = reframe π K t) (hd : scalarPart (basis (embed π W) t) = polePolynomial D)
    (hs : MovingTests D x S) (hB : AnalyticOnNhd ℂ B (punctured D))
    (hF : Horizontal D (coeff (embed π W) t) B F) (he : F x.val * K t = Y) (hy : Y.det ≠ 0) :
    returns S (active C (basis W)) z = fun γ : S => returnMatrix B γ.val Y := by
  have hA : AnalyticOnNhd ℂ (coeff (embed π W) t) (punctured D) := fun _ hw =>
    (analytic_system hd hw).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hn : (K t).det ≠ 0 := fun hn => hy (by rw [← he,det_mul,hn,mul_zero])
  funext γ
  change returnMatrix (fun u => system d l (active C (basis W) z,u)) γ.val (framePart (active C (basis W) z)) = _
  simp only [active_embed h,frame_mark,system_mark]
  exact hs.return_comparison hA hB hn hy hF he γ.val γ.property

theorem reframe_center {y : Vec (h+r*r)} (he : s ∘ π = y) (hk : K s = FrameTuple.matrix h r y) :
    y = reframe π K s := by rw [reframe,he,hk,pack_base_matrix]

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
