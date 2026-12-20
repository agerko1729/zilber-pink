import ZilberPink.HodgeExceptionRecenter
import ZilberPink.GaugeFamilyArithmetic

/-!
# The integral variation gives rational observations in a Betti marking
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

/-- The argument uses only the countability of rational matrices.
The basis that realizes the observations can be transcendental. -/
def RationalAt (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (Q : FamilyMatrix h r)
    (e : ℕ) (z : ℂ) (y : Vec (h+r*r)) :=
  let D := punctured (punctures v (base h r y))
  let A := GaugeFamily.coeff W (base h r y)
  let L := FrameTuple.matrix h r y
  L.det ≠ 0 ∧
    (∀ M, Reach D A z L z M → ∃ g : RationalChange r, M = L*g.l) ∧
    ∃ T : Matrix (Fin r) (Fin r) ℚ, gramValue (atMark W Q e z) y = T.map (algebraMap ℚ ℂ)

theorem rational_at [Fintype S] (H : HodgeChart C W Q B v e V x N S) : RationalAt W v Q e x.val (unmark N p) := by
  have h₀ : base h r (unmark N p) = source C 0 := by rw [unmark,preserves_base,source,Function.comp_apply,C.center]
  let F := family C W v x.val N
  have h₁ : FrameTuple.matrix h r (unmark N p) = F.L 0 := by
    change FrameTuple.matrix h r (unmark N p) = FrameTuple.matrix h r (C.g 0) * N⁻¹
    rw [C.center,unmark,changeMark,matrix_pack]
  unfold RationalAt gramValue
  rw [h₀,h₁]
  refine ⟨H.regular_family.self_of_nhds.det,?_,V.Q (AffineLine.of x.val x.property),?_⟩
  · intro M h
    obtain ⟨g,_,hg⟩ := (H.criterion.self_of_nhds H.level).1.1 M h
    exact ⟨g,hg⟩
  exact gram_cancel H.mark H.level.2

theorem observed_return {D : Finset ℂ} {A : ℂ → Mat r} {L : Mat r}
    (ha : AnalyticOnNhd ℂ A (punctured D)) (hl : L.det ≠ 0)
    (hr : ∀ M, Reach (punctured D) A x.val L x.val M → ∃ g : RationalChange r, M = L*g.l)
    (hs : MovingTests D x S) (hN : N.det ≠ 0) (γ : S) :
    ∃ g : RationalChange r, returnMatrix A γ.val (L*N) = N⁻¹*g.l*N := by
  obtain ⟨u,f,he,_,hf⟩ := hs
  have hh := reach_move ha (f γ.val) L
  rw [he] at hh
  obtain ⟨g,hg⟩ := hr _ hh
  have hv : returnMatrix A (f γ.val) L = g.l := by
    rw [returnMatrix_eq_transport ha,hg,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hl)]
  have hj : returnMatrix A (f γ.val) (L*N) = returnMatrix A γ.val (L*N) :=
    congrFun (framedReturn_eq_of_path (hf _ γ.property) (fun t : ℂ × ℂ => A t.2) (fun _ => L*N)) 0
  refine ⟨g,?_⟩
  rw [← hj,returnMatrix_mul (fun s => ha _ ((f γ.val s).property)) L N hN,hv]

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
