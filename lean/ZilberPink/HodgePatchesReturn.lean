import ZilberPink.HodgeExceptionTransport
import ZilberPink.HodgePatchesDiscrete

/-!
# Integral returns persist along arbitrary prescribed loops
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

def IntegralSystem (P : Finset ℂ) (A : ℂ → Mat r) (x : ℂ) (L : Mat r) :=
  ∀ Y, Reach (punctured P) A x L x Y → ∃ g : RationalChange r, g.integral ∧ Y = L*g.l

theorem IntegralSystem.entry {D : Finset ℂ} {A : ℂ → Mat r} {L : Mat r}
    (h : IntegralSystem D A x.val L) (ha : AnalyticOnNhd ℂ A (punctured D)) (hL : L.det ≠ 0)
    (hs : MovingTests D x S) (γ : S) : FixedSpan.Integral (returnMatrix A γ.val L) := by
  obtain ⟨u,f,he,_,hf⟩ := hs
  have hh := reach_move ha (f γ.val) L
  rw [he] at hh
  obtain ⟨g,hi,hg⟩ := h _ hh
  have hv : returnMatrix A (f γ.val) L = returnMatrix A γ.val L :=
    congrFun (framedReturn_eq_of_path (hf _ γ.property) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  rw [← hv,returnMatrix_eq_transport ha,hg,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hL)]
  exact hi.1

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

def HodgeChart.returnsIntegral (H : HodgeChart C W Q B v e V x N S) (t : Vec n) :=
  IntegralSystem (H.deleted t) (H.equation t) x.val ((family C W v x.val N).L t)

theorem HodgeChart.integral_level : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → H.returnsIntegral t := by
  filter_upwards [H.nearby,H.regular_family] with t ht hr hl Y hy
  have hm := hl.matches H.mark ht.2.1 hr.fibers.self_of_nhds.1
  obtain ⟨g,hg,he⟩ := hm.returns ht.2.1 hr.fibers.self_of_nhds.1 hr.det _ hy
  exact ⟨g,group_integral V x g hg,he⟩

theorem HodgeChart.integral_match (T : Set (Path x x)) (ht : T.Finite) :
    ∀ᶠ t in 𝓝 0, MovingTests (H.deleted t) x T → H.returnsIntegral t →
      Matches V x T (H.equation t) ((family C W v x.val N).L t) := by
  letI := ht.fintype
  let F := family C W v x.val N
  have hr := H.regular_family.self_of_nhds
  have hM (γ : T) : ∀ᶠ t in 𝓝 0, MovingTests (H.deleted t) x T → H.returnsIntegral t →
      returnMatrix (H.equation t) γ.val (F.L t) = V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ.val)) := by
    have ha : ∀ u, AnalyticAt ℂ F.A (0,(γ.val u).val) := by
      intro u
      apply hr.analytic.self_of_nhds
      change (γ.val u).val ∉ punctures (v ∘ source C) 0
      rw [H.central]
      exact (γ.val u).property
    have hc := (analytic_framedReturn γ.val ha hr.mark hr.det).continuousAt
    obtain ⟨R,he,_⟩ := H.realized
    have h₀ : framedReturn F.A γ.val F.L 0 =
        V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ.val)) := by
      change returnMatrix (F.coeff 0) γ.val (F.L 0) = _
      rw [← he]
      exact R.returnMatrix_eq_betti γ.val
    obtain ⟨g,hg,hg'⟩ := group_loop V γ.val
    have hi : FixedSpan.Integral (framedReturn F.A γ.val F.L 0) := by
      rw [h₀,hg'];exact (group_integral V x g hg).1
    filter_upwards [hc.eventually (FormCorrection.discrete hi),H.regular_family] with t ht hr hm hi
    exact (ht (IntegralSystem.entry hi hr.fibers.self_of_nhds.1 hr.det hm γ)).trans h₀
  filter_upwards [eventually_all.mpr hM] with t hh hm hi γ hγ
  exact hh ⟨γ,hγ⟩ hm hi

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
