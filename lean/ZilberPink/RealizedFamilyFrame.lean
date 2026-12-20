import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FirstMonodromyGlue
import ZilberPink.PlaneVariationExistence

/-!
# Analytic local frames reached from a common marking on the punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

open Metric

structure LocalFrame (A : ℂ → Mat r) (x : punctured P) (L : Mat r) (y : punctured P) where
  U : Set ℂ
  isOpen : IsOpen U
  center : y.val ∈ U
  frame : ℂ → Mat r
  initial : y = x → frame y.val = L
  solves : ∀ z ∈ U, LinearAt A frame z
  reaches : ∀ z ∈ U, Reach (punctured P) A x.val L z (frame z)

theorem reach_center (hA : AnalyticOnNhd ℂ A (punctured P)) (x : punctured P) (L : Mat r) :
    Reach (punctured P) A x.val L x.val L := by
  let T := linearTable hA
  refine ⟨x.property,x.property,Path.refl x,fun _ => L,fun _ => ?_,rfl,rfl⟩
  exact ⟨fun z => T.read x z L,T.solves x L _ (T.mem x),.of_forall fun _ => (T.initial x L).symm⟩

theorem exists_localFrame (hA : AnalyticOnNhd ℂ A (punctured P)) (x : punctured P) (L : Mat r) (y : punctured P) :
    Nonempty (LocalFrame A x L y) := by
  letI := pathConnected_punctured P
  obtain ⟨M,hM,hi⟩ : ∃ M, Reach (punctured P) A x.val L y.val M ∧ (y = x → M = L) := by
    by_cases he : y = x
    · subst y;exact ⟨L,reach_center hA x L,fun _ => rfl⟩
    exact ⟨_,reach_move hA (PathConnectedSpace.somePath x y) L,fun h => (he h).elim⟩
  let T := linearTable hA
  have hu : T.patch y ∩ punctured P ∈ 𝓝 y.val :=
    inter_mem ((T.open_patch y).mem_nhds (T.mem y)) (P.finite_toSet.isClosed.isOpen_compl.mem_nhds y.property)
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp hu
  let F := fun z => T.read y z M
  have h₀ : F y.val = M := T.initial _ _
  have hf (z : ℂ) (hz : z ∈ ball y.val s) : ∀ᶠ t in 𝓝 z, LinearAt A F t := T.solves _ _ _ (hb hz).1
  refine ⟨⟨ball y.val s,isOpen_ball,mem_ball_self hs,F,fun h => h₀.trans (hi h),
    fun z hz => (hf z hz).self_of_nhds,?_⟩⟩
  intro z hz
  let u : punctured P := ⟨z,(hb hz).2⟩
  obtain ⟨γ,he⟩ := T.on_segment (x := y) (y := u) (fun _ h => (hb h).2) hf (mem_ball_self hs) hz
  rw [h₀] at he
  exact Reach.trans hA hM (he ▸ reach_move hA γ M)

variable {y : punctured P} (F : LocalFrame A x L y) {z : ℂ}

theorem LocalFrame.analytic (h : z ∈ F.U) : AnalyticAt ℂ F.frame z :=
  (show DifferentiableOn ℂ F.frame F.U from fun t ht => (F.solves t ht).differentiableAt.differentiableWithinAt).analyticAt
    (F.isOpen.mem_nhds h)

end RealizedFamily
end
end ZilberPink.Fuchsian
