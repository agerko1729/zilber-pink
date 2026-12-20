import ZilberPink.CharacterSlideNear
import ZilberPink.MotionSpectrumValues

/-! Continuation of the entire labeled character along an arithmetic model with constant unmarked spectrum. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

variable {n : ℕ} {p : Vec n} {π : Fin l → Fin n} {w : ℂ} (M : SpectrumModel p π w)
    {B : Vec n → ℂ → Mat r} (hB : ∀ t z, z ∉ M.sites t → AnalyticAt ℂ (uncurry B) (M.tuple t,z))

def stage (t : M.T.M.Points) : Stage l r :=
  ⟨⟨M.sites t,⟨w,M.ordinary t⟩⟩,M.tuple t ∘ π,B (M.tuple t),
    fun z hz => (hB t z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl⟩

theorem continuation {K : Set ℂ} (hk : K ⊆ range (fun n : ℤ => (n:ℂ)))
    (he : ∀ᶠ t in 𝓝 (M.T.M.point M.b), M.values B t = K) (a b : M.T.M.Points) :
    (stage M hB a).Equivalent (stage M hB b) := by
  let F := stage M hB
  have hI (t) : (F t).Integral := by
    have hh := M.propagate ((countable_range _).mono hk) hB he t
    change spectrumAt (F t).X.P (F t).X.w.val (F t).A = K at hh
    rw [spectrumAt_eq_range (F t).X.w (F t).analytic (L:=1) (by simp)] at hh
    intro g
    rw [←hh] at hk
    exact hk (mem_range_self g)
  letI := M.T.M.preconnectedSpace_points_iff.mpr M.T.M.classicallyConnected
  apply Stage.propagate F _ a b
  intro t
  have hu : Continuous (fun u => (F u).u) := continuous_pi fun i => (continuous_apply (π i)).comp M.continuous_tuple
  apply Stage.near F t hu.continuousAt (M.good _).1 (fun _ => rfl) (fun _ => rfl) hI
  intro γ
  have ha : AnalyticAt ℂ (fun s => returnMatrix (B s) γ 1) (M.tuple t) :=
    analytic_framedReturn (A:=uncurry B) γ (fun s => hB _ _ (γ s).property) analyticAt_const (by simp)
  exact (((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp ha).continuousAt.comp
    M.continuous_tuple.continuousAt

end
end ZilberPink.CharacterSlide
