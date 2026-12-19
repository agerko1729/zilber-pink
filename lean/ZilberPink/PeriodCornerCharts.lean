import ZilberPink.PeriodCornerExtension
import ZilberPink.PeriodReachPoints

/-!
# A finite cover by holomorphic maps from punctured polydisks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms
variable [Nonempty X] {A : Set X}

open Metric

structure TorusChart (M : ProjectiveModel X n) where
  d : ℕ
  f : Vec d → X
  source : ∀ t ∈ box univ, M.AnalyticSource f t

namespace TorusChart

def inner (d : ℕ) := closedBall (0:Vec d) (1/2)
theorem inner_subset (d : ℕ) : inner d ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
theorem compact_inner (d : ℕ) : IsCompact (inner d) := isCompact_closedBall _ _

def seen (P : M.TorusChart) := P.f '' (inner P.d ∩ box univ)

theorem exists_cover (M : ProjectiveModel X n) :
    ∃ J : Finset M.TorusChart, ∀ x, ∃ P ∈ J, x ∈ P.seen := by
  obtain ⟨J,hJ⟩ := finite_cover_of_ultra (⊤ : Filter X) (seen (M := M)) (by
    intro F _
    obtain ⟨d,f,hf,ha⟩ := M.exists_torus_lift F
    let P : M.TorusChart := ⟨d,f,fun t ht => ha t ht.1 (fun i => ht.2 i (mem_univ _))⟩
    have hh : inner d ∩ box univ ∈ 𝓝[torus d] 0 := by
      filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds 0 (show (0:ℝ) < 1/2 by norm_num)),
        self_mem_nhdsWithin] with t ht hs
      exact ⟨ht,inner_subset _ ht,fun i _ => hs i⟩
    exact ⟨P,hf (image_mem_map hh)⟩)
  exact ⟨J,eventually_top.mp hJ⟩

end TorusChart

end ProjectiveModel
end
end ZilberPink.Coordinates
