import ZilberPink.ACKProjection
import ZilberPink.AAGCoverCurve
import ZilberPink.CompactCurve

/-!
# One analytic equation along plots and a punctured-disk test

These local hypotheses are inherited by regular inverse
images. The disk test concerns arbitrary holomorphic disks.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

def PlotPrincipal (M : ProjectiveModel X n) (S : Set X) : Prop :=
  ∀ {d : ℕ} {g : Vec d → X}, M.Plot g →
    ∃ h : Vec d → ℂ, AnalyticAt ℂ h 0 ∧ ∀ᶠ t in 𝓝 0, g t ∈ S ↔ h t = 0

def DiskTest (M : ProjectiveModel X n) (S : Set X) : Prop :=
  ∀ g : ℂ → X, (∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt g t) →
    (∃ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ S) → ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t ∈ S

theorem PlotPrincipal.analytic (h : M.PlotPrincipal S) : M.PlotAnalyticSet S := by
  classical
  intro k g hg
  obtain ⟨b,hb,he⟩ := h hg
  exact ⟨{b},by simpa using hb,by simpa using he⟩

variable {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m} {f : T → X}

theorem PlotPrincipal.preimage (h : M.PlotPrincipal S) (hf : N.RegularInCharts M f) :
    N.PlotPrincipal (f ⁻¹' S) := by
  intro k g hg
  exact h (hf.preservesPlots hg)

theorem DiskTest.preimage (h : M.DiskTest S) (hf : N.RegularInCharts M f) :
    N.DiskTest (f ⁻¹' S) :=
  fun g hg hm => h (f ∘ g) (fun t ht => hf.holomorphicCurveAt (hg t ht)) hm

/-- Project only points over the principal open. -/
def CoverProjection.projection (F : M.CoverProjection d) (S : Set X) : Set (Vec d) :=
  {v | ∃ y : F.region, M.value y.val ∈ S ∧ (F.proj y).val = v}

theorem PlotAnalyticSet.univ_of_interior [IrreducibleSpace X] (h : M.PlotAnalyticSet S)
    (hc : IsClosed (M.value ⁻¹' S)) (hi : (interior (M.value ⁻¹' S)).Nonempty) : S = univ := by
  obtain ⟨D,hD,hn,ha⟩ := M.exists_analyticCover_diff (whole X)
  have he := M.closure_diff hD hn
  obtain ⟨x,hx⟩ := hi
  have hu : x ∈ closure (M.value ⁻¹' ((whole X : Set X) \ D)) := by rw [he]; exact mem_univ _
  obtain ⟨y,hy,hy'⟩ := (mem_closure_iff.mp hu _ isOpen_interior hx)
  have hs := h.subset_of_near ha hy'
    ((M.eventually_point_iff (M.value y) _).mp (mem_interior_iff_mem_nhds.mp hy))
  have ht := closure_minimal (preimage_mono hs) hc
  rw [he] at ht
  exact eq_univ_of_forall fun z => ht (a := M.point z) (mem_univ _)

end ZilberPink.Coordinates.ProjectiveModel
