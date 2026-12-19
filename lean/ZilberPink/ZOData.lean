import ZilberPink.ZOSpecializes
import ZilberPink.ZLProject
import ZilberPink.ZLInside
import ZilberPink.ZOGermGroup
import ZilberPink.ArithmeticFrameChart
import ZilberPink.Curve

/-!
# Graph representatives of an ordinary center

The base locus is constructed from the displaced point,
which inherits a gap by projection to selected coordinates.
-/

namespace ZilberPink.Coordinates.Variation.FrameChart

open Filter Precision Separation MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r m : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {p : Vec m} (F : V.FrameChart p)

/-- A displaced tuple in the same horizontal marking. -/
structure NearGraph where
  L : Ultrafilter ℕ
  u : ℕ → ℕ
  g : ℝ
  z : ℕ → Vec m
  representative : NearRepresentative L u g p z
  idx : Fin n ↪ Fin m
  center : M.chart F.j (F.base 0) = p ∘ idx
  coords : ∀ᶠ a in (L : Filter ℕ), M.chart F.j (F.base (F.π (z a))) = z a ∘ idx
  identity : ∀ᶠ a in (L : Filter ℕ), F.θ (z a) = 1

namespace NearGraph

variable {F} (e : F.NearGraph)

def y (a : ℕ) : X := F.base (F.π (e.z a))

def points (a : ℕ) : Subvariety X :=
  letI := M.t1
  ZilberPink.point (e.y a)

abbrev Base := ProjectiveModel.BaseLocus (M := M) e.L e.u F.j e.points e.y
abbrev System := Locus.MaximalSystem e.L e.u e.z

theorem tendsto_base : Tendsto (F.π ∘ e.z) (e.L : Filter ℕ) (𝓝 0) := by
  simpa only [F.π₀] using F.projection.continuousAt.tendsto.comp e.representative.tendsto

theorem actual : ∀ᶠ a in (e.L : Filter ℕ), M.rep (e.y a) F.j ≠ 0 ∧ e.y a ∈ V.patch F.i := by
  have h : M.Plot F.base := ⟨F.j,F.chart,F.analytic⟩
  exact e.tendsto_base.eventually (F.chart.and (h.eventually_of_near (V.openPatch _ _ F.mem)))

theorem samples : M.BaseSamples e.L e.u e.g F.j e.points e.y := by
  refine ⟨e.actual.mono (fun _ h => ⟨Set.mem_singleton _,h.1⟩),?_⟩
  intro f hf hn
  let q := fun a => rename e.idx (f a)
  have he : (fun a => eval (M.chart F.j (e.y a)) (f a)) =ᶠ[(e.L : Filter ℕ)]
      fun a => eval (e.z a) (q a) := by
    filter_upwards [e.coords] with a ha
    rw [y,ha,show eval (e.z a) (q a) = _ from eval_rename _ _ _]
  have hv := e.representative.gap q (hf.rename e.idx) (hn.congr he)
  filter_upwards [he,hv] with a ha hh w hw _
  rw [show w = e.y a from hw,ha,hh]

theorem nonempty : Nonempty e.System ∧ Nonempty e.Base :=
  ⟨Locus.exists_maximalSystem e.representative.scale.2 e.z,e.samples.exists_locus e.representative.scale.2⟩

theorem mem_envelope :
    ∀ᶠ a in (e.L : Filter ℕ), e.y a ∈ M.arithmeticClosure {F.base 0} := by
  filter_upwards [e.actual,e.coords,e.representative.specializes] with a ha he hs
  apply (M.mem_arithmeticClosure_iff_chart F.chart.self_of_nhds ha.1).mpr
  rw [y,he,e.center]
  intro q hq
  have hh := hs (rename e.idx q)
  rw [eval₂_rename,eval₂_rename] at hh
  exact hh hq

/-- Only inclusion of Lie directions is required. The group
is formed in the original marking on the entire local base germ. -/
def LieBound (N : e.System) (B : e.Base) : Prop :=
  ∀ᶠ a in (e.L : Filter ℕ), ∀ T ∈ lie (V.germGroup (B.Y a) F.i (e.y a)), ∃ v,
    (Locus.atPoint (N.p a) (e.z a)).mulVec v ∈ Locus.free N.s ∧ derivativeAt F.θ (e.z a) v = T

end NearGraph

def HasLowRepresentative : Prop := ∃ (e : F.NearGraph) (N : e.System) (B : e.Base), e.LieBound N B

end
end ZilberPink.Coordinates.Variation.FrameChart
