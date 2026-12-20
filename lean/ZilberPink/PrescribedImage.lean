import ZilberPink.PrescribedBand
import ZilberPink.ParallelPaths
import ZilberPink.ParallelTail
import ZilberPink.PeriodRationalImageOpen

/-!
# Paths in the closed image of a prescribed curve
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {C : PrescribedCurve n} {A : ModelObj}

/-- The chart coordinates in the target are among the supplied
coordinates of the curve. Its regular map can omit points in the
closed image. -/
structure ChartMap (C : PrescribedCurve n) (A : ModelObj) where
  f : C.X → A.X
  reg : C.M.RegularInCharts A.M f
  j : Fin A.n
  nz : ∀ x, A.M.rep (f x) j ≠ 0
  cols : Fin A.n ↪ Fin (n+1)
  eq_chart : ∀ x, C.G.planeModel.F.pos (C.M.point x) ∘ cols = A.M.chart j (f x)

namespace ChartMap

variable (T : C.ChartMap A)

def Y := T.reg.imageClosure (whole C.X)
def region (V : Set (Vec A.n)) : Set A.M.Points :=
  {t | A.M.value t ∈ (T.Y : Set A.X) ∧ A.M.rep (A.M.value t) T.j ≠ 0 ∧ A.M.chart T.j (A.M.value t) ∈ V}

theorem joined_image {V : Set (Vec A.n)} (ho : IsOpen V) {x : A.X}
    (hx : A.M.point x ∈ T.region V) : ∃ v, JoinedIn (T.region V) (A.M.point x) (A.M.point (T.f v)) := by
  obtain ⟨U,hU,⟨y,hy,hy'⟩,hs⟩ := T.reg.exists_open_in_image (whole C.X)
  have hn : ¬ (T.Y : Set A.X) ⊆ Uᶜ := fun h => h hy hy'
  have hw : A.M.Near x (fun t => A.M.rep t T.j ≠ 0 ∧ A.M.chart T.j t ∈ V) :=
    ⟨T.j,hx.2.1,V,ho.mem_nhds hx.2.2,fun _ hi hu => ⟨hi,hu⟩⟩
  obtain ⟨u,hu,h₀,ht⟩ := A.M.exists_arc_diff hU.isClosed_compl hn hx.1 hw
  change u 0 = x at h₀
  have hp (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : u t ∈ {x | A.M.point x ∈ T.region V} := by
    rcases h.1.eq_or_lt with rfl | h'
    · exact h₀.symm ▸ hx
    exact ⟨(ht _ ⟨h',h.2⟩).2.1,(ht _ ⟨h',h.2⟩).1⟩
  obtain ⟨γ,hγ⟩ := ProjectiveModel.exists_path_of_arc hu hp
  obtain ⟨z,_,hz⟩ := hs ⟨(ht _ ⟨zero_lt_one,le_rfl⟩).2.1,not_not.mp (ht _ ⟨zero_lt_one,le_rfl⟩).2.2⟩
  refine ⟨z,?_⟩
  rw [hz,← h₀]
  exact ⟨γ,fun t => hγ (mem_range_self t)⟩

local instance : Nonempty C.M.Points := ⟨C.M.point (Classical.choice inferInstance)⟩

def ambient (v : Vec (n+1)) : A.M.Points := T.reg.onPoints (invFun C.G.planeModel.F.pos v)

theorem ambient_pos (x : C.X) : T.ambient (C.G.planeModel.F.pos (C.M.point x)) = A.M.point (T.f x) := by
  exact congrArg T.reg.onPoints (leftInverse_invFun C.G.planeModel.F.pos_inj (C.M.point x))

theorem ambient_mem {v : Vec (n+1)} (hv : v ∈ C.base) :
    A.M.value (T.ambient v) ∈ (T.Y : Set A.X) ∧ A.M.rep (A.M.value (T.ambient v)) T.j ≠ 0 ∧
      A.M.chart T.j (A.M.value (T.ambient v)) = v ∘ T.cols := by
  obtain ⟨x,hx⟩ := C.range_pos.symm ▸ hv
  rw [← hx,show x = C.M.point (C.M.value x) from rfl,T.ambient_pos,A.M.value_point]
  exact ⟨subset_closure ⟨_,mem_univ _,rfl⟩,T.nz _,(T.eq_chart _).symm⟩

theorem continuousOn_ambient : ContinuousOn T.ambient C.base := by
  intro v hv U hU
  obtain ⟨_,hj,he⟩ := T.ambient_mem hv
  obtain ⟨W,hW,hh⟩ := ((A.M.eventually_point_iff (A.M.value (T.ambient v)) (· ∈ U)).mp hU).in_chart hj
  rw [he] at hW
  have hc : Continuous (fun v : Vec (n+1) => v ∘ T.cols) := continuous_pi fun i => continuous_apply (T.cols i)
  change ∀ᶠ t in 𝓝[C.base] v, T.ambient t ∈ U
  filter_upwards [self_mem_nhdsWithin,hc.continuousWithinAt.eventually hW] with t ht hw
  obtain ⟨_,hj,he⟩ := T.ambient_mem ht
  exact hh (A.M.value (T.ambient t)) hj (he.symm ▸ hw)

theorem joined_ambient {Q : Finset (JetRing (A.n+A.n))} {u v : Vec (n+1)}
    (h : JoinedIn (C.base ∩ Locus.positive (projectTests T.cols Q)) u v) :
    JoinedIn (T.region (Locus.positive Q)) (T.ambient u) (T.ambient v) := by
  apply (h.map_continuousOn (T.continuousOn_ambient.mono inter_subset_left)).mono
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨hy,hj,he⟩ := T.ambient_mem ht.1
  exact ⟨hy,hj,he.symm ▸ (positive_projectTests T.cols Q t).mp ht.2⟩

end ChartMap

end PrescribedCurve
end
end ZilberPink.Coordinates
