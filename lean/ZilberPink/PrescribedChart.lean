import ZilberPink.PrescribedBand
import ZilberPink.ParallelPaths
import ZilberPink.ParallelTail
import ZilberPink.PeriodRationalImageOpen
import ZilberPink.RegionNearBox

/-!
# Quantitative disks inside varying closed curve images
-/

/-!
## Paths in the closed image of a prescribed curve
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

/-! ## Disks in the closed images -/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open Metric RealSampling
variable {n : ℕ} {C : PrescribedCurve n} {A : ModelObj}

def ChartMap.ImageDisk (T : C.ChartMap A) (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing (A.n+A.n))) (x : A.X) : Prop :=
  ∃ (B : C.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    JoinedIn (T.region (Locus.positive Q)) (A.M.point x) (A.M.point (T.f B.x)) ∧
    (∀ v, JoinedIn (C.base ∩ Locus.positive (projectTests T.cols Q)) B.center v →
      JoinedIn (T.region (Locus.positive Q)) (A.M.point x) (T.ambient v)) ∧
    B.BandDisk k ε τ (projectTests T.cols Q)

def ChartMap.Budget (T : C.ChartMap A) (k b : ℕ) (ε τ : ℝ) : Prop :=
  ∀ Q : Finset (JetRing (A.n+A.n)), (∀ p ∈ Q, p ∈ tests (Fin (A.n+A.n)) b) →
    ∀ x, A.M.point x ∈ T.region (Locus.positive Q) → T.ImageDisk k ε τ Q x

/-- The source coordinate count, number of punctures and projection degree
are bounded in advance. The target and the subvariety may vary. -/
theorem uniform_imageDisk (n m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ C : PrescribedCurve n, C.complexity ≤ m → finrank ℚ C.J ≤ b →
        (∀ p ∈ insert C.pole C.eqs, p ∈ tests (Fin (n+1)) b) →
        ∀ (A : ModelObj) (T : C.ChartMap A), T.Budget k b ε τ := by
  obtain ⟨ε,k₀,he,hk,h⟩ := uniform_disk n m hτ
  refine ⟨ε,k₀,he,hk,fun k hk' b hb C hc hd ht A T Q hQ x hx => ?_⟩
  obtain ⟨v,hv⟩ := T.joined_image (isOpen_positive Q) hx
  let z := C.G.planeModel.F.pos (C.M.point v)
  let R := projectTests T.cols Q
  have hz : z ∈ C.base ∩ Locus.positive R := by
    refine ⟨C.G.planeModel.F.pos_mem _,(positive_projectTests T.cols Q z).mpr ?_⟩
    rw [show z ∘ T.cols = A.M.chart T.j (T.f v) from T.eq_chart v]
    exact hv.target_mem.2.2
  obtain ⟨B,s,h₁,h₂,h₃,hjoin,hr⟩ := (h k hk' b hb C hc hd ht R (projectTests_cost T.cols hQ) z hz).reads (hk.trans hk')
  have heq : T.ambient z = A.M.point (T.f v) := T.ambient_pos v
  have hp := hv.trans (heq ▸ T.joined_ambient (Q:=Q) hjoin)
  exact ⟨B,s,h₁,h₂,h₃,T.ambient_pos B.x ▸ hp,fun w hw => hp.trans (T.joined_ambient hw),hr⟩

theorem ChartMap.Budget.nearby {T : C.ChartMap A} {k c b : ℕ} {ε τ : ℝ} (h : T.Budget k c ε τ)
    (hb : finrank ℚ Gaussian.field + 3*(b+3)+1 ≤ c)
    {P : Finset (JetRing (A.n+A.n))} (hP : ∀ p ∈ P, p ∈ tests (Fin (A.n+A.n)) b)
    {x : A.X} (hx : A.M.point x ∈ T.region (Locus.positive P)) (hn : ‖A.M.chart T.j x‖ ≤ (2:ℝ)^b) :
    ∃ Q, Locus.positive Q ⊆ Locus.positive P ∩ ball (A.M.chart T.j x) ((2:ℝ)^b)⁻¹ ∧ T.ImageDisk k ε τ Q x := by
  obtain ⟨Q,hQ,hsub,ht⟩ := RegionNear.exists_region b (A.M.chart T.j x) hn hx.2.2 hP
  exact ⟨Q,hsub,h Q (fun p hp => tests_mono _ hb (ht p hp)) x ⟨hx.1,hx.2.1,hQ⟩⟩

end PrescribedCurve
end
end ZilberPink.Coordinates
