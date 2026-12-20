import ZilberPink.PrescribedLowOffset
import ZilberPink.PrescribedDisk
import ZilberPink.ParallelChanged

/-!
# Full ambient monodromy returns on a prescribed parallel slice
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}
local instance prescribedSliceSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

variable (hs : M.Smooth)

def SliceDisk (a : A.offsets) (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) (z : Vec (n+1)) : Prop :=
  ∃ (B : D.Mark) (b : ℕ), B.a = a ∧ ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    JoinedIn (F.plate A a ∩ Locus.positive Q) z B.center ∧
    (B.arithmetic hF).ReturnDisk B.point_arithmetic k ε τ Q B.center ∧
    SurjectiveCurve.Arithmetic.ChangedBandDisk hs hM (B.arithmetic_curve hF hs) k ε τ Q B.center

theorem sliceDisk_of_curveAt {a : A.offsets} {J : CoeffField} [NumberField J]
    {hE : D.E ≤ J} {ha : ∀ i, a.val i ∈ J} {k : ℕ} {ε τ : ℝ} {Q : Finset (JetRing ((n+1)+(n+1)))} {z : Vec (n+1)}
    (hk : 1 ≤ k) (h : (D.curveAt a hF J hE ha).HasDisk k ε τ Q z) : D.SliceDisk hF hs a k ε τ Q z := by
  obtain ⟨B,b,hc,hb,hdeg,hpath,hr⟩ := h
  let W : D.Mark := ⟨a,B.x,B.J,hE.trans B.field_le,B.values⟩
  have ht : (W.arithmetic hF).ReturnDisk W.point_arithmetic k ε τ Q W.center := hr
  refine ⟨W,b,rfl,hc,hb,hdeg,?_,ht,(W.arithmetic_curve hF hs).changedBandDisk_of_returnDisk hs hk ht⟩
  rw [← F.affine_eq_plate A a]
  exact hpath

theorem uniform_sliceDisk {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^ε →
      ∀ a : A.offsets, ArithmeticCost a.val b b →
        ∀ Q : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ Q, f ∈ tests (Fin ((n+1)+(n+1))) b) →
        ∀ z ∈ F.plate A a ∩ Locus.positive Q, D.SliceDisk hF hs a k ε τ Q z := by
  by_contra! h
  let e := fun a : ℕ => (1:ℝ)/(a+1)
  have he (a) : 0 < e a := by unfold e; positivity
  choose k hk b hb t ht Q hQ z hz hf using fun a => h (e a) (a+1) (he a) (Nat.succ_pos a)
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto k (I : Filter ℕ) atTop := tendsto_atTop.mpr fun t =>
    ((eventually_ge_atTop t).filter_mono hi).mono fun a ha => ha.trans ((Nat.le_succ a).trans (hk a))
  have he' (δ : ℝ) (hd : 0 < δ) : ∀ᶠ a in (I : Filter ℕ), e a ≤ δ := by
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ht.mono_left hi).eventually (eventually_le_nhds hd)
  have hh : Subpower I b k := by
    apply (subpower_iff_rpow hu).mpr
    intro δ hd
    filter_upwards [he' δ hd,hu.eventually (eventually_ge_atTop 1)] with a ha hk
    exact (hb a).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) ha)
  choose J hJ hE hv hd using fun a => D.field_of_offset (ht a)
  letI := hJ
  have hdeg : Subpower I (fun a => finrank ℚ (J a)) k := fun j =>
    (((subpower_const hu (finrank ℚ D.E)).mul hh) j).mono fun a ha => (Nat.pow_le_pow_left (hd a) _).trans ha
  let C := fun a => D.curveAt (t a) hF (J a) (hE a) (hv a)
  have hC : PrescribedCurve.Low I k C := D.low_curveAt hF t J hE hv hu ⟨b,hh,.of_forall ht⟩ hdeg
  have hpos (a) : z a ∈ (C a).base ∩ Locus.positive (Q a) := by
    rw [show (C a).base = F.plate A (t a) from F.affine_eq_plate A (t a)]
    exact hz a
  obtain ⟨ε,hε,hr⟩ := hC.eventually_disk hu (lowHeightList_of_tests hu hh (.of_forall hQ)) (.of_forall hpos) hτ
  obtain ⟨a,hr,he'⟩ := (hr.and (he' ε hε)).exists
  exact hf a (D.sliceDisk_of_curveAt hF hs ((Nat.succ_pos a).trans_le (hk a)) (hr _ (he a) he'))

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
