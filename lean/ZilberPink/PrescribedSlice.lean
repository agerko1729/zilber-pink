import ZilberPink.PrescribedKernel
import ZilberPink.ParallelPlate
import ZilberPink.PrescribedPrime
import ZilberPink.AAZImage
import ZilberPink.ReachableTests
import ZilberPink.PrescribedDisk
import ZilberPink.ParallelChanged

/-!
# Full ambient monodromy returns on a prescribed parallel slice
-/

/-!
## Presenting any prescribed good parallel slice
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
    (a : A.offsets)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

def fiberEquations : Finset (Pol (n+1)) :=
  insert (F.shift A 0) (D.D ∪ Finset.univ.image (fun i : Fin d => F.shift A i.succ - C (a.val i)))

theorem fiberEquations_iff (v : Vec (n+1)) :
    (∀ p ∈ D.fiberEquations a, eval v p = 0) ↔
      eval v (F.shift A 0) = 0 ∧ (∀ p ∈ D.D, eval v p = 0) ∧ F.offsetMap A v = a.val := by
  simp only [fiberEquations,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image,
    Finset.mem_univ,forall_const,map_sub,eval_C,sub_eq_zero,funext_iff,offsetMap]

variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
local instance prescribedOffsetSpace : IrreducibleSpace (F.slice (A.line a)) := F.irreducible_slice _

def curveAt (J : CoeffField) [NumberField J] (hE : D.E ≤ J) (ha : ∀ i, a.val i ∈ J) : PrescribedCurve n where
  X := F.slice (A.line a)
  M := F.model (A.line a)
  P := (A.line a).P
  G := F.curve (A.line a)
  arithmetic := hF.curve (A.arithmetic_line a fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,ha i⟩ : J)).algHom J.val)
  J := J
  eqs := D.fiberEquations a
  pole := F.pole
  denom := fun e => hE (D.pole e)
  coeff := by
    intro p hp e
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hE (D.shift _ _)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hE (D.coeff _ hp _)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rw [coeff_sub]
    apply J.sub_mem (hE (D.shift _ _))
    rw [coeff_C]
    split
    · exact ha i
    · exact J.zero_mem
  range_eq := by
    intro v
    rw [D.fiberEquations_iff,F.range_slice A a]
    constructor
    · rintro ⟨hv,he⟩
      obtain ⟨hn,hd⟩ := (D.equations v).mp hv
      have h₀ := ((F.position_iff A v).mp hv).2.1
      exact ⟨(F.pole_iff A a v h₀ he).mp hn,h₀,hd,he⟩
    rintro ⟨ht,h₀,hd,he⟩
    exact ⟨(D.equations v).mpr ⟨(F.pole_iff A a v h₀ he).mpr ht,hd⟩,he⟩
  open_eq := by
    intro v hv
    obtain ⟨h₀,_,he⟩ := (D.fiberEquations_iff a v).mp hv
    exact (F.pole_iff A a v h₀ he).symm

theorem curveAt_bound : ∃ m, ∀ (a : A.offsets) (J : CoeffField) [NumberField J]
    (hE : D.E ≤ J) (ha : ∀ i, a.val i ∈ J), (D.curveAt a hF J hE ha).complexity ≤ m := by
  let b := A.offsets_nonempty.to_subtype.some
  let w := (A.line b).inc (A.line b).w
  refine ⟨max A.f.natDegree (F.proj ⁻¹' {w}).ncard,fun a J _ hE ha => max_le_max (punctures_card a) ?_⟩
  let L := A.line a
  let u := L.w
  have h : ((F.down L) ⁻¹' {u}).ncard ≤ (F.proj ⁻¹' {L.inc u}).ncard := by
    rw [← (F.embedding L).injective.injOn.ncard_image]
    apply ncard_le_ncard _ (F.finite _)
    rintro _ ⟨v,hv,rfl⟩
    exact (F.square L v).trans (congrArg L.inc hv)
  haveI : PathConnectedSpace {u : Vec (d+1) // eval u F.p ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnected_polynomial w.property)
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (L.inc u) w)
  have hc : (F.proj ⁻¹' {L.inc u}).ncard = (F.proj ⁻¹' {w}).ncard :=
    Nat.card_congr (Equiv.ofBijective _ (F.cover.monodromy_bijective γ))
  exact ((F.curve L).planeModel.S.size u).2.symm.le.trans (h.trans_eq hc)

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-!
## Bounds for the presentation of prescribed slices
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
local instance prescribedLowOffsetSpace (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

variable (a : ℕ → A.offsets) (J : ℕ → CoeffField) [∀ k, NumberField (J k)]
    (hE : ∀ k, D.E ≤ J k) (ha : ∀ k i, (a k).val i ∈ J k)

theorem low_curveAt (hu : Tendsto u (I : Filter ℕ) atTop) (ht : Small I u (fun k => (a k).val))
    (hd : Subpower I (fun k => finrank ℚ (J k)) u) :
    PrescribedCurve.Low I u (fun k => D.curveAt (a k) hF (J k) (hE k) (ha k)) := by
  classical
  obtain ⟨m,hm⟩ := D.curveAt_bound hF
  refine ⟨?_,lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e)),hd,m,.of_forall fun k => hm _ _ _ _⟩
  let q := fun k (i : Fin d) => F.shift A i.succ - C ((a k).val i)
  have hq : ∀ i, LowHeight I u (fun k => q k i) := fun i =>
    (lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift i.succ e))).sub (ht.coeff i) hu
  have h (R : Finset (Pol (n+1))) : R ⊆ D.D → LowHeightList I u (fun k => R ∪ Finset.univ.image (q k)) := by
    induction R using Finset.induction_on with
    | empty => intro _; simpa only [Finset.empty_union] using lowHeightList_image hu q hq
    | @insert p R _ ih =>
      intro hp
      simp only [Finset.insert_union]
      exact low_insert hu (lowHeight_const hu (fun e => D.algebraic_of_mem (D.coeff p (hp (Finset.mem_insert_self ..)) e)))
        (ih fun _ h => hp (Finset.mem_insert_of_mem h))
  exact low_insert hu (lowHeight_const hu (fun e => D.algebraic_of_mem (D.shift 0 e))) (h D.D (fun _ ht => ht))

omit [IrreducibleSpace X] in
theorem field_of_offset {b : ℕ} {t : Vec d} (h : ArithmeticCost t b b) :
    ∃ J : CoeffField, NumberField J ∧ D.E ≤ J ∧ (∀ i, t i ∈ J) ∧ finrank ℚ J ≤ finrank ℚ D.E * b := by
  obtain ⟨J,hJ,_,ht,hd,_⟩ := h
  letI := hJ
  exact ⟨D.E ⊔ J,NumberField.of_module_finite ℚ _,le_sup_left,fun i => (le_sup_right : J ≤ D.E ⊔ J) (ht i),
    (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul_left _ hd)⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-! ## Uniform return disks on the slice -/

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
