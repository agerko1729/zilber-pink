import ZilberPink.PrescribedPrime
import ZilberPink.BandRegionMove
import ZilberPink.BandRegionFine
import ZilberPink.PrescribedPackets
import ZilberPink.PrescribedKernel
import ZilberPink.ParallelSample
import ZilberPink.RegionDepthDisk

/-!
# Finite monodromy returns within the given curve and test region
-/

/-!
## Separated centers reachable within the prescribed curve
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)}
    {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {C : ℕ → PrescribedCurve n}

open SheetReturns
def Accessible (C : PrescribedCurve n) (z : Vec (n+1))
    (Q : Finset (JetRing ((n+1)+(n+1)))) (r : ℕ) : Set (Vec (n+1)) :=
  {v | JoinedIn (C.base ∩ Locus.positive Q) z v ∧ closedBall v (Real.exp (-(r:ℝ))) ⊆ Locus.positive Q}

theorem Low.exists_centers (D : Low I u C) (hu : Tendsto u (I : Filter ℕ) atTop) (hQ : LowHeightList I u Q)
    (hz : ∀ᶠ k in (I : Filter ℕ), z k ∈ (C k).base ∩ Locus.positive (Q k)) :
    ∃ (y : ℕ → Vec (n+1)) (N : MaximalSystem I u y) (r : ℕ → ℕ),
      (∀ i, Moderate I u 0 (fun k => y k i)) ∧ Gap I u 0 y ∧ dimension N.s = 1 ∧ Subpower I r u ∧
      (∀ᶠ k in (I : Filter ℕ), y k ∈ (C k).base) ∧
      ∀ κ > (0:ℝ), ∀ᶠ k in (I : Filter ℕ), ∀ (j : Fin (dimension N.s) ↪ Fin (n+1)) (T : N.FineSheet k j (fineRadius u κ k)),
        MapsTo T.lift (ball (y k ∘ j) (fineRadius u κ k)) ((C k).Accessible (z k) (Q k) (r k)) := by
  classical
  let U := fun k => (C k).base ∩ Locus.positive (Q k)
  have h (k) : ∃ v, z k ∈ U k → JoinedIn (U k) (z k) v ∧ ¬ IsAlgebraic ℚ (v 0) := by
    by_cases h : z k ∈ U k
    · unfold U at h ⊢
      obtain ⟨v,hv⟩ := (C k).G.planeModel.joined_transcendental (isOpen_positive _) h
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using h
  have hw' := hz.mono fun k h => hw k h
  have hn : ¬ Small I u w := by
    rintro ⟨_,_,hs⟩
    obtain ⟨k,h,J,hJ,_,hh,_⟩ := (hw'.and hs).exists
    letI := hJ
    exact h.2 ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hh 0⟩:J)).algHom J.val)
  obtain ⟨B⟩ := exists_maximalSystem hu w
  let Q' := fun k => insert (normTest (C k).pole) (Q k)
  have hQ' : LowHeightList I u Q' := low_insert hu (low_normTest hu D.pole) hQ
  have hw'' : ∀ᶠ k in (I : Filter ℕ), w k ∈ univ ∩ Locus.positive (Q' k) := by
    filter_upwards [hw'] with k h
    refine ⟨mem_univ _,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff]
      exact (((C k).equations _).mp h.1.target_mem.1).1
    exact h.1.target_mem.2 _ hp
  have ha : ArithmeticPiece Gaussian.field (univ : Set (Vec (n+1))) := by
    simpa using ArithmeticPiece.closed (fun _ : Unit => (0 : DiskMoments.FieldCover.Affine.Poly Gaussian.field (n+1)))
  obtain ⟨f,y,N,r,hy,_,hsm,hr,hsub,hh⟩ := B.exists_fine_region ha hu hQ' hw''
  have hd := D.prime B hu (hw'.mono fun _ h => h.1.target_mem.1)
  have hl (κ : ℝ) (hk : 0 < κ) : ∀ᶠ k in (I : Filter ℕ),
      ∀ (j : Fin (dimension N.s) ↪ Fin (n+1)) (T : N.FineSheet k j (fineRadius u κ k)),
        MapsTo T.lift (ball (y k ∘ j) (fineRadius u κ k)) ((C k).Accessible (z k) (Q k) (r k)) := by
    filter_upwards [hh κ hk,hsub,hd,hw'] with k hh hs hd hw j T v hv
    have he : B.region k (insert (normTest f) (Q' k)) ⊆ U k := by
      intro t ht
      have hn := (hs.2 ht).2 _ (Finset.mem_insert_self ..)
      rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at hn
      exact ⟨hd _ ht.2 hn,fun p hp => (hs.2 ht).2 _ (Finset.mem_insert_of_mem hp)⟩
    obtain ⟨h₁,h₂⟩ := hh j T hv
    exact ⟨hw.1.trans (h₁.mono he),fun t ht p hp => h₂ ht _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)))⟩
  obtain ⟨j,hj⟩ := N.exists_fine_sheets ⟨le_rfl,hu⟩ hy.moderate hy.gap
  have hxy : ∀ᶠ k in (I : Filter ℕ), y k ∈ (C k).base := by
    filter_upwards [hl 1 zero_lt_one,hj 1 zero_lt_one] with k h ⟨T⟩
    have ht := h j T (mem_ball_self T.pos)
    rw [T.center] at ht
    exact ht.1.target_mem.1
  have hd := D.dimension_le_one N hu hxy
  have hp := mt (N.dimension_zero_iff_small hu).mp (mt hsm hn)
  exact ⟨y,N,r,hy.moderate,hy.gap,by omega,hr,hxy,hl⟩
end PrescribedCurve
end
end ZilberPink.Coordinates

/-!
## Bounded algebraic marks in the given component of the test region
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)}
    {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {C : ℕ → PrescribedCurve n}

theorem Low.exists_marks (D : Low I u C) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hz : ∀ᶠ a in (I : Filter ℕ), z a ∈ (C a).base ∩ Locus.positive (Q a)) :
    ∃ d e : ℕ → ℕ, Subpower I d u ∧ Subpower I e u ∧ ∀ᶠ a in (I : Filter ℕ), ∃ B : (C a).Mark,
      ArithmeticCost B.center (d a) (d a) ∧ finrank ℚ B.J ≤ e a ∧ JoinedIn ((C a).base ∩ Locus.positive (Q a)) (z a) B.center := by
  classical
  let R := fun a => insert (normTest (C a).pole) (Q a)
  have hR : LowHeightList I u R := low_insert hu (low_normTest hu D.pole) hQ
  have hp : ∀ᶠ a in (I : Filter ℕ), z a ∈ Locus.positive (R a) := by
    filter_upwards [hz] with a h f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff]
      exact (((C a).equations _).mp h.1).1
    exact h.2 _ hf
  obtain ⟨N⟩ := exists_maximalSystem hu z
  obtain ⟨v,⟨d,hd,hcost⟩,h⟩ := N.exists_reachable_sample hu hR hp
  refine ⟨d,_,hd,D.field.mul hd,?_⟩
  filter_upwards [h,hcost,D.prime N hu (hz.mono fun _ h => h.1)] with a h hc he
  have hj : JoinedIn ((C a).base ∩ Locus.positive (Q a)) (z a) (v a) := by
    apply h.mono
    intro w hw
    have hn := hw.1.1 _ (Finset.mem_insert_self ..)
    rw [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at hn
    exact ⟨he w hw.2 hn,fun t ht => hw.1.1 t (Finset.mem_insert_of_mem ht)⟩
  obtain ⟨x,hx⟩ := (C a).range_pos.symm ▸ hj.target_mem.1
  obtain ⟨J,hJ,_,hv,he,_⟩ := show ArithmeticCost _ _ _ from hc
  letI := hJ
  let T := (C a).J ⊔ J
  letI : NumberField T := NumberField.of_module_finite ℚ _
  let B : (C a).Mark := ⟨(C a).M.value x,T,le_sup_left,fun i => (le_sup_right : J ≤ T) (hx.symm ▸ hv i)⟩
  have he' : B.center = v a := hx
  refine ⟨B,he'.symm ▸ hc,?_,he'.symm ▸ hj⟩
  exact (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul_left _ he)

end PrescribedCurve
end
end ZilberPink.Coordinates

/-! ## Constructing a return disk -/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve

open MvPolynomial RealSampling Metric
variable {n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec (n+1)}
    {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {C : ℕ → PrescribedCurve n}

open DiskMoments DiskMoments.FieldCover SheetReturns

def HasDisk (B₀ : PrescribedCurve n) (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) (z : Vec (n+1)) : Prop :=
  ∃ (B : B₀.Mark) (b : ℕ), ArithmeticCost B.center b b ∧ (b:ℝ) ≤ (k:ℝ)^τ ∧ (finrank ℚ B.J:ℝ) ≤ (k:ℝ)^τ ∧
    JoinedIn (B₀.base ∩ Locus.positive Q) z B.center ∧ B₀.arithmetic.ReturnDisk B.algebraic k ε τ Q B.center

theorem Low.eventually_disk (D : Low I u C) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ (C a).base ∩ Locus.positive (Q a))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (I : Filter ℕ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε → (C a).HasDisk (u a) ξ τ (Q a) (y a) := by
  obtain ⟨d,e,hs,hdeg,hmark⟩ := D.exists_marks hu hQ hy
  obtain ⟨z,N,c,hm,hg,hd,hc,hz,hhc⟩ := D.exists_centers hu hQ hy
  obtain ⟨j,_,h⟩ := D.packets N hu hdeg hd hz hm hg
  obtain ⟨ε,η,δ,he,hh,hδ,h⟩ := h 1 zero_lt_one
  refine ⟨min ε (min η δ⁻¹),lt_min he (lt_min hh (inv_pos.mpr hδ)),?_⟩
  filter_upwards [h,hhc 1 zero_lt_one,hmark,hu.eventually (eventually_ge_atTop 1),(subpower_iff_rpow hu).mp hc τ hτ,
    (subpower_iff_rpow hu).mp hdeg τ hτ,(subpower_iff_rpow hu).mp hs τ hτ] with a h hhc hmark h₁ hc hdeg hs ξ hξ hb
  obtain ⟨B,hsize,hde,hjump⟩ := hmark
  obtain ⟨T⟩ := h.1
  let U := ball (z a ∘ j) (fineRadius u 1 a)
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr h₁
  have hR : fineRadius u 1 a = Real.exp (-(u a:ℝ)*Real.log (u a)) := by
    simp only [fineRadius,fineScale,Real.rpow_one]
  obtain ⟨hξε,hξη,hξδ⟩ : ξ ≤ ε ∧ ξ ≤ η ∧ ξ ≤ δ⁻¹ := by simpa only [le_min_iff] using hb
  refine ⟨B,d a,hsize,hs,(Nat.cast_le.mpr hde).trans hdeg,hjump,?_⟩
  refine ⟨_,hd,j,_,_,T.lift,hR,T.analytic,?_,?_,?_⟩
  · intro s hs t ht
    have h : (dimension N.s:ℝ) = 1 := by rw [hd,Nat.cast_one]
    simpa only [h,mul_one] using T.lipschitz s hs t ht
  · intro t ht
    obtain ⟨hp,hr⟩ := hhc j T ht
    exact ⟨T.projects t ht,hjump.symm.trans hp,(closedBall_subset_closedBall (Real.exp_le_exp.mpr (neg_le_neg hc))).trans hr⟩
  intro H _ _ _ _ ρ hρ hb
  obtain ⟨K,J,hJ,h₁,_,h₂,h₃,h⟩ := h.2 B hde H ρ hρ (hb.trans (Real.rpow_le_rpow_of_exponent_le hu' hξη))
  obtain ⟨hv,h⟩ := h T
  have hδξ : δ ≤ ξ⁻¹ := by
    rw [← inv_inv δ]
    exact inv_anti₀ hξ hξδ
  refine ⟨K,J,hJ,T.chart K.cover hv,h₁,h₂,h₃.trans (Real.rpow_le_rpow_of_exponent_le hu' hδξ),fun _ => rfl,?_⟩
  intro p hp i
  have h' : K.PacketBound (T.chart K.cover hv) i J (U ∩ principal p) (fineScale u ε a) ((fineScale u 1 a)^(1-ε)) :=
    h p hp i
  refine h'.weaken (Real.rpow_le_rpow_of_exponent_le hu' hξε) ?_
  rw [fineScale,Real.rpow_one]
  exact Real.rpow_le_rpow_of_exponent_le hu' (sub_le_sub_left hξε 1)

end PrescribedCurve
end
end ZilberPink.Coordinates
