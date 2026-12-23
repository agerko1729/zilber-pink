import ZilberPink.CutReturnSystem
import ZilberPink.BandRegionFine

/-!
# Reaching a separated smooth subcurve inside the original low locus
-/

/-!
## The row dimension is intrinsic to the sequence of primes
-/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

namespace MaximalSystem
variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (B : MaximalSystem L u y)

theorem dimension_of_prime (hu : Tendsto u (L : Filter ℕ) atTop) (h : N.prime =ᶠ[(L : Filter ℕ)] B.prime) :
    dimension N.s = dimension B.s := by
  have hdet : ∀ᶠ a in (L : Filter ℕ), (atPoint (N.p a) (y a)).det ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    have hh := (B.low_iff hu ((N.low_jac hu).det hu)).mpr (hz.mono fun a ha => by rw [RingHom.map_det]; exact ha)
    obtain ⟨a,he,hm⟩ := (h.and hh).exists
    rw [← he] at hm
    have hv := (N.chart a).center_mem _ hm
    rw [RingHom.map_det] at hv
    exact N.det a hv
  obtain ⟨a,he,hd,hz,hw⟩ := (h.and (hdet.and (N.system.zero.and B.system.zero))).exists
  obtain ⟨A⟩ := exists_chart N.s hd
  have hy : y a ∈ PrimeChart.locus (N.prime a) := he.symm ▸ (B.chart a).center_mem
  have hA := (N.chart a).prime_eq_at_regular A hz hy
  have ha := A.finrank_zariskiTangent (fun j hj => hy _ ((N.chart a).row_mem hz hj))
  rw [hA] at ha
  change finrank ℂ (zariskiTangent (N.prime a) (y a)) = _ at ha
  rw [he] at ha
  exact ha.symm.trans ((B.chart a).finrank_zariskiTangent hw)

end MaximalSystem
end
end ZilberPink.Precision.Locus

/-! ## Reaching a smooth subcurve -/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

open Set MvPolynomial RealSampling SheetReturns
variable (N : MaximalSystem L u x) {P : ℕ → Finset (JetRing (n+n))}

private theorem exists_low_cut (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (w : ℕ → Vec n) (T : MaximalSystem L u w), dimension T.s = min (dimension N.s) 1 ∧
      ∀ᶠ a in (L : Filter ℕ), JoinedIn (N.region a (P a)) (x a) (w a) ∧ N.prime a ≤ T.prime a := by
  by_cases hd : dimension N.s ≤ 1
  · obtain ⟨_,_,h⟩ := N.exists_reachable_sample hu hP hx
    exact ⟨x,N,(min_eq_left hd).symm,h.mono fun _ h => ⟨h.trans h.symm,le_rfl⟩⟩
  rw [min_eq_right (by omega : 1 ≤ dimension N.s)]
  exact N.exists_curve_cut hu (by omega) hP hx

theorem exists_reached_curve (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (y : ℕ → Vec n) (B : MaximalSystem L u y) (r : ℕ → ℕ),
      (∀ i, Moderate L u 0 (fun a => y a i)) ∧ Gap L u 0 y ∧ dimension B.s = min (dimension N.s) 1 ∧ Subpower L r u ∧
      (∀ᶠ a in (L : Filter ℕ), N.prime a ≤ B.prime a ∧ y a ∈ N.reached a (P a) (Real.exp (-(r a:ℝ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ a in (L : Filter ℕ), ∀ (j : Fin (dimension B.s) ↪ Fin n)
        (F : B.FineSheet a j (fineRadius u κ a)),
          MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) (N.reached a (P a) (Real.exp (-(r a:ℝ)))) := by
  obtain ⟨w,T,hT,hw⟩ := N.exists_low_cut hu hP hx
  let Q := fun a => N.regularTests a (P a)
  have hQ : LowHeightList L u Q := low_insert hu (low_normTest hu ((N.low_jac hu).det hu)) hP
  have hv : ∀ᶠ a in (L : Filter ℕ), w a ∈ univ ∩ positive (Q a) := hw.mono fun a h =>
    ⟨mem_univ _,((N.region_iff a h.1.source_mem.1.2.2 _ _).mp h.1.target_mem).1⟩
  have ha : ArithmeticPiece Gaussian.field (univ : Set (Vec n)) := by
    simpa using ArithmeticPiece.closed (fun _ : Unit => (0 : Affine.Poly Gaussian.field n))
  obtain ⟨f,y,B,r,hy,he,_,hr,hsub,hh⟩ := T.exists_fine_region ha hu hQ hv
  have hdim := (T.dimension_of_prime B hu he).symm.trans hT
  have h (κ : ℝ) (hk : 0 < κ) : ∀ᶠ a in (L : Filter ℕ), ∀ (j : Fin (dimension B.s) ↪ Fin n)
      (F : B.FineSheet a j (fineRadius u κ a)),
        MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) (N.reached a (P a) (Real.exp (-(r a:ℝ)))) := by
    filter_upwards [hh κ hk,hsub,hw] with a h hsub hw j F v hv
    obtain ⟨h₁,h₂⟩ := h j F hv
    have hs : T.region a (insert (normTest f) (Q a)) ⊆ N.region a (P a) := by
      intro z hz
      apply (N.region_iff a hw.1.source_mem.1.2.2 _ _).mpr
      exact ⟨(hsub.2 hz).2,fun p hp => hz.2 p (hw.2 hp)⟩
    exact ⟨hw.1.trans (h₁.mono hs),fun z hz p hp => h₂ hz _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))⟩
  refine ⟨y,B,r,hy.moderate,hy.gap,hdim,hr,?_,h⟩
  obtain ⟨j,hj⟩ := B.exists_fine_sheets ⟨le_rfl,hu⟩ hy.moderate hy.gap
  filter_upwards [he,hw,h 1 zero_lt_one,hj 1 zero_lt_one] with a he hw h hj
  obtain ⟨F⟩ := hj
  have hv := h j F (mem_ball_self F.pos)
  rw [F.center] at hv
  exact ⟨he ▸ hw.2,hv⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
