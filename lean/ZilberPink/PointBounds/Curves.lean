import ZilberPink.CurveCriterion
import ZilberPink.GradingProjectorBound
import ZilberPink.PeriodFactorRealization
import ZilberPink.PeriodRationalCofinite
import ZilberPink.PointBounds.Certificates
import ZilberPink.PointBounds.FlagRank
import ZilberPink.PointBounds.Height
import ZilberPink.PointBounds.Monodromy
import ZilberPink.PointBounds.PeriodCoordinates
import ZilberPink.PointBounds.Plots

/-!
# Subpower counting of points with orbit loss on a curve

Only the moving part of a period chart needs independent
coordinates. The point grading lies in the rational space
spanned by the marked integer columns. Its displacement
lies in the monodromy algebra. The allowed fiber dimension
is bounded by the rank of the intersection of these spaces.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter RationalAdvance
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- High loss refers to the dimension of the Hodge orbit,
regardless of whether a point is special or atypical. -/
def highOrbitLoss (y : B.X) : Prop :=
  V.data.a (ZilberPink.point y) + 2 ≤ V.data.a (whole B.X)

/-- Least denominator of any certificate for at least two
units of loss. It is used only at points of high loss. -/
def lossCost (x : B.X) : ℕ :=
  sInf {n | GradingProjector.Cert V x n (V.data.a (whole B.X) - 2)}

private theorem cert_native {x : B.X} (hx : V.highOrbitLoss x) :
    GradingProjector.Cert V x (lieDenominator V (ZilberPink.point x)) (V.data.a (whole B.X)-2) := by
  obtain ⟨R,P,_,hr,hc,hg,he,d,hd,hi,hn⟩ := chart_certificate V (V.covers x)
    (Y:=ZilberPink.point x) (mem_singleton x)
  exact ⟨R,P,hr,hc,hg,he.le.trans (le_sub_iff_add_le.mpr hx),d,hd,hn.le,hi⟩

theorem lossCost_spec {x : B.X} (hx : V.highOrbitLoss x) :
    GradingProjector.Cert V x (V.lossCost x) (V.data.a (whole B.X)-2) :=
  Nat.sInf_mem (show {n | GradingProjector.Cert V x n (V.data.a (whole B.X)-2)}.Nonempty from
    ⟨_,V.cert_native hx⟩)

theorem lossCost_le_native {x : B.X} (hx : V.highOrbitLoss x) :
    V.lossCost x ≤ lieDenominator V (ZilberPink.point x) :=
  Nat.sInf_le (V.cert_native hx)

theorem cert_iff_lossCost (x : B.X) (n : ℕ) :
    GradingProjector.Cert V x n (V.data.a (whole B.X)-2) ↔ V.highOrbitLoss x ∧ V.lossCost x ≤ n := by
  constructor
  · intro hc
    refine ⟨?_,Nat.sInf_le hc⟩
    rw [highOrbitLoss,V.domain_point]
    exact le_sub_iff_add_le.mp hc.rank_le
  rintro ⟨h,hn⟩
  exact (V.lossCost_spec h).mono hn le_rfl

private theorem near_columns_loss (x : B.X) :
    let N := lieSpace (V.rational_algebraicMonodromy x)
    ∃ C : ℕ, B.M.Near x fun y => V.highOrbitLoss y →
      ∃ Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
        let S := Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ)))
        (∀ i j k, ‖(Z i j k : ℂ)‖ ≤ (C*V.lossCost y:ℕ)) ∧
        (V.H x y).det ≠ 0 ∧ grade V.weight V.label (V.H x y) ∈ S ∧
        grade V.weight V.label (V.H x y) - grade V.weight V.label (V.H x x) ∈ N ∧
        Filtered.rank (parabolicSpace V.label (V.H x y)) (S ⊓ N) + 2 ≤ V.monodromyOrbitRank x := by
  obtain ⟨C,hC⟩ := near_cert_columns V x
  refine ⟨C,((V.openPatch x x (V.covers x)).and (hC.and (V.near_moving_loss x))).mono ?_⟩
  rintro y ⟨hy,hc,hd,h⟩ hl
  obtain ⟨Z,hZ,hr,hg,hm,he⟩ := hc _ _ (V.lossCost_spec hl)
  have hh := h _ hr hg hm
  exact ⟨Z,hZ,(V.polarized _ _ hy).basis,hm,hd,by linarith⟩

/-- The polynomial degree and the chart may depend on k. The
exponent on the number of points depends only on the lattice rank. -/
theorem local_count_cost (hd : sdim (whole B.X) = 1) :
    B.M.LocalCount V.highOrbitLoss V.lossCost
      (15*2^(FlagGerm.width r)) := by
  classical
  intro k x
  obtain ⟨C,hC⟩ := V.near_columns_loss x
  let m := V.monodromyOrbitRank x
  let N := lieSpace (V.rational_algebraicMonodromy x)
  by_cases hm : 2 ≤ m
  swap
  · have he : B.M.Near x fun y => ¬ V.highOrbitLoss y := by
      apply hC.mono
      intro y hy hl
      obtain ⟨Z,_,_,_,_,he⟩ := hy hl
      have hf := Filtered.rank_nonneg (parabolicSpace V.label (V.H x y))
        (Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ))) ⊓ N)
      exact hm (le_trans (by linarith) he)
    refine ⟨{y | ¬ V.highOrbitLoss (B.M.value y)},(B.M.eventually_point_iff x _).mpr he,1,?_⟩
    intro H hH E hE
    have hz : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun y hy => (hE y hy).1 (hE y hy).2.1)
    rw [hz,Finset.card_empty,Nat.cast_zero]
    exact pow_nonneg (zero_le_one.trans hH) _
  have he : (Order.height (whole B.X)).toNat = 1 := by unfold sdim at hd;omega
  have hs : B.M.SmoothOfDim 1 := he ▸ B.smooth.2
  obtain ⟨P⟩ := hs.exists_local_plot x
  let p := (m-2).toNat
  have hp : (↑(p+2) : ℤ) = m := by unfold p;omega
  obtain ⟨R,L,_,_,hr,ha,hi⟩ := V.exists_independent_moving_plot B.smooth P hp.le
  let A := V.H x x
  let f t := L (grade V.weight V.label (A * (R t)⁻¹) - grade V.weight V.label A)
  let F := FlagGerm.family N V.weight V.label A L FlagGerm.slot p (V.polarized x x (V.covers x)).basis
  refine P.count_incidence F f ha hi C ?_ k
  have hevent {Q : B.X → Prop} (hh : B.M.Near x Q) : ∀ᶠ t in 𝓝 0, Q (P.g t) :=
    P.plot.eventually_of_near (P.center.symm ▸ hh)
  filter_upwards [hr,hevent hC] with t ht hc hl
  obtain ⟨Z,hZ,hh,hg,hn,ha⟩ := hc hl
  refine ⟨FlagGerm.entries Z,FlagGerm.entries_bound Z hZ,?_⟩
  apply (FlagGerm.mem_family ..).mpr
  unfold FlagGerm.Realizes
  rw [FlagGerm.columns_entries]
  refine ⟨V.H x (P.g t),R t,hh,ht.1,ht.2.1,ht.2.2.2,hg,hn,?_,rfl⟩
  apply (add_le_add_iff_right (2:ℤ)).mp
  exact ha.trans_eq hp.symm

/-- Competing certificates may use distinct rational subspaces,
and only have to certify loss two. The count is of base points. -/
theorem compact_count_certificates (hd : sdim (whole B.X) = 1) (K : Set B.M.Points) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      let S := {y | B.M.point y ∈ K ∧ GradingProjector.Cert V y n (V.data.a (whole B.X)-2)}
      S.Finite ∧ (S.ncard:ℝ) ≤ A*(n:ℝ)^ε := by
  obtain ⟨A,hA,ha⟩ := (V.local_count_cost hd).subpower K hK ε hε
  refine ⟨A,hA,fun n hn => ?_⟩
  simpa only [V.cert_iff_lossCost,Nat.cast_le] using ha n (by exact_mod_cast hn)

/-- For a fixed denominator bound this statement is global and
requires only a loss of one. -/
theorem finite_curve_certificates (hd : sdim (whole B.X) ≤ 1) (N : ℕ) :
    {x | GradingProjector.Cert V x N (V.data.a (whole B.X)-1)}.Finite := by
  let T := {x | GradingProjector.Cert V x N (V.data.a (whole B.X)-1)}
  have h : GradingProjector.Bound V (whole B.X) T := ⟨N,fun _ hx => hx⟩
  exact (B.M.finite_proper_curve hd isClosed_closure (subset_univ _) (h.nonDense (subset_univ _))).subset subset_closure

end
end ZilberPink.Coordinates.Variation
