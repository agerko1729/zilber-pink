import ZilberPink.ArithmeticSamplesComparison
import ZilberPink.RationalSweepWitness

/-!
# Testing moving systems with arithmetic frozen slots

The moving system has maximal period rank on every irreducible
input. The arithmetic test itself only refers to the whole base.
There is no arithmetic model hypothesis on the variation.
-/

namespace ZilberPink.Coordinates.ArithmeticSamples

open Set PointWitness
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (D : V.MonodromySplit B.smooth z)

theorem exists_arithmetic_samples :
    ∃ L : List B.X, (∀ x ∈ L, x ∈ arithmeticPoints V (whole B.X)) ∧ L.length ≤ D.fixed.variation.dimPointLie z ∧
      arithmeticPoints V (whole B.X) ⊆ arithmeticPoints (D.moving.weighted.withFrozen L).V (whole B.X) := by
  obtain ⟨L,hL,hl,he⟩ := D.exists_samples_on (arithmeticPoints V (whole B.X))
  refine ⟨L,hL,hl,fun x hx => ⟨hx.1,hx.2.1,?_⟩⟩
  have hh := he x hx (whole B.X) hx.1
  have hf := hx.2.2
  rw [Variation.source_defect_sdim] at hf ⊢
  omega

theorem ranks_of_drop {x : B.X} (hx : V.pointOrbitRank x < V.data.e (whole B.X)) :
    4 ≤ D.s ∧ 0 < sdim (whole B.X) ∧ sdim (whole B.X) < D.moving.variation.data.a (whole B.X) := by
  have hd : 0 < sdim (whole B.X) := by
    have hn : point x ≠ whole B.X := fun he =>
      (ne_of_lt hx) ((V.source_defect_point x).symm.trans (congrArg V.data.e he))
    simpa only [B.point_dim] using sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole (point x)) hn)
  have ht := D.spread le_rfl
  obtain ⟨y,hy,he⟩ := (V.domain_isGreatest (whole B.X)).1
  have hh := ht y hy x (mem_univ _)
  rw [he] at hh
  rw [Variation.source_defect_sdim] at hx
  have ha : sdim (whole B.X) < D.moving.variation.data.a (whole B.X) := by omega
  refine ⟨?_,hd,ha⟩
  by_contra! hr
  have hk := D.moving.variation.domain_le_one_low_rank (by omega) (whole B.X)
  omega

def Moving (W : WeightedVariation B.M 0) (z : B.X) : Prop :=
  W.V.FullMonodromyLie B.smooth z ∧ (∀ x, W.V.monodromyDimension x = W.r) ∧ W.V.NoMonodromyInvariants z ∧
    4 ≤ W.r ∧ 0 < sdim (whole B.X) ∧ sdim (whole B.X) < W.V.data.a (whole B.X) ∧ ∀ Y, W.V.data.p Y = sdim Y

def Tests (B : ModelObj) : Prop :=
  ∀ (W : WeightedVariation B.M 0) (z : B.X), Moving W z → ∀ L : List B.X,
    (∀ x ∈ L, Chow.DefinedOverAlgebraics B.M.chow {x}) →
    (W.withFrozen L).V.BoundsArithmeticPoints (whole B.X)

theorem Tests.bounds (h : Tests B) (V : Variation B.M r) (hp : ∀ Y, V.data.p Y = sdim Y) :
    V.BoundsArithmeticPoints (whole B.X) := by
  by_cases hn : (arithmeticPoints V (whole B.X)).Nonempty
  swap
  · exact ⟨∅,isClosed_empty,fun he => he (mem_univ (Classical.arbitrary B.X)),
      fun x hx ha ht => hn ⟨x,hx,ha,ht⟩⟩
  obtain ⟨z,hz⟩ := hn
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  obtain ⟨hr,hd,ha⟩ := ranks_of_drop D hz.2.2
  have hm : Moving D.moving.weighted z :=
    ⟨D.fullLie,D.moving_rank_at,D.noMonodromyInvariants,hr,hd,ha,fun Y => (congrFun D.moving_period Y).trans (hp Y)⟩
  obtain ⟨L,hL,_,hsub⟩ := exists_arithmetic_samples D
  obtain ⟨C,hC,hc,hC'⟩ := h _ z hm L (fun x hx => (hL x hx).2.1)
  exact ⟨C,hC,hc,fun x hx hk ht => hC' x hx hk (hsub ⟨hx,hk,ht⟩).2.2⟩

end
end ZilberPink.Coordinates.ArithmeticSamples
