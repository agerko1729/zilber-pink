import ZilberPink.BBTExistRankTwo
import ZilberPink.BBTLegendreFull

/-!
# Dominance and the empty atypical family for the full modular line
-/

namespace ZilberPink.Coordinates.Variation

open Set Legendre AffineLine

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace T] [IrreducibleSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {hs : M.Smooth}
    {V : Variation M r} {z : X} {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}

theorem AlgebraicPeriodFactor.dense_of_period_dimension (F : V.AlgebraicPeriodFactor hs hg N)
    (hl : V.DomainLevel hs z Γ) (ht : N.Smooth) (hp : sdim (whole T) ≤ V.data.p (whole X)) :
    DenseRange F.f := by
  have h : F.regular.imageClosure (whole X) = whole T := by
    by_contra! hn
    have hh := sdim_strictMono ht.1 (lt_of_le_of_ne (le_whole (F.regular.imageClosure (whole X))) hn)
    exact hh.not_ge (hp.trans_eq (F.period_dimension hl _))
  have he : closure (F.f '' univ) = univ := congrArg (fun Z : Subvariety T => (Z : Set T)) h
  rw [image_univ] at he
  exact dense_iff_closure_eq.mpr he

variable (W : Variation M 2) (hs : M.Smooth) (hp : 0 < W.data.p (whole X)) (z : X)

theorem dense_rankTwoFactor : DenseRange (W.rankTwoFactor hs hp z).f :=
  (W.rankTwoFactor hs hp z).dense_of_period_dimension (W.arithmetic_modular_level hs hp z).domain
    (smooth ∅) (by rw [sdim_whole]; omega)

theorem rankTwoFactor_empty : W.algebraicAtypical (W.rankTwoFactor hs hp z).regular = ∅ := by
  have hd := W.domain_le_one_low_rank (by decide) (whole X)
  have hh := W.period_le_domain (whole X)
  exact (W.rankTwoFactor hs hp z).algebraicAtypical_empty_of_smooth_full (W.arithmetic_modular_level hs hp z).domain
    (smooth ∅) (by rw [sdim_whole]; omega)

end ZilberPink.Coordinates.Variation
