import ZilberPink.JointGrowthDomain
import ZilberPink.PointExcessSets

/-!
# A comparison between growth of joint orbit ranks and strict drops
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (Y : Subvariety B.X)

/-- The growth-rate loss on a Zariski dense subset is at most
the source dimension plus the specified allowance. -/
def Bound (arith : Prop) (k : ℤ) : Prop :=
  ∀ S : Set B.X, S ⊆ (Y : Set B.X) → (Y : Set B.X) ⊆ closure S →
    (arith → ∀ x ∈ S, Chow.DefinedOverAlgebraics B.M.chow {x}) →
    slope W Y - slope W S ≤ sdim Y + k

variable {arith : Prop} {k : ℤ}

theorem bound_of_adjoin (h : ∀ L, ¬ PointExcess.Dense arith (adjoin W L).V Y (k+1)) : Bound W Y arith k := by
  intro S hS hs ha
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := Y.isIrreducible.1
    obtain ⟨u,_,hu⟩ := mem_closure_iff.mp (hs hx) univ isOpen_univ (mem_univ _)
    exact ⟨u,hu⟩
  obtain ⟨L,hL⟩ := slope_attained W S hn
  have hh := slope_le_width W Y Y.isIrreducible.1 L
  rw [width_domain] at hh
  by_contra! he
  refine h L (hs.trans (closure_mono ?_))
  intro x hx
  refine ⟨hS hx,fun a => ha a x hx,?_⟩
  have ht := gain_le_width W S L hx
  rw [gain_eq,hL] at ht
  rw [Variation.source_defect_sdim]
  omega

theorem not_dense_of_bound (h : Bound W Y arith k) : ¬ PointExcess.Dense arith W.V Y (k+1) := by
  intro hd
  let S := PointExcess.drops arith W.V Y (k+1)
  have hn := hd.nonempty
  have hb := h S (fun _ hx => hx.1) hd (fun a _ hx => hx.2.1 a)
  obtain ⟨L,hL⟩ := slope_attained W Y Y.isIrreducible.1
  obtain ⟨x,hx,hg⟩ := width_attained W S hn L
  let U := (adjoin W L).V
  have hu : U.LocalHodgeQuotient W.V :=
    (samples W L).V.directSum_quotient_right W.V ((samples W L).weight.trans W.weight.symm)
  have ht := hu.increment B.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx.1)
  rw [U.domain_point,W.V.domain_point] at ht
  have ha := hx.2.2
  rw [Variation.source_defect_sdim] at ha
  have hl := slope_le_width W S hn L
  rw [width_domain] at hL
  rw [gain_eq] at hg
  dsimp only [U] at ht
  omega

theorem bound_of_finite {k : ℤ} (hk : 0 ≤ k) (h : ∀ L, (adjoin W L).V.FiniteOptima) : Bound W Y arith k :=
  bound_of_adjoin W Y fun L hd => PointExcess.not_dense_of_finite (h L) (hd.mono (by omega))

theorem bound_of_arithmetic (hs : B.M.StableOverAlgebraics) (h : RationalSweep.ArithmeticTest)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hk : 0 ≤ k) : Bound W Y True k := by
  apply bound_of_adjoin
  intro L hd
  have he := h.drops hs (adjoin W L).V Y hY
  have ht := (RationalSweep.zero_iff _ _).mp ((RationalSweep.bound_iff _ _).mpr he 0)
  exact PointExcess.not_dense_iff.mpr ht (hd.mono (by omega))

end
end ZilberPink.Coordinates.JointGrowth
