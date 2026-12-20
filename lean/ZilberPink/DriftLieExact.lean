import ZilberPink.DriftLieAdjoint
import ZilberPink.GenericHodgeVectors

/-!
# The normalizer test on an arithmetic moving adjoint

The criterion gives pathwise persistence of all integral Hodge
tensors. With the arithmetic bracket on a moving adjoint, the
condition on each derivation moving a parameter is also necessary.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open AffineLine PlaneVariation Permuted
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}

theorem Sample.hodgeAlong_of_normalizes (h : Sample δ F (fun _ => 0) (coord i))
    (ha : ∀ᶠ t in 𝓝 (coord i), AtSite W i F t) (hd : δ (coord i) ≠ 0)
    (hz : discrepancy δ F (fun _ => 0) (coord i) ∈ lie (normalizer (W.pointLieSpace i)))
    {j : Space P} (γ : Path ((model P).point j) ((model P).point i)) (m k : ℕ) (p : ℤ) :
    Tensor.hodgeVectors W.weight W.label (W.H i i) m k p ⊆ W.hodgeAlong γ m k p := by
  have he := W.group_of_max_orbit_smooth (smooth P) (mem_univ i) (h.rank_of_normalizes ha hd hz)
  apply (W.group_inclusion_iff_hodgeAlong γ).mp _ m k p
  rw [←W.genericGroup_eq_of_max (smooth P) he]
  exact fun X hX => ⟨j,γ,hX⟩

private theorem maximal_of_not_special (h : point i ∉ W.data.special) :
    W.pointOrbitRank i = W.data.a (whole (Space P)) := by
  by_contra he
  apply h
  intro Y hY hh
  have hy : Y = whole (Space P) := by
    by_contra hn
    obtain ⟨j,rfl⟩ := eq_point_of_lt_curve ((model P).height_lt_top _) (sdim_whole P).le hn
    have hi : i = j := hY.le (mem_singleton i)
    exact hY.ne (congrArg point hi)
  apply he
  rw [←hy,←W.domain_point]
  exact W.domain_eq_smooth (smooth P) hY.le hh.symm

namespace Permuted.ArithFrame
variable {z : Space P} {D : W.MonodromySplit (smooth P) z} (E : ArithFrame D)

theorem not_special_iff_normalizes (hd : δ (coord i) ≠ 0) :
    point i ∉ D.moving.variation.data.special ↔
      E.raw δ i (coord i) ∈ lie (normalizer (D.moving.variation.pointLieSpace i)) :=
  ⟨fun he => (E.maximal_iff_normalizes hd).mp (maximal_of_not_special he),
    fun he => (E.sample δ i).self_of_nhds.not_special_of_normalizes ((E.site i).mono fun _ ht => ht.1) hd he⟩

theorem arithmetic_iff_normalizes :
    D.moving.variation.ArithmeticSpecials (B:=ClosedFamily.plane P) ↔
      ∀ (i : Space P) (δ : ArithmeticDerivation), δ (coord i) ≠ 0 →
        E.raw δ i (coord i) ∈ lie (normalizer (D.moving.variation.pointLieSpace i)) := by
  constructor
  · intro h i δ hd
    apply (E.not_special_iff_normalizes hd).mp
    intro hi
    exact hd (δ.kills ((singleton_defined_iff (stable_of_algebraic E.sites) i).mp (h _ hi)))
  intro h
  apply LieTest.arithmetic_specials E.C E.sites (E.regular none) (E.arithmetic none) E.adapted
  intro i hi
  have he : ∃ δ : ArithmeticDerivation, δ (coord i) ≠ 0 := by
    by_contra! hn
    exact hi (ArithmeticDerivation.detects hn)
  obtain ⟨δ,hd⟩ := he
  exact ⟨δ,hd,h i δ hd⟩

end Permuted.ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare
