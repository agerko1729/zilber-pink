import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ZilberPink.AnalyticCover

/-!
# Dimension bounds from local equations (§9.2)

The ambient branch may be singular. By Krull's height theorem, the
number of equations bounds the dimension drop. Inclusion in the
radical suffices even for a nonreduced intersection. The geometric
application requires a local ring model and a dimension comparison.
-/

namespace ZilberPink.Germs

theorem dim_le_of_radical {R : Type*} [CommRing R] {I J : Ideal R}
    (h : J ≤ I.radical) : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ J) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical I]
  have hs : PrimeSpectrum.zeroLocus (R := R) I.radical ⊆ PrimeSpectrum.zeroLocus (R := R) J :=
    fun _ hx => le_trans h hx
  exact Order.krullDim_le_of_strictMono (Set.inclusion hs) (fun _ _ hxy => hxy)

/-- Set-theoretic containment of the germ cut out by `s` in the one
defined by `J` is encoded by reverse containment in the radical. -/
theorem equation_bound {R : Type*} [CommRing R] [IsNoetherianRing R]
    (s : Finset R) (hs : (s : Set R) ⊆ Ring.jacobson R)
    (J : Ideal R) (hJ : J ≤ (Ideal.span (s : Set R)).radical) {m n : ℕ}
    (hm : m ≤ ringKrullDim R) (hn : ringKrullDim (R ⧸ J) ≤ n) :
    m ≤ n + s.card := by
  have hu := ringKrullDim_le_ringKrullDim_quotient_add_card s hs
  have hle := hm.trans (hu.trans (add_le_add_left ((dim_le_of_radical hJ).trans hn) _))
  exact_mod_cast hle

open Filter
open scoped Topology

/-- No constant-rank assumption at the special point. The fiber
dimension bound on a set accumulating there suffices. -/
theorem fiber_bound {E : Type*} [TopologicalSpace E] (D : E → ℤ)
    {x : E} {U : Set E} (hx : x ∈ closure U) (hu : UpperSemicontinuousAt D x)
    {dY pY dZ pZ : ℤ} (hr : ∀ t ∈ U, dY - pY ≤ D t) (hs : D x ≤ dZ - pZ) :
    dY - pY ≤ dZ - pZ := by
  apply le_trans _ hs
  by_contra! h
  have hh : ∀ᶠ t in 𝓝 x, D t < dY - pY := hu _ h
  obtain ⟨t, ht, htU⟩ := mem_closure_iff_nhds.mp hx _ hh
  exact (not_lt_of_ge (hr t htU)) ht

end ZilberPink.Germs
