import ZilberPink.AAYDisplace
import ZilberPink.ABEChartRank

/-!
# The group and discrepancy for the jet test

The group is in the actual local marking and the
discrepancy is on the smooth germ of the full prime.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} (P : D.Representative I u g y z)

def jetGroup (a : ℕ) : Set (Mat r) := V.germGroup (P.B.Y a) D.i (b (z a))

def jetMap (a : ℕ) : Vec (Locus.dimension P.N.s) → Mat r := D.marking ∘ (P.N.chart a).c

theorem jetGroup_dimension (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∀ᶠ a in (I : Filter ℕ), ∃ hG : RationalGroup (P.jetGroup a),
      Module.finrank ℂ (lieSpace hG) = V.data.g (P.B.Y a) := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have hp := D.residue_baseSamples hM hu hy P.close P.gap P.N
  filter_upwards [P.B.immersedPlot hp hu.2 hM,ht.eventually D.eventually_shift] with a hP hi
  obtain ⟨B⟩ := hP
  obtain ⟨t,_,ht,hG,_,hd,_⟩ := V.germGroup_maximal hs B.toLocalPlot hi.mem
  change P.jetGroup a = V.markedGroup D.i t at hG
  rw [hG]
  exact ⟨V.markedGroup_rational ht,(V.chart_finrank ht).symm.trans hd⟩

theorem exists_constant_dimension (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∃ h : ℕ, ∀ᶠ a in (I : Filter ℕ), V.data.g (P.B.Y a) = h := by
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ h : Fin (Module.finrank ℂ (Mat r) + 1), V.data.g (P.B.Y a) = h.val := by
    filter_upwards [P.jetGroup_dimension hs hM hu hy] with a ha
    obtain ⟨hG,hg⟩ := ha
    exact ⟨⟨_,Nat.lt_succ_of_le (lieSpace hG).finrank_le⟩,hg.symm⟩
  obtain ⟨h,hh⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact ⟨h.val,hh⟩

theorem jetMap_mem (hc : P.Contained) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 0, P.jetMap a t ∈ P.jetGroup a := by
  filter_upwards [hc,P.N.system.zero] with a hc hz
  let C := P.N.chart a
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually hc,C.eventually_locus hz] with t hh ht
  exact hh ht

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
