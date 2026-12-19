import ZilberPink.ABFRank
import ZilberPink.ABIConnection

/-!
# Validity of the rational differential equation on any chart of the prime
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Separation MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z)

local notation "ν" => n+r*r

theorem valid_charts (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hc : P.Contained)
    (R : Jets.Rows n r) (hR : ∀ᶠ w in 𝓝 (D.graph x), ∀ (m : ℕ) (c : Vec m → Vec ν), c 0 = w → AnalyticAt ℂ c 0 →
      (∀ᶠ t in 𝓝 0, RepresentsBase (L := L) (c t)) → R.On c (D.marking ∘ c)) :
    ∀ᶠ a in (I : Filter ℕ), ∀ (s : Finset (Fin ν)) (p : PolyField ν) (C : Locus.Chart s p (z a)),
      (∀ i ∈ s, eval (z a) (p i) = 0) → C.prime = P.N.prime a →
      R.On C.c (D.marking ∘ C.c) ∧ AnalyticAt ℂ (D.marking ∘ C.c) 0 ∧
        ∀ᶠ t in 𝓝 0, (D.marking ∘ C.c) t ∈ P.jetGroup a := by
  have ht := P.limit hu hy
  filter_upwards [ht.eventually hR,ht.eventually D.marking_analytic.eventually_analyticAt,
    D.residue_represents hM hu hy P.close P.gap P.N,hc] with a hR ha hr hc s p C hp he
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have h := C.eventually_locus hp
  rw [he] at h
  exact ⟨hR _ _ C.center C.analytic (((ht.eventually hr).and h).mono fun _ h => h.1 h.2),
    ha.comp_of_eq C.analytic C.center,((ht.eventually hc).and h).mono fun _ h => h.1 h.2⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
