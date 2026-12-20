import ZilberPink.GradingProjectorDrop
import ZilberPink.PointExcessConclusion

/-!
# Bounded clearing denominators prevent dense orbit drops
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}

theorem Cert.mono {N K : ℕ} {s t : ℤ} (h : Cert V x N s) (hk : N ≤ K) (ht : s ≤ t) :
    Cert V x K t := by
  obtain ⟨R,P,hr,hc,ha,hs,d,hd,hn,he⟩ := h
  exact ⟨R,P,hr,hc,ha,hs.trans ht,d,hd,hn.trans hk,he⟩

theorem Cert.rank_le {N : ℕ} {s : ℤ} (h : Cert V x N s) : V.pointOrbitRank x ≤ s := by
  obtain ⟨R,P,hr,hc,ha,hs,_⟩ := h
  exact (GradingLie.rank_le (V.polarized _ _ (V.covers x)).basis hr hc ha).trans hs

theorem exists_cert_iff (s : ℤ) : (∃ N, Cert V x N s) ↔ V.pointOrbitRank x ≤ s := by
  constructor
  · rintro ⟨_,h⟩;exact h.rank_le
  intro h
  obtain ⟨N,hN⟩ := point_cert V x
  exact ⟨N,hN.mono le_rfl h⟩

def Bound (V : Variation B.M r) (Y : Subvariety B.X) (T : Set B.X) : Prop :=
  ∃ N, ∀ x ∈ T, Cert V x N (V.data.a Y - 1)

theorem Bound.subset {S T : Set B.X} (h : Bound V Y T) (hs : S ⊆ T) : Bound V Y S :=
  h.imp fun _ hh y hy => hh y (hs hy)

theorem Bound.nonDense {T : Set B.X} (h : Bound V Y T) (ht : T ⊆ Y) :
    ¬ (Y : Set B.X) ⊆ closure T := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨D,hD,hn,he⟩ := PointWitness.nonDenseIn V.endomorphisms.endomorphisms Y {(1,1)} ((N:ℝ)^2*r^2)
  have hh : T ⊆ D := fun y hy => he y (ht hy) (has_vector (ht hy) (hN _ hy) (by omega))
  exact fun h => hn (h.trans (closure_minimal hh hD))

def ComplexDenominators (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let M := AffinePrincipal.obj p hp
    ∀ W : WeightedVariation M.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
      W.V.data.p (whole M.X) = d → Bound W.V (whole M.X)
        (PointExcess.drops False W.V (whole M.X) (PointExcess.threshold f M W.r))

theorem analytic_of_denominators {f : ℕ → ℕ} (hf : PointExcess.SmallOnRays f) (h : ComplexDenominators f) :
    AnalyticZilberPink := by
  apply (PointExcess.analyticZilberPink_iff hf).mpr
  intro d p hp M W hm hr hd he
  exact (h d p hp W hm hr hd he).nonDense (fun _ hx => hx.1)

end
end ZilberPink.Coordinates.GradingProjector
