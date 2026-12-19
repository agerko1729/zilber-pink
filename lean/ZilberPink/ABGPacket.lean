import ZilberPink.ABGCopies
import ZilberPink.ABGMeasure
import ZilberPink.ABFSize

/-!
# Comparing short bands in translated packets

For the application to mean order, the arithmetic input
must supply an action with separating translates, admissible
measurements, size bounds, and packet comparison on the
indicated finite list. The band bijections and transport of
the rows follow from linear algebra over the dyadic integers.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E) {b : ℕ}
local notation "q" => finrank R E

abbrev WireMeasurements (c : ℕ) (j : Fin b → ℕ) :=
  Measurements q (fun k => A.Wire c (j k)) (fun k => ScalarWire c (j k))

namespace Translates

variable {A} (S : A.Translates) {c : ℕ} {j : Fin b → ℕ} (M : A.WireMeasurements c j)

/-- Arithmetic realization and size comparison are hypotheses.
The same translated marking works on every band. -/
structure Packets (m : ℕ) : Prop where
  width : ∀ k, j k ≤ m
  admitted : ∀ i k, A.wireRow c (j k) (S.g i) ∈ M.admissible k
  compare : ∀ i, ∃ g, S.mark m g = S.mark m (S.g i) ∧
    ∀ k, M.push k ((A.wireRow c (j k) 1).comp (A.wireAct c (j k) g)) ≤ M.evaluation i k

variable {S M} {m d w : ℕ} {C length : ℝ}

def Packets.bounds (h : S.Packets M m) (B : SizeBounds M d w C length) :
    Coordinates.Jets.BandBounds q d w C length where
  bands := b
  endpoint := B.endpoint
  shift := B.shift
  indexTerm := B.indexTerm
  nonneg := B.nonneg
  source := M.source
  row i k := M.push k (A.wireRow c (j k) (S.g i))
  evaluation := M.evaluation
  target := M.target
  lower := B.lower
  separate := M.kernel _ h.admitted (fun k => S.wire_injective c (j k))
  transport i k := by
    obtain ⟨g,he,hg⟩ := h.compare i
    have hv := hg k
    rwa [S.wire_transport c (h.width k) he] at hv
  grade := M.grade
  upper := B.upper

theorem Packets.weight_add_index (h : S.Packets M m) (B : SizeBounds M d w C length) :
    length * w + B.indexTerm ≤ 4 * C * d * q :=
  (h.bounds B).weight_add_index

theorem Packets.weight_le (h : S.Packets M m) (B : SizeBounds M d w C length) (hl : 0 < length) :
    (w : ℝ) ≤ (4*C/length) * d * q :=
  (h.bounds B).weight_le hl

end Translates
end Action

end
end ZilberPink.DyadicOrbit
