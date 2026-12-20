import ZilberPink.HeckeSurfaceEnvelope
import ZilberPink.ShortPowerElliptic

/-!
# The arithmetic-point tests for elliptic period curves

Two matches on a full four-slot curve that is not defined
over the algebraic numbers are finite without an arithmetic
finiteness premise. On the remaining curves it suffices to
test only points defined over the algebraic numbers.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates AffineLine Factors ModelObj IsogenyHeight TriangleCusp
noncomputable section
variable {Y : Subvariety (power 4).X}

theorem ordinary_parameters (k : ℕ) : ArithmeticParameters (stable k) (origin.slot line k) :=
  ⟨origin.slot_regular line k,fun i σ x =>
    congrFun (external_act origin line origin_stable stable_line values_axis_act k σ x) (i,0)⟩

theorem free_of_full {k : ℕ} {C : Subvariety (power k).X} (ha : (joint k).V.data.a C = k) :
    ∃ x ∈ (C : Set (power k).X), Free (values (origin.slot line k) x) := by
  obtain ⟨x,hx,h⟩ := ((joint k).V.domain_isGreatest C).1
  refine ⟨x,hx,HeckeSurface.free_of_rank ?_⟩
  rw [Nat.card_fin]
  rw [rank_ordinary,ha] at h
  exact_mod_cast h

def algebraicPairs (Y : Subvariety (power 4).X) :=
  {x ∈ coincidences Y | Chow.DefinedOverAlgebraics (power 4).M.chow {x}}

theorem finite_transcendental_pairs (hd : sdim Y ≤ 1) (ha : (joint 4).V.data.a Y = 4) :
    (coincidences Y \ algebraicPairs Y).Finite := by
  by_cases h : sdim ((stable 4).envelope Y) ≤ 2
  · refine (HeckeSurface.finite_nonarithmetic (stable 4) (ordinary_parameters 4)
      (fun _ _ hh => origin.power_ext line (Subsingleton.elim ..) (fun j => coord_injective (congrFun hh j))) hd h (free_of_full ha)).subset ?_
    exact fun _ hx => ⟨hx.1.1,hx.1.2,fun hh => hx.2 ⟨hx.1,hh⟩⟩
  exact (finite_pairs_of_finite hd ha (ordinary_finite_curve 4 Y hd (by omega))).subset diff_subset

theorem finite_pairs_iff_algebraic (hd : sdim Y ≤ 1) (ha : (joint 4).V.data.a Y = 4) :
    (coincidences Y).Finite ↔ (algebraicPairs Y).Finite := by
  refine ⟨fun h => h.subset (fun _ hx => hx.1),fun h => ?_⟩
  refine ((finite_transcendental_pairs hd ha).union h).subset ?_
  intro x hx
  by_cases he : x ∈ algebraicPairs Y
  · exact .inr he
  exact .inl ⟨hx,he⟩

theorem finite_pairs_nonarithmetic (hd : sdim Y ≤ 1) (ha : (joint 4).V.data.a Y = 4)
    (hn : ¬ Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X)) :
    (coincidences Y).Finite :=
  (finite_pairs_iff_algebraic hd ha).mpr ((HeckeSurface.finite_arithmetic_of_nonarithmetic (stable 4) hd hn).subset
    (fun _ h => ⟨h.1.1,h.2⟩))

def ArithmeticPairs : Prop :=
  ∀ Y : Subvariety (power 4).X, sdim Y = 1 → (joint 4).V.data.a Y = 4 →
    Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X) → (algebraicPairs Y).Finite

theorem remainingPairs_iff_arithmetic : RemainingPairs ↔ ArithmeticPairs := by
  constructor
  · exact fun h Y hd ha _ => (finite_pairs_iff_algebraic hd.le ha).mp (finite_four h Y hd.le ha)
  intro h Y hd ha _
  by_cases he : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X)
  · exact (finite_pairs_iff_algebraic hd.le ha).mpr (h Y hd ha he)
  exact finite_pairs_nonarithmetic hd.le ha he

theorem curveFiniteness_iff_arithmetic : CurveFiniteness ↔ ArithmeticTriples ∧ ArithmeticPairs := by
  rw [curveFiniteness_iff,remainingPairs_iff_arithmetic]

theorem pointEllipticThrough_one_iff_arithmetic : PointEllipticThrough 1 ↔ ArithmeticTriples ∧ ArithmeticPairs := by
  rw [pointEllipticThrough_one_iff,remainingPairs_iff_arithmetic]

end
end ZilberPink.Legendre.DisjointCusp
