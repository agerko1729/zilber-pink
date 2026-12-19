import ZilberPink.RationalPowerTraces
import ZilberPink.RationalPowerInputs

/-!
# Finitely many variations to test for each rational base and rank

Selection is by existence and does not give a procedure to
enumerate or recognize the representatives.
-/

namespace ZilberPink.Coordinates

open Set AffinePrincipal
noncomputable section

namespace ModelObj

variable (B : ModelObj) (r : ℕ)

def movingTests : Set (Variation B.M r) :=
  {V | V.weight = 0 ∧ 4 ≤ r ∧ 2 ≤ V.data.a (whole B.X) ∧ 0 < V.data.p (whole B.X) ∧
    (∀ x, V.monodromyDimension x = r) ∧ ∃ z, V.FullMonodromyLie B.smooth z ∧ V.NoMonodromyInvariants z}

theorem exists_movingRepresentatives :
    ∃ L : Finset (Variation B.M r), (↑L : Set (Variation B.M r)) ⊆ B.movingTests r ∧
      ∀ V ∈ B.movingTests r, ∃ W ∈ L, V.data.e = W.data.e :=
  B.finite_defect_representatives (B.movingTests r) (fun _ h => h.1)
    (fun _ h => h.2.2.2.2.2.imp fun _ ht => ht.1)

def movingRepresentatives : Finset (Variation B.M r) := (B.exists_movingRepresentatives r).choose

theorem movingRepresentatives_subset : (↑(B.movingRepresentatives r) : Set (Variation B.M r)) ⊆ B.movingTests r :=
  (B.exists_movingRepresentatives r).choose_spec.1

theorem exists_eq_defect {V : Variation B.M r} (hv : V ∈ B.movingTests r) :
    ∃ W ∈ B.movingRepresentatives r, V.data.e = W.data.e :=
  (B.exists_movingRepresentatives r).choose_spec.2 V hv

end ModelObj

/-- The family for each rank depends on the base but is independent of
the input. There are countably many possible arithmetic inputs. -/
theorem rationalWholeTest_iff_representatives : RationalWholeTest ↔
    ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
      let B := obj (rationalMap d q) (rationalMap_ne hq)
      ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r → V.ArithmeticDropTest := by
  constructor
  · intro h d q hq B r V hv
    have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
    have hw := (B.movingRepresentatives_subset r hv).1
    exact (V.arithmeticOptimaFinite_iff_drops hB).mp (h.arithmetic B hB ⟨r,V,hw⟩)
  intro h
  apply rationalWholeTest_iff_moving.mpr
  intro d q hq B W z hf hr hn h₁ h₂ _ hp
  have hB : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  have hx : W.V ∈ B.movingTests W.r := ⟨W.weight,h₁,h₂,hp,hr,z,hf,hn⟩
  obtain ⟨V,hV,he⟩ := B.exists_eq_defect W.r hx
  have ht := (V.arithmeticOptimaFinite_iff_drops hB).mpr (h d q hq W.r V hV)
  exact fun A hA => he.symm ▸ ht A hA

end
end ZilberPink.Coordinates
