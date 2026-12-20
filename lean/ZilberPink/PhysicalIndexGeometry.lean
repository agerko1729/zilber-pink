import ZilberPink.PhysicalIndexEnds
import ZilberPink.PhysicalIndexMeridian
import ZilberPink.PhysicalIndexArithmetic
import ZilberPink.PhysicalIndexSum

/-!
# Arithmetic descent from the ordinary rigidity index

The centralizer codimensions computed from a normalized
logarithmic connection agree with those of ordinary
meridians. Arithmetic punctures and irreducible complex
monodromy then suffice for unfiltered arithmetic descent
if the ordinary index is positive.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal LogDegree FilteredLine AffineLine PlaneVariation
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {x : Space P}
    (F : (V.planeAtlas (line_curve P)).Splitting) {N : PolMat r}

theorem cost_eq_local (x : Space P) (ha : Clears P 1 N (Global.connection F.frame)) (hn : Profile F.degree (P.card-1) N) :
    cost P F.degree N N = ∑ b ∈ puncturePlaces P, localCodimension V x b := by
  classical
  rw [cost_eq_sum]
  calc
    _ = ∑ q : Pole P, localCodimension V x (place q) :=
      Finset.sum_congr rfl fun t _ => (codim_end F ha hn t).trans (codim_local V x t).symm
    _ = _ := by
      rw [Fintype.sum_option,puncturePlaces,Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
      exact congrArg (localCodimension V x none + ·)
        (Finset.sum_coe_sort P (fun t => localCodimension V x (some t)))

theorem positive_iff_index (x : Space P) :
    Positive P (Global.connection F.frame) F.degree ↔ 0 < rigidityIndex V x := by
  rw [rigidityIndex,sub_pos]
  constructor
  · rintro ⟨N,ha,hn,h⟩
    rw [cost_eq_local F x ha hn] at h
    exact_mod_cast h
  intro h
  obtain ⟨N,ha,hn⟩ := exists_clears (normalSplit_of_splitting F).fitted
  refine ⟨N,ha,hn,?_⟩
  rw [cost_eq_local F x ha hn]
  exact_mod_cast h

theorem arithmetic_of_index (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x) :
    ∃ B, ArithmeticRegular P B ∧ LogarithmicEnds P B ∧ Nonempty (Realization V B) := by
  obtain ⟨S⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  obtain ⟨B,E,hB,hL,_⟩ := arithmetic_vector (Global.realization S.frame) hi
    (normalSplit_of_splitting S) hp ((positive_iff_index S x).mpr hr)
    (a := fun _ => 0) (fun _ _ he => (lt_irrefl _ he).elim)
  exact ⟨B,hB,hL,⟨E⟩⟩

theorem arithmetic_filtered_of_index (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) (hr : 0 < rigidityIndex V x)
    (ha : Global.Adapted F.frame) (hs : Separated V.label F.degree) :
    ∃ (B : ℂ → Mat r) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      (∀ z p, E.filtration z p = step V.label 1 p) := by
  obtain ⟨B,E,hB,hL,he⟩ := arithmetic_vector (Global.realization F.frame) hi
    (normalSplit_of_splitting F) hp ((positive_iff_index F x).mpr hr) hs
  exact ⟨B,E,hB,hL,fun z p => he z p (Global.adapted_filtration F.frame ha z p)⟩

theorem arithmetic_moving_of_index (D : V.MonodromySplit (smooth P) x)
    (S : (D.moving.variation.planeAtlas (line_curve P)).Splitting)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hi : Scott.Irreducible (D.moving.variation.piMatrices ((model P).point x)))
    (hr : 0 < rigidityIndex D.moving.variation x)
    (ha : Global.Adapted S.frame) (hs : Separated D.moving.variation.label S.degree) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  arithmetic_moving D S hi hp ((positive_iff_index S x).mpr hr) ha hs

end
end ZilberPink.Fuchsian.Physical
