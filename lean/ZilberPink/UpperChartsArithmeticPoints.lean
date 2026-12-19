import ZilberPink.ArithmeticLine
import ZilberPink.CurveJetCriterion

/-!
# The arithmetic curve test on the punctured line
-/

namespace ZilberPink.Coordinates.AffineLine

open Set
variable {F : Finset ℂ}

theorem singleton_defined_iff (hs : (model F).StableOverAlgebraics) (x : Space F) :
    Chow.DefinedOverAlgebraics (model F).chow {x} ↔ IsAlgebraic ℚ (coord x) := by
  have he (σ : ArithmeticAut) : coord (hs.act σ x) = σ (coord x) := by
    simpa using congrFun (hs.chart_act σ (x := x) (j := 0) (by simp)).2 1
  rw [hs.definedOverAlgebraics_iff_invariant isClosed_singleton]
  simp only [image_singleton,singleton_eq_singleton_iff]
  constructor
  · intro h
    apply algebraic_of_finite_orbit
    apply (finite_singleton (coord x)).subset
    rintro _ ⟨σ,rfl⟩
    change σ (coord x) = coord x
    rw [← he,h]
  · intro h σ
    exact coord_injective ((he σ).trans (σ.fix h))

theorem finite_defined_iff {S : Set (Space F)} {N : Set (Subvariety (Space F))}
    (hs : (model F).StableOverAlgebraics)
    (h : ∀ Z, Z ∈ N ↔ ∃ x ∈ S, (Z : Set (Space F)) = {x}) :
    (N.Finite ∧ ∀ Z ∈ N, Chow.DefinedOverAlgebraics (model F).chow (Z : Set (Space F))) ↔
      S.Finite ∧ ∀ x ∈ S, IsAlgebraic ℚ (coord x) := by
  have hp (x : Space F) (hx : x ∈ S) : point x ∈ N := (h _).mpr ⟨x,hx,rfl⟩
  constructor
  · rintro ⟨hn,ha⟩
    have hi : Function.Injective (point : Space F → Subvariety (Space F)) := by
      intro x y he
      exact singleton_eq_singleton_iff.mp (congrArg (fun Z : Subvariety (Space F) => (Z : Set (Space F))) he)
    exact ⟨(hn.preimage hi.injOn).subset hp,fun x hx => (singleton_defined_iff hs x).mp (ha _ (hp x hx))⟩
  rintro ⟨hn,ha⟩
  refine ⟨(hn.image point).subset fun Z hz => ?_,fun Z hz => ?_⟩
  · obtain ⟨x,hx,he⟩ := (h Z).mp hz
    exact ⟨x,hx,SetLike.coe_injective he.symm⟩
  obtain ⟨x,hx,he⟩ := (h Z).mp hz
  rw [he,singleton_defined_iff hs]
  exact ha x hx

end ZilberPink.Coordinates.AffineLine
