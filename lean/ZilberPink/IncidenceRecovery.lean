import ZilberPink.AlgebraicIncidence
import ZilberPink.BasicIncidence
import ZilberPink.ChowAudit
import ZilberPink.DistinctDegrees
import ZilberPink.IncidenceMinor

/-!
# Exact meaning of the incidence descriptions in fixed coordinates

Finite systems of homogeneous equations with algebraic coefficients
are equivalent to the definition using one incidence polynomial.
In the reverse direction, substitute the cofactor vector of a
matrix of hyperplanes into a polynomial separating the equations
by degree. This construction allows more hyperplanes than the
classical Chow form and makes no claim about its height.
-/

namespace ZilberPink.Chow

open Set MvPolynomial

variable {P : Type} {T : Presentation P} {Z : Set P}

theorem described_of_definedOverAlgebraics (hn : 0 < T.n) (hZ : DefinedOverAlgebraics T Z) :
    Z ∈ described T := by
  obtain ⟨F, hF, rfl⟩ := hZ
  by_cases h₁ : T.n = 1
  · exact described_of_one T h₁ fun _ h => h.1
  have hn' : 2 ≤ T.n := by omega
  let j : Fin T.n := ⟨0, hn⟩
  obtain ⟨q, hq, he⟩ := exists_line_equation F (fun f hf => (hF f hf).2)
    (fun f hf => (hF f hf).1)
  let g := bind₁ (cr j) q
  have hg (h : Fin T.n × Fin T.n → ℂ) :
      eval h g = eval (fun i => eval h (cr j i)) q :=
    eval₂Hom_bind₁ (RingHom.id ℂ) h (cr j) q
  have eq : {x ∈ T.ambient | ∀ f ∈ F, eval (T.rep x) f = 0} = decode T T.n g := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun l hl => ?_⟩
      obtain ⟨c, hc⟩ := cr_proportional j (T.valid x hx) hl
      rw [hg, hc]
      exact (he _).mp h c
    · rintro ⟨hx, h⟩
      refine ⟨hx, (he _).mpr fun c => ?_⟩
      obtain ⟨l, hl, heq⟩ := cr_surjective hn' j (T.valid x hx) c
      rw [← heq, ← hg]
      exact h l hl
  rw [eq]
  exact decode_described T ⟨hn, le_rfl⟩ (algebraic_bind₁ hq (cr_algebraic j))

theorem described_iff_definedOverAlgebraics (hn : 0 < T.n) :
    Z ∈ described T ↔ DefinedOverAlgebraics T Z :=
  ⟨definedOverAlgebraics_of_described T, described_of_definedOverAlgebraics hn⟩

/-- With at least one fixed projective coordinate the ordinary
condition is algebraicity over the algebraic numbers relative to
the chosen ambient set. The quantitative condition remains. -/
theorem estimates_iff_finite_defined {a d : Set P → ℤ} {U : Set (Set P)} {B H : Set P → ℕ}
    (hn : 0 < T.n) (ha : ∀ Z ∈ U, 0 ≤ a Z) (hd : ∀ Z ∈ U, 0 ≤ d Z)
    (hc : ∀ Z ∈ U, Z ⊆ T.ambient) (hB : Controls T U B) :
    Estimates T a d U B H ↔
      (optima (fun Y => a Y - d Y) U).Finite ∧
        ∀ Z ∈ optima (fun Y => a Y - d Y) U, DefinedOverAlgebraics T Z := by
  rw [estimates_iff ha hd hc hB]
  constructor
  · exact fun h => ⟨h.1, fun _ hz => (described_iff_definedOverAlgebraics hn).mp (h.2 hz)⟩
  · exact fun h => ⟨h.1, fun _ hz => (described_iff_definedOverAlgebraics hn).mpr (h.2 _ hz)⟩

end ZilberPink.Chow
