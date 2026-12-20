import ZilberPink.DiskGaugeOne

/-!
# Descent preserves the degree and denominator bounds on the connection and Lie bracket
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

def ArithmeticFits (P : Finset ℂ) (e : Option (Fin r) → ℕ) (n : ℕ) (A : Data r) :=
  ∃ c : Coeffs r n → ℂ, (∀ i, IsAlgebraic ℚ (c i)) ∧ ∀ i z, z ∉ P → A i z = family P e c i z

theorem ArithmeticFits.defined {e : Option (Fin r) → ℕ} {n : ℕ} (h : ArithmeticFits P e n A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) : Defined P A := by
  obtain ⟨c,hc,he⟩ := h
  intro i
  obtain ⟨m,q,hq,hr⟩ := arithmetic_family P e c hp hc i
  exact ⟨m,q,hq,fun z hz => by rw [he i z hz];exact hr z hz⟩

theorem Fits.same_format {e : Option (Fin r) → ℕ} {n : ℕ} (h : Fits P e n A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : ArithmeticModel P a A) :
    ∃ B, ArithmeticFits P e n B ∧ Iso P a A B := by
  obtain ⟨c,hc⟩ := h
  have k : Iso P a A (family P e c) := Iso.congr hc
  let R := Compare P a e (n := n)
  have he : Equivalence R := ⟨fun _ => Iso.refl _,Iso.symm,Iso.trans⟩
  have hh (σ : ArithmeticAut) (u v) (huv : R u v) : R (σ ∘ u) (σ ∘ v) := by
    change Iso P a _ _ at huv ⊢
    simpa only [act_family hp] using huv.acted hp σ
  have ht : GaugeDescent.CountableClasses R c := by
    refine ⟨{c},countable_singleton _,fun σ => ⟨c,mem_singleton _,?_⟩⟩
    change Iso P a _ _
    rw [← act_family hp]
    exact (k.symm.trans (ha.invariant hp σ)).trans (k.acted hp σ)
  obtain ⟨y,hy,hy'⟩ := GaugeDescent.descends_of_countable R c he hh (stratified_compare P a e) ht
  exact ⟨_,⟨y,hy,fun _ _ _ => rfl⟩,k.trans hy'⟩

open AffineLine

def ArithmeticBounded (P : Finset ℂ) (A : Data r) :=
  ArithmeticFits P (fun _ => 1) (PlaneVariation.operationBound r P.card + 1) A

variable {n : ℕ} {V : Variation (model P) n} {w : Space P}
    {D : V.MonodromySplit (smooth P) w} {b : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.bounded_iff (h : Presents D b U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hb : BoundedFrame P U) :
    (∃ W, Presents D b W ∧ ArithmeticBounded P W) ↔ ∃ W, Presents D b W ∧ Defined P W := by
  constructor
  · rintro ⟨W,hW,k⟩
    exact ⟨W,hW,ArithmeticFits.defined k hp⟩
  intro ha
  obtain ⟨B,hB,k⟩ := Fits.same_format hb hp (h.exists_iff_model.mp ha)
  exact ⟨B,h.change k (hB.defined hp).regular,hB⟩

/-- There is no assumption about a compact factor or the
stabilizer of a germ here. The comparison is global. -/
theorem bounded_iff_one (D : V.MonodromySplit (smooth P) w) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    let b := D.moving.variation.label
    ∃ U, Presents D b U ∧ BoundedFrame P U ∧ (∃ σ, IndependentAt P U σ) ∧
      ∀ σ, IndependentAt P U σ →
        ((∃ W, Presents D b W ∧ ArithmeticBounded P W) ↔ Iso P b U (act U σ)) := by
  obtain ⟨U,h,hb⟩ := exists_bounded D
  exact ⟨U,h,hb,h.1.exists_independent,fun _ hs =>
    (h.bounded_iff hp hb).trans (h.exists_iff_model.trans (arithmetic_iff_one hp h.1 hs))⟩

end FilteredLine
end
end ZilberPink.Fuchsian
