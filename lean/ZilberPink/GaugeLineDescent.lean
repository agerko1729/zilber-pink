import ZilberPink.GaugeLineProject
import ZilberPink.GaugeLineConjugate

/-!
# A descent criterion for filtered connections on an algebraic punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

def ArithmeticModel (P : Finset ℂ) (a : Fin r → ℤ) (A : Data r) : Prop :=
  ∃ B, Defined P B ∧ Iso P a A B

def CountableOrbit (P : Finset ℂ) (a : Fin r → ℤ) (A : Data r) : Prop :=
  ∃ S : Set (Data r), S.Countable ∧ ∀ σ : ArithmeticAut, ∃ B ∈ S, Iso P a B (act A σ)

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
include hp

theorem act_family {n : ℕ} (e : Option (Fin r) → ℕ) (x : Coeffs r n → ℂ) (σ : ArithmeticAut) :
    act (family P e x) σ = family P e (σ ∘ x) := funext fun i => conjugate_family P e x hp σ i

theorem ArithmeticModel.invariant (h : ArithmeticModel P a A) (σ : ArithmeticAut) :
    Iso P a A (act A σ) := by
  obtain ⟨B,hb,k⟩ := h
  exact (k.trans (hb.invariant hp σ)).trans (k.acted hp σ).symm

theorem CountableOrbit.model (h : CountableOrbit P a A) (hr : RationalInParameter P A) :
    ArithmeticModel P a A := by
  obtain ⟨e,n,x,hx⟩ := exists_family P A hr
  have hi : Iso P a A (family P e x) := Iso.congr hx
  let R := Compare P a e (n := n)
  have he : Equivalence R := ⟨fun _ => Iso.refl _,Iso.symm,Iso.trans⟩
  have hc (σ : ArithmeticAut) (u v) (huv : R u v) : R (σ ∘ u) (σ ∘ v) := by
    change Iso P a _ _ at huv ⊢
    simpa only [act_family hp] using huv.acted hp σ
  obtain ⟨S,hs,hc'⟩ := h
  let t (B : Data r) := Classical.epsilon (fun u : Coeffs r n → ℂ => Iso P a B (family P e u))
  have ht : GaugeDescent.CountableClasses R x := by
    refine ⟨t '' S,hs.image t,fun σ => ?_⟩
    obtain ⟨B,hB,hσ⟩ := hc' σ
    have h' := hσ.trans (hi.acted hp σ)
    rw [act_family hp] at h'
    have hu : Iso P a B (family P e (t B)) := Classical.epsilon_spec (p := fun u => Iso P a B (family P e u)) ⟨σ ∘ x,h'⟩
    exact ⟨t B,mem_image_of_mem _ hB,hu.symm.trans h'⟩
  obtain ⟨y,hy,hy'⟩ := GaugeDescent.descends_of_countable R x he hc (stratified_compare P a e) ht
  exact ⟨family P e y,arithmetic_family P e y hp hy,hi.trans hy'⟩

/-- Both the connection and the bilinear operation have algebraic
coefficients after one regular, filtration-preserving change of frame. -/
theorem arithmeticModel_iff_countable (hr : RationalInParameter P A) :
    ArithmeticModel P a A ↔ CountableOrbit P a A :=
  ⟨fun h => ⟨{A},countable_singleton _,fun σ => ⟨A,mem_singleton _,h.invariant hp σ⟩⟩,
    fun h => h.model hp hr⟩

theorem arithmeticModel_iff_invariant (hr : RationalInParameter P A) :
    ArithmeticModel P a A ↔ ∀ σ, Iso P a A (act A σ) :=
  ⟨fun h => h.invariant hp,fun h => (arithmeticModel_iff_countable hp hr).mpr
    ⟨{A},countable_singleton _,fun σ => ⟨A,mem_singleton _,h σ⟩⟩⟩

end FilteredLine
end
end ZilberPink.Fuchsian
