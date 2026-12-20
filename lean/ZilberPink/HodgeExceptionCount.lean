import ZilberPink.GaugeFamilyIsolated

/-!
# Countable images assembled from local statements and arithmetic relation ideals
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

namespace Exceptions

open Specialization

def ideal (x : Vec n) := RingHom.ker (Specialization.value x)

theorem countable_ideals : Countable (Ideal (MvPolynomial (Fin n) k₀)) := by
  haveI : Countable (MvPolynomial (Fin n) k₀) := GaugeDescent.countable_equations
  have h : Surjective (fun s : Finset (MvPolynomial (Fin n) k₀) => Ideal.span (s : Set (MvPolynomial (Fin n) k₀))) :=
    fun I => IsNoetherian.noetherian I
  exact h.countable

theorem countable_of_near {X : Type} [TopologicalSpace X] [SecondCountableTopology X] {Z : Type}
    {S : Set X} {g : X → Z} (h : ∀ x ∈ S, ∃ T : Set Z, T.Countable ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y ∈ T) :
    (g '' S).Countable := by
  choose T ht hu using h
  let U := fun x hx => {y | y ∈ S → g y ∈ T x hx}
  obtain ⟨A,hA,he⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  apply (hA.biUnion (fun x _ => ht x.val x.property)).mono
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (he hy)
  exact mem_iUnion₂.mpr ⟨x,hx,hv hy⟩

theorem countable_of_specialization {Z : Type} {S : Set (Vec n)} {g : Vec n → Z}
    (h : ∀ x ∈ S, ∃ T : Set Z, T.Countable ∧ ∀ᶠ y in 𝓝 x, y ∈ S → Specialization.Specializes x y → g y ∈ T) :
    (g '' S).Countable := by
  haveI := countable_ideals (n := n)
  let D := fun I : Ideal (MvPolynomial (Fin n) k₀) => {x | x ∈ S ∧ ideal x = I}
  have hd (I) : (g '' D I).Countable := by
    apply countable_of_near
    intro x hx
    obtain ⟨T,ht,hu⟩ := h x hx.1
    refine ⟨T,ht,?_⟩
    filter_upwards [hu] with y hu hy
    exact hu hy.1 (show ideal x ≤ ideal y from (hx.2.trans hy.2.symm).le)
  apply (countable_iUnion hd).mono
  rintro _ ⟨y,hy,rfl⟩
  exact mem_iUnion_of_mem (ideal y) ⟨y,⟨hy,rfl⟩,rfl⟩

end Exceptions

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
