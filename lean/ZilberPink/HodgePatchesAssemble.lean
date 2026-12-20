import ZilberPink.HodgePatchesBase

/-!
# Patching compact images over all relation ideals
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

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

open Exceptions

theorem covered_of_near {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set X} {g : X → Vec q} (h : ∀ x ∈ S, ∃ T : Set (Vec q), Covered A T ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y ∈ T) :
    Covered A (g '' S) := by
  choose T ht hu using h
  let U := fun x hx => {y | y ∈ S → g y ∈ T x hx}
  obtain ⟨B,hB,he⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  haveI : Countable B := hB.to_subtype
  apply (Covered.union (fun x : B => ht x.val.val x.val.property)).mono
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (he hy)
  exact mem_iUnion_of_mem (⟨x,hx⟩ : B) (hv hy)

theorem covered_of_specialization {S : Set (Vec n)} {g : Vec n → Vec q}
    (h : ∀ x ∈ S, ∃ T : Set (Vec q), Covered A T ∧ ∀ᶠ y in 𝓝 x, y ∈ S → Specialization.Specializes x y → g y ∈ T) :
    Covered A (g '' S) := by
  haveI := countable_ideals (n := n)
  let D := fun I : Ideal (MvPolynomial (Fin n) k₀) => {x | x ∈ S ∧ ideal x = I}
  have hd (I) : Covered A (g '' D I) := by
    apply covered_of_near
    intro x hx
    obtain ⟨T,ht,hu⟩ := h x hx.1
    refine ⟨T,ht,?_⟩
    filter_upwards [hu] with y hu hy
    exact hu hy.1 (show ideal x ≤ ideal y from (hx.2.trans hy.2.symm).le)
  apply (Covered.union hd).mono
  rintro _ ⟨y,hy,rfl⟩
  exact mem_iUnion_of_mem (ideal y) ⟨y,⟨hy,rfl⟩,rfl⟩

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
