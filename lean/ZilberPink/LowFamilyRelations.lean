import ZilberPink.HodgePatchesAssemble
import ZilberPink.LowFamilyImages

/-!
# Contributions of small dimension grouped by arithmetic relations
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

theorem small_of_specialization {j : ℕ} {S : Set (Vec n)} {g : Vec n → Vec q}
    (h : ∀ x ∈ S, ∃ T : Set (Vec q), LowerDimension.Small j T ∧ ∀ᶠ y in 𝓝 x, y ∈ S → Specialization.Specializes x y → g y ∈ T) :
    LowerDimension.Small j (g '' S) := by
  haveI := countable_ideals (n := n)
  let D := fun I : Ideal (MvPolynomial (Fin n) k₀) => {x | x ∈ S ∧ ideal x = I}
  have hd (I) : LowerDimension.Small j (g '' D I) := by
    apply LowerDimension.Small.of_near
    intro x hx
    obtain ⟨T,ht,hu⟩ := h x hx.1
    refine ⟨T,ht,?_⟩
    filter_upwards [hu] with y hu hy
    exact hu hy.1 (show ideal x ≤ ideal y from (hx.2.trans hy.2.symm).le)
  apply (LowerDimension.Small.union hd).subset
  rintro _ ⟨y,hy,rfl⟩
  exact mem_iUnion_of_mem (ideal y) ⟨y,⟨hy,rfl⟩,rfl⟩

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
