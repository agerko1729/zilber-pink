import ZilberPink.HodgePatchesCover

/-!
# Changing to a separated conjugate parameter under explicit geometric and arithmetic hypotheses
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

open ProjectionPatches
variable {s : Fin l → Fin q} {w : Vec q} {O : Set (Vec q)}

/-- The locus may be cut down by any classical open set. Its
relative Baire property, local arithmetic Zariski density, the
slice-isolation implication and arithmetic connection descent
are hypotheses. Analyticity of the locus is not assumed. -/
theorem separated_transport (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    [BaireSpace (markedLocus V x S s w O)] (hne : (markedLocus V x S s w O).Nonempty)
    (hi : SliceIsolation (markedLocus V x S s w O))
    (hg : LocallyDense (markedLocus V x S s w O) (parameterClosure w))
    (hd : descentOn V x S s (markedLocus V x S s w O)) :
    ∃ u ∈ O, u ∈ parameterClosure w ∧ Carries V x S (deleted s u) ∧ (∀ i, IsAlgebraic ℚ (u i)) ∧
      ∃ᶠ y in 𝓝 u, y ∈ O ∧ Carries V x S (deleted s y) ∧
        Separation.SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y := by
  obtain ⟨u,hu,ha,hy⟩ := (covered_locus hx hs ho hd).separated hne hi hg
  refine ⟨u,hu.1,hu.2.1,hu.2.2,ha,hy.mono ?_⟩
  rintro y ⟨hy,he⟩
  exact ⟨hy.1,hy.2.2,he,conjugate_separated he⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
