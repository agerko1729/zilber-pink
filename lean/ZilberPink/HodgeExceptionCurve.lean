import ZilberPink.HodgeExceptionMove

/-!
# One exceptional set for every integral variation in one arithmetic parameter dimension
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

variable {u : Vec q} {s : Fin P.card → Fin q}

def mobile (V : Variation (AffineLine.model P) r) (x : punctured P) (u : Vec q)
    (s : Fin P.card → Fin q) :=
  ∃ S : Set (Path x x), S.Finite ∧ Generates S ∧ moves V x S u s ∧
    (∃ᶠ y in 𝓝 u, (∀ i, IsAlgebraic ℚ (y i)) ∧
      y ∈ parameterClosure u ∧ Carries V x S (Finset.univ.image (y ∘ s))) ∧
    ∃ᶠ y in 𝓝 u, (∃ σ : ArithmeticAut, σ ∘ u = y) ∧
      Separation.SeparatedOn (parameterClosure u) y ∧ Carries V x S (Finset.univ.image (y ∘ s))

theorem moves.mobile (h : moves V x S u s) (hs : S.Finite) (hg : Generates S) : mobile V x u s := by
  refine ⟨S,hs,hg,h,?_,?_⟩
  · intro hn
    obtain ⟨z,⟨hz,hn⟩,ha,he⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ (h.and hn)
    exact hn ⟨ha,mem_parameterClosure.mpr he,hz (mem_parameterClosure.mpr he)⟩
  exact ((separated_parameter u).and_eventually h).mono fun _ h => ⟨conjugate_separated h.1,h.1,h.2 h.1.1⟩

/-- The exceptional set is uniform in the rank, deleted points,
algebraic base point, integral system and tuple relation locus.
An individual parameter can still be exceptional. -/
theorem mobile_on_curve (q : ℕ) : ∃ E : Set (Vec q), E.Countable ∧
    ∀ (u : Vec q), u ∉ E → ∀ k, k ≤ 1 → Nonempty (Specialization.Chart u k) →
    ∀ (r : ℕ) (P : Finset ℂ) (s : Fin P.card → Fin q), u ∘ s = numbered P →
    ∀ (V : Variation (AffineLine.model P) r) (x : punctured P), IsAlgebraic ℚ x.val → mobile V x u s := by
  refine ⟨isolatedTuples q,countable_isolatedTuples q,?_⟩
  rintro u hu k hk ⟨A⟩ r P s hs V x hx
  obtain ⟨S,ht,hg,hm⟩ := moves_on_curve V x hx A hk hu s hs
  exact hm.mobile ht hg

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
