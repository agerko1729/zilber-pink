import ZilberPink.HodgeCurveRank

/-!
# A marked locus with an uncountable germ on an arithmetic parameter curve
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

def UncountableGerm (A : Set (Vec q)) (w : Vec q) := ∀ T ∈ 𝓝 w, ¬ (T ∩ A).Countable

theorem UncountableGerm.avoids {A T : Set (Vec q)} (h : UncountableGerm A w) (ht : T.Countable) :
    ∃ᶠ z in 𝓝 w, z ∈ A ∧ z ∉ T := by
  intro hn
  exact h _ hn (ht.mono fun z hz => not_not.mp (fun h => hz.1 ⟨hz.2,h⟩))

theorem open_germs (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (D : Specialization.Chart w 1) (h : UncountableGerm (markedLocus V x S s w O) w) :
    ∃ᶠ u in 𝓝 w, u ∈ markedLocus V x S s w O ∧ parameterClosure u = parameterClosure w ∧
      ∀ᶠ y in 𝓝 u, y ∈ parameterClosure w → y ∈ markedLocus V x S s w O := by
  have hg := h.avoids ((countable_isolatedTuples q).union (countable_algebraic q))
  apply (hg.and_eventually (relation_closure D)).mono
  rintro u ⟨⟨hu,hc⟩,hd⟩
  obtain ⟨k,A,_⟩ := Specialization.exists_regular_chart u
  obtain ⟨hk,he⟩ := hd hu.2.1 k ⟨A⟩
  have hp : k ≠ 0 := by
    rintro rfl
    exact hc (Or.inr (algebraic_of_zero A))
  have he' := he (Nat.one_le_iff_ne_zero.mpr hp)
  have ho' := marked_open_on_curve hx hs ho hu (fun h => hc (Or.inl h)) A hk
  rw [he'] at ho'
  exact ⟨hu,he',ho'⟩

/-- In this case there is no arithmetic descent assumption, no
assumption on non-isolation in algebraic slices and no Baire
hypothesis on the marked locus. -/
theorem separated_on_curve (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (D : Specialization.Chart w 1) (h : UncountableGerm (markedLocus V x S s w O) w) :
    (∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧ ∀ i, IsAlgebraic ℚ (y i)) ∧
    ∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧
      Separation.SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y := by
  have hg := open_germs hx hs ho D h
  constructor
  · intro hn
    obtain ⟨u,⟨_,he,hu⟩,hn⟩ := (hg.and_eventually (eventually_eventually_nhds.mpr hn)).exists
    obtain ⟨z,⟨hz,hn⟩,ha,hsp⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ (hu.and hn)
    exact hn ⟨hz (he ▸ mem_parameterClosure.mpr hsp),ha⟩
  intro hn
  obtain ⟨u,⟨_,he,hu⟩,hn⟩ := (hg.and_eventually (eventually_eventually_nhds.mpr hn)).exists
  have ht := separated_parameter u
  rw [he] at ht
  obtain ⟨y,hy,hu,hn⟩ := (ht.and_eventually (hu.and hn)).exists
  exact hn ⟨hu hy.1,hy,conjugate_separated hy⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
