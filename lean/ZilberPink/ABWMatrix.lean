import ZilberPink.ABWGenerators
import ZilberPink.ABWPolynomial

/-!
# Detection from bounded rational matrices

A common dyadic scalar may clear each generator.
It is enough for words in the generators to be
dense on each orbit in the dyadic topology.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

section

variable {G : Type} [Group G] (a : Action G (Space q))

def SmallMatrix (g : G) (t : ℕ) : Prop :=
  ∃ (c : R) (B : Fin q → ZVec q), c ≠ 0 ∧ size B ≤ t ∧
    ∀ j, column (B j) = c • a.ρ g (column (Pi.single j 1))

variable {a} {g : G} {t : ℕ}

theorem SmallMatrix.smallRows (h : SmallMatrix a g t) : SmallRows a g t := by
  obtain ⟨c,B,hc,hb,he⟩ := h
  intro f
  let v := fun j => dotProduct f (B j)
  refine ⟨c,v,hc,?_,?_⟩
  · calc
      height v ≤ ∑ j, height f * height (B j) := Finset.sum_le_sum fun _ _ => dot_le _ _
      _ = size B * height f := by rw [← Finset.mul_sum,mul_comm]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  have hh : test v = c • (test f).comp (a.ρ g).toLinearMap := by
    apply LinearMap.ext_on standard_columns
    rintro _ ⟨j,rfl⟩
    change test v (column (Pi.single j 1)) = c • test f (a.ρ g (column (Pi.single j 1)))
    rw [← map_smul,← he,test_column,test_column,dotProduct_single_one]
  exact fun x => DFunLike.congr_fun hh x

def DenseWords (a : Action G (Space q)) (S : Set G) : Prop :=
  ∀ (x : Space q) (g : G), a.ρ g x ∈ closure ((fun h => a.ρ h x) '' (Submonoid.closure S : Set G))

theorem denseWords_of_alphabet {S : Set G} (hS : Submonoid.closure S = ⊤) : DenseWords a S :=
  fun _ g => subset_closure ⟨g,by rw [hS]; trivial,rfl⟩

theorem DenseWords.generated {S : Set G} (h : DenseWords a S) (ht : ∀ g ∈ S, SmallMatrix a g t) :
    Generated a t := by
  have he : Submonoid.closure S ≤ Submonoid.closure {g | SmallRows a g t} :=
    Submonoid.closure_mono fun g hg => (ht g hg).smallRows
  intro x v hv g
  have hc : Continuous (test v) := by
    change Continuous (fun x : Space q => ∑ i, column v i * x i)
    fun_prop
  have hd : (fun j => a.ρ j x) '' (Submonoid.closure S : Set G) ⊆ {y | test v y = 0} := by
    rintro _ ⟨j,hj,rfl⟩
    exact hv j (he hj)
  exact closure_minimal hd (isClosed_eq hc continuous_const) (h x g)

end

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

variable {I u A}

theorem raised_detection_of_generated {d : ℕ}
    (ha : ∀ᶠ i in (I : Filter ℕ), Generated (A i) ((u i)^d)) : DetectionAtRaisedScales I u A := by
  intro w _ hw
  exact ⟨fun i => Nat.clog 2 (w i),Eventually.of_forall fun i => Nat.le_pow_clog (by decide) (w i),detection_of_generated (hw.pow d) ha⟩

end ShortRows

end
end ZilberPink.DyadicOrbit
