import ZilberPink.RationalAdvanceMetric
import ZilberPink.RationalAdvanceSite
import ZilberPink.ResolvedComparisons

/-!
# Polynomial comparison at an arithmetic site

Only the smaller subvariety used to sample the Weil metric needs
arithmetic equations. The two polynomial losses are uniform.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hM : B.M.StableOverAlgebraics)
include hM

theorem height_of_site :
    ∃ N : ℕ, ∀ (Z Y : Subvariety B.X), Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      V.intrinsicHeight Y ≤ (2+B.M.chartCost Z+lieDenominator V Y)^N := by
  let x : B.X := Classical.choice inferInstance
  let W := V.endomorphisms.endomorphisms
  obtain ⟨d,hd⟩ := exists_marked_sample W B.smooth hM x
  obtain ⟨C,N,h⟩ := height_of_sample V x
  refine ⟨C+(d+1)*N,fun Z Y hle hZ => ?_⟩
  obtain ⟨y,hy,γ,hγ⟩ := hd Z hZ
  let U := (2+B.M.chartCost Z)^d
  have hb (i) : (weilForm 0 (label (label V.label)) (form (form (V.Q x)))
      (action (action (V.transportedFrame γ).val)) i i).re ≤ U := by
    rw [←V.endFrame_eq,←V.endomorphisms.endFrame_eq]
    exact hγ i
  have hu : 1 ≤ U := one_le_pow₀ (by omega)
  exact (h Y y (hle hy) γ U hu hb).trans (scale_bound C N d _ _)

theorem subpower_iff {l : Filter ℕ} {u : ℕ → ℕ} (hu : Tendsto u l atTop)
    {Z Y : ℕ → Subvariety B.X} (hY : ∀ᶠ i in l, Z i ≤ Y i)
    (hZ : ∀ᶠ i in l, Chow.DefinedOverAlgebraics B.M.chow (Z i : Set B.X))
    (hc : Subpower l (B.M.chartCost ∘ Z) u) :
    Subpower l (lieDenominator V ∘ Y) u ↔ Subpower l (V.intrinsicHeight ∘ Y) u := by
  have h (f g : Subvariety B.X → ℕ) (he : ∃ N : ℕ, ∀ (Z Y : Subvariety B.X),
      Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      g Y ≤ (2+B.M.chartCost Z+f Y)^N)
      (hf : Subpower l (f ∘ Y) u) : Subpower l (g ∘ Y) u := by
    obtain ⟨N,hN⟩ := he
    intro k
    have he' := (((subpower_const hu 2).add hu hc).add hu hf).pow N
    filter_upwards [hY,hZ,he' k] with i hy hz hb
    exact (Nat.pow_le_pow_left (hN _ _ hy hz) _).trans hb
  exact ⟨h _ _ (height_of_site V hM), h _ _ (denominator_of_site V hM)⟩

theorem polynomial_iff (A : Set (Subvariety B.X))
    (hA : ∀ Y ∈ A, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    (∃ N : ℕ, ∀ Y ∈ A, lieDenominator V Y ≤ (2+B.M.chartCost Y)^N) ↔
    (∃ N : ℕ, ∀ Y ∈ A, V.intrinsicHeight Y ≤ (2+B.M.chartCost Y)^N) := by
  have h (f g : Subvariety B.X → ℕ) (he : ∃ N : ℕ, ∀ (Z Y : Subvariety B.X),
      Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      g Y ≤ (2+B.M.chartCost Z+f Y)^N)
      (hf : ∃ N : ℕ, ∀ Y ∈ A, f Y ≤ (2+B.M.chartCost Y)^N) :
      ∃ N : ℕ, ∀ Y ∈ A, g Y ≤ (2+B.M.chartCost Y)^N := by
    obtain ⟨N,hN⟩ := he
    obtain ⟨n,hn⟩ := hf
    refine ⟨(n+2)*N,fun Y hy => ?_⟩
    let a := 2+B.M.chartCost Y
    rw [pow_mul]
    refine (hN Y Y le_rfl (hA Y hy)).trans (Nat.pow_le_pow_left ?_ _)
    have ha : 2 ≤ a := by unfold a; omega
    have hb : a ≤ a^(n+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ n+1)
    calc
      _ ≤ a^(n+1) + a^(n+1) := Nat.add_le_add hb ((hn Y hy).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ a^(n+1)*a := by rw [←mul_two]; exact Nat.mul_le_mul_left _ ha
      _ = _ := (pow_succ a (n+1)).symm
  exact ⟨h _ _ (height_of_site V hM), h _ _ (denominator_of_site V hM)⟩

theorem heightComparison_iff : V.HasHeightComparison ↔
    ∃ N : ℕ, ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      lieDenominator V Y ≤ (2+B.M.chartCost Y)^N := by
  rw [V.hasHeightComparison_iff_intrinsic B.smooth hM]
  exact (polynomial_iff V hM {Y | Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)} (fun _ h => h)).symm

theorem optimalHeightBound_iff (A : Set B.X) : V.OptimalHeightBound A ↔
    ∃ N : ℕ, ∀ Y ∈ optima V.data.e (B.M.arithmeticInside A),
      lieDenominator V Y ≤ (2+B.M.chartCost Y)^N :=
  (polynomial_iff V hM _ (fun _ h => h.1.2)).symm


end
end ZilberPink.Coordinates.RationalAdvance
