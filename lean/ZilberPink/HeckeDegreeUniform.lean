import ZilberPink.HeckeDegreeProjection
import ZilberPink.PeriodRationalGeneric

/-!
# Polynomial cost of eliminating parameters of arithmetic graphs

A thin image at an arithmetic generic point gives a nonzero
arithmetic equation of polynomially bounded cost. For a constant
image the field degree and logarithmic heights are bounded as well.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem exists_arithmetic_generic [IrreducibleSpace X] (M : ProjectiveModel X n) (Y : Subvariety X) :
    ∃ x ∈ (Y : Set X), (Y : Set X) ⊆ M.arithmeticClosure {x} := by
  letI := M.locallyCompactSpace_points
  obtain ⟨x,⟨hx,_⟩,he⟩ := M.exists_generic_image Y isClosed_empty
    (by obtain ⟨y,hy⟩ := Y.isIrreducible.1; exact fun h => h hy) M continuous_id
  refine ⟨x,hx,?_⟩
  rw [image_id,id_eq] at he
  rw [he]
  exact M.subset_arithmeticClosure _

private theorem uniform_generic (hM : M.StableOverAlgebraics)
    (P : Subvariety X → X → Prop) (T : Subvariety X → X → ℕ → Prop)
    (h : ∀ {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n},
      Tendsto u (L : Filter ℕ) atTop → Subpower L k u → (∀ a, Z a ∈ M.chartBounded (k a)) →
        M.AvoidsTests L u j Z x → (∀ a, P (Z a) (x a)) → ∀ᶠ a in (L : Filter ℕ), T (Z a) (x a) (u a)) :
    ∃ N : ℕ, ∀ (k : ℕ) (Z : Subvariety X) (x : X), Z ∈ M.chartBounded k → x ∈ (Z : Set X) →
      (Z : Set X) ⊆ M.arithmeticClosure {x} → P Z x → T Z x ((2+k)^N) := by
  classical
  by_contra! hn
  choose k Z x hz hx hg hp ht using hn
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun a => (2+k a)^a
  have hu : Tendsto u (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hL] with a ha
    exact (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  have hk : Subpower L k u := by
    intro r
    filter_upwards [(eventually_ge_atTop r).filter_mono hL] with a ha
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) r).trans (Nat.pow_le_pow_right (by omega) ha)
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ j, M.rep (x a) j ≠ 0 := .of_forall fun a => by
    by_contra! hh
    exact M.nonzero _ (funext hh)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  have ha : M.AvoidsTests L u j Z x := by
    refine ⟨hj.mono fun a h => ⟨hx a,h⟩,.of_forall fun a p ht he => ?_⟩
    have hh := (exists_test_iff p).mp ⟨_,ht⟩
    have hD := hM.defined_chartCut j (E:={p}) (by simpa using hh)
    have hx' : x a ∈ M.chartCut j {p} := by simpa [chartCut] using fun _ : M.rep (x a) j ≠ 0 => he
    have hb := (hg a).trans (M.arithmeticClosure_minimal hD (singleton_subset_iff.mpr hx'))
    exact (M.mem_chartIdeal _ _ _).mpr fun y hy hj => hb hy hj p (Finset.mem_singleton_self _)
  obtain ⟨a,ha⟩ := (h hu hk hz ha hp).exists
  exact ht a ha

theorem uniform_avoiding_generic (hM : M.StableOverAlgebraics)
    (P : Subvariety X → X → Prop) (T : Subvariety X → X → ℕ → Prop)
    (h : ∀ {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n},
      Tendsto u (L : Filter ℕ) atTop → Subpower L k u → (∀ a, Z a ∈ M.chartBounded (k a)) →
        M.AvoidsTests L u j Z x → (∀ a, P (Z a) (x a)) → ∀ᶠ a in (L : Filter ℕ), T (Z a) (x a) (u a)) :
    ∃ N : ℕ, ∀ (k : ℕ) (Z : Subvariety X) (x : X), Z ∈ M.chartBounded k → x ∈ (Z : Set X) →
      (Z : Set X) ⊆ M.arithmeticClosure {x} → P Z x → T Z x ((2+k)^N) :=
  uniform_generic hM P T h

variable [IrreducibleSpace X] {f : X → Vec m} (hM : M.StableOverAlgebraics)
    (hf : ∀ i, M.ScalarEquations (fun v => f v i) ι)
include hM hf

theorem StableOverAlgebraics.image_equation_bound :
    ∃ N : ℕ, ∀ (k : ℕ) (Z : Subvariety X) (x : X), Z ∈ M.chartBounded k → x ∈ (Z : Set X) →
      (Z : Set X) ⊆ M.arithmeticClosure {x} → f '' (Z : Set X) ∉ 𝓝 (f x) →
        ∃ p ∈ tests (Fin m) ((2+k)^N), p ≠ 0 ∧ eval (f x) p = 0 := by
  apply uniform_generic hM (fun Z x => f '' (Z : Set X) ∉ 𝓝 (f x))
    (fun _ x b => ∃ p ∈ tests (Fin m) b, p ≠ 0 ∧ eval (f x) p = 0)
  intro L u k Z x j hu hk hz hx hp
  exact AvoidsTests.image_equation hM hf hu hk (.of_forall hz) hx (.of_forall hp)

theorem StableOverAlgebraics.constant_image_cost :
    ∃ N : ℕ, ∀ (k : ℕ) (Z : Subvariety X) (x : X), Z ∈ M.chartBounded k → x ∈ (Z : Set X) →
      (∀ y ∈ (Z : Set X), f y = f x) → Locus.ArithmeticCost (f x) ((2+k)^N) ((2+k)^N) := by
  obtain ⟨N,hN⟩ := uniform_generic hM (fun Z x => ∀ y ∈ (Z : Set X), f y = f x)
    (fun _ x b => Locus.ArithmeticCost (f x) b b) (by
      intro L u k Z x j hu hk hz hx hp
      obtain ⟨b,hb,ht⟩ := AvoidsTests.image_small hM hf hu hk (.of_forall hz) hx (.of_forall hp)
      filter_upwards [hb 1,ht] with a ha he
      rw [pow_one] at ha
      exact he.mono ha ha)
  refine ⟨N,fun k Z x hz _ hp => ?_⟩
  obtain ⟨y,hy,hg⟩ := M.exists_arithmetic_generic Z
  rw [← hp y hy]
  exact hN k Z y hz hy hg fun z ht => (hp z ht).trans (hp y hy).symm

end
end ZilberPink.Coordinates.ProjectiveModel
