import ZilberPink.ACCDense
import ZilberPink.ACCIndex

/-!
# Uniform polynomial bounds from bounded integral generators

For fixed matrix size and degree, the exponent is
independent of the group. Density of words refers
to polynomial equations on the supplied image.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open ShortRows Filter
open scoped Topology

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] {r d : ℕ} {I : Ultrafilter ℕ} {u m : ℕ → ℕ}
    {τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) R}

theorem coefficient_detection (hu : Tendsto u (I : Filter ℕ) atTop) {t : ℕ → ℕ}
    (ht : Subpower I t u) (hg : ∀ᶠ i in (I : Filter ℕ), IntegralGenerators (τ i) (t i)) :
    InvariantDetection I u m (fun i => coefficientAction (τ i) d) := by
  obtain ⟨b,hb⟩ := generated_coefficients r d
  have hc := (subpower_const hu ((Poly.width r d)^2)).mul (((subpower_const hu 2).add hu ht).pow b)
  exact detection_of_generated hc (hg.mono fun i hi => hb (τ i) (t i) hi)

def BoundedIndexAndBasis {G : Type} [Group G] (μ : G →* Matrix (Fin r) (Fin r) R) (d H : ℕ) : Prop :=
  0 < (action μ d).index ∧ (action μ d).index ≤ H ∧
    ∃ F : Frame (Poly.width r d), F.weight ≤ H ∧ ∃ J, OrbitBasis (coefficientAction μ d) F J

private structure Datum (r : ℕ) where
  group : Type
  [isGroup : Group group]
  matrices : group →* Matrix (Fin r) (Fin r) R
  bound : ℕ
  generators : IntegralGenerators matrices bound

attribute [local instance] Datum.isGroup

private theorem uniform_datum (r d : ℕ) :
    ∃ n : ℕ, ∀ a : Datum r, BoundedIndexAndBasis a.matrices d ((2+a.bound)^n) := by
  classical
  by_contra! h
  choose a ha using h
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun i => (2+(a i).bound)^i
  have hu : Tendsto u (I : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(eventually_ge_atTop k).filter_mono hi] with i hki
    exact (hki.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have ht : Subpower I (fun i => (a i).bound) u := by
    intro k
    filter_upwards [(eventually_ge_atTop k).filter_mono hi] with i hki
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) _).trans (Nat.pow_le_pow_right (by omega) hki)
  let m := fun i => Nat.clog 2 (u i)
  have hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i) := Eventually.of_forall fun i => Nat.le_pow_clog (by decide) (u i)
  have hd := coefficient_detection (d := d) (m := m) hu ht (Eventually.of_forall fun i => (a i).generators)
  obtain ⟨hb,F,J,hF,hJ⟩ := hd.orbit_estimate hu hm (f := fun _ => Poly.initial r d)
    (Eventually.of_forall fun _ => rfl) (subpower_const hu _)
  obtain ⟨i,hj,hbi,hfi⟩ := (hJ.and ((hb 1).and (hF 1))).exists
  rw [pow_one] at hbi hfi
  apply ha i
  unfold BoundedIndexAndBasis
  rw [index_coefficients]
  exact ⟨hj.1,hbi,F i,hfi,J i,hj.2⟩

theorem uniform_index_and_basis (r d : ℕ) :
    ∃ n : ℕ, ∀ {G : Type} [Group G] (μ : G →* Matrix (Fin r) (Fin r) R) (H : ℕ),
      IntegralGenerators μ H → BoundedIndexAndBasis μ d ((2+H)^n) := by
  obtain ⟨n,hn⟩ := uniform_datum r d
  exact ⟨n,fun {G} _ μ H hg => hn ⟨G,μ,H,hg⟩⟩

end MatrixRows

end
end ZilberPink.DyadicOrbit
