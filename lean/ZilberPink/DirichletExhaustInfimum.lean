import ZilberPink.DirichletExhaustTail

/-!
# Energy infima with a prescribed metric near the frontier

Truncation energies are the raw integrals. Competitors in
this infimum agree with the reference in a neighborhood of
the frontier and outside the truncation.
-/

namespace ZilberPink.Energy.Dirichlet

open Hermitian Cut Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (K : FlatMetric X ρ)

def collarValues (D : Set ℂ) : Set ℝ :=
  {e | ∃ (H : FlatMetric X ρ) (U : Set ℂ), IsCompact U ∧ U ⊆ interior D ∧
    AgreesOutside H K U ∧ H.total D = e}

def collarEnergy (D : Set ℂ) := sInf (collarValues K D)

theorem collar_nonempty (D : Set ℂ) : (collarValues K D).Nonempty :=
  ⟨K.total D,K,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,rfl⟩

theorem collar_nonneg (D : Set ℂ) : 0 ≤ collarEnergy K D :=
  le_csInf (collar_nonempty K D) fun _ ⟨M,_,_,_,_,he⟩ => he ▸ integral_nonneg M.baseDensity_nonneg

variable {K}

theorem collar_le {D : Set ℂ} {e : ℝ} (he : e ∈ collarValues K D) : collarEnergy K D ≤ e := by
  refine csInf_le ⟨0,?_⟩ he
  rintro _ ⟨H,_,_,_,_,rfl⟩
  exact integral_nonneg H.baseDensity_nonneg

theorem collar_lower {D : Set ℂ} (hd : IsCompact D) (hD : D ⊆ X.base) (hi : IntegrableOn K.baseDensity X.base) :
    16 * wholeEnergy X ρ - K.total (X.base \ D) ≤ collarEnergy K D := by
  refine le_csInf (collar_nonempty K D) ?_
  rintro _ ⟨H,U,_,hu,he,rfl⟩
  exact he.lower (hu.trans interior_subset) hd hD hi

theorem collarEnergy_tendsto {P : Finset ℂ} (hP : X.base = (P : Set ℂ)ᶜ)
    (hi : IntegrableOn K.baseDensity X.base) {D : ℕ → Set ℂ} (h : Exhausts D X.base) :
    Tendsto (fun n => collarEnergy K (D n)) atTop (𝓝 (16 * wholeEnergy X ρ)) := by
  have he := (h.tail hi).const_sub (16 * wholeEnergy X ρ)
  rw [sub_zero] at he
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [he.eventually (eventually_gt_nhds hb)] with n hn
    exact hn.trans_le (collar_lower (h.compact n) (h.inside n) hi)
  · obtain ⟨M,U,hc,hs,hm,hj,hlt⟩ := exists_compact_trial hP hi hb
    filter_upwards [h.eventually_interior U hc hs] with n hn
    have h₁ : M.total (D n) ∈ collarValues K (D n) := ⟨M,U,hc,hn,hm,rfl⟩
    have h₂ : M.total (D n) ≤ M.total X.base :=
      setIntegral_mono_set hj (.of_forall M.baseDensity_nonneg) (.of_forall (h.inside n))
    exact ((collar_le h₁).trans h₂).trans_lt hlt

end
end ZilberPink.Energy.Dirichlet
