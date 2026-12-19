import ZilberPink.DirichletExhaustLimits
import ZilberPink.DirichletCutoffPlane
import ZilberPink.ZVMap

/-!
# Approximation with prescribed behavior outside a compact set

Any finite-energy reference may be used. The competing
metric first approaches its unmodified energy by clipping,
then returns to the reference near all the ends.
-/

namespace ZilberPink.Energy.Dirichlet

open Hermitian Cut Filter MeasureTheory Set
open scoped Topology MatrixOrder ComplexOrder
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {H K : FlatMetric X ρ}

def AgreesOutside (H K : FlatMetric X ρ) (U : Set ℂ) : Prop :=
  ∀ p, X.z p ∉ U → H.value p = K.value p

theorem AgreesOutside.mono {U V : Set ℂ} (h : AgreesOutside H K U) (hUV : U ⊆ V) :
    AgreesOutside H K V := fun p hp => h p fun hu => hp (hUV hu)

theorem AgreesOutside.densities {U : Set ℂ} (h : AgreesOutside H K U) (hu : IsClosed U) :
    EqOn H.baseDensity K.baseDensity (X.base \ U) := by
  intro z hz
  apply density_eq_of_near _ _ hz.1
  filter_upwards [hu.isOpen_compl.mem_nhds hz.2] with w hw p hp
  exact h p (hp.symm ▸ hw)

theorem compact_trial (C : CutoffSequence X.base) (hi : IntegrableOn H.baseDensity X.base)
    (hj : IntegrableOn K.baseDensity X.base) {B : ℝ} (hB : H.total X.base < B) :
    ∃ (M : FlatMetric X ρ) (U : Set ℂ), IsCompact U ∧ U ⊆ X.base ∧ AgreesOutside M K U ∧
      IntegrableOn M.baseDensity X.base ∧ M.total X.base < B := by
  let s : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (eventually_lt_nhds zero_lt_one)).and
    ((total_clipped hi hj hs ht).eventually (eventually_lt_nhds hB))).exists
  let L := clipped H K (hs n)
  let b := (s n)⁻¹ + s n
  have hpos : 0 ≤ b := (add_pos (inv_pos.mpr (hs n)) (hs n)).le
  have hl (p : Ω) : s n • K.value p ≤ L.value p ∧ L.value p ≤ b • K.value p :=
    clip_bounds (H.pos p) (K.pos p) (hs n)
  obtain ⟨hm,hlim⟩ := total_joined (clipped_integrable hi hj (hs n)) hj C ⟨hs n,hn.le⟩ hpos
    (fun p => (hl p).1) (fun p => (hl p).2)
  obtain ⟨m,hlt⟩ := (hlim.eventually (eventually_lt_nhds hn')).exists
  exact ⟨joined L K C m,tsupport (C.ψ m),C.compact m,C.inside m,joined_outside L K C m,hm m,hlt⟩

theorem exists_compact_trial {P : Finset ℂ} (hP : X.base = (P : Set ℂ)ᶜ)
    (hj : IntegrableOn K.baseDensity X.base) {B : ℝ} (hB : 16 * wholeEnergy X ρ < B) :
    ∃ (M : FlatMetric X ρ) (U : Set ℂ), IsCompact U ∧ U ⊆ X.base ∧ AgreesOutside M K U ∧
      IntegrableOn M.baseDensity X.base ∧ M.total X.base < B := by
  have hh : (wholeValues X ρ).Nonempty := ⟨_,K,hj,rfl⟩
  have he : sInf (wholeValues X ρ) < B / 16 := by
    unfold wholeEnergy at hB
    linarith only [hB]
  obtain ⟨_,⟨H,hi,rfl⟩,hb⟩ := exists_lt_of_csInf_lt hh he
  obtain ⟨C⟩ : Nonempty (CutoffSequence X.base) := hP.symm ▸ exists_cutoffSequence P
  exact compact_trial C hi hj (by linarith only [hb])

end
end ZilberPink.Energy.Dirichlet
