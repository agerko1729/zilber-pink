import ZilberPink.SaturatedPeriod
import ZilberPink.PeriodSubmersion

/-!
# A dense open represents a dense set on every subvariety of full period rank
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V : Variation M r) (hs : M.Smooth) (hg : V.monodromyGroup z ≤ Γ)

def represented (U : Set X) : Set X :=
  V.chosenPeriodMap hg ⁻¹' (V.chosenPeriodMap hg '' U)

include hs in
theorem dense_represented {Y : Subvariety X} (hp : V.data.p (whole X) ≤ V.data.p Y)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) :
    closure ((Y : Set X) ∩ V.represented hg U) = (Y : Set X) := by
  refine (closure_minimal inter_subset_left Y.isClosed).antisymm ?_
  by_contra hm
  let E := closure ((Y : Set X) ∩ V.represented hg U)
  obtain ⟨u,A,i,F,hu,he,hi,hF,hd⟩ := V.exists_period_submersion hs (E := E) isClosed_closure hm
  have hh : ∀ᶠ t in 𝓝 0, A.g t ∈ V.patch i ∧ A.g t ∈ (Y : Set X) \ E := by
    have h₁ := V.openPatch i _ hi
    have h₂ := M.near_of_isOpen (show IsOpen Eᶜ from isClosed_closure.isOpen_compl) he
    filter_upwards [A.plot.eventually_of_near (A.center.symm ▸ h₁),A.lands,
      A.plot.eventually_of_near (A.center.symm ▸ h₂)] with t ht hy hv
    exact ⟨ht,hy,hv⟩
  have hf := V.near_periodMap_of_full_plot hs A.plot hh hF (hp.trans_eq hd.symm) z
  have hnot : ¬ (whole X : Set X) ⊆ Uᶜ := by
    obtain ⟨a,ha⟩ := hn
    exact fun h => h (mem_univ a) ha
  have hd' : M.point (A.g 0) ∈ closure (M.value ⁻¹' ((whole X : Set X) \ Uᶜ)) := by
    rw [M.closure_diff ho.isClosed_compl hnot]
    exact mem_univ _
  have hv {P : X → Prop} (h : M.Near (A.g 0) P) : ∀ᶠ t in 𝓝 (M.point (A.g 0)), P (M.value t) :=
    (M.eventually_point_iff _ (fun t => P (M.value t))).mpr h
  obtain ⟨a,ha,b,hb,hc,_⟩ := ((mem_closure_iff_frequently.mp hd').and_eventually (hv hf)).exists
  exact hb.2 (subset_closure ⟨hb.1,M.value a,not_not.mp ha.2,congrArg (V.toFlagQuotient hg) hc.symm⟩)
end
end ZilberPink.Coordinates.Variation
