import ZilberPink.CharacterSheets

/-!
# Trivializations over the patches
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Sheets
variable {B : Type*} [TopologicalSpace B] {L : B → Type*} (D : Sheets B L)
variable (x : B)

def band (S : Set (L x)) : Set D.Total :=
  {u | ∃ h : u.proj ∈ D.patch x, (D.tr x u.proj h).symm u.label ∈ S}

theorem open_band (S : Set (L x)) : IsOpen (D.band x S) := by
  rintro ⟨y,b⟩ ⟨hy,hb⟩
  filter_upwards [D.agree x y hy,(D.opened x).eventually_mem hy] with z he hz k
  refine ⟨hz,?_⟩
  let a := (D.tr x y hy).symm b
  have hh := he hz k a
  simp only [a,Equiv.apply_symm_apply] at hh
  change (D.tr x z hz).symm (D.tr y z k b) ∈ S
  rwa [← hh,Equiv.symm_apply_apply]

abbrev overPatch := (Total.proj : D.Total → B) ⁻¹' D.patch x

def chart : D.overPatch x ≃ D.patch x × L x where
  toFun u := (⟨u.1.proj,u.2⟩,(D.tr x u.1.proj u.2).symm u.1.label)
  invFun p := ⟨D.sectionAt x p.2 p.1,p.1.2⟩
  left_inv := fun ⟨⟨y,b⟩,h⟩ => Subtype.ext (congrArg (Total.mk y) ((D.tr x y h).apply_symm_apply b))
  right_inv := fun ⟨y,b⟩ => Prod.ext rfl ((D.tr x y y.2).symm_apply_apply b)

def chartHomeo [TopologicalSpace (L x)] [DiscreteTopology (L x)] : D.overPatch x ≃ₜ D.patch x × L x where
  toEquiv := D.chart x
  continuous_toFun := by
    refine ((D.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_def.mpr fun S _ => ?_)
    have he : (fun u : D.overPatch x => (D.tr x u.1.proj u.2).symm u.1.label) ⁻¹' S =
        Subtype.val ⁻¹' D.band x S := by
      ext u
      exact ⟨fun h => ⟨u.2,h⟩,fun ⟨_,h⟩ => h⟩
    rw [he]
    exact (D.open_band x S).preimage continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have h : Continuous (fun v : D.patch x × L x => D.sectionAt x u.2 v.1) :=
      (D.continuous_sectionAt x u.2).comp continuous_fst
    refine h.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto u).eventually ((isOpen_discrete {u.2}).eventually_mem rfl)] with v hv
    exact congrArg (fun a => D.sectionAt x a v.1) hv

theorem covering : IsCoveringMap (Total.proj : D.Total → B) := by
  intro y
  letI : TopologicalSpace (L y) := ⊥
  letI : DiscreteTopology (L y) := ⟨rfl⟩
  have he : IsEvenlyCovered (Total.proj : D.Total → B) y (L y) :=
    ⟨inferInstance,_,D.mem y,D.opened y,(D.opened y).preimage D.continuous_proj,D.chartHomeo y,fun _ => rfl⟩
  exact he.to_isEvenlyCovered_preimage

end Sheets

end
end ZilberPink.Energy.Characters
