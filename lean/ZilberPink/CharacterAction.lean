import ZilberPink.CharacterConjugation
import ZilberPink.CharacterIndex

/-!
# The reached character fiber is the classical trace orbit
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic
namespace Family
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    (x : B) (χ : (D.X x).G → A) (g : FundamentalGroup B x)

theorem transfer_inv_action : transfer (D.action x g⁻¹) χ = χ ∘ D.action x g := by
  rw [map_inv]
  rfl

theorem reached_action :
    (D.sheets A).reached ⟨x,χ⟩ x = traceOrbit (D.action x) χ := by
  ext χ'
  constructor
  · rintro ⟨γ⟩
    let k : FundamentalGroup B x := .fromPath (.mk (γ.map (D.sheets A).continuous_proj))
    have he := D.endpoint_label γ
    refine ⟨k⁻¹,?_⟩
    change χ ∘ D.action x k⁻¹ = χ'
    rw [← D.transfer_inv_action,inv_inv]
    exact he.symm
  rintro ⟨k,rfl⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (k⁻¹).toPath
  change FundamentalGroup.fromPath (.mk γ) = k⁻¹ at hγ
  have hh := D.lift_endpoint χ γ
  rw [hγ,D.transfer_inv_action] at hh
  exact ⟨⟨_,(D.sheets A).covering.liftPath_zero ..,hh⟩⟩

variable [LocPathConnectedSpace B]

theorem mem_stabilizer :
    g ∈ D.stabilizer (⟨x,χ⟩ : (D.sheets A).Total) ↔ ∀ a, χ (D.action x g a) = χ a := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  let e := D.action x (.fromPath (.mk γ))
  rw [D.mem_stabilizer_path,D.lift_endpoint]
  constructor
  · intro he a
    have hh : transfer e χ = χ := eq_of_heq (Sheets.Total.mk.inj he).2
    exact (congrFun hh (e a)).symm.trans (congrArg χ (e.symm_apply_apply a))
  intro he
  refine congrArg (Sheets.Total.mk x) (funext fun a => ?_)
  exact (he (e.symm a)).symm.trans (congrArg χ (e.apply_symm_apply a))

theorem index_eq_orbit :
    (D.stabilizer (⟨x,χ⟩ : (D.sheets A).Total)).index = (traceOrbit (D.action x) χ).ncard := by
  rw [D.index_eq_card,D.reached_action]

end Family

end
end ZilberPink.Energy.Characters
