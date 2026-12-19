import ZilberPink.YPUniversal
import ZilberPink.YGCovering

/-!
# Mapping based path classes to a specified covering

Transport a fixed lift of the basepoint along the
path class. Short path extensions stay in one
local inverse chart, giving continuity.
-/

namespace ZilberPink.PathCover

open Set Function Energy

variable {Ω : Type*} [TopologicalSpace Ω] {U : Set ℂ} {π : Ω → U}
  (hc : IsCoveringMap π) {w : U} (u : π ⁻¹' {w})

noncomputable def transport (p : Total w) : Ω := (hc.monodromy p.path u).val

@[simp] theorem transport_proj (p : Total w) : π (transport hc u p) = p.proj :=
  (hc.monodromy p.path u).property

@[simp] theorem transport_point : transport hc u (point w) = u.val :=
  congrArg Subtype.val (congrFun hc.monodromy_refl u)

@[simp] theorem transport_deck_point (g : FundamentalGroup U w) :
    transport hc u (deck g (point w)) = (hc.monodromy g.toPath u).val := by
  change (hc.monodromy (g.toPath.trans (.refl w)) u).val = _
  rw [Path.Homotopic.Quotient.trans_refl]

theorem continuous_transport (ho : IsOpen U) : Continuous (transport hc u) := by
  refine continuous_def.mpr fun S hS p hp => ?_
  obtain ⟨T,hT⟩ := exists_planeChart ho hc (transport hc u p)
  have hd : p.proj.val ∈ T.domain := by rw [← transport_proj hc u p]; exact T.project hT
  have he : T.lift p.proj.val = transport hc u p := by rw [← transport_proj hc u p]; exact T.recover hT
  let V := (Subtype.val : U → ℂ) ⁻¹' (T.domain ∩ T.lift ⁻¹' S)
  have hV : IsOpen V := (T.open_domain.inter (hS.preimage T.cont)).preimage continuous_subtype_val
  refine ⟨V,hV,⟨hd,by change T.lift p.proj.val ∈ S; rwa [he]⟩,fun y γ hγ => ?_⟩
  let q := hc.monodromy p.path u
  let F : C(unitInterval,Ω) := ⟨fun t => T.lift (γ t).val,T.cont.comp (continuous_subtype_val.comp γ.continuous)⟩
  have hF : π ∘ F = γ := funext fun t => Subtype.ext (T.proj _ (hγ ⟨t,rfl⟩).1)
  have h₀ : F 0 = q.val := by change T.lift (γ 0).val = transport hc u p; rw [γ.source,he]
  have hl : F = hc.liftPath γ q.val (γ.source.trans q.property.symm) :=
    (hc.eq_liftPath_iff' _).mpr ⟨hF,h₀⟩
  change (hc.monodromy (p.path.trans (.mk γ)) u).val ∈ S
  rw [hc.monodromy_trans_apply]
  change hc.liftPath γ q.val (γ.source.trans q.property.symm) 1 ∈ S
  rw [← hl]
  exact (hγ ⟨1,rfl⟩).2

end ZilberPink.PathCover
