import ZilberPink.CharacterPull

/-!
# The stabilizer on a pullback is the preimage of the original stabilizer
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Path.Homotopic.Quotient
namespace Family
variable {B C A : Type} [TopologicalSpace B] [TopologicalSpace C]
    {q : ℕ} (D : Family B q) (f : C(C,B))

theorem forward_inj {u v : ((D.pull f).sheets A).Total} (h : u.proj = v.proj)
    (h' : D.forward f u = D.forward f v) : u = v := by
  obtain ⟨x,k⟩ := u
  obtain ⟨y,l⟩ := v
  change x = y at h
  subst y
  have hk : k = l := eq_of_heq (Sheets.Total.mk.inj h').2
  rw [hk]

variable [LocPathConnectedSpace B]

theorem mem_stabilizer_path (a : (D.sheets A).Total) (γ : Path a.proj a.proj) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ D.stabilizer a ↔
      (D.sheets A).covering.liftPath γ.toContinuousMap a γ.source 1 = a := by
  let x : (Sheets.Total.proj : (D.system a).Total → B) ⁻¹' {a.proj} := ⟨D.start a,rfl⟩
  have hh := monodromy_natural (D.system a).covering (D.sheets A).covering
    (D.continuous_include a) (fun _ => rfl) (Path.Homotopic.Quotient.mk γ) x
  change (D.system a).covering.monodromy (Path.Homotopic.Quotient.mk γ) x = x ↔
    ((D.sheets A).covering.monodromy (Path.Homotopic.Quotient.mk γ) ⟨D.includeSystem a x.val,rfl⟩).val = D.includeSystem a x.val
  rw [← hh,(D.injective_include a).eq_iff,Subtype.val_inj]

variable [LocPathConnectedSpace C]

theorem stabilizer_pull (a : ((D.pull f).sheets A).Total) :
    (D.pull f).stabilizer a = (D.stabilizer (D.forward f a)).comap (FundamentalGroup.map f a.proj) := by
  ext g
  obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  let u := D.forward f a
  let δ : Path u.proj u.proj := γ.map f.continuous
  change _ ↔ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈ D.stabilizer u
  rw [mem_stabilizer_path,mem_stabilizer_path]
  let H := ((D.pull f).sheets A).covering
  let F := H.liftPath γ.toContinuousMap a γ.source
  let G : C(unitInterval,(D.sheets A).Total) := ⟨D.forward f ∘ F,(D.continuous_forward f).comp F.continuous⟩
  have hp (t) : (F t).proj = γ t := congrFun (H.liftPath_lifts γ.toContinuousMap a γ.source) t
  have he : G = (D.sheets A).covering.liftPath δ.toContinuousMap u δ.source := by
    apply ((D.sheets A).covering.eq_liftPath_iff' _).mpr
    exact ⟨funext fun t => congrArg f (hp t),congrArg (D.forward f) (H.liftPath_zero ..)⟩
  rw [← he]
  exact ⟨fun h => congrArg (D.forward f) h,D.forward_inj f ((hp 1).trans γ.target)⟩

end Family

end
end ZilberPink.Energy.Characters
