import ZilberPink.RiemannArithmeticNormal
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.YPBasis

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

open Trace ProfiniteGrp

def Presentations (P : Finset ℂ) (good : ∀ {n}, Model P n → Prop) : Prop :=
  ∀ {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] [ConnectedSpace Ω] {π : Ω → punctured P}
    (S : Sheets π), ∃ (n : ℕ) (F : S.CoordinatesOn n), good (Model.of F)

namespace Presentations
variable {good : ∀ {n}, Model P n → Prop} (h : Presentations P good) (z : punctured P)
include h

theorem realize (U : FiniteIndexNormalSubgroup (Loops z)) :
    ∃ (n : ℕ) (M : Model P n) (x : M.layer z), good M ∧ PathConnectedSpace M.Ω ∧
      ∀ a b : Loops z, M.permutes z a x = M.permutes z b x ↔
        QuotientGroup.mk' U.toSubgroup a = QuotientGroup.mk' U.toSubgroup b := by
  letI := pathConnected_punctured P
  let hb := hasBasis_of_isOpen (isOpen_punctured P)
  let ρ := QuotientGroup.mk' U.toSubgroup
  let D := NormalCover.sheets ρ hb
  letI : PathConnectedSpace D.Total := NormalCover.connected ρ hb (QuotientGroup.mk'_surjective _)
  obtain ⟨S⟩ := exists_sheets D.covering z (NormalCover.finite_fiber ρ hb)
  obtain ⟨n,F,hF⟩ := h S
  refine ⟨n,Model.of F,⟨NormalCover.origin ρ hb,rfl⟩,hF,show PathConnectedSpace D.Total from inferInstance,?_⟩
  exact fun a b => NormalCover.endpoint_eq ρ hb a b

theorem separates {a b : Completed z}
    (he : ∀ (n : ℕ) (M : Model P n), good M → ∀ x : M.layer z, M.turn z a x = M.turn z b x) : a = b := by
  apply Subtype.ext
  funext U
  let d := ProfiniteCompletion.diagram (GrpCat.of (Loops z))
  let π := (limitCone d).π.app U
  haveI : Finite (d.obj U) := inferInstanceAs (Finite (Loops z ⧸ U.toSubgroup))
  obtain ⟨n,M,x,hM,_,hf⟩ := h.realize z U
  have ht (t : Completed z) : ∃ w : Loops z, M.permutes z w x = M.turn z t x ∧ π.hom (eta _ w) = π.hom t := by
    have hu := (M.continuous_turn z x).continuousAt.eventually ((isOpen_discrete {M.turn z t x}).eventually_mem rfl)
    have hv := π.hom.continuous_toFun.continuousAt.eventually ((isOpen_discrete {π.hom t}).eventually_mem rfl)
    obtain ⟨_,⟨hc,hd⟩,⟨w,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta (Loops z) t) _ (hu.and hv)
    change M.turn z (eta _ w) x = M.turn z t x at hc
    rw [M.turn_eta] at hc
    exact ⟨w,hc,hd⟩
  obtain ⟨u,hu,hu'⟩ := ht a
  obtain ⟨v,hv,hv'⟩ := ht b
  change π.hom a = π.hom b
  rw [← hu',← hv']
  exact (hf u v).mp (hu.trans ((he n M hM x).trans hv.symm))

end Presentations

end
end ZilberPink.RiemannCover
