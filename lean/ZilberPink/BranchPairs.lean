import ZilberPink.BranchSupports
import ZilberPink.SPProjection
import ZilberPink.MTPullback

/-! # Agreement with a graph is locally constant on the relation of equal values -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable [IrreducibleSpace X] [IrreducibleSpace Y] (P : BranchMap M Γ D p) (S : BranchMap N Γ D p)

theorem near_supports_iff (hs : M.Smooth) (ht : N.Smooth) {t : M.Product N}
    (hc : P.val t.fst = S.val t.snd) (hg : P.HasGraph t.fst) :
    (M.segre N).Near t (fun u => P.val u.fst = S.val u.snd →
      (P.Supports S u.fst u.snd ↔ P.Supports S t.fst t.snd)) := by
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val t.fst)
  obtain ⟨q,ψ,hq,hψ,he⟩ := hg L L.mem
  have hnear := P.near (L.isOpen.mem_nhds L.mem)
  have hcoords := (P.germ L L.mem).continuousAt.eventually
    (hq.eventually_analyticAt.and (hq.continuousAt.eventually hψ.eventually_analyticAt))
  have h₁ := (M.regular_fst N).preimage_near (y := t) (hnear.and
    (he.near.and ((M.eventually_point_iff _ _).mp hcoords)))
  have hL := S.germ L (show S.val t.snd ∈ L.region by rw [← hc]; exact L.mem)
  have hcoord : P.coord L t.fst = S.coord L t.snd := congrArg L.coord hc
  obtain ⟨B⟩ := ht.2.exists_local_plot t.snd
  have h₂ := (M.regular_snd N).preimage_near (y := t)
    (B.near_germ_eq_iff hL (hL.comp (hcoord ▸ hψ.comp hq)))
  obtain ⟨A⟩ := hs.2.exists_local_plot t.fst
  refine (h₁.and h₂).mono fun u hu hc' => ?_
  obtain ⟨C⟩ := hs.2.exists_local_plot u.fst
  exact (P.supports_iff S C hc' L hu.1.1 hu.1.2.2.1 hu.1.2.2.2 hu.1.2.1).trans
    (hu.2.trans (P.supports_iff S A hc L L.mem hq hψ he).symm)

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
