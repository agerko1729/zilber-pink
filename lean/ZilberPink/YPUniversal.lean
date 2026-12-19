import ZilberPink.YPLift
import ZilberPink.YPCovering
import Mathlib.Topology.Homotopy.Lifting

/-!
# The based path cover is simply connected

Transport along a path class appends that class.
At the distinguished point transport around a based
loop agrees with the deck map indexed by that loop.
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {z y : X}
    (h : IsCoveringMap (Total.proj (z := z)))

theorem monodromy (p : Total z) (γ : Path.Homotopic.Quotient p.proj y) :
    (h.monodromy γ ⟨p,rfl⟩).val = Total.mk y (p.path.trans γ) := by
  obtain ⟨δ,rfl⟩ := mk_surjective γ
  exact congrArg Subtype.val (h.monodromy_map (mk (lift p δ)))

theorem monodromy_deck (g : FundamentalGroup X z) :
    (h.monodromy g.toPath ⟨point z,rfl⟩).val = deck g (point z) := by
  refine (monodromy h (point z) g.toPath).trans ?_
  change Total.mk z ((refl z).trans g.toPath) = Total.mk z (g.toPath.trans (refl z))
  rw [refl_trans,trans_refl]

theorem path_eq (p q : Total z) (γ : Path.Homotopic.Quotient p q) :
    γ.map ⟨Total.proj,h.continuous⟩ = p.path.symm.trans q.path := by
  have he := congrArg Subtype.val (h.monodromy_map γ)
  rw [monodromy] at he
  have hk : p.path.trans (γ.map ⟨Total.proj,h.continuous⟩) = q.path := by
    change Total.mk q.proj _ = Total.mk q.proj q.path at he
    simpa only [Total.mk.injEq,true_and,heq_eq_eq] using he
  rw [← hk,← trans_assoc,symm_trans,refl_trans]

theorem simplyConnected (hb : HasBasis X) (x : X) : SimplyConnectedSpace (Total x) := by
  let hc := isCoveringMap hb x
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance,fun p q => ⟨fun γ δ => ?_⟩⟩
  exact hc.injective_path_homotopic_map p q ((path_eq hc p q γ).trans (path_eq hc p q δ).symm)

end ZilberPink.PathCover
