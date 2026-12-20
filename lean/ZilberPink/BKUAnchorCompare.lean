import ZilberPink.BKUAnchorKernel
import ZilberPink.BKUAnchorIncrement
import ZilberPink.BKUAnchorGeneral
import ZilberPink.BKUAnchorTransition
import ZilberPink.SPArithmetic
import ZilberPink.BKUFieldDescent

/-!
# From a comparison of marked tori to relative orbit dimensions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics) (y x : B.X)

theorem point_gain_le_of_graph
    (h : let W := V.endomorphisms.endomorphisms
      let a : (B.product B).X := ⟨y,x⟩
      let hc := B.M.stableOverAlgebraics_segre B.M hb hb
      (B.product B).M.Near a (fun q => (∃ σ, hc.act σ a = q) →
        q.fst ∈ W.patch y → q.snd ∈ W.patch x → W.AnchorGraph y q.fst x q.snd (V.gradingVector y))) :
    V.data.a (hb.envelope (ZilberPink.point y)) - V.pointOrbitRank y ≤
      V.data.a (hb.envelope (ZilberPink.point x)) - V.pointOrbitRank x := by
  let C := B.product B
  let a : C.X := ⟨y,x⟩
  let hc : C.M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  let E := hc.envelope (ZilberPink.point a)
  let f : C.M.RegularInCharts B.M (fun t : C.X => t.fst) := B.M.regular_fst B.M
  let g : C.M.RegularInCharts B.M (fun t : C.X => t.snd) := B.M.regular_snd B.M
  let U := V.pullback f
  let T := V.pullback g
  have hw : U.weight = T.weight := rfl
  let J := U.directSum T hw
  have hh : U.data.a E - U.pointOrbitRank a ≤ T.data.a E - T.pointOrbitRank a := by
    apply U.increment_le_of_near_kernel T hw (hc.le_envelope _ (mem_singleton a))
    refine h.near.mono ?_
    intro q hn hq hi X hX h₀
    obtain ⟨σ,ht,hσ,hL⟩ := J.exists_chartLie_le_conjugate (B:=C) hc a hq hi hn
    obtain ⟨R,e,hr,hu,hg⟩ := hσ ⟨σ,rfl⟩ ht.1 ht.2
    exact U.anchor_kernel (B:=C) T hw ht hr hu hg (hL hX) h₀
  have h₁ (σ) (t : C.X) : (hc.act σ t).fst = hb.act σ t.fst :=
    congrArg (fun t : C.X => t.fst) (B.M.act_segre B.M hb hb σ t)
  have h₂ (σ) (t : C.X) : (hc.act σ t).snd = hb.act σ t.snd :=
    congrArg (fun t : C.X => t.snd) (B.M.act_segre B.M hb hb σ t)
  have hl := V.point_envelope_pullback hb hc f h₁ a
  have hr := V.point_envelope_pullback hb hc g h₂ a
  change (V.pullback f).data.a _ - (V.pullback f).pointOrbitRank _ ≤
    (V.pullback g).data.a _ - (V.pullback g).pointOrbitRank _ at hh
  unfold E at hh
  rw [hl,hr,V.pullback_pointOrbitRank,V.pullback_pointOrbitRank] at hh
  exact hh
end Variation

end
end ZilberPink.Coordinates
