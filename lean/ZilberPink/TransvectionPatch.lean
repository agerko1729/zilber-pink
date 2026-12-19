import ZilberPink.InertiaPacket
import ZilberPink.ZEClass

/-!
# A meridian contained in one marking patch has trivial monodromy
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Filter RiemannCover RiemannCover.Inertia Energy.Hermitian
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ} (V : Variation (model P) r)

theorem meridian_one_of_patch {p : ℂ} {i : Space P}
    (h : ∀ᶠ z in 𝓝 p, ∀ hz : z ∉ P, of z hz ∈ V.patch i)
    {a : (model P).Loops x} (ha : Meridian (some p) (planeLoops x a)) :
    V.piMatrices ((model P).point x) a = 1 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨q,_,_,_,_,h₀⟩ := ha.exists_end
  obtain ⟨R,hR,hr⟩ := h₀ δ hδ
  obtain ⟨y,η,γ,hγ,hη⟩ := PathCover.peripheralLoop_iff.mp hR
  let e := classicalLine P
  let u := γ.map e.continuous
  have hu : ∀ t, (model P).value (u t) ∈ V.patch i := by
    intro t
    change of (γ t).val (γ t).property ∈ V.patch i
    refine hd ?_ (γ t).property
    rw [Metric.mem_ball,dist_eq_norm,hγ]
    exact (hr t.val).2
  have hi : (model P).value (e y) ∈ V.patch i := by simpa only [Path.source] using hu 0
  have he : V.transportChange u = 1 := by
    rw [V.transportChange_in u hu hi hi,← V.transportChange_in (.refl (e y)) (fun _ => hi) hi hi]
    exact RationalChange.eq_of_left_eq (V.transportChange_refl_l (e y))
  change planeLoops x a = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hη
  rw [← planeLoops_matrix x V,hη,V.loopMatrices_path,Path.map_trans,Path.map_trans,← Path.map_symm,
    V.transportChange_trans_mul,V.transportChange_trans_mul,he,V.transportChange_symm,one_mul,inv_mul_cancel]
  rfl

end
end ZilberPink.Coordinates.AffineLine
