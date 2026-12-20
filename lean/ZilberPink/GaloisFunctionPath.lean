import ZilberPink.GaloisFunctionAction
import ZilberPink.CoverFiberInjection

/-! Loops with equal images through a covering can be represented by paths with equal images pointwise. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q R : Finset ℂ} {F : PlaneFunction P R} {G : PlaneFunction Q R}
  {x : punctured P} {y : punctured Q} {z : punctured R}
  (hf : F.map x = z) (hg : G.map y = z) (h : IsCoveringMap G.map)

include h in
theorem exists_paths {a : Loops x} {b : Loops y} (he : F.loopsTo hf a = G.loopsTo hg b) :
    ∃ (γ : Path x x) (δ : Path y y), FundamentalGroup.fromPath (.mk γ) = a ∧
      FundamentalGroup.fromPath (.mk δ) = b ∧ ∀ t, F.map (γ t) = G.map (δ t) := by
  cases hg
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk γ) = a at hγ
  let η := (γ.map F.map.continuous).cast hf.symm hf.symm
  have hu : FundamentalGroup.fromPath (.mk η) = G.loops y b := by
    rw [loopsTo_rfl,←hγ,loopsTo,FundamentalGroup.mapOfEq_apply] at he
    exact he
  let L := h.liftPath η.toContinuousMap y η.source
  have hk : L 1 = y := by
    have hm := h.monodromy_map b.toPath
    change h.monodromy (G.loops y b).toPath ⟨y,rfl⟩ = ⟨y,rfl⟩ at hm
    rw [←hu] at hm
    exact congrArg Subtype.val hm
  let δ : Path y y := ⟨L,h.liftPath_zero ..,hk⟩
  have he' : δ.map G.map.continuous = η :=
    Path.ext (h.liftPath_lifts η.toContinuousMap y η.source)
  refine ⟨γ,δ,hγ,?_,fun t => congrArg (fun α : Path _ _ => α t) he'.symm⟩
  apply loops_injective_cover h y
  exact (congrArg Path.Homotopic.Quotient.mk he').trans hu

end PlaneFunction

end
end ZilberPink.RiemannCover
