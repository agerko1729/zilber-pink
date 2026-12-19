import ZilberPink.GOTransport
import ZilberPink.YPMonodromy

/-!
# Restriction of monodromy along a surjection on loop classes
-/

namespace ZilberPink

open Function Path.Homotopic.Quotient

namespace PathCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) {x z : X}

theorem map_change_point (γ : Path x z) (a : FundamentalGroup X x) :
    FundamentalGroup.map f z (FundamentalGroup.fundamentalGroupMulEquivOfPath γ a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous) (FundamentalGroup.map f x a) := by
  obtain ⟨δ,hδ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (mk δ) = a at hδ
  subst a
  change mk ((γ.symm.trans (δ.trans γ)).map f.continuous) =
    mk ((γ.map f.continuous).symm.trans ((δ.map f.continuous).trans (γ.map f.continuous)))
  rw [Path.map_trans,Path.map_trans,Path.map_symm]

theorem surjective_change_point (γ : Path x z) (h : Surjective (FundamentalGroup.map f x)) :
    Surjective (FundamentalGroup.map f z) := by
  intro a
  obtain ⟨b,rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map f.continuous)).surjective a
  obtain ⟨c,rfl⟩ := h b
  exact ⟨_,map_change_point f γ c⟩

end PathCover

namespace Coordinates.Variation

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (V : Variation M r) (hf : N.RegularInCharts M f)

theorem piMatrices_pullback (u : N.Points) :
    (V.pullback hf).piMatrices u = (V.piMatrices (hf.onPoints u)).comp (FundamentalGroup.map hf.onPoints u) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  subst a
  exact congrArg RationalChange.l (V.pullback_transportChange hf (x := N.value u) (z := N.value u) γ)

theorem pullback_monodromyGroup_of_surjective (x : T)
    (h : Surjective (FundamentalGroup.map hf.onPoints (N.point x))) :
    (V.pullback hf).monodromyGroup x = V.monodromyGroup (f x) := by
  refine le_antisymm (V.pullback_monodromyGroup_le hf x) ?_
  rintro _ ⟨γ,rfl⟩
  obtain ⟨a,ha⟩ := h (.fromPath (Path.Homotopic.Quotient.mk γ))
  obtain ⟨δ,hδ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = a at hδ
  subst a
  have he : Path.Homotopic.Quotient.mk (hf.onPath δ) = Path.Homotopic.Quotient.mk γ := ha
  exact ⟨δ,(V.pullback_transportChange hf δ).trans (V.transportChange_homotopic (Path.Homotopic.Quotient.eq.mp he))⟩

end Coordinates.Variation
end ZilberPink
