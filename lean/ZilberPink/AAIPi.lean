import ZilberPink.AAHOrder
import ZilberPink.AAGCurveBasepoint
import ZilberPink.AAIDyadic
import ZilberPink.MLCoefficients

/-!
# Dyadic transport on the profinite completion of the fundamental group

This is the completion of the topological fundamental group.
The statements do not identify it with an étale group.
-/

namespace ZilberPink.Coordinates

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

namespace ProjectiveModel

abbrev Loops (M : ProjectiveModel X m) (z : X) := FundamentalGroup M.Points (M.point z)

noncomputable abbrev LoopCompletion (M : ProjectiveModel X m) (z : X) := Trace.Completion (M.Loops z)

namespace RegularInCharts

noncomputable abbrev loops (h : M.RegularInCharts N f) (z : X) : M.Loops z →* N.Loops (f z) :=
  FundamentalGroup.map h.onPoints (M.point z)

noncomputable abbrev completed (h : M.RegularInCharts N f) (z : X) :=
  Trace.completedMap (h.loops z)

end RegularInCharts
end ProjectiveModel

namespace Variation

variable (V : Variation M r) (z : X)

noncomputable abbrev dyadicPi := Trace.dyadic (V.integerPiMatrices z)

theorem integerPiMatrices_range (R : V.monodromyGroup z → Arithmetic.Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) : range (V.integerPiMatrices z) = range R := by
  have hi : Injective (fun A : Arithmetic.Square ℤ r => A.map (Int.castRingHom ℂ)) :=
    fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  have he (γ : Path (M.point z) (M.point z)) :
      V.integerPiMatrices z (.fromPath (Path.Homotopic.Quotient.mk γ)) =
        R ⟨V.transportChange γ,γ,rfl⟩ := by
    apply hi
    dsimp only
    rw [hR,integerPiMatrices_cast]
    rfl
  apply Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact ⟨⟨_,γ,rfl⟩, (he γ).symm⟩
  rintro _ ⟨⟨_,γ,rfl⟩,rfl⟩
  exact ⟨.fromPath (Path.Homotopic.Quotient.mk γ),he γ⟩

theorem integerPi_cast_range (K : Type*) [CommRing K] (R : V.monodromyGroup z → Arithmetic.Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) :
    range (fun g => (V.integerPiMatrices z g).map (Int.castRingHom K)) =
      range (fun j => (R j).map (Int.castRingHom K)) := by
  let F := fun A : Arithmetic.Square ℤ r => A.map (Int.castRingHom K)
  change range (F ∘ V.integerPiMatrices z) = range (F ∘ R)
  rw [range_comp, range_comp, V.integerPiMatrices_range z R hR]

theorem dyadicPi_separates [IrreducibleSpace X] (hs : M.Smooth) : Arithmetic.TraceSeparates (V.dyadicPi z) := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  apply Trace.dyadic_separates
  exact (V.integral_monodromy_trace_field hs z ℚ_[2] R hR).of_span_eq
    (congrArg (Submodule.span ℚ_[2]) (V.integerPi_cast_range z ℚ_[2] R hR))

variable (W : Variation N r) (h : M.RegularInCharts N f)

theorem integerPiMatrices_pullback (z : X) :
    (W.pullback h).integerPiMatrices z = (W.integerPiMatrices (f z)).comp (h.loops z) := by
  apply MonoidHom.ext
  intro a
  have he : ((W.pullback h).integerPiMatrices z a).map (Int.castRingHom ℂ) =
      (W.integerPiMatrices (f z) (h.loops z a)).map (Int.castRingHom ℂ) := by
    rw [integerPiMatrices_cast,integerPiMatrices_cast,W.piMatrices_pullback h]
    rfl
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)

theorem dyadicPi_pullback (z : X) :
    (W.pullback h).dyadicPi z = (W.dyadicPi (f z)).comp (h.completed z) := by
  unfold dyadicPi
  rw [integerPiMatrices_pullback,Trace.dyadic_comp]

end Variation
end ZilberPink.Coordinates
