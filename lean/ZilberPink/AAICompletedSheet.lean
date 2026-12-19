import ZilberPink.AAITransport
import ZilberPink.AAIPi

/-!
# The marked sheet in the dyadic local system
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

variable (C : Charts h q) (V : Variation M r)

variable (x : X)

theorem integral_mark (g : M.Loops x) :
    insertAt (r := r) (K := ℤ) (C.mark x) * V.integerPiMatrices x g =
      (C.push V).integerPiMatrices (f x) (h.loops x g) * insertAt (r := r) (K := ℤ) (C.mark x) := by
  let A := insertAt (r := r) (K := ℤ) (C.mark x)
  have he : (A * V.integerPiMatrices x g).map (Int.castRingHom ℂ) =
      ((C.push V).integerPiMatrices (f x) (h.loops x g) * A).map (Int.castRingHom ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, Variation.integerPiMatrices_cast, Variation.integerPiMatrices_cast]
    unfold A
    rw [insertAt_map]
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact C.transport V γ
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)

theorem dyadic_mark (g : M.LoopCompletion x) :
    insertAt (r := r) (K := ℚ_[2]) (C.mark x) * V.dyadicPi x g =
      (C.push V).dyadicPi (f x) (h.completed x g) * insertAt (r := r) (K := ℚ_[2]) (C.mark x) := by
  let A := insertAt (r := r) (K := ℚ_[2]) (C.mark x)
  have hc : Continuous (fun u : M.LoopCompletion x => A * V.dyadicPi x u) :=
    continuous_const.matrix_mul (Trace.dyadic_continuous _)
  have hd : Continuous (fun u : M.LoopCompletion x => (C.push V).dyadicPi (f x) (h.completed x u) * A) :=
    ((Trace.dyadic_continuous _).comp (Trace.completedMap_continuous _)).matrix_mul continuous_const
  refine Trace.completed_ext hc hd ?_ g
  intro u
  have he := congrArg (fun B : Matrix (Fin (q*r)) (Fin r) ℤ => B.map (Int.castRingHom ℚ_[2])) (C.integral_mark V x u)
  simp only [Matrix.map_mul, insertAt_map] at he
  simpa only [Variation.dyadicPi, ProjectiveModel.RegularInCharts.completed,
    Trace.completedMap_eta, Trace.dyadic_eta] using he

end ZilberPink.Coordinates.DirectImage.Charts
