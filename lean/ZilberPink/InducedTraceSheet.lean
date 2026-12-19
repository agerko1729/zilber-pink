import ZilberPink.InducedTracePolynomial
import ZilberPink.AAICompletedSheet
import ZilberPink.ACGEmbedding

/-!
# The monodromy translates of a marked sheet generate the direct image
-/

namespace ZilberPink.Coordinates.DirectImage

open Arithmetic Tannakian Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r s : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

private theorem insertAt_delta (i : Fin q) (j : Fin (q*r)) (b : Fin r) :
    (insertAt (K := ℂ) i) j b = if j = Segre.index i b then 1 else 0 := by
  obtain ⟨a,c,rfl⟩ := all_index j
  rw [insertAt_apply]
  by_cases he : a = i <;> simp [he,Matrix.one_apply,Segre.index]

private theorem all_columns {A : Mat (q*r)} (h : ∀ i : Fin q, A * insertAt (r := r) (K := ℂ) i = 0) :
    A = 0 := by
  ext a b
  obtain ⟨i,j,rfl⟩ := all_index b
  have he := congrFun (congrFun (h i) a) j
  simpa [Matrix.mul_apply,insertAt_delta,mul_ite] using he

private theorem loop_of_path (W : Variation N s) {x y : Y} (γ : Path (N.point x) (N.point y)) (hy : y = x) :
    ∃ g, W.piMatrices (N.point x) g = (W.transportChange γ).l := by
  subst y
  exact ⟨FundamentalGroup.fromPath (.mk γ),rfl⟩

namespace Charts

variable (C : Charts h q) (V : Variation M r)

theorem mark_center (z : Y) (i : Fin q) : C.mark (C.center z i) = i := by
  let y := C.center z i
  have hy : f y = z := C.proj z i z
  have he := C.center_mark y
  rw [hy] at he
  exact C.injective z z he

variable [IrreducibleSpace X] (x : X)

theorem generates_complex :
    Generates ((C.push V).piMatrices (N.point (f x))) (insertAt (r := r) (K := ℂ) (C.mark x)) := by
  letI := M.pathConnected_points
  intro A hA
  apply all_columns
  intro i
  let y := C.center (f x) i
  let γ := PathConnectedSpace.somePath (M.point x) (M.point y)
  obtain ⟨g,hg⟩ := loop_of_path (C.push V) (h.onPath γ) (C.proj (f x) i (f x))
  have hu := hA g
  rw [hg,← C.transport V γ,show C.mark y = i from C.mark_center _ i,← Matrix.mul_assoc] at hu
  have hv := congrArg (fun B : Matrix (Fin (q*r)) (Fin r) ℂ => B * (V.transportChange γ).v) hu
  simpa only [Matrix.mul_assoc,(V.transportChange γ).lv,Matrix.mul_one,Matrix.zero_mul] using hv

theorem generates_dyadic :
    Generates ((C.push V).dyadicPi (f x)) (insertAt (r := r) (K := ℚ_[2]) (C.mark x)) := by
  obtain ⟨e⟩ := padic_complex_embedding 2
  intro A hA
  have he : A.map e = 0 := by
    refine C.generates_complex V x _ fun g => ?_
    have ht : (((C.push V).integerPiMatrices (f x) g).map (Int.castRingHom ℚ_[2])).map e =
        (C.push V).piMatrices (N.point (f x)) g := by
      rw [← Variation.integerPiMatrices_cast]
      ext i j
      exact map_intCast e _
    have hh := congrArg (fun B : Matrix (Fin (q*r)) (Fin r) ℚ_[2] => B.map e) (hA (Trace.eta _ g))
    simpa only [Variation.dyadicPi,Trace.dyadic_eta,Matrix.map_mul,ht,insertAt_map,Matrix.map_zero _ e.map_zero] using hh
  exact Matrix.ext fun i j => e.injective ((congrFun (congrFun he i) j).trans e.map_zero.symm)

end Charts
end
end ZilberPink.Coordinates.DirectImage
