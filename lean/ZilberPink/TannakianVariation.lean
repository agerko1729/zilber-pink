import ZilberPink.TannakianOrbit
import ZilberPink.TannakianTransport
import ZilberPink.TannakianTensor
import ZilberPink.MOMatrixGroup

/-!
# Arithmetic trace criteria using ordinary complex monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Arithmetic Tannakian
noncomputable section

variable {X B : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) {x : X}

theorem piMatrices_mem_algebraicMonodromy (g : M.Loops x) :
    V.piMatrices (M.point x) g ∈ V.algebraicMonodromy x := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact mem_matrixClosure (V.monodromyGroup x) (show V.transportChange γ ∈ V.monodromyGroup x from ⟨γ,rfl⟩)

theorem character_mem_of_regular {F : Mat r → Mat s}
    (hF : ∀ i j, GroupRegular (V.algebraicMonodromy x) (fun A => F A i j))
    (he : ∀ g, W.piMatrices (M.point x) g = F (V.piMatrices (M.point x) g)) :
    matrixTrace (W.piMatrices (M.point x)) ∈ coefficients (V.piMatrices (M.point x)) :=
  Tannakian.character_mem_of_regular _ _ (fun _ => (V.rational_algebraicMonodromy x).mem_of_affine)
    V.piMatrices_mem_algebraicMonodromy hF he

variable [IrreducibleSpace X] (hs : M.Smooth) {α : B → MulAut (M.LoopCompletion x)}

include hs in
theorem finite_dyadic_iff_fg :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔
    (Submodule.span ℚ_[2] (traceOrbit α (matrixTrace (V.dyadicPi x)))).FG :=
  finite_traceOrbit_iff_fg _ _ (V.dyadicPi_separates x hs)

variable (ho : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite)

include hs ho

theorem finite_dyadic_of_character
    (hf : matrixTrace (W.piMatrices (M.point x)) ∈ coefficients (V.piMatrices (M.point x))) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite :=
  finite_traceOrbit_of_coefficients α _ _ (V.dyadicPi_separates x hs) (W.dyadicPi_separates x hs) ho
    (V.dyadic_character_mem x W hf)

theorem finite_dyadic_of_regular {F : Mat r → Mat s}
    (hF : ∀ i j, GroupRegular (V.algebraicMonodromy x) (fun A => F A i j))
    (he : ∀ g, W.piMatrices (M.point x) g = F (V.piMatrices (M.point x) g)) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite :=
  V.finite_dyadic_of_character W hs ho (V.character_mem_of_regular W hF he)

theorem finite_dyadic_of_tensor
    (h : TensorSubquotient (V.piMatrices (M.point x)) (W.piMatrices (M.point x))) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite :=
  V.finite_dyadic_of_character W hs ho h.character_mem

end
end ZilberPink.Coordinates.Variation
