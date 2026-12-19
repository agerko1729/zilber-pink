import ZilberPink.PowerTraceVariation
import ZilberPink.TannakianTensor

/-!
# Ordinary monodromy criteria tested on a subgroup of finite index
-/

namespace ZilberPink.Tannakian

open Coordinates

variable {G : Type} [Group G] {r s : ℕ}

def VirtuallyTensorSubquotient (ρ : G →* Mat r) (τ : G →* Mat s) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ TensorSubquotient (ρ.comp H.subtype) (τ.comp H.subtype)

end ZilberPink.Tannakian

namespace ZilberPink.Coordinates.Variation

open Arithmetic Tannakian
noncomputable section

variable {X B I : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {d : I → ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (W : Variation M s) (hs : M.Smooth)
    {x : X} {α : B → MulAut (M.LoopCompletion x)} (ha : ∀ b, Continuous (α b))

include hs ha

theorem finite_dyadic_of_joint_restriction (U : ∀ i, Variation M (d i))
    (hv : ∀ i, (traceOrbit α (matrixTrace ((U i).dyadicPi x))).Finite)
    (H : Subgroup (M.Loops x)) (hi : H.FiniteIndex)
    (hf : matrixTrace ((W.piMatrices (M.point x)).comp H.subtype) ∈
      joint (fun i => ((U i).piMatrices (M.point x)).comp H.subtype)) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite := by
  have hm (g : M.Loops x) : g^H.index.factorial ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero g (fun _ hm hn => Nat.dvd_factorial hm hn)
  exact finite_dyadic_of_joint_power U W hs ha (Nat.factorial_pos H.index) hv
    (powerTrace_mem_of_restriction _ _ H hm hf)

variable (hv : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite)

include hv

theorem finite_dyadic_of_restriction (H : Subgroup (M.Loops x)) (hi : H.FiniteIndex)
    (hf : matrixTrace ((W.piMatrices (M.point x)).comp H.subtype) ∈
      coefficients ((V.piMatrices (M.point x)).comp H.subtype)) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite :=
  W.finite_dyadic_of_joint_restriction hs ha (fun _ : Unit => V) (fun _ => hv) H hi
    (coefficients_le_joint _ () hf)

theorem finite_dyadic_of_virtual_tensor
    (h : VirtuallyTensorSubquotient (V.piMatrices (M.point x)) (W.piMatrices (M.point x))) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite := by
  obtain ⟨H,hi,ht⟩ := h
  exact V.finite_dyadic_of_restriction W hs ha hv H hi ht.character_mem

theorem finite_dyadic_of_regular_restriction (H : Subgroup (M.Loops x)) (hi : H.FiniteIndex)
    {D : Set (Mat r)} (hd : ∀ A ∈ MatrixWords.affine D, A.det ≠ 0 → A ∈ D)
    (hV : ∀ g ∈ H, V.piMatrices (M.point x) g ∈ D) {F : Mat r → Mat s}
    (hF : ∀ i j, GroupRegular D (fun A => F A i j))
    (he : ∀ g ∈ H, W.piMatrices (M.point x) g = F (V.piMatrices (M.point x) g)) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite :=
  V.finite_dyadic_of_restriction W hs ha hv H hi (Tannakian.character_mem_of_regular _ _ hd
    (fun g : H => hV g g.property) hF (fun g : H => he g g.property))

end
end ZilberPink.Coordinates.Variation
