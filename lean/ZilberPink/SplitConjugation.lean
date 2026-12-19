import ZilberPink.SplitFiniteAction
import ZilberPink.AOStabilizer

/-!
# Conjugation on the original kernel of a split sequence

The action is transferred by the actual inclusion.
Compactness gives continuity on profinite groups.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function Topology Arithmetic
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)

def kernelEquiv : N ≃* p.ker := by
  let f := i.codRestrict p.ker (fun a => D.trivial a)
  refine MulEquiv.ofBijective f ⟨fun a b h => D.faithful (congrArg Subtype.val h),fun a => ?_⟩
  obtain ⟨n,hn⟩ := D.exact_range.ge a.property
  exact ⟨n,Subtype.ext hn⟩

theorem kernelEquiv_val (n : N) : (D.kernelEquiv n).val = i n := rfl

def conjugation : E →* MulAut N where
  toFun g := D.kernelEquiv.trans ((conj p.ker g).trans D.kernelEquiv.symm)
  map_one' := by
    ext n
    change D.kernelEquiv.symm (conj p.ker 1 (D.kernelEquiv n)) = n
    rw [map_one]
    exact D.kernelEquiv.symm_apply_apply n
  map_mul' g h := by
    ext n
    change D.kernelEquiv.symm (conj p.ker (g*h) (D.kernelEquiv n)) =
      D.kernelEquiv.symm (conj p.ker g (D.kernelEquiv (D.kernelEquiv.symm (conj p.ker h (D.kernelEquiv n)))))
    rw [map_mul,D.kernelEquiv.apply_symm_apply]
    rfl

theorem conjugation_val (g : E) (n : N) : i (D.conjugation g n) = g * i n * g⁻¹ := by
  change (D.kernelEquiv (D.kernelEquiv.symm (conj p.ker g (D.kernelEquiv n)))).val = _
  rw [D.kernelEquiv.apply_symm_apply]
  rfl

theorem traceOrbit_kernel {K : Type} (χ : N → K) :
    (traceOrbit (conj p.ker) (χ ∘ D.kernelEquiv.symm)).Finite ↔
      (traceOrbit D.conjugation χ).Finite := by
  let f := fun a : p.ker → K => a ∘ D.kernelEquiv
  have hi : Injective f := by
    intro a b he
    funext x
    obtain ⟨n,rfl⟩ := D.kernelEquiv.surjective x
    exact congrFun he n
  have he : f '' traceOrbit (conj p.ker) (χ ∘ D.kernelEquiv.symm) = traceOrbit D.conjugation χ := by
    unfold traceOrbit
    rw [← range_comp]
    rfl
  rw [← he]
  exact ⟨fun h => h.image _,fun h => h.of_finite_image hi.injOn⟩

variable [TopologicalSpace N] [CompactSpace N] [TopologicalSpace E] [T2Space E]

theorem continuous_inverse (hi : Continuous i) : Continuous D.kernelEquiv.symm := by
  have he := (hi.isClosedEmbedding D.faithful).isEmbedding.isInducing
  apply he.continuous_iff.mpr
  rw [show i ∘ D.kernelEquiv.symm = Subtype.val from
    funext fun t => congrArg Subtype.val (D.kernelEquiv.apply_symm_apply t)]
  exact continuous_subtype_val

theorem continuous_action [IsTopologicalGroup E] (hi : Continuous i) :
    Continuous (fun x : E × N => D.conjugation x.1 x.2) := by
  apply (hi.isClosedEmbedding D.faithful).isEmbedding.isInducing.continuous_iff.mpr
  rw [show i ∘ (fun x : E × N => D.conjugation x.1 x.2) =
    (fun x : E × N => x.1 * i x.2 * x.1⁻¹) from funext fun x => D.conjugation_val x.1 x.2]
  exact (continuous_fst.mul (hi.comp continuous_snd)).mul continuous_fst.inv

end
end ZilberPink.Trace.SplitExact
