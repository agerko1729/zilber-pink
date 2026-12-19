import ZilberPink.ACEMonomial
import ZilberPink.ACEAction

/-!
# Mapping short evaluation rows to short tensor operators
-/

namespace ZilberPink.Coordinates.Tensor

open Set DyadicOrbit.MatrixRows

variable {r m k d H : ℕ} {G : Set (Mat r)}

theorem shortAction_of_boundedRows (h : BoundedRows G d H) (hd : m*k ≤ d) :
    HasShortAction G m k H := by
  classical
  let q := Poly.width r d
  let W := Word r m k
  have hπ (s t : W) : ∃ f : (Fin q → ℂ) →ₗ[ℂ] ℂ,
      (∀ T, f (evaluation d T) = rho m k T s t) ∧
      (∀ x : Fin q → ℤ, (∀ j, (x j).natAbs ≤ H) →
        ∃ v : ℤ, ‖(v:ℂ)‖ ≤ H ∧ (v:ℂ) = f (fun j => (x j:ℂ))) := by
    rcases rho_evaluation hd s t with hz | ⟨j,hj⟩
    · exact ⟨0,fun T => (hz T).symm,fun _ _ => ⟨0,by simp,by simp⟩⟩
    refine ⟨LinearMap.proj j,fun T => (hj T).symm,fun x hx => ⟨x j,?_,rfl⟩⟩
    have ht : ((x j).natAbs:ℝ) ≤ H := Nat.cast_le.mpr (hx j)
    simpa only [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs] using ht
  choose f he hf using hπ
  let F : (Fin q → ℂ) →ₗ[ℂ] Matrix W W ℂ := LinearMap.pi fun s => LinearMap.pi (f s)
  have hr : F ∘ evaluation d = rho m k := funext fun T => funext fun s => funext fun t => he s t T
  obtain ⟨U,hU,hu⟩ := h
  choose A hA ha using fun i s t => hf s t (U i) (hU i)
  let P : Fin q → Matrix W W ℤ := A
  let v := fun i j => (U i j:ℂ)
  have hp : (fun i => (P i).map (Int.castRingHom ℂ)) = F ∘ v :=
    funext fun i => funext fun s => funext fun t => ha i s t
  refine ⟨Fin q,P,hA,?_⟩
  rw [hp,range_comp,← Submodule.map_span,show Submodule.span ℂ (range v) = _ from hu,
    Submodule.map_span,← image_comp,hr]

end ZilberPink.Coordinates.Tensor
