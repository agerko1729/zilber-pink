import ZilberPink.SplitCharactersAction
import ZilberPink.SplitCharactersSamples

/-!
# A finite integral coefficient lattice

Simultaneous interpolation of all conjugate representations
gives an injective evaluation map into a finite free abelian group.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function Arithmetic
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)
    {r : ℕ} (σ : N →* Square ℤ r) (V : N →* Square ℂ r)
    (he : ∀ n, (σ n).map (Int.castRingHom ℂ) = V n)

include he in
private theorem coefficient_interp {k : ℕ} (v : Fin k → N) (a : Fin k → ℂ) (n : N)
    (ha : ∀ g, ∑ j, a j • V (D.conjugation g (v j)) = V (D.conjugation g n))
    {f : N → Fin r → ℤ} (hf : f ∈ D.coefficientModule σ) (t : Fin r) :
    (f n t : ℂ) = ∑ j, a j * (f (v j) t : ℂ) := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨g,u⟩,rfl⟩ := hx
    let b := (s (p g))⁻¹
    let w := (Int.castRingHom ℂ) ∘ (σ (D.shift g 1)).mulVec u
    have hw (y : N) : ((σ (D.shift g y)).mulVec u t : ℂ) = (V (D.conjugation b y)).mulVec w t := by
      rw [D.shift_eq_conjugation,map_mul,← Matrix.mulVec_mulVec,← he]
      exact (Int.castRingHom ℂ).map_mulVec _ _ _
    change ((σ (D.shift g n)).mulVec u t : ℂ) = ∑ j, a j * ((σ (D.shift g (v j))).mulVec u t : ℂ)
    simp only [hw,← ha b,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply,Int.cast_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | smul c f _ hf =>
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,hf,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include he in
theorem finite_coefficientModule (hs : TraceSeparates V) (h : (traceOrbit D.conjugation (matrixTrace V)).Finite) :
    Module.Finite ℤ (D.coefficientModule σ) := by
  obtain ⟨k,v,hv⟩ := exists_character_samples V hs D.conjugation h
  let F : D.coefficientModule σ →ₗ[ℤ] (Fin k → Fin r → ℤ) :=
    { toFun := fun f => f.val ∘ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective F
  intro f g hfg
  apply Subtype.ext
  funext n t
  obtain ⟨a,ha⟩ := hv n
  have ht (j : Fin k) : f.val (v j) t = g.val (v j) t := congrFun (congrFun hfg j) t
  apply Int.cast_injective (α := ℂ)
  rw [D.coefficient_interp σ V he v a n ha f.property t,D.coefficient_interp σ V he v a n ha g.property t]
  simp only [ht]

end
end ZilberPink.Trace.SplitExact
