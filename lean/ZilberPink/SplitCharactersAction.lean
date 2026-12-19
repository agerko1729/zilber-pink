import ZilberPink.SplitConjugation

/-!
# The integral module of translated matrix coefficients

Pullback by right shifts acts on the span of the vector valued
coefficient functions. Evaluation at the identity splits the
inclusion of the original lattice as an abelian group.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function Arithmetic
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s)
    {r : ℕ} (σ : N →* Square ℤ r)

theorem shift_eq_conjugation (g : E) (n : N) :
    D.shift g n = D.conjugation (s (p g))⁻¹ n * D.shift g 1 := by
  apply D.faithful
  simp only [map_mul,D.shift_spec,D.conjugation_val,inv_inv,map_one]
  group

theorem shift_of_kernel (a n : N) : D.shift (i n) a = a * n := by
  apply D.faithful
  simp only [D.shift_spec,D.trivial,map_mul,map_one,inv_one,one_mul]

def coefficientModule : Submodule ℤ (N → Fin r → ℤ) :=
  Submodule.span ℤ (range fun x : E × (Fin r → ℤ) => fun n => (σ (D.shift x.1 n)).mulVec x.2)

theorem shift_mem (g : E) {f : N → Fin r → ℤ} (hf : f ∈ D.coefficientModule σ) :
    f ∘ D.shift g ∈ D.coefficientModule σ := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨h,v⟩,rfl⟩ := hx
    refine Submodule.subset_span ⟨(g*h,v),funext fun n => ?_⟩
    simp only [D.shift_mul,comp_apply]
  | zero => exact (D.coefficientModule σ).zero_mem
  | add _ _ _ _ ha hb => exact (D.coefficientModule σ).add_mem ha hb
  | smul a _ _ hx => exact (D.coefficientModule σ).smul_mem a hx

def coefficientAction : E →* Module.End ℤ (D.coefficientModule σ) where
  toFun g :=
    { toFun := fun f => ⟨f.val ∘ D.shift g,D.shift_mem σ g f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun n => congrArg f.val (D.shift_one n))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun n => congrArg f.val (D.shift_mul g h n))

def coefficientIncl : (Fin r → ℤ) →ₗ[ℤ] D.coefficientModule σ where
  toFun v := ⟨fun n => (σ n).mulVec v,Submodule.subset_span ⟨(1,v),by simp [D.shift_one]⟩⟩
  map_add' v w := Subtype.ext (funext fun n => Matrix.mulVec_add (σ n) v w)
  map_smul' a v := Subtype.ext (funext fun n => Matrix.mulVec_smul (σ n) a v)

def coefficientRetract : D.coefficientModule σ →ₗ[ℤ] (Fin r → ℤ) where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_retract (v : Fin r → ℤ) : D.coefficientRetract σ (D.coefficientIncl σ v) = v := by
  change (σ 1).mulVec v = v
  rw [map_one,Matrix.one_mulVec]

theorem coefficient_intertwines (n : N) (v : Fin r → ℤ) :
    D.coefficientAction σ (i n) (D.coefficientIncl σ v) = D.coefficientIncl σ ((σ n).mulVec v) := by
  apply Subtype.ext
  funext t
  change (σ (D.shift (i n) t)).mulVec v = (σ t).mulVec ((σ n).mulVec v)
  rw [D.shift_of_kernel,map_mul,Matrix.mulVec_mulVec]

end
end ZilberPink.Trace.SplitExact
