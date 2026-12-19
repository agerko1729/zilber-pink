import ZilberPink.QKPower
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Extending a space of relations and an endomorphism to a field
-/

namespace ZilberPink.Separation.Nilpotence

open Set

variable {ι R K : Type*} [Fintype ι] [CommRing R] [Field K]
    (f : R →+* K) (G : Set (ι → R))

def fieldSpan : Submodule K (ι → K) := Submodule.span K ((fun x => f ∘ x) '' G)

omit [Fintype ι] in
theorem mem_fieldSpan {x : ι → R} (h : x ∈ Submodule.span R G) : f ∘ x ∈ fieldSpan f G := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [show f ∘ (0 : ι → R) = 0 from funext fun _ => f.map_zero]
    exact (fieldSpan f G).zero_mem
  | add x y _ _ hx hy =>
    rw [show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun i => f.map_add (x i) (y i)]
    exact (fieldSpan f G).add_mem hx hy
  | smul c x _ hx =>
    rw [show f ∘ (c • x) = f c • (f ∘ x) from funext fun i => f.map_mul c (x i)]
    exact (fieldSpan f G).smul_mem _ hx

theorem power_fieldSpan (T : Module.End R (ι → R)) (hs : ∀ x ∈ Submodule.span R G, T x ∈ Submodule.span R G)
    {x : ι → R} {N : ℕ} (hn : (T ^ N) x ∈ Submodule.span R G) :
    f ∘ (T ^ Fintype.card ι) x ∈ fieldSpan f G := by
  classical
  let U := ((LinearMap.toMatrix' T).map f).mulVecLin
  have he (v : ι → R) : U (f ∘ v) = f ∘ T v := by
    rw [← LinearMap.toMatrix'_mulVec T v]
    exact funext fun i => (f.map_mulVec _ _ i).symm
  have hp (m : ℕ) : (U ^ m) (f ∘ x) = f ∘ (T ^ m) x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, he]
  have hu : fieldSpan f G ≤ (fieldSpan f G).comap U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change U (f ∘ v) ∈ (fieldSpan f G)
    rw [he]
    exact mem_fieldSpan f G (hs v (Submodule.subset_span hv))
  have ht : (U ^ N) (f ∘ x) ∈ fieldSpan f G := by rw [hp]; exact mem_fieldSpan f G hn
  simpa only [Module.finrank_pi, hp] using mem_at_finrank (fieldSpan f G) U hu ht

end ZilberPink.Separation.Nilpotence
