import ZilberPink.SpinInnerSpan

/-!
# Triple traces force the Leibniz rule for the infinitesimal deformation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

namespace Inner

variable {b d : I → Mat r} (hb : Submodule.span ℂ (range b) = ⊤)
    (h₂ : ∀ i j, Matrix.trace (d i*b j+b i*d j) = 0)
include hb h₂

theorem exists_flow : ∃ D : Mat r →ₗ[ℂ] Mat r, ∀ X, Matches b d X (D X) := by
  have h (X : Mat r) : ∃ L, Matches b d X L := by
    have hx : X ∈ Submodule.span ℂ (range b) := by rw [hb];trivial
    induction hx using Submodule.span_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx;exact ⟨d i,fun j => h₂ j i⟩
    | zero => exact ⟨0,fun _ => by simp⟩
    | add _ _ _ _ h k => exact ⟨_,h.choose_spec.add k.choose_spec⟩
    | smul a _ _ h => exact ⟨_,h.choose_spec.smul a⟩
  choose f hf using h
  exact ⟨{ toFun := f
           map_add' := fun X Y => (hf _).unique hb ((hf X).add (hf Y))
           map_smul' := fun t X => (hf _).unique hb ((hf X).smul t) },hf⟩

theorem leibniz (D : Mat r →ₗ[ℂ] Mat r) (hD : ∀ X, Matches b d X (D X))
    (h₃ : ∀ i j k, Matrix.trace (d i*b j*b k+b i*d j*b k+b i*b j*d k) = 0)
    (X Y : Mat r) : D (X*Y) = D X*Y+X*D Y := by
  have hd (i) : D (b i) = d i := (hD _).unique hb (fun j => h₂ j i)
  have he (i j) : D (b i*b j) = D (b i)*b j+b i*D (b j) := by
    refine (hD _).unique hb (fun k => ?_)
    rw [hd,hd,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←add_assoc]
    exact h₃ _ _ _
  have hx : X ∈ Submodule.span ℂ (range b) := by rw [hb];trivial
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    have hy : Y ∈ Submodule.span ℂ (range b) := by rw [hb];trivial
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨j,rfl⟩ := h;exact he _ _
    | zero => simp
    | add _ _ _ _ hu hv => simp only [mul_add,map_add,hu,hv];abel
    | smul a _ _ h => simp only [mul_smul_comm,map_smul,h,smul_add]
  | zero => simp
  | add _ _ _ _ hu hv => simp only [add_mul,map_add,hu,hv];abel
  | smul a _ _ h => simp only [smul_mul_assoc,map_smul,h,smul_add]

end Inner

end
end ZilberPink.Fuchsian.SpinSquare
