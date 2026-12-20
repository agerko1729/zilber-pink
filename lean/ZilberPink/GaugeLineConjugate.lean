import ZilberPink.GaugeLineIso

/-!
# Arithmetic conjugation preserves the entire filtered comparison
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut)

theorem bracket_acted (z : ℂ) (u v : Vec r) :
    bracket (act A σ) (σ z) (σ ∘ u) (σ ∘ v) = σ ∘ bracket A z u v := by
  funext k
  simp only [bracket,act,conjugate_apply,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,map_sum,map_mul]
  rfl

include hp

theorem Arrow.acted (h : Arrow P a A B F) : Arrow P a (act A σ) (act B σ) (conjugate σ F) := by
  refine ⟨h.regular.conjugated hp σ,?_,?_,?_⟩
  · intro t ht
    obtain ⟨z,rfl⟩ := σ.surjective t
    have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
    simp only [act,conjugate_apply,← map_mul,← map_sub]
    exact h.regular.conjugate_deriv hp σ hz (h.horizontal z hz)
  · intro t ht i j hij
    change σ (F (σ.symm t) i j) = 0
    rw [h.filtered _ (off_arithmetic hp σ.symm ht) i j hij,map_zero]
  intro t ht u v
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
  have he (w : Vec r) : (conjugate σ F (σ z)).mulVec (σ ∘ w) = σ ∘ (F z).mulVec w := by
    rw [conjugate_apply]
    exact funext fun i => (σ.toRingHom.map_mulVec (F z) w i).symm
  have hs : Surjective (fun w : Vec r => σ ∘ w) := fun w =>
    ⟨σ.symm ∘ w,funext fun i => σ.apply_symm_apply (w i)⟩
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  rw [bracket_acted,he,he,he,bracket_acted,h.preserves z hz]

theorem Iso.acted (h : Iso P a A B) : Iso P a (act A σ) (act B σ) := by
  obtain ⟨U,W,hu,hw,h⟩ := h
  refine ⟨_,_,hu.acted hp σ,hw.acted hp σ,fun t ht => ?_⟩
  obtain ⟨hl,hr⟩ := h _ (off_arithmetic hp σ.symm ht)
  simp only [conjugate,← map_mul,hl,hr,map_one,and_self]

theorem Defined.invariant (h : Defined P A) : Iso P a A (act A σ) := by
  apply Iso.congr
  intro i t ht
  simpa only [act,conjugate,σ.apply_symm_apply] using
    (h i).equivariant hp σ _ (off_arithmetic hp σ.symm ht)

end FilteredLine
end
end ZilberPink.Fuchsian
