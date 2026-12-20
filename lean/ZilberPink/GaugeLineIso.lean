import ZilberPink.GaugeLineArrow

/-!
# Isomorphism of filtered connections with a bilinear operation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

theorem Iso.congr (h : ∀ i z, z ∉ P → A i z = B i z) : Iso P a A B :=
  ⟨_,_,Arrow.identity h,Arrow.identity (fun i z hz => (h i z hz).symm),fun _ _ => ⟨one_mul _,one_mul _⟩⟩

theorem Iso.refl (A : Data r) : Iso P a A A := Iso.congr fun _ _ _ => rfl

theorem Iso.symm (h : Iso P a A B) : Iso P a B A := by
  obtain ⟨U,W,hu,hw,h⟩ := h
  exact ⟨W,U,hw,hu,fun z hz => (h z hz).symm⟩

theorem Iso.trans (h : Iso P a A B) (k : Iso P a B C) : Iso P a A C := by
  obtain ⟨U,W,hu,hw,h⟩ := h
  obtain ⟨X,Y,hx,hy,k⟩ := k
  refine ⟨_,_,hx.comp hu,hw.comp hy,fun z hz => ?_⟩
  constructor
  · rw [mul_assoc,← mul_assoc (Y z),(k z hz).1,one_mul,(h z hz).1]
  · rw [mul_assoc,← mul_assoc (U z),(h z hz).2,one_mul,(k z hz).2]

theorem iso_equivalence : Equivalence (Iso P a) := ⟨Iso.refl,Iso.symm,Iso.trans⟩

end FilteredLine
end
end ZilberPink.Fuchsian
