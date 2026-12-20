import ZilberPink.InfinitesimalMatrix
import ZilberPink.InfinitesimalCramer

/-!
# Eliminating the unknown gauge in the first-order equation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

variable {x : ℂ} {E : Mat r}

def response (P : Finset ℂ) (d : Fin r → ℤ) (M : PolMat r) (x : ℂ) (E : Mat r) :=
  record d P.card M (poles P x • E)

theorem matrix_iff_witness (hn : Profile d ((P.card:ℤ)-1) N) (hm : Profile d (2*(P.card:ℤ)-1) M)
    (u : Columns d P.card → ℂ) :
    (testMatrix P d N x).mulVec u = response P d M x E ↔ Witness P d N M x E (assemble d P.card u) := by
  rw [testMatrix_apply,response]
  exact ⟨fun h => ⟨profile_assemble u,record_injective (profile_operator hn (profile_assemble u)) hm h⟩,
    fun h => by rw [h.2.1,h.2.2]⟩

theorem testMatrix_injective (hn : Profile d ((P.card:ℤ)-1) N) (hx : x ∉ P) :
    Injective (testMatrix P d N x).mulVec := by
  intro u v he
  let M := operator P N (assemble d P.card v)
  let E := (poles P x)⁻¹ • evaluate (assemble d P.card v) x
  have hm : Profile d (2*(P.card:ℤ)-1) M := profile_operator hn (profile_assemble v)
  have he' : (testMatrix P d N x).mulVec v = response P d M x E := by
    rw [testMatrix_apply,response,show poles P x • E = evaluate (assemble d P.card v) x by
      simp only [E,smul_smul,mul_inv_cancel₀ ((poles_ne_zero P x).mpr hx),one_smul]]
  have hk := ((matrix_iff_witness hn hm u).mp (he.trans he')).unique ((matrix_iff_witness hn hm v).mp he') hx
  exact (coefficients_assemble u).symm.trans ((congrArg (coefficients d P.card) hk).trans (coefficients_assemble v))

/-- Only the supplied data occur on the right. This test is linear
in the forcing numerator and the marked value. -/
theorem framed_iff_residual (hx : x ∉ P) (hs : NormalSplit P A d) (ha : Clears P 1 N A) (hb : Clears P 2 M B)
    (hn : Profile d ((P.card:ℤ)-1) N) (hm : Profile d (2*(P.card:ℤ)-1) M) :
    Framed P A B x E ↔ ResidualZero (testMatrix P d N x) (response P d M x E) := by
  rw [framed_iff hx hs ha hb hm,← exists_iff_residual (testMatrix_injective hn hx)]
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨coefficients d P.card Q,(matrix_iff_witness hn hm _).mpr (by rw [h.1.assemble_coefficients];exact h)⟩
  rintro ⟨v,hv⟩
  exact ⟨_,(matrix_iff_witness hn hm v).mp hv⟩

end Infinitesimal
end
end ZilberPink.Fuchsian
