import ZilberPink.RealScaleConjugate
import ZilberPink.PolynomialSpecialization

/-!
# Preserving all negligible polynomial relations upon adjoining one real variable
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

variable {D} {A : Type} [CommRing A] {φ : A →+* D.R} {z : D.R}

/-- At each of almost all indices, every negligible element of the
image actually vanishes. The index set is common to all elements. -/
def Exact (φ : A →+* D.R) : Prop :=
  ∀ᶠ n in (D.L : Filter ℕ), ∀ q, D.reduce (φ q) = 0 → D.coord n (φ q) = 0

theorem Exact.comp {B : Type} [CommRing B] (h : Exact φ) (f : B →+* A) : Exact (φ.comp f) :=
  h.mono fun _ hh _ => hh _

theorem Exact.kernel (h : Exact φ) :
    ∀ᶠ n in (D.L : Filter ℕ), RingHom.ker (D.reduce.comp φ) ≤ RingHom.ker ((D.emb.comp (D.coord n)).comp φ) := by
  filter_upwards [h] with n hn q hq
  change D.emb (D.coord n (φ q)) = 0
  rw [hn q hq,map_zero]

variable [IsDomain A]
open Polynomial

theorem Exact.extend (h : Exact φ) (hr : D.bar.comp φ = φ) (hz : D.IsReal z) :
    ∃ y : D.R, D.IsReal y ∧ D.reduce y = D.reduce z ∧ Exact (eval₂RingHom φ y) := by
  let g := D.reduce.comp φ
  let b := fun n => D.emb.comp (D.coord n)
  have he (y : D.R) (hy : D.reduce y = D.reduce z)
      (ht : ∀ᶠ n in (D.L : Filter ℕ), ∀ q : Polynomial A,
        q.eval₂ g (D.reduce z) = 0 → q.eval₂ ((b n).comp φ) (b n y) = 0) :
      Exact (eval₂RingHom φ y) := by
    filter_upwards [ht] with n hn q hq
    change D.reduce (q.eval₂ φ y) = 0 at hq
    rw [hom_eval₂,hy] at hq
    have hh := hn q hq
    rw [←hom_eval₂] at hh
    exact D.emb.injective (hh.trans (map_zero D.emb).symm)
  rcases Specialization.one_step_unramified g (D.reduce z) with H | ⟨f,hf,hl,hd,H⟩
  · exact ⟨z,hz,rfl,he z rfl (h.kernel.mono fun n hn => H _ hn _)⟩
  have hl' : φ f.leadingCoeff ≠ 0 := fun hn => hl ((congrArg D.reduce hn).trans (map_zero _))
  have hc : D.reduce (f.map φ).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hl']
    exact hl
  have hv : D.reduce ((f.map φ).eval z) = 0 := by rw [←eval₂_eq_eval_map,hom_eval₂];exact hf
  have hu : D.reduce ((f.map φ).derivative.eval z) ≠ 0 := by
    rw [derivative_map,←eval₂_eq_eval_map,hom_eval₂]
    exact hd
  have hm : (f.map φ).map D.bar = f.map φ := by rw [Polynomial.map_map,hr]
  obtain ⟨y,hy,hz',ht⟩ := exists_real_root hm hz hc hv hu
  refine ⟨y,hy,hz',he _ hz' ?_⟩
  filter_upwards [h.kernel,D.coord_ne (x:=φ f.leadingCoeff) hl,ht] with n hn hl ht
  apply H _ hn _ ((map_ne_zero D.emb).mpr hl)
  rw [←hom_eval₂,eval₂_eq_eval_map]
  change D.emb (D.coord n ((f.map φ).eval y)) = 0
  rw [ht,map_zero]
end Data
end
end ZilberPink.Precision.RealScale
