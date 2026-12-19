import ZilberPink.CycloFiberOrbit
import ZilberPink.CycloDiscriminant

/-!
# Simultaneous transitivity for a finite set of irreducible plane covers

The prime conductor can depend on the entire
finite set. The input degree condition ensures
that the fibers above the roots at parameter
zero have no ramification.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

open Filter
open Precision.LineApprox.LocalPacket (Transitive)

variable {E : CoeffField} [NumberField E] {Q R : Polynomial E}

structure Cover (F : Polynomial (Polynomial E)) : Prop where
  monic : F.Monic
  pos : 0 < F.natDegree
  irreducible : Irreducible F

variable (hq : Q.Monic) (hd : R.natDegree < Q.natDegree) (hr : R ≠ 0) (hi : Irreducible Q)
include hq hd hr hi

theorem eventual_orbit {F : Polynomial (Polynomial E)} (hf : Cover F)
    (hD : (branchTest F).natDegree < Q.natDegree) :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      Irreducible (specialize (pencil Q R) ζ) → ∀ x, (equation Q R ζ).eval x = 0 →
        (atValue F x).Separable ∧ Transitive E x (atValue F x) := by
  obtain ⟨b,hb⟩ := exists_correspondence hf.monic hf.pos hf.irreducible hq hd hr
    (coprime_of_degree hi hr hd) hi.separable (fun _ hx => separable_of_degree hf.monic hf.pos hf.irreducible hi hD hx)
  obtain ⟨B,hB⟩ := irreducible_specialization hb.target hb.degree (fun _ hk => hb.power hk)
  filter_upwards [eventually_gt_atTop B] with p hp hp' ζ hζ he x hx
  letI := join_finite (E:=E) hp' hζ
  obtain ⟨hs,ht⟩ := transitive_of_push hq hd he (hB p hp hp' ζ hζ) hx
  refine ⟨?_,transitive_unshift ht⟩
  rw [shift_value] at hs
  let v := (b:ℂ)*x
  have H (q : Polynomial ℂ) : (q.comp (X+C v)).comp (X-C v) = q := by
    rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X]
  change IsCoprime _ _ at hs ⊢
  rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul] at hs
  have hh := hs.map (compRingHom (X-C v))
  change IsCoprime (((atValue F x).comp (X+C v)).comp (X-C v))
    (((atValue F x).derivative.comp (X+C v)).comp (X-C v)) at hh
  rwa [H,H] at hh

theorem simultaneous (A : Finset (Polynomial (Polynomial E))) (hA : ∀ F ∈ A, Cover F)
    (hD : ∀ F ∈ A, (branchTest F).natDegree < Q.natDegree) :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      Irreducible (specialize (pencil Q R) ζ) ∧
        ∀ x, (equation Q R ζ).eval x = 0 → ∀ F ∈ A, (atValue F x).Separable ∧ Transitive E x (atValue F x) := by
  obtain ⟨B,hB⟩ := irreducible_pencil hq hd hr (coprime_of_degree hi hr hd) hi.separable
  have he := eventually_all.mpr (fun F : A => eventual_orbit hq hd hr hi (hA F F.property) (hD F F.property))
  filter_upwards [eventually_gt_atTop B,he] with p hp he hp' ζ hζ
  have hm := hB p hp hp' ζ hζ
  exact ⟨hm,fun x hx F hF => he ⟨F,hF⟩ hp' ζ hζ hm x hx⟩

end
end ZilberPink.CycloSpecialization
