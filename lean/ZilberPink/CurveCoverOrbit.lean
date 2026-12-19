import ZilberPink.PacketCurveDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Dependence of a complex coordinate with a finite relative orbit

Only automorphisms fixing the projected
parameter and the coefficient field matter.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open scoped IntermediateField.algebraAdjoinAdjoin

variable {E : CoeffField} {t x : ℂ}

def values (E : CoeffField) (t x : ℂ) : Set ℂ :=
  {y | ∃ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) ∧ σ t = t ∧ σ x = y}

theorem dependent_of_finite (h : (values E t x).Finite) :
    ∃ p : Polynomial (Polynomial E), 0 < p.natDegree ∧ atValue p t ≠ 0 ∧ (atValue p t).eval x = 0 := by
  let A := Algebra.adjoin E {t}
  let K := IntermediateField.adjoin E {t}
  have hx : IsAlgebraic K x := by
    by_contra hx
    obtain ⟨σ,hσ⟩ := exists_complex_algAut_translate hx
    have hn (n : ℕ) : (σ^n) x = x + (n:ℂ) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,hσ,map_add,map_one,ih,Nat.cast_succ,add_assoc]
    have hi : Function.Injective (fun n : ℕ => x + (n:ℂ)) := fun _ _ he => Nat.cast_injective (add_left_cancel he)
    apply Set.infinite_range_of_injective hi
    refine h.subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨(σ^n).toRingEquiv,fun a => (σ^n).commutes ⟨_,K.algebraMap_mem a⟩,
      (σ^n).commutes ⟨t,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩,hn n⟩
  obtain ⟨q,hq,hqx⟩ := hx.restrictScalars A
  let z : A := ⟨t,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let φ := (aeval (R:=E) z).toRingHom
  have hf : (algebraMap A ℂ).comp φ = eval₂RingHom (algebraMap E ℂ) t := by
    ext <;> simp [φ,z]
  have hs : Function.Surjective φ := by
    intro a
    have ha : a.val ∈ Algebra.adjoin E {t} := a.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p,hp⟩ := ha
    exact ⟨p,Subtype.ext ((DFunLike.congr_fun hf p).trans hp)⟩
  obtain ⟨p,hp⟩ := map_surjective φ hs q
  have he : atValue p t = q.map (algebraMap A ℂ) := by rw [← hp,Polynomial.map_map,hf]; rfl
  have hi : Function.Injective (algebraMap A ℂ) := Subtype.val_injective
  have hn : atValue p t ≠ 0 := by rw [he]; exact fun h => hq ((Polynomial.map_eq_zero_iff hi).mp h)
  have hv : (atValue p t).eval x = 0 := by rw [he,eval_map]; exact hqx
  have hd := natDegree_pos_of_eval₂_root hn (RingHom.id ℂ) hv (fun _ h => h)
  exact ⟨p,hd.trans_le natDegree_map_le,hn,hv⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
