import ZilberPink.OrbitComponentEquations

/-!
# Arithmetic pieces in affine coordinates
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open MvPolynomial

namespace ArithmeticPiece
variable {E : CoeffField} {S T : Set (Vec q)}

theorem of_families {I J : Type} (p : I → Affine.Poly E q) (u : J → Affine.Poly E q)
    (he : ∀ v, v ∈ S ↔ (∀ i, eval₂ (algebraMap E ℂ) v (p i) = 0) ∧
      ∃ j, eval₂ (algebraMap E ℂ) v (u j) ≠ 0) : ArithmeticPiece E S := by
  refine ⟨range p,range u,Set.ext fun v => ?_⟩
  simpa only [mem_setOf_eq,forall_mem_range,exists_range_iff] using he v

theorem closed {I : Type} (p : I → Affine.Poly E q) :
    ArithmeticPiece E {v | ∀ i, eval₂ (algebraMap E ℂ) v (p i) = 0} := by
  apply of_families p (fun _ : Unit => 1)
  simp

theorem preimage (σ : Fin q → Fin n) (hs : ArithmeticPiece E S) :
    ArithmeticPiece E {v : Vec n | v ∘ σ ∈ S} := by
  obtain ⟨I,U,rfl⟩ := hs
  apply of_families (fun i : I => rename σ i.val) (fun u : U => rename σ u.val)
  simp only [mem_setOf_eq,eval₂_rename,Subtype.forall,Subtype.exists,exists_prop,implies_true]

theorem inter (hs : ArithmeticPiece E S) (ht : ArithmeticPiece E T) : ArithmeticPiece E (S ∩ T) := by
  obtain ⟨I,U,rfl⟩ := hs
  obtain ⟨J,V,rfl⟩ := ht
  apply of_families (fun p : ↥(I ∪ J) => p.val) (fun t : U × V => t.1.val*t.2.val)
  intro v
  constructor
  · rintro ⟨⟨hi,p,hp,hp'⟩,⟨hj,q,hq,hq'⟩⟩
    refine ⟨fun t => t.property.elim (hi _) (hj _),(⟨p,hp⟩,⟨q,hq⟩),?_⟩
    rw [eval₂_mul]
    exact mul_ne_zero hp' hq'
  rintro ⟨h,⟨p,q⟩,hv⟩
  rw [eval₂_mul,mul_ne_zero_iff] at hv
  exact ⟨⟨fun i hi => h ⟨i,Or.inl hi⟩,p.val,p.property,hv.1⟩,⟨fun j hj => h ⟨j,Or.inr hj⟩,q.val,q.property,hv.2⟩⟩

theorem enlarge {J : CoeffField} (hs : ArithmeticPiece E S) (he : E ≤ J) : ArithmeticPiece J S := by
  obtain ⟨I,U,rfl⟩ := hs
  let f := (IntermediateField.inclusion he).toRingHom
  have hm (p : Affine.Poly E q) (v : Vec q) :
      eval₂ (algebraMap J ℂ) v (map f p) = eval₂ (algebraMap E ℂ) v p := by
    rw [eval₂_eq_eval_map,eval₂_eq_eval_map,MvPolynomial.map_map]
    rfl
  apply of_families (fun i : I => map f i.val) (fun u : U => map f u.val)
  simp only [mem_setOf_eq,hm,Subtype.forall,Subtype.exists,exists_prop,implies_true]

end ArithmeticPiece
end
end ZilberPink.SheetReturns
