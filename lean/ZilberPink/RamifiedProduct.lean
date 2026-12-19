import ZilberPink.RamifiedPlane

/-!
# The resultant as the product over projected conjugates
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {R : Type} [CommRing R] {f : Polynomial R} (hf : f.Monic)
    (φ : R →+* ℂ) (hs : (f.map φ).Separable)
include hf hs

theorem normPoly_product (F : Polynomial (Polynomial R)) :
    ∃ s : Finset ℂ, s.card = f.natDegree ∧ (∀ x, x ∈ s ↔ (f.map φ).eval x = 0) ∧
      (normPoly f F).map φ = ∏ x ∈ s, fiber φ F x := by
  let p := f.map φ
  let s : Finset ℂ := ⟨p.roots,nodup_roots hs⟩
  have hd : p.natDegree = f.natDegree := hf.natDegree_map φ
  have hp : p.Monic := hf.map φ
  have h := IsAlgClosed.splits p
  refine ⟨s,h.natDegree_eq_card_roots.symm.trans hd,fun _ => mem_roots hp.ne_zero,Polynomial.funext fun y => ?_⟩
  rw [normPoly_eval,← hd,resultant_eq_prod_eval p _ _ natDegree_map_le h,hp.leadingCoeff,one_pow,one_mul,eval_prod]
  change ∏ x ∈ s, (F.map (eval₂RingHom φ y)).eval x = _
  exact Finset.prod_congr rfl (fun x _ => (fiber_eval φ F x y).symm)

omit hf hs in
private theorem monic_prod (s : Finset ℂ) (u : ℂ → Polynomial ℂ) {d : ℕ}
    (hu : ∀ x, (u x).Monic ∧ (u x).natDegree = d) :
    (∏ x ∈ s, u x).Monic ∧ (∏ x ∈ s, u x).natDegree = s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.card_insert_of_notMem hx]
    refine ⟨(hu x).1.mul ih.1,?_⟩
    rw [natDegree_mul (hu x).1.ne_zero ih.1.ne_zero,(hu x).2,ih.2]
    ring

theorem normPoly_monic_degree (hφ : Function.Injective φ) {F : Polynomial (Polynomial R)} {d : ℕ}
    (hu : ∀ x, (fiber φ F x).Monic ∧ (fiber φ F x).natDegree = d) :
    (normPoly f F).Monic ∧ (normPoly f F).natDegree = f.natDegree*d := by
  obtain ⟨s,hc,_,he⟩ := normPoly_product hf φ hs F
  obtain ⟨hm,hd⟩ := monic_prod s _ hu
  rw [← he] at hm hd
  rw [hc,natDegree_map_eq_of_injective hφ] at hd
  refine ⟨hφ ?_,hd⟩
  rw [← leadingCoeff_map_of_injective hφ,map_one]
  exact hm

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
