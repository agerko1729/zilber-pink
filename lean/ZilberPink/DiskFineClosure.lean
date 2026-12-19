import ZilberPink.DiskCoverDegree
import ZilberPink.DiskMomentsSheet

/-!
# Testing tuples over a small coefficient field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

def relClosure (E : CoeffField) (S : Set (Vec n)) : Set (Vec n) :=
  {x | ∀ p : Poly E n, (∀ y ∈ S, eval₂ (algebraMap E ℂ) y p = 0) → eval₂ (algebraMap E ℂ) x p = 0}

theorem project (π : Fin n → Fin q) {S : Set (Vec q)} {T : Set (Vec n)} (h : ∀ y ∈ S, y ∘ π ∈ T)
    {x : Vec q} (hx : x ∈ relClosure E S) : x ∘ π ∈ relClosure E T := by
  intro p hp
  have hh := hx (rename π p) (fun y hy => by rw [eval₂_rename]; exact hp _ (h y hy))
  rwa [eval₂_rename] at hh

theorem contracted (h : (PrimeChart.locus P).Nonempty) {x : Vec q}
    (hx : ∀ p ∈ ideal E P, eval₂ (algebraMap E ℂ) x p = 0) : x ∈ relClosure E (PrimeChart.locus P) := by
  intro p hp
  apply hx
  by_contra hn
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz,hz'⟩ := (PrimeChart.frequently_mem_locus_ne P hy hn).exists
  exact hz' (by rw [← eval₂_eq_eval_map]; exact hp _ hz)

theorem transfer {F : CoeffField} (h : E ≤ F) {S : Set (Vec n)} : relClosure F S ⊆ relClosure E S := by
  intro x hx p hp
  let i := (IntermediateField.inclusion h).toRingHom
  have he (w : Vec n) : eval₂ (algebraMap F ℂ) w (map i p) = eval₂ (algebraMap E ℂ) w p := by
    rw [eval₂_eq_eval_map,eval₂_eq_eval_map,map_map]
    rfl
  exact (he x).symm.trans (hx _ (fun y hy => (he y).trans (hp y hy)))

theorem cleared [NumberField E] {N B : ℕ} (hN : 0 < N) (hb : N ≤ 2^B) {p : JetRing n}
    (hp : ClearPoly E N B p) {S : Set (Vec n)} (h : ∀ y ∈ S, eval y p = 0) {x : Vec n}
    (hx : x ∈ relClosure E S) : eval x p = 0 := by
  obtain ⟨q,rfl,-⟩ := hp.exists_preimage hN hb
  simp only [eval_map] at h ⊢
  exact hx q h

theorem cleared_head [NumberField E] {N B : ℕ} (hN : 0 < N) (hb : N ≤ 2^B) {p : JetRing (q+1)}
    (hp : ClearPoly E N B p) {S : Set (Vec n)} (j : Fin q → Fin n) (i : Fin n)
    (h : ∀ y ∈ S, (specializeHead p (y ∘ j)).eval (y i) = 0)
    {x : Vec n} (hx : x ∈ relClosure E S) : (specializeHead p (x ∘ j)).eval (x i) = 0 := by
  let f : Fin (q+1) → Fin n := Fin.cons i j
  let T := {w : Vec (q+1) | eval w p = 0}
  have hv (y : Vec n) : eval (y ∘ f) p = (specializeHead p (y ∘ j)).eval (y i) := by
    rw [show y ∘ f = Fin.cons (y i) (y ∘ j) from funext (Fin.cases rfl (fun _ => rfl)),eval_eq_eval_mv_eval']
    rfl
  have hh : x ∘ f ∈ relClosure E T := project E f (fun y hy => (hv y).trans (h y hy)) hx
  exact (hv x).symm.trans (cleared E hN hb hp (fun _ hu => hu) hh)

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
