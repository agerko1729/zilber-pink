import ZilberPink.ParameterSeparable
import ZilberPink.YPPlane

/-!
# The full simultaneous root space over the punctured parameter line
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open PathCover

structure System (P : Finset ℂ) (n : ℕ) where
  p : Fin n → Poly
  degree : ∀ i, 0 < (p i).natDegree
  regular : ∀ i, (p i).discr ≠ 0
  deleted : ∀ i, branchValues (p i) ⊆ P

namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n)

theorem ne_zero (i) : S.p i ≠ 0 := by
  have := S.degree i
  intro he
  simp [he] at this

def poly (x : punctured P) (i : Fin n) := (S.p i).map (evalRingHom x.val)

theorem good (x : punctured P) (i : Fin n) :
    (S.poly x i).natDegree = (S.p i).natDegree ∧ (S.poly x i).Separable := by
  obtain ⟨ha,hb⟩ := regular_value (S.ne_zero i) (S.regular i) (fun h => x.property (S.deleted i h))
  exact simple_value (S.degree i) ha hb

def roots (x : punctured P) (i : Fin n) := (S.poly x i).roots.toFinset

theorem mem_roots (x : punctured P) (i : Fin n) (z : ℂ) :
    z ∈ S.roots x i ↔ (S.p i).eval₂ (evalRingHom x.val) z = 0 := by
  have hp : S.poly x i ≠ 0 := by
    intro he
    have hd := (S.good x i).1
    rw [he,natDegree_zero] at hd
    exact (S.degree i).ne hd
  rw [roots,Multiset.mem_toFinset,Polynomial.mem_roots hp,IsRoot,poly,eval_map]

theorem card_roots (x : punctured P) (i : Fin n) : (S.roots x i).card = (S.p i).natDegree := by
  rw [roots,Multiset.toFinset_card_of_nodup (nodup_roots (S.good x i).2),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(S.good x i).1]

def graph : Set (punctured P × (Fin n → ℂ)) := {w | ∀ i, w.2 i ∈ S.roots w.1 i}
def proj : S.graph → punctured P := fun w => w.val.1
def coords : S.graph → Fin n → ℂ := fun w => w.val.2

def order := ∏ i, (S.p i).natDegree

theorem fiber (x : punctured P) : (S.proj ⁻¹' {x}).Finite ∧ (S.proj ⁻¹' {x}).ncard = S.order := by
  let F := Fintype.piFinset (S.roots x)
  have hi : InjOn S.coords (S.proj ⁻¹' {x}) := fun _ h _ k e => Subtype.ext (Prod.ext (h.trans k.symm) e)
  have he : S.coords '' (S.proj ⁻¹' {x}) = F := by
    ext a
    constructor
    · rintro ⟨w,rfl,rfl⟩
      exact Fintype.mem_piFinset.mpr w.property
    intro h
    exact ⟨⟨(x,a),Fintype.mem_piFinset.mp h⟩,rfl,rfl⟩
  refine ⟨(he.symm ▸ F.finite_toSet).of_finite_image hi,?_⟩
  rw [← hi.ncard_image,he,ncard_coe_finset]
  simp only [F,Fintype.card_piFinset,card_roots,order]

end System
end Equation
end
end ZilberPink.Energy.Characters
