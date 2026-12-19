import ZilberPink.RiemannDescentPrimitive
import ZilberPink.RiemannDescentTwist

/-!
# Finitely many conjugate systems of coordinate functions
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

variable [PathConnectedSpace M.Ω] (u : M.layer z) (hM : M.HasConjugates)

structure Label where
  a : ℂ
  d : ℕ
  r : Fin d → loopStabilizer u
  inj : Injective (fun i => (r i).val.val a)
  hits : ∀ g : loopStabilizer u, ∃ i, (r i).val.val a = g.val.val a
  fixes : ∀ g : loopStabilizer u, g.val.val a = a → ∀ i, twist u hM g (original i) = original i

theorem exists_label (h : M.IsArithmetic) (hz : IsAlgebraic ℚ z.val) : Nonempty (Label u hM) := by
  classical
  obtain ⟨S,hs,he⟩ := h.finite_definition hz
  obtain ⟨a,ha,hb⟩ := primitive_label S hs
  let s (g : loopStabilizer u) := g.val.val a
  have hf : (range s).Finite := ha.subset (by rintro _ ⟨g,rfl⟩; exact ⟨g.val.val,rfl⟩)
  letI := hf.fintype
  let e := (Fintype.equivFin (range s)).symm
  choose r hr using fun i => (e i).property
  refine ⟨⟨a,_,r,?_,?_,?_⟩⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((hr i).symm.trans (hij.trans (hr j))))
  · intro g
    obtain ⟨i,hi⟩ := e.surjective ⟨s g,mem_range_self g⟩
    exact ⟨i,(hr i).trans (congrArg Subtype.val hi)⟩
  intro g hg i
  obtain ⟨b,hb'⟩ := he g.val.val g.val.property.2 (hb _ hg)
  exact twist_self u hM g b (hb' u) i

namespace Label

variable {u hM} (L : Label u hM)

def node (i : Fin L.d) := (L.r i).val.val L.a

theorem agrees {g k : loopStabilizer u} (h : g.val.val L.a = k.val.val L.a) (i : Fin (n+1)) :
    twist u hM g (original i) = twist u hM k (original i) := by
  have hk : (k⁻¹*g).val.val L.a = L.a := by
    change k.val.val.symm (g.val.val L.a) = _
    rw [h,k.val.val.symm_apply_apply]
  calc
    _ = twist u hM (k*(k⁻¹*g)) (original i) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [twist_mul,L.fixes _ hk]

end Label

end Model

end
end ZilberPink.RiemannCover
