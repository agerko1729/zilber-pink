import ZilberPink.CMLaurent
import ZilberPink.CMSubstitution

/-!
# Integral congruences of Laurent expansions

Products preserve congruences, and a congruence between
modular functions specializes at every integral value of J.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} {f g F G : ℂ → ℂ} {t : ℂ}

theorem laurent_series (h : Expansion cusp (Q N) f) : Laurent N f :=
  ⟨0,h.congr' (.of_forall fun z => by simp [cleared])⟩

structure Congruent (N : ℕ) (t : ℂ) (f g : ℂ → ℂ) : Prop where
  left : Laurent N f
  right : Laurent N g
  err : Laurent N (fun z => (f z-g z)/t)

namespace Congruent

theorem refl (h : Laurent N f) : Congruent N t f f := by
  exact ⟨h,h,by simpa using (Laurent.const (N:=N) O.zero_mem)⟩

theorem congr' (h : Congruent N t f g) (hf : f =ᶠ[cusp] F) (hg : g =ᶠ[cusp] G) : Congruent N t F G :=
  ⟨h.left.congr' hf,h.right.congr' hg,h.err.congr' ((hf.and hg).mono fun z hz => by simp only [hz.1,hz.2])⟩

theorem symm (h : Congruent N t f g) : Congruent N t g f := by
  refine ⟨h.right,h.left,h.err.neg.congr' (.of_forall fun z => ?_)⟩
  ring

theorem trans (h : Congruent N t f g) (k : Congruent N t g F) (hN : 0 < N) : Congruent N t f F := by
  refine ⟨h.left,k.right,(h.err.add k.err hN).congr' (.of_forall fun z => ?_)⟩
  ring

theorem mul (h : Congruent N t f g) (k : Congruent N t F G) (hN : 0 < N) :
    Congruent N t (fun z => f z*F z) (fun z => g z*G z) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,
    ((h.err.mul k.right).add (h.left.mul k.err) hN).congr' (.of_forall fun z => ?_)⟩
  ring

theorem pow (h : Congruent N t f g) (hN : 0 < N) (k : ℕ) :
    Congruent N t (fun z => f z^k) (fun z => g z^k) := by
  induction k with
  | zero => simpa using refl (t:=t) (Laurent.const (N:=N) O.one_mem)
  | succ k ih => simpa only [pow_succ] using ih.mul h hN

theorem prod {I : Type} {u v : I → ℂ → ℂ} (h : ∀ i, Congruent N t (u i) (v i)) (hN : 0 < N)
    (s : Finset I) : Congruent N t (fun z => ∏ i ∈ s, u i z) (fun z => ∏ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl (t:=t) (Laurent.const (N:=N) O.one_mem)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih hN

theorem integral (h : Congruent N t f g) (hN : 0 < N) (hf : Modular f) (hg : Modular g)
    {z : ℂ} (hz : 0 < z.im) (hi : Delta.J z ∈ O) : (f z-g z)/t ∈ O := by
  have hm : Modular (fun x => (f x-g x)/t) :=
    ⟨fun x hx => ((hf.analytic x hx).sub (hg.analytic x hx)).div_const,
      fun x hx => by simp only [hf.inv x hx,hg.inv x hx],
      fun x hx => by simp only [hf.shift x hx,hg.shift x hx]⟩
  exact h.err.integral hm (Delta.generator hN) hz hi

end Congruent

end
end ZilberPink.Legendre.CM.Node
