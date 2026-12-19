import ZilberPink.CMHeckePaired

/-!
# Comparing Laurent coefficients after clearing common pole orders
-/

namespace ZilberPink.Legendre.CM

open Filter
open scoped Topology
noncomputable section

def PairedLaurent (N : ℕ) (σ : ℂ ≃+* ℂ) (f g : ℂ → ℂ) :=
  ∃ n, Paired (Q N) σ (cleared (Q N) n f) (cleared (Q N) n g)

namespace PairedLaurent

variable {f g F G : ℂ → ℂ} {N n m : ℕ} {σ : ℂ ≃+* ℂ}

theorem const (c : ℂ) : PairedLaurent N σ (fun _ => c) (fun _ => σ c) := by
  refine ⟨0,(Paired.const c).congr' ?_ ?_⟩ <;> exact .of_forall fun _ => by simp [cleared]

theorem mul (h : PairedLaurent N σ f g) (k : PairedLaurent N σ F G) :
    PairedLaurent N σ (fun z => f z*F z) (fun z => g z*G z) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  refine ⟨n+m,(hn.mul hm).congr' ?_ ?_⟩ <;> exact .of_forall fun _ => by unfold cleared; rw [pow_add]; ring

theorem const_sub (h : PairedLaurent N σ f g) (hN : 0 < N) (c : ℂ) :
    PairedLaurent N σ (fun z => c-f z) (fun z => σ c-g z) := by
  obtain ⟨n,hn⟩ := h
  have hc := ((Paired.param (σ := σ) (Q_limit hN) (Q_ne N)).pow n).mul (Paired.const c)
  refine ⟨n,(hc.sub hn).congr' ?_ ?_⟩ <;> exact .of_forall fun _ => by unfold cleared; ring

theorem prod {I : Type} {u v : I → ℂ → ℂ} (h : ∀ i, PairedLaurent N σ (u i) (v i)) (t : Finset I) :
    PairedLaurent N σ (fun z => ∏ i ∈ t, u i z) (fun z => ∏ i ∈ t, v i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,map_one] using (const (σ := σ) (N := N) 1)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end PairedLaurent
end
end ZilberPink.Legendre.CM
