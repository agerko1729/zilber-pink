import ZilberPink.RiemannArithmeticEquivariant

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover

abbrev K := algebraicClosure ℚ ℂ
abbrev inc := algebraMap K ℂ
abbrev Ring := Polynomial K

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} (h : M.IsArithmetic)

def evaluate (M : Model P n) (x : M.Ω) : Ring →+* ℂ := Polynomial.eval₂RingHom inc (M.π x).val

/-- Functions with a polynomial bound on the cover and arithmetic
graph in the chosen separating coordinates. -/
structure Good (f : M.Ω → ℂ) : Prop where
  controlled : M.S.Controlled f
  action : ∀ σ : ArithmeticAut, ∀ x, f ((h.conjugate σ).map x) = σ (f x)

namespace Good

theorem coord (i : Fin (n+1)) : Good h (fun x => M.F.pos x i) :=
  ⟨M.F.controlled_pos i,fun σ x => congrFun ((h.conjugate σ).pos x) i⟩

theorem const (c : K) : Good h (fun _ => inc c) :=
  ⟨⟨fun _ => analyticAt_const,Grows.const _ _⟩,fun σ _ => (σ.commutes c).symm⟩

theorem one : Good h (fun _ => 1) := by simpa using const h 1
theorem zero : Good h (fun _ => 0) := by simpa using const h 0

variable {h} {f g : M.Ω → ℂ}

theorem add (hf : Good h f) (hg : Good h g) : Good h (fun x => f x + g x) :=
  ⟨⟨fun x => (hf.controlled.analytic x).add (hg.controlled.analytic x),
     hf.controlled.growth.add hg.controlled.growth⟩,by intros;rw [hf.action,hg.action,map_add]⟩

theorem mul (hf : Good h f) (hg : Good h g) : Good h (fun x => f x * g x) :=
  ⟨hf.controlled.mul hg.controlled,by intros;rw [hf.action,hg.action,map_mul]⟩

theorem pow (hf : Good h f) (k : ℕ) : Good h (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using one h
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {I : Type*} {u : I → M.Ω → ℂ} (s : Finset I) (hu : ∀ i, Good h (u i)) :
    Good h (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero h
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih

theorem prod {I : Type*} {u : I → M.Ω → ℂ} (s : Finset I) (hu : ∀ i, Good h (u i)) :
    Good h (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one h
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hu i).mul ih

theorem deck [ConnectedSpace M.Ω] (hf : Good h f) (A : Arrow M M) : Good h (f ∘ A.map) :=
  ⟨A.controlled hf.controlled,fun σ x => by
    change f (A.map ((h.conjugate σ).map x)) = _
    rw [A.equivariant h h,hf.action]
    rfl⟩

theorem poly (h : M.IsArithmetic) (p : Ring) : Good h (fun x => evaluate M x p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | monomial k c =>
    have hz : Good h (fun x => (M.π x).val) := coord h 0
    simpa [evaluate] using (const h c).mul (hz.pow k)

end Good
end
end ZilberPink.ArithmeticFrame
