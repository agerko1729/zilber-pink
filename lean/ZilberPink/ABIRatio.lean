import ZilberPink.ABIExpression

/-!
# Specializing the common rational expressions at the center
-/

namespace ZilberPink.Precision.JetFamily

open Filter Coordinates MvPolynomial Separation

variable {β J : Type} {n : ℕ} (l : Filter ℕ) (u : ℕ → ℕ) (a : β → ℕ) (v : β → Vec n)

def Ratio (f : β → ℂ) : Prop :=
  ∃ p q : ℕ → JetRing n, LowHeight l u p ∧ LowHeight l u q ∧
    ∀ b, eval (v b) (q (a b)) ≠ 0 ∧ f b = eval (v b) (p (a b)) / eval (v b) (q (a b))

namespace Ratio

variable {l u a v} {f g : β → ℂ}

theorem polynomial (hu : Tendsto u l atTop) {p : ℕ → JetRing n} (hp : LowHeight l u p) :
    Ratio l u a v (fun b => eval (v b) (p (a b))) :=
  ⟨p,fun _ => 1,hp,lowHeight_one hu,fun _ => by simp⟩

theorem zero (hu : Tendsto u l atTop) : Ratio l u a v (fun _ => 0) := by
  simpa using polynomial (a := a) (v := v) hu (lowHeight_zero hu)

theorem one (hu : Tendsto u l atTop) : Ratio l u a v (fun _ => 1) := by
  simpa using polynomial (a := a) (v := v) hu (lowHeight_one hu)

theorem neg (hf : Ratio l u a v f) (hu : Tendsto u l atTop) : Ratio l u a v (fun b => -f b) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  refine ⟨_,_,(lowHeight_zero hu).sub hp hu,hq,fun b => ⟨(h b).1,?_⟩⟩
  simp only [zero_sub,map_neg,neg_div,(h b).2]

theorem add (hf : Ratio l u a v f) (hg : Ratio l u a v g) (hu : Tendsto u l atTop) :
    Ratio l u a v (fun b => f b + g b) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨r,s,hr,hs,h'⟩ := hg
  refine ⟨_,_,(hp.mul hs hu).add (hq.mul hr hu) hu,hq.mul hs hu,fun b => ?_⟩
  simp only [map_add,map_mul,(h b).2,(h' b).2]
  exact ⟨mul_ne_zero (h b).1 (h' b).1,div_add_div _ _ (h b).1 (h' b).1⟩

theorem mul (hf : Ratio l u a v f) (hg : Ratio l u a v g) (hu : Tendsto u l atTop) :
    Ratio l u a v (fun b => f b * g b) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨r,s,hr,hs,h'⟩ := hg
  refine ⟨_,_,hp.mul hr hu,hq.mul hs hu,fun b => ?_⟩
  simp only [map_mul,(h b).2,(h' b).2]
  exact ⟨mul_ne_zero (h b).1 (h' b).1,div_mul_div_comm _ _ _ _⟩

theorem inv (hf : Ratio l u a v f) (hn : ∀ b, f b ≠ 0) : Ratio l u a v (fun b => (f b)⁻¹) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  refine ⟨q,p,hq,hp,fun b => ⟨fun h₀ => hn b ?_,?_⟩⟩
  · rw [(h b).2,h₀,zero_div]
  simp only [(h b).2,inv_div]

theorem sum {I : Type} (hu : Tendsto u l atTop) (s : Finset I) {f : I → β → ℂ}
    (hf : ∀ i, Ratio l u a v (f i)) : Ratio l u a v (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero hu
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih hu

theorem prod {I : Type} (hu : Tendsto u l atTop) (s : Finset I) {f : I → β → ℂ}
    (hf : ∀ i, Ratio l u a v (f i)) : Ratio l u a v (fun b => ∏ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one hu
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih hu

theorem det {k : ℕ} {A : β → Matrix (Fin k) (Fin k) ℂ} (hu : Tendsto u l atTop)
    (hA : ∀ i j, Ratio l u a v (fun b => A b i j)) : Ratio l u a v (fun b => (A b).det) := by
  simp_rw [Matrix.det_apply']
  apply sum hu Finset.univ
  intro σ
  have h := prod hu Finset.univ (fun i => hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using h
  simpa [he] using h.neg hu

end Ratio

variable {l u a v} {x : β → ℂ → Vec n} {T : β → ℂ → J → ℂ} {f : β → ℂ → ℂ}

theorem Expr.start (h : Expr l u a x T f) (hu : Tendsto u l atTop)
    (hx : ∀ b, x b 0 = v b) (hT : ∀ i, Ratio l u a v (fun b => T b 0 i)) :
    Ratio l u a v (fun b => f b 0) := by
  induction h with
  | polynomial hp => simpa only [hx] using Ratio.polynomial hu hp
  | entry i => exact hT i
  | add _ _ hi hj => exact hi.add hj hu
  | mul _ _ hi hj => exact hi.mul hj hu
  | inv _ hn hi => exact hi.inv hn
  | congr _ he hi => rwa [funext fun b => (he b).self_of_nhds] at hi

end ZilberPink.Precision.JetFamily
