import ZilberPink.CMExpansion

/-!
# Arithmetic and limits of expansions at a cusp
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {X : Type} {l : Filter X} {q f g : X → ℂ} {c : ℂ}

namespace Expansion

theorem congr' (h : Expansion l q f) (he : f =ᶠ[l] g) : Expansion l q g :=
  fun n => (h n).congr' he

theorem coeff (h : Expansion l q f) : ∃ c ∈ O, Tendsto f l (𝓝 c) := by
  obtain ⟨a,ha,ht,_⟩ := h 1
  exact ⟨a,ha,ht⟩

theorem next [l.NeBot] (h : Expansion l q f) (ht : Tendsto f l (𝓝 c)) :
    Expansion l q (tail q f c) := by
  intro n
  obtain ⟨a,_,ha,hb⟩ := h (n+1)
  rwa [tendsto_nhds_unique ha ht] at hb

theorem const (hc : c ∈ O) : Expansion l q (fun _ => c) := Jet.const hc

theorem parameter (ht : Tendsto q l (𝓝 0)) (hne : ∀ᶠ x in l, q x ≠ 0) :
    Expansion l q q := by
  rintro (_|n)
  · trivial
  exact ⟨0,O.zero_mem,ht,(Jet.const O.one_mem n).congr' (hne.mono fun x hx => by simp [tail,hx])⟩

theorem add (h : Expansion l q f) (k : Expansion l q g) : Expansion l q (fun x => f x + g x) :=
  fun n => (h n).add (k n)

theorem mul (h : Expansion l q f) (k : Expansion l q g) : Expansion l q (fun x => f x * g x) :=
  fun n => (h n).mul (k n)

theorem neg (h : Expansion l q f) : Expansion l q (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (O.neg_mem O.one_mem)).mul h

theorem sub (h : Expansion l q f) (k : Expansion l q g) : Expansion l q (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Expansion l q f) (n : ℕ) : Expansion l q (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (l := l) (q := q) O.one_mem)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem prod {I : Type} {v : I → X → ℂ} (hv : ∀ i, Expansion l q (v i)) (s : Finset I) :
    Expansion l q (fun x => ∏ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (l := l) (q := q) O.one_mem)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hv i).mul ih

theorem inv [l.NeBot] (h : Expansion l q f) (ht : Tendsto f l (𝓝 c))
    (hc : c ≠ 0) (hi : c⁻¹ ∈ O) : Expansion l q (fun x => (f x)⁻¹) := by
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨c⁻¹,hi,ht.inv₀ hc,?_⟩
    apply (((Jet.const (O.neg_mem hi) n).mul (h.next ht n)).mul ih).congr'
    filter_upwards [ht.eventually_ne hc] with x hx
    dsimp only [tail]
    by_cases hq : q x = 0
    · simp [hq]
    field_simp
    ring

end Expansion

end CM
end
end ZilberPink.Legendre
