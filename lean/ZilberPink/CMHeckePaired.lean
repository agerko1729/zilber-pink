import ZilberPink.CMHeckeJets

/-!
# Arithmetic operations on corresponding cusp coefficients
-/

namespace ZilberPink.Legendre.CM.Paired

open Filter
open scoped Topology
noncomputable section

variable {q f g F G : ℂ → ℂ} {σ : ℂ ≃+* ℂ} {a : ℂ}

theorem congr' (h : Paired q σ f g) (hf : f =ᶠ[cusp] F) (hg : g =ᶠ[cusp] G) :
    Paired q σ F G := fun n => (h n).congr' hf hg

theorem next (h : Paired q σ f g) (ht : Tendsto f cusp (𝓝 a)) :
    Paired q σ (tail q f a) (tail q g (σ a)) := by
  intro n
  obtain ⟨c,hc,_,he⟩ := h (n+1)
  rwa [tendsto_nhds_unique hc ht] at he

theorem coeff (h : Paired q σ f g) :
    ∃ a : ℂ, Tendsto f cusp (𝓝 a) ∧ Tendsto g cusp (𝓝 (σ a)) := by
  obtain ⟨c,hc,hc',_⟩ := h 1
  exact ⟨c,hc,hc'⟩

theorem const (c : ℂ) : Paired q σ (fun _ => c) (fun _ => σ c) := PairedJet.const c

theorem one : Paired q σ (fun _ => 1) (fun _ => 1) := by
  simpa using const (σ := σ) (q := q) 1

theorem param (ht : Tendsto q cusp (𝓝 0)) (hn : ∀ z, q z ≠ 0) : Paired q σ q q := by
  rintro (_|n)
  · trivial
  refine ⟨0,ht,by rwa [map_zero],(one n).congr' ?_ ?_⟩ <;>
    exact .of_forall fun z => by simp [tail,hn z]

theorem add (h : Paired q σ f g) (k : Paired q σ F G) :
    Paired q σ (fun z => f z + F z) (fun z => g z + G z) := fun n => (h n).add (k n)

theorem mul (h : Paired q σ f g) (k : Paired q σ F G) :
    Paired q σ (fun z => f z * F z) (fun z => g z * G z) := fun n => (h n).mul (k n)

theorem neg (h : Paired q σ f g) : Paired q σ (fun z => -f z) (fun z => -g z) := by
  simpa only [map_neg,map_one,neg_one_mul] using (const (-1)).mul h

theorem sub (h : Paired q σ f g) (k : Paired q σ F G) :
    Paired q σ (fun z => f z - F z) (fun z => g z - G z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Paired q σ f g) (k : ℕ) :
    Paired q σ (fun z => f z ^ k) (fun z => g z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (σ := σ) (q := q))
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem prod {I : Type} {u v : I → ℂ → ℂ} (h : ∀ i, Paired q σ (u i) (v i)) (t : Finset I) :
    Paired q σ (fun z => ∏ i ∈ t, u i z) (fun z => ∏ i ∈ t, v i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (σ := σ) (q := q))
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem inv (h : Paired q σ f g) (hf : Tendsto f cusp (𝓝 1)) (hg : Tendsto g cusp (𝓝 1)) :
    Paired q σ (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) := by
  have he (u : ℂ → ℂ) (ht : Tendsto u cusp (𝓝 1)) :
      (fun z => -tail q u 1 z * (u z)⁻¹) =ᶠ[cusp] tail q (fun z => (u z)⁻¹) 1 := by
    filter_upwards [ht.eventually_ne one_ne_zero] with z hz
    unfold tail
    by_cases hq : q z = 0
    · simp [hq]
    field_simp
    ring
  have ht := (h.next hf).neg
  rw [map_one] at ht
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨1,by simpa using hf.inv₀ one_ne_zero,by simpa using hg.inv₀ one_ne_zero,?_⟩
    rw [map_one]
    exact ((ht n).mul ih).congr' (he f hf) (he g hg)

end
end ZilberPink.Legendre.CM.Paired
