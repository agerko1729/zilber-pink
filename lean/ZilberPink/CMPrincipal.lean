import ZilberPink.CMSeries
import ZilberPink.CMModular

/-!
# Pole orders and their integral leading terms at infinity
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {q f g : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

def cleared (q : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => q z ^ n * f z

/-- The coefficient can vanish, in which case the pole order can be lowered. -/
structure Term (q : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) (a : ℂ) : Prop where
  series : Expansion cusp q (cleared q n f)
  limit : Tendsto (cleared q n f) cusp (𝓝 a)

namespace Term

theorem of_eq (h : Expansion cusp q g) (ht : Tendsto g cusp (𝓝 a))
    (he : g =ᶠ[cusp] cleared q n f) : Term q n f a :=
  ⟨h.congr' he,ht.congr' he⟩

theorem integral (h : Term q n f a) : a ∈ O := by
  obtain ⟨c,hc,ht⟩ := h.series.coeff
  rwa [tendsto_nhds_unique ht h.limit] at hc

theorem const (ha : a ∈ O) : Term q 0 (fun _ => a) a :=
  of_eq (Expansion.const ha) tendsto_const_nhds (.of_forall fun z => by simp [cleared])

theorem add (h : Term q n f a) (k : Term q n g b) : Term q n (fun z => f z + g z) (a + b) :=
  of_eq (h.series.add k.series) (h.limit.add k.limit) (.of_forall fun z => by simp [cleared,mul_add])

theorem neg (h : Term q n f a) : Term q n (fun z => -f z) (-a) :=
  of_eq h.series.neg h.limit.neg (.of_forall fun z => by simp [cleared])

theorem sub (h : Term q n f a) (k : Term q n g b) : Term q n (fun z => f z - g z) (a - b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Term q n f a) (k : Term q m g b) : Term q (n+m) (fun z => f z * g z) (a * b) :=
  of_eq (h.series.mul k.series) (h.limit.mul k.limit) (.of_forall fun z => by unfold cleared; ring)

theorem pow (h : Term q n f a) (k : ℕ) : Term q (n*k) (fun z => f z ^ k) (a ^ k) :=
  of_eq (h.series.pow k) (h.limit.pow k) (.of_forall fun z => by simp [cleared,pow_mul,mul_pow])

theorem raise (h : Term q n f a) (ht : Tendsto q cusp (𝓝 0)) (he : ∀ z, q z ≠ 0)
    (hm : n < m) : Term q m f 0 := by
  have hh := (ht.pow (m-n)).mul h.limit
  rw [zero_pow (Nat.sub_ne_zero_of_lt hm),zero_mul] at hh
  refine of_eq (((Expansion.parameter ht (.of_forall he)).pow (m-n)).mul h.series) hh ?_
  exact .of_forall fun z => by simp [cleared,← mul_assoc,← pow_add,Nat.sub_add_cancel hm.le]

theorem lower (h : Term q (n+1) f 0) (he : ∀ z, q z ≠ 0) :
    Expansion cusp q (cleared q n f) := by
  refine (h.series.next h.limit).congr' (.of_forall fun z => ?_)
  simp only [tail,cleared,sub_zero,pow_succ',mul_assoc,mul_div_cancel_left₀ _ (he z)]

end Term

end CM
end
end ZilberPink.Legendre
