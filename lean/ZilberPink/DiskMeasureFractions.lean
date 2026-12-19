import ZilberPink.DiskMeasureDivisor

/-!
# Orders on the rational function field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

abbrev K (n : ℕ) := FractionRing (ZPoly n)
def incl (n : ℕ) := algebraMap (ZPoly n) (K n)

theorem inj : Function.Injective (incl n) := IsFractionRing.injective _ _
theorem map_ne {p : ZPoly n} (hp : p ≠ 0) : incl n p ≠ 0 :=
  fun h => hp (inj (h.trans (map_zero _).symm))

structure Representation (x : K n) where
  num : ZPoly n
  den : ZPoly n
  hn : den ≠ 0
  eq : incl n num / incl n den = x

def rep (x : K n) : Representation x := Classical.choice (by
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (ZPoly n) x
  exact ⟨⟨p,q,nonZeroDivisors.ne_zero hq,he⟩⟩)

variable {x y : K n}

theorem Representation.nonzero (h : x ≠ 0) (r : Representation x) : r.num ≠ 0 := by
  intro he
  apply h
  rw [← r.eq,he,map_zero,zero_div]

def orders (x : K n) := divisor (rep x).num - divisor (rep x).den

theorem Representation.orders_eq (r : Representation x) (h : x ≠ 0) : orders x = divisor r.num - divisor r.den := by
  let s := rep x
  have he := (div_eq_div_iff (map_ne s.hn) (map_ne r.hn)).mp (s.eq.trans r.eq.symm)
  rw [← map_mul,← map_mul] at he
  have hh := congrArg divisor (inj he)
  rw [divisor_mul (s.nonzero h) r.hn,divisor_mul (r.nonzero h) s.hn] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr hh

theorem orders_incl {p : ZPoly n} (hp : p ≠ 0) : orders (incl n p) = divisor p := by
  let r : Representation (incl n p) := ⟨p,1,one_ne_zero,by simp⟩
  rw [r.orders_eq (map_ne hp)]
  simp [r]

@[simp] theorem orders_one : orders (1 : K n) = 0 := by
  rw [← map_one (incl n),orders_incl one_ne_zero,divisor_one]

theorem orders_mul (hx : x ≠ 0) (hy : y ≠ 0) : orders (x*y) = orders x + orders y := by
  let r := rep x
  let s := rep y
  let t : Representation (x*y) := ⟨r.num*s.num,r.den*s.den,mul_ne_zero r.hn s.hn,by
    rw [map_mul,map_mul,← div_mul_div_comm,r.eq,s.eq]⟩
  rw [r.orders_eq hx,s.orders_eq hy,t.orders_eq (mul_ne_zero hx hy)]
  dsimp only [t]
  rw [divisor_mul (r.nonzero hx) (s.nonzero hy),divisor_mul r.hn s.hn]
  abel

theorem min_le_orders_add (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) (v : Option (ZPoly n)) :
    min (place v (orders x)) (place v (orders y)) ≤ place v (orders (x+y)) := by
  let r := rep x
  let s := rep y
  let t : Representation (x+y) := ⟨r.num*s.den+r.den*s.num,r.den*s.den,mul_ne_zero r.hn s.hn,by
    rw [map_add,map_mul,map_mul,map_mul,← div_add_div _ _ (map_ne r.hn) (map_ne s.hn),r.eq,s.eq]⟩
  have h := min_le_divisor_add (mul_ne_zero (r.nonzero hx) s.hn) (mul_ne_zero r.hn (s.nonzero hy)) (t.nonzero hz) v
  rw [divisor_mul (r.nonzero hx) s.hn,divisor_mul r.hn (s.nonzero hy),map_add,map_add] at h
  rw [r.orders_eq hx,s.orders_eq hy,t.orders_eq hz]
  dsimp only [t]
  rw [divisor_mul r.hn s.hn,map_sub,map_sub,map_sub,map_add]
  omega

end FunctionField
end
end ZilberPink.Precision.DiskMoments
