import ZilberPink.MixedWordsFricke

/-!
# Closure under word operations on three unit quaternions
-/

namespace ZilberPink.Fuchsian.MixedWords

open Quaternion FrickeSpin
noncomputable section

variable {a b c x y : H}

private theorem add (h : Algebraic b c x) (h' : Algebraic b c y) : Algebraic b c (x+y) := by
  simp only [Algebraic,add_mul,re_add]
  exact ⟨h.1.add h'.1,h.2.1.add h'.2.1,h.2.2.1.add h'.2.2.1,h.2.2.2.add h'.2.2.2⟩

private theorem sub (h : Algebraic b c x) (h' : Algebraic b c y) : Algebraic b c (x-y) := by
  simp only [Algebraic,sub_mul,re_sub]
  exact ⟨h.1.sub h'.1,h.2.1.sub h'.2.1,h.2.2.1.sub h'.2.2.1,h.2.2.2.sub h'.2.2.2⟩

private theorem scale {d : ℂ} (h : IsAlgebraic ℚ d) (h' : Algebraic b c y) : Algebraic b c (d • y) := by
  simp only [Algebraic,pull_left,re_smul,smul_eq_mul]
  exact ⟨h.mul h'.1,h.mul h'.2.1,h.mul h'.2.2.1,h.mul h'.2.2.2⟩

def Words (a b c x : H) : Prop := Algebraic b c x ∧ Algebraic b c (x*a)

theorem Words.star {u : H} (h : Words a b c x) (h' : Words a b c (x*u))
    (hu : IsAlgebraic ℚ u.re) : Words a b c (x*star u) := by
  refine ⟨h.1.star_step h'.1 hu,?_⟩
  rw [star_formula,mul_sub,pull_right,mul_one,sub_mul,pull_left]
  exact sub (scale (two.mul hu) h.2) h'.2

theorem Words.first (h : Words a b c x) (ha : normSq a = 1) (ha' : IsAlgebraic ℚ a.re) :
    Words a b c (x*a) := by
  refine ⟨h.2,?_⟩
  have hk : a*a = (2*a.re) • a-1 := by
    simpa only [mul_one,star_one] using sandwich a 1 ha
  rw [mul_assoc,hk,mul_sub,pull_right,mul_one]
  exact sub (scale (two.mul ha') h.2) h.1

private theorem swap (q p : H) :
    p*q = (2*q.re) • p + (2*p.re) • q + (2*(q*p).re-4*q.re*p.re) • (1 : H) - q*p := by
  ext <;> simp <;> ring

theorem Words.step {u : H} (h : Words a b c x) (ha : IsAlgebraic ℚ a.re) (hu : IsAlgebraic ℚ u.re)
    (hp : IsAlgebraic ℚ (a*u).re) (he : ∀ v, Algebraic b c v → Algebraic b c (v*u)) :
    Words a b c (x*u) := by
  refine ⟨he _ h.1,?_⟩
  rw [mul_assoc,swap a u,mul_sub,mul_add,mul_add,pull_right,pull_right,pull_right,mul_one,← mul_assoc]
  exact sub (add (add (scale (two.mul ha) (he _ h.1)) (scale (two.mul hu) h.2))
    (scale ((two.mul hp).sub ((four.mul ha).mul hu)) h.1)) (he _ h.2)

end
end ZilberPink.Fuchsian.MixedWords
