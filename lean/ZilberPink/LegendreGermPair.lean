import ZilberPink.OUConnection
import ZilberPink.OGTest

/-!
# Transferring equations between conjugate Taylor expansions
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

structure GermPair (σ : ArithmeticAut) (f g : ℂ → ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  derivatives : ∀ n, σ (iteratedDeriv n f 0) = iteratedDeriv n g 0

variable {σ : ArithmeticAut} {f g u v : ℂ → ℂ}

theorem RationalPair.germPair {I : Type*} {x y : ℂ → I → ℂ}
    (h : RationalPair σ.toRingEquiv x y f g) (H : ConjugateODE σ.toRingEquiv x y) : GermPair σ f g :=
  ⟨(h.analytic H).1,(h.analytic H).2,h.iterated H⟩

namespace GermPair

theorem const (σ : ArithmeticAut) (a : ℂ) : GermPair σ (fun _ => a) (fun _ => σ a) := by
  refine ⟨analyticAt_const,analyticAt_const,fun n => ?_⟩
  cases n <;> simp [iteratedDeriv_const]

theorem sub (h : GermPair σ f g) (k : GermPair σ u v) :
    GermPair σ (fun z => f z - u z) (fun z => g z - v z) := by
  refine ⟨h.left.sub k.left,h.right.sub k.right,fun n => ?_⟩
  rw [iteratedDeriv_fun_sub h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_sub h.right.contDiffAt k.right.contDiffAt,map_sub,h.derivatives,k.derivatives]

theorem mul (h : GermPair σ f g) (k : GermPair σ u v) :
    GermPair σ (fun z => f z * u z) (fun z => g z * v z) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,fun n => ?_⟩
  rw [iteratedDeriv_fun_mul h.left.contDiffAt k.left.contDiffAt,
    iteratedDeriv_fun_mul h.right.contDiffAt k.right.contDiffAt,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,map_mul,map_natCast,h.derivatives,k.derivatives]

private theorem zero_germ (ha : AnalyticAt ℂ f 0) :
    (∀ᶠ t in 𝓝 0, f t = 0) ↔ ∀ n, iteratedDeriv n f 0 = 0 := by
  constructor
  · intro h n
    have he : f =ᶠ[𝓝 0] fun _ => 0 := h
    rw [he.iteratedDeriv_eq n]
    simp
  intro h
  have he : analyticOrderAt f 0 = ⊤ := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
    exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i _ => h i)
  exact analyticOrderAt_eq_top.mp he

theorem zero_iff (h : GermPair σ f g) :
    (∀ᶠ t in 𝓝 0, f t = 0) ↔ ∀ᶠ t in 𝓝 0, g t = 0 := by
  rw [zero_germ h.left,zero_germ h.right]
  exact forall_congr' fun n => by rw [← h.derivatives,map_eq_zero]

end GermPair
end ZilberPink.OrbitDescent.Jet
