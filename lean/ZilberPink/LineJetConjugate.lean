import ZilberPink.LineJetFlat
import ZilberPink.LineJetOperation
import ZilberPink.GaugeLineConjugate

/-! Transfer of horizontality of the bracket by conjugating derivatives, without
applying a discontinuous field automorphism to an analytic germ. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet.Flow

open Filter Coordinates OrbitDescent.Jet Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {x : ℂ} {A B : FilteredLine.Data r}
    {F : Flow A x} {G : Flow B x} {σ : ArithmeticAut}

theorem transfer {f g h k : ℂ → ℂ} (H : ConjugateODE σ.toRingEquiv F.state G.state)
    (a : F.Pair G σ f g) (b : F.Pair G σ h k) (e : f =ᶠ[𝓝 0] h) : g =ᶠ[𝓝 0] k := by
  have c := RationalPair.add a (RationalPair.neg b)
  have h₀ : (fun t => f t + -h t) =ᶠ[𝓝 0] (fun _ => 0) := e.mono fun _ hh => by simp only [hh,add_neg_cancel]
  have hh := (c.analytic H).2
  have ht : analyticOrderAt (fun t => g t + -k t) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
    apply hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh).mpr ?_)
    intro i _
    rw [← c.iterated H i,h₀.iteratedDeriv_eq i]
    simp
  exact (analyticOrderAt_eq_top.mp ht).mono fun _ hv => sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hv)

private def VPair (F : Flow A x) (G : Flow B x) (σ : ArithmeticAut) (u v : ℂ → Coordinates.Vec r) :=
  ∀ i, F.Pair G σ (fun t => u t i) (fun t => v t i)

private theorem pair_mulVec {C D : ℂ → Mat r} {u v : ℂ → Coordinates.Vec r}
    (h : ∀ i j, F.Pair G σ (fun t => C t i j) (fun t => D t i j)) (k : VPair F G σ u v) :
    VPair F G σ (fun t => (C t).mulVec (u t)) (fun t => (D t).mulVec (v t)) :=
  fun i => RationalPair.sum Finset.univ _ _ fun j _ => RationalPair.mul (h i j) (k j)

private theorem pair_bracket {z : ℂ → ℂ} {u v w y : ℂ → Coordinates.Vec r}
    (h : ∀ k i j, F.Pair G σ (fun t => A (some k) (z t) i j) (fun t => B (some k) (z t) i j))
    (p : VPair F G σ u v) (q : VPair F G σ w y) :
    VPair F G σ (fun t => bracket A (z t) (u t) (w t)) (fun t => bracket B (z t) (v t) (y t)) := by
  intro i
  simp only [bracket,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact RationalPair.sum Finset.univ _ _ fun k _ => RationalPair.mul (p k) (pair_mulVec (h k) q i)

theorem Flat.acted (hf : F.Flat) (σ : ArithmeticAut) (G : Flow (act A σ) x)
    (ha : RationalInParameter P A) (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    G.Flat := by
  let e := (1 : Mat r).col
  have he (j) : VPair F G σ (fun _ => e j) (fun _ => e j) := by
    intro i
    have h : σ (e j i) = e j i := by simp only [e,col_apply,one_apply]; split <;> simp
    have hp : F.Pair G σ (fun _ => e j i) (fun _ => σ (e j i)) := RationalPair.const _
    rwa [h] at hp
  have hc (k i j) : F.Pair G σ (fun _ => A (some k) x i j) (fun _ => act A σ (some k) x i j) := by
    change F.Pair G σ _ (fun _ => σ (A (some k) (σ.symm x) i j))
    rw [ArithmeticAut.fix σ.symm hq]
    exact RationalPair.const _
  have hd := F.direct_pair G σ
  have ht (j k i) : ∀ᶠ t in 𝓝 0,
      (G.direct t).mulVec (bracket (act A σ) x (e j) (e k)) i =
        bracket (act A σ) (x+t) ((G.direct t).mulVec (e j)) ((G.direct t).mulVec (e k)) i := by
    have hl := pair_mulVec hd (pair_bracket (z := fun _ => x) hc (he j) (he k)) i
    have hr := pair_bracket (z := fun t => x+t) (fun l => F.coefficient G ha hp hx σ (some l))
      (pair_mulVec hd (he j)) (pair_mulVec hd (he k)) i
    apply transfer (F.ode σ G ha hp hx hq) hl hr
    exact ((translate x).eventually hf).mono fun _ hh => congrFun (hh (e j) (e k)) i
  apply untranslate
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr (ht j k)] with t hh
  exact bracketMap_of_cols (Q := 1) (by simp) fun j k => funext (hh j k)

end
end ZilberPink.Fuchsian.FilteredLine.LineJet.Flow
