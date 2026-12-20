import ZilberPink.QuadraticSliceBudget
import ZilberPink.QuadraticSliceVariation

/-!
# A one-dimensional sufficient height estimate

The cost and number of deleted values are controlled. The
splitting, polarization and entire integral loop subgroup at
the origin are fixed before asking for a uniform estimate at 1.
-/

namespace ZilberPink.Coordinates

open Set Function Filter Precision AffinePrincipal
noncomputable section

namespace AffineLine

def UniformMovingHeight (r m : ℕ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : Mat r) (G : Subgroup (RationalChange r)) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop, ∀ (P : Finset ℂ) (h₀ : (0:ℂ) ∉ P) (h₁ : (1:ℂ) ∉ P),
    P.card ≤ m → (∀ z ∈ P, Locus.ArithmeticCost (fun _ : Fin 1 => z) k k) →
    ∀ W ∈ (ClosedFamily.plane P).movingTests r,
    let x := of 0 h₀
    let y := of 1 h₁
    W.label = a → W.Q x = Q → W.H x x = F → W.monodromyGroup x = G →
    W.pointOrbitRank y + 2 ≤ W.data.a (whole (Space P)) →
    W.intrinsicHeight ((model P).pointsOf (fun _ => y) 0) ≤ 2^(H k)

end AffineLine

namespace AffinePrincipal

open PathCover.QuadraticSlice
variable {d r : ℕ} {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include ha in
theorem exists_height_origin :
    ∃ (q : region p) (m : ℕ), (∀ i, IsAlgebraic ℚ (q.val i)) ∧ ∀ (r : ℕ) (V : Variation (obj p hp).M r),
      V ∈ (obj p hp).movingTests r →
      let z := into p q
      AffineLine.UniformMovingHeight r m V.label (V.Q z) (V.H z z) (V.monodromyGroup z) →
        ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop, ∀ x,
          V.pointOrbitRank x + 2 ≤ V.data.a (whole (obj p hp).X) →
          let Z := (obj p hp).M.pointsOf (fun _ => x) 0
          Z ∈ (obj p hp).M.chartBounded k → V.intrinsicHeight Z ≤ 2^(H k) := by
  obtain ⟨q,u,m,e,hq,_,hb⟩ := exists_bounded_slices hp ha
  refine ⟨q,m,hq,?_⟩
  rintro r V hV z ⟨H,hH,h⟩
  let l := 2*e+1
  have hl : 0 < l := by unfold l; omega
  let w := fun k : ℕ => k^l
  have hw : Tendsto w atTop atTop := tendsto_atTop.mpr fun c =>
    (eventually_ge_atTop c).mono fun k hk => hk.trans (Nat.le_self_pow hl.ne' _)
  have ht : Subpower atTop (H ∘ w) w := fun j => hw.eventually (hH j)
  refine ⟨H ∘ w,ht.of_power_scale hl (.of_forall fun _ => le_rfl),?_⟩
  filter_upwards [eventually_ge_atTop 2,hw.eventually h] with k hk h x hx Z hc
  have hle : (2+k)^e ≤ w k := calc
    _ ≤ (k^2)^e := Nat.pow_le_pow_left (by nlinarith only [hk]) _
    _ = k^(2*e) := (pow_mul _ _ _).symm
    _ ≤ w k := Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  let t := back p x
  have he : into p t = x := into_back p x
  obtain ⟨n,hn,hn',hL⟩ := hb t k (by rw [he]; exact hc)
  let a := (n:ℂ) • u
  let b := endTerm q a t
  let P := poles q a b
  let A := ClosedFamily.plane P
  let B := obj p hp
  let f : A.X → B.X := mapPlane q a b
  have hf : A.M.RegularInCharts B.M f := regular q a b
  have hg (y : A.X) : Surjective (FundamentalGroup.map hf.onPoints (A.M.point y)) := hL _
  let x₀ : A.X := AffineLine.of 0 (zero_valid q a b)
  let x₁ : A.X := AffineLine.of 1 (one_valid q a t)
  have h₀ : f x₀ = z := mapPlane_zero q a b
  have h₁ : f x₁ = x := (mapPlane_one q a t).trans he
  let W := V.pullback hf
  have hv := V.movingTests_pullback_of_loops hf hg hV
  have ha' : W.pointOrbitRank x₁ + 2 ≤ W.data.a (whole A.X) := by
    obtain ⟨_,hs,_⟩ := hV.2.2.2.2.2
    change V.pointOrbitRank (f x₁) + 2 ≤ (V.pullback hf).data.a (whole A.X)
    rwa [h₁,hs.domain_of_loops hf hg]
  have hd : W.intrinsicHeight (A.M.pointsOf (fun _ => x₁) 0) ≤ 2^(H (w k)) :=
    h P (zero_valid q a b) (one_valid q a t) hn (fun y hy => (hn' y hy).mono hle hle)
      W hv rfl (congrArg V.Q h₀) (congrArg (fun y => V.H y y) h₀)
      ((V.pullback_monodromyGroup_of_surjective hf x₀ (hg x₀)).trans (congrArg V.monodromyGroup h₀)) ha'
  have hh := V.intrinsicHeight_pullback_point hf x₁
  rw [h₁] at hh
  exact hh.ge.trans hd

end AffinePrincipal
end
end ZilberPink.Coordinates
