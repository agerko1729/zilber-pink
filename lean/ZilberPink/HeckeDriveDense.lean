import ZilberPink.HeckeDriveSheet
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Density for an arbitrary infinite set of Hecke degrees

Composition on the right with an integral modular
transformation supplies any rational denominator slope.
Density of these slopes gives all real parameters with
positive derivative and no pole at the origin.
-/

namespace ZilberPink.Legendre.HeckeDrive

open Set CM MatrixGroups Filter
open scoped Topology
noncomputable section

private def den (g : SL(2,ℤ)) (P : Param) := (g 1 1 : ℝ) + P.2.2 * (g 0 1 : ℝ)
private def turn (g : SL(2,ℤ)) (P : Param) : Param :=
  (P.1 / den g P ^ 2, P.2.1 + P.1 * g 0 1 / den g P, ((g 1 0 : ℝ) + P.2.2 * g 0 0) / den g P)

private theorem compose (a b c d u v w z : ℂ) (he : a*d-b*c=1) (h₁ : d+w*b ≠ 0) (h₂ : c*z+d ≠ 0)
    (h₃ : 1 + (c+w*a) / (d+w*b) * z ≠ 0) :
    v + u * b / (d+w*b) + u / (d+w*b)^2 * z / (1 + (c+w*a)/(d+w*b)*z) =
      v + u * ((a*z+b)/(c*z+d)) / (1 + w*((a*z+b)/(c*z+d))) := by
  let D := d+w*b
  let A := c+w*a
  let N := D+A*z
  have hd : D ≠ 0 := h₁
  have hl : 1 + A / D * z = N / D := by unfold N;field_simp
  generalize hj : c*z+d = E at h₂ ⊢
  have hr : 1 + w * ((a*z+b)/(c*z+d)) = N / (c*z+d) := by rw [hj];field_simp;rw [← hj];dsimp only [N,D,A];ring
  rw [hj] at hr
  have hn : N ≠ 0 := fun hh => h₃ (by change 1 + A / D * z = 0; rw [hl,hh,zero_div])
  change v + u*b/D + u/D^2*z/(1+A/D*z) = _
  rw [hl,hr]
  field_simp
  dsimp only [N,A,D]
  linear_combination -u*z*he

private theorem onSheet_turn (g : SL(2,ℤ)) {n : ℕ} {P : Param} (h : OnSheet n P) (hd : den g P ≠ 0) :
    OnSheet n (turn g P) := by
  refine ⟨div_pos h.1 (sq_pos_of_ne_zero hd),fun z hz => ?_⟩
  have hg : 0 < (g:MatZ).det := by rw [g.property];exact zero_lt_one
  obtain ⟨t,ht,he⟩ := h.2 _ (frac_pos hg hz)
  have hk : run (turn g P) z = run P (frac g z) := by
    have hm := g.property
    rw [Matrix.det_fin_two] at hm
    have h₁ : ((den g P : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have h₂ := row_ne hg hz
    have h₃ := den_ne (turn g P) hz
    unfold run turn den frac row
    dsimp only [turn,den] at h₁ h₃
    push_cast at h₁ h₃ ⊢
    apply compose _ _ _ _ _ _ _ _ _ h₁ h₂ h₃
    exact_mod_cast hm
  refine ⟨t,ht,?_⟩
  rw [he,hk]
  simp only [value,Delta.modular_J.frac g hz]

private theorem rational_turn (g : SL(2,ℤ)) {P : Param} (h : Rational P) : Rational (turn g P) := by
  obtain ⟨a,b,c,rfl⟩ := h
  let d : ℚ := g 1 1 + c * g 0 1
  exact ⟨a/d^2,b+a*g 0 1/d,(g 1 0+c*g 0 0)/d,by simp [turn,den,d]⟩

private theorem turn_mem {N : Set ℕ} (g : SL(2,ℤ)) {P : Param} (h : P ∈ closure (sheets N))
    (hd : den g P ≠ 0) : turn g P ∈ closure (sheets N) := by
  have hc : Continuous (den g) := by unfold den;fun_prop
  have hq : ContinuousAt (turn g) P := by
    unfold turn
    have he := pow_ne_zero 2 hd
    fun_prop
  apply mem_closure_iff_frequently.mpr
  refine hq.frequently ?_
  refine ((mem_closure_iff_frequently.mp h).and_eventually (hc.continuousAt.eventually_ne hd)).mono ?_
  rintro Q ⟨⟨hr,n,hn,hp,hh⟩,hQ⟩
  exact ⟨rational_turn g hr,n,hn,hp,onSheet_turn g hh hQ⟩

private theorem rational_mem {N : Set ℕ} (hN : N.Infinite) {u : ℝ} (hu : 0 < u) (v : ℝ) (q : ℚ) :
    (u,v,(q:ℝ)) ∈ closure (sheets N) := by
  obtain ⟨a,b,he⟩ := q.isCoprime_num_den
  let g : SL(2,ℤ) := ⟨!![b,-a;q.num,(q.den:ℤ)],by simp [Matrix.det_fin_two];linarith⟩
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  let P : Param := (u * (q.den:ℝ)^2,v + u * q.den * a,0)
  have ht : den g P = q.den := by simp [den,g,P]
  have hr : turn g P = (u,v,(q:ℝ)) := by
    unfold turn
    rw [ht]
    simp [g,P,Rat.cast_def,hd]
    field_simp
    ring
  rw [← hr]
  exact turn_mem g (triangular hN (mul_pos hu (sq_pos_of_ne_zero hd)) _) (ht.symm ▸ hd)

theorem dense {N : Set ℕ} (hN : N.Infinite) {P : Param} (hP : 0 < P.1) : P ∈ closure (sheets N) := by
  have hc : IsClosed {t : ℝ | (P.1,P.2.1,t) ∈ closure (sheets N)} := isClosed_closure.preimage (by fun_prop)
  have hs : range (fun q : ℚ => (q:ℝ)) ⊆ {t : ℝ | (P.1,P.2.1,t) ∈ closure (sheets N)} :=
    range_subset_iff.mpr (fun q => rational_mem hN hP P.2.1 q)
  exact closure_minimal hs hc (Rat.denseRange_cast P.2.2)

end
end ZilberPink.Legendre.HeckeDrive
