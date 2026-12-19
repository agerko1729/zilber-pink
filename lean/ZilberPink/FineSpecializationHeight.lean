import ZilberPink.FineRootHeight
import ZilberPink.FineEvalHeight
import ZilberPink.AASBounds

/-!
# Lifting heights through a low relation
-/

namespace ZilberPink.Precision

open Separation MvPolynomial Filter
noncomputable section

variable {n b H : ℕ} {K L : CoeffField} [NumberField L]

def liftCost (n b : ℕ) := b*(1 + 2*((b+1)^n*(4*b+1)))

theorem subpower_liftCost {l : Filter ℕ} {b u : ℕ → ℕ} (hu : Tendsto u l atTop) (hb : Subpower l b u) (n : ℕ) :
    Subpower l (fun a => liftCost n (b a)) u := by
  have h := subpower_const hu 1
  have ht := ((hb.add hu h).pow n).mul (((subpower_const hu 4).mul hb).add hu h)
  exact hb.mul (h.add hu ((subpower_const hu 2).mul ht))

theorem heightLE_specialization {p : JetRing (n+1)} (hp : p.totalDegree ≤ b) {D : ℕ}
    (hd : 0 < D) (hd' : D ≤ 2^b) (hc : ClearPoly K D b p) (hle : K ≤ L)
    {t : Fin n → L} (ht : ∀ i, HeightLE (t i) H) {z : L}
    (hn : specializeHead p (algebraMap L ℂ ∘ t) ≠ 0)
    (he : (specializeHead p (algebraMap L ℂ ∘ t)).eval (algebraMap L ℂ z) = 0) :
    HeightLE z (liftCost n b * (1+H)) := by
  have hc' : ClearPoly L D b p := fun e => (hc e).of_le hle
  obtain ⟨q,hq,hdeg,hq'⟩ := hc'.exists_preimage hd hd'
  let f := finSuccEquiv L n q
  let s := f.map (eval t)
  have hf (i) : (finSuccEquiv ℂ n p).coeff i = (f.coeff i).map (algebraMap L ℂ) := by
    ext e
    simp only [hq,f,finSuccEquiv_coeff_coeff,coeff_map]
  have hs : specializeHead p (algebraMap L ℂ ∘ t) = s.map (algebraMap L ℂ) := by
    ext i
    simp only [specializeHead,s,Polynomial.coeff_map,hf]
    exact (MvPolynomial.map_eval _ _ _).symm
  have hz : s.eval z = 0 := by
    rw [hs,Polynomial.eval_map_apply] at he
    exact (map_eq_zero_iff _ (algebraMap L ℂ).injective).mp he
  have hs' : s ≠ 0 := fun h => hn (by rw [hs,h,Polynomial.map_zero])
  have hqdeg := hdeg.le.trans hp
  have hsd : s.natDegree ≤ b := by
    apply Polynomial.natDegree_map_le.trans
    rw [show f = finSuccEquiv L n q from rfl,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans hqdeg
  have hu (i) : HeightLE (s.coeff i) ((b+1)^n * (b+b+b + b*H + 1)) := by
    rw [show s = _ from rfl,Polynomial.coeff_map]
    apply HeightLE.value _ _ ht
    · intro e
      simp only [f,finSuccEquiv_coeff_coeff]
      exact hq' _
    by_cases hi : f.coeff i = 0
    · simp [hi]
    exact ((Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le q i hi)).trans hqdeg
  refine (HeightLE.of_root hs' hsd hu hz).mono ?_
  unfold liftCost
  rw [mul_assoc b,← two_mul]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul,mul_assoc 2,mul_assoc ((b+1)^n)]
  gcongr
  · omega
  nlinarith

end
end ZilberPink.Precision
