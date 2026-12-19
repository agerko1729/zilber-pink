import ZilberPink.QKMonic
import ZilberPink.QKLift
import ZilberPink.QKTorsion
import Mathlib.Tactic.Ring

/-!
# A polynomial bound on nilpotence for presented modules

Induction on the number of variables uses a torsion equation of
degree at most the product of the free rank and the degree bound
on the relations. Its monic coordinate bounds both the free rank
and the degrees of relations in one fewer variable. No degree
bound on the endomorphism is needed.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

variable {ι : Type} {n : ℕ}

lemma MonicCoordinate.degree_shifts {δ : Poly (n+1)} (L : MonicCoordinate δ)
    {G : Set (ι → Poly (n+1))} {D : ℕ}
    (hG : ∀ x ∈ G, ∀ i, (x i).totalDegree ≤ D) :
    ∀ y ∈ shifts L.e L.Q G, ∀ i, (y i).totalDegree ≤ D + L.Q.natDegree := by
  rintro _ ⟨x, hx, j, rfl⟩ i
  change ((L.e (L.e.symm (Polynomial.X ^ (j : ℕ)) * x i.1) %ₘ L.Q).coeff i.2).totalDegree ≤ _
  rw [map_mul, RingEquiv.apply_symm_apply]
  have hb := (L.bounded (x i.1)).X_pow_mul j.val
  exact ((hb.remainder L.monic L.bounded_Q).coeff_le _).trans
    (Nat.add_le_add (hG x hx i.1) j.isLt.le)

def ModuleBound (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ℕ) (G : Set (ι → Poly n)),
    (∀ x ∈ G, ∀ i, (x i).totalDegree ≤ D) →
    ∀ T : Module.End (Poly n) (ι → Poly n),
      (∀ x ∈ Submodule.span (Poly n) G, T x ∈ Submodule.span (Poly n) G) →
      (∃ N : ℕ, ∀ x, (T^N) x ∈ Submodule.span (Poly n) G) →
      ∀ x, (T^((D + Fintype.card ι + 1)^(4^n))) x ∈ Submodule.span (Poly n) G

private lemma size_estimate (D r q n : ℕ) (hq : q ≤ D*r) :
    r + (D+q+r*q+1)^(4^n) ≤ (D+r+1)^(4^(n+1)) := by
  let b := D+r+1
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hr : r+1 ≤ b := by dsimp [b]; omega
  have hd : D+q+r*q+1 ≤ b^3 := by
    calc
      _ ≤ D+D*r+r*(D*r)+1 := by gcongr
      _ ≤ (D+r+1)^3 := by ring_nf; omega
  have hn : 1 ≤ 4^n := Nat.one_le_pow _ _ (by decide)
  have hp : 1 ≤ b^(3*4^n) := Nat.one_le_pow _ _ hb
  calc
    _ ≤ r + (b^3)^(4^n) := Nat.add_le_add_left (Nat.pow_le_pow_left hd _) _
    _ = r + b^(3*4^n) := by rw [pow_mul]
    _ ≤ r * b^(3*4^n) + b^(3*4^n) := by
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left r hp) _
    _ = (r+1) * b^(3*4^n) := by rw [add_mul, one_mul]
    _ ≤ b * b^(3*4^n) := Nat.mul_le_mul_right _ hr
    _ = b^(3*4^n+1) := (pow_succ' _ _).symm
    _ ≤ b^(4^(n+1)) := Nat.pow_le_pow_right hb (by rw [pow_succ]; omega)

theorem moduleBound (n : ℕ) : ModuleBound n := by
  induction n with
  | zero =>
    intro ι _ D G hG T hs hn
    obtain ⟨δ, hδ, _, hr⟩ := exists_torsion D G hG T hs hn
    let e := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    have he : e δ ≠ 0 := by simpa using hδ
    have hi : e.symm (e δ)⁻¹ * δ = 1 := by
      apply e.injective
      simp [he]
    have hh (x : ι → Poly 0) : (T^Fintype.card ι) x ∈ Submodule.span (Poly 0) G := by
      have := (Submodule.span (Poly 0) G).smul_mem (e.symm (e δ)⁻¹) (hr x)
      rwa [smul_smul, hi, one_smul] at this
    exact increase_power hh (by simp only [pow_zero, pow_one]; omega)
  | succ n ih =>
    intro ι _ D G hG T hs hn
    obtain ⟨δ, hδ, hd, hr⟩ := exists_torsion D G hG T hs hn
    obtain ⟨L⟩ := exists_monicCoordinate hδ
    have hh (x : ι → Poly (n+1)) :
        L.e.symm L.Q • (T^Fintype.card ι) x ∈ Submodule.span (Poly (n+1)) G := by
      obtain ⟨b, hb⟩ := L.multiple
      rw [hb, mul_comm, mul_smul]
      exact (Submodule.span (Poly (n+1)) G).smul_mem _ (hr _)
    have h := lift_bound L.e L.monic G hs hn hh
      (ih (D + L.Q.natDegree) (shifts L.e L.Q G) (L.degree_shifts hG))
    refine increase_power h ?_
    rw [Fintype.card_prod, Fintype.card_fin, L.degree]
    exact size_estimate D (Fintype.card ι) δ.totalDegree n hd

end

end ZilberPink.Separation.Nilpotence
