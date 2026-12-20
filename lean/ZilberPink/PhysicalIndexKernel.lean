import ZilberPink.PhysicalIndexPair
import ZilberPink.PhysicalIndexDual

/-!
# A nonzero horizontal comparison from a positive residue index

The sum of the ranks of the residue differences on
the Hom spaces must be strictly less than twice
the rank of the Hom bundle. At least one direction
then admits a nonzero global polynomial comparison.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal Module
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {N M Q : PolMat r} {A B : ℂ → Mat r}

def cost (P : Finset ℂ) (d : Fin r → ℤ) (N M : PolMat r) : ℕ :=
  finrank ℂ (commutator (residues P d N) (residues P d M)).range

theorem kernel_of_positive (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (h : cost P d N M < 2*(r*r)) :
    (∃ x, x ≠ 0 ∧ op hn hm x = 0) ∨ (∃ x, x ≠ 0 ∧ op hm hn x = 0) := by
  let T := commutator (residues P d N) (residues P d M)
  let q := edgeMap P d (P.card-1)
  let L := pair.comp (edgeMap P d 0)
  apply dual_index _ _ q T L
  · exact fun x => ⟨_,(op_boundary hn hm x).symm⟩
  · exact fun x y => pair_boundary y (op hn hm x)
  · intro y he
    rw [show q (op hm hn y) = _ from op_boundary hm hn y]
    apply pair_separates
    intro X
    have hh := he X
    change pair (edgeMap P d 0 y) (commutator _ _ X) = 0 at hh
    rwa [pair_commutator,neg_eq_zero] at hh
  have hh := kernel_dimension P d
  have hk := section_dimension d
  change finrank ℂ T.range < 2*(r*r) at h
  change finrank ℂ q.ker ≤ finrank ℂ (space d (-2)) at hh
  omega

theorem horizontal_of_comparison (ha : Clears P 1 N A) (hb : Clears P 1 M B) (he : comparison P N M Q = 0) :
    Horizontal P A B (evaluate Q) := by
  intro z hz
  have ht := congrArg (fun Q => evaluate Q z) he
  change evaluate (polePolynomial P • derivative Q - (M*Q-Q*N)) z = evaluate 0 z at ht
  rw [evaluate_sub,evaluate_sub,evaluate_mul,evaluate_mul,evaluate_smul,eval_polePolynomial,
    ha z hz,hb z hz,pow_one,smul_mul_assoc,mul_smul_comm,← smul_sub,
    show evaluate 0 z = 0 from map_zero (Polynomial.evalRingHom z).mapMatrix,sub_eq_zero] at ht
  exact (hasDerivAt_evaluate Q z).congr_deriv ((smul_right_inj ((poles_ne_zero P z).mpr hz)).mp ht)

def Witness (P : Finset ℂ) (d : Fin r → ℤ) (A B : ℂ → Mat r) :=
  ∃ Q, Profile d 0 Q ∧ Q ≠ 0 ∧ Horizontal P A B (evaluate Q)

theorem witness_of_positive (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (ha : Clears P 1 N A) (hb : Clears P 1 M B) (h : cost P d N M < 2*(r*r)) :
    Witness P d A B ∨ Witness P d B A := by
  rcases kernel_of_positive hn hm h with ⟨x,hx,he⟩|⟨y,hy,he⟩
  · exact .inl ⟨x.val,mem_space.mp x.property,fun ht => hx (Subtype.ext ht),
      horizontal_of_comparison ha hb (congrArg Subtype.val he)⟩
  exact .inr ⟨y.val,mem_space.mp y.property,fun ht => hy (Subtype.ext ht),
    horizontal_of_comparison hb ha (congrArg Subtype.val he)⟩

end
end ZilberPink.Fuchsian.Physical
