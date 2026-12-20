import ZilberPink.PhysicalIndexBoundary

/-!
# The connection on the Hom bundle in split coordinates

The values at finite punctures are scaled by the same
nonzero factors for both systems. At infinity the
diagonal correction comes from the splitting degree.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {N M Q : PolMat r}

def comparison (P : Finset ℂ) (N M : PolMat r) : PolMat r →ₗ[ℂ] PolMat r where
  toFun Q := polePolynomial P • derivative Q - (M*Q-Q*N)
  map_add' U V := by
    rw [show derivative (U+V) = derivative U + derivative V from
      Matrix.ext fun _ _ => map_add Polynomial.derivative _ _,smul_add,add_mul,mul_add]
    abel
  map_smul' c U := by
    rw [show derivative (c • U) = c • derivative U from
      Matrix.ext fun _ _ => map_smul Polynomial.derivative _ _,
      smul_comm,mul_smul_comm,smul_mul_assoc,← smul_sub,← smul_sub]
    rfl

theorem profile_comparison (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (hq : Profile d 0 Q) : Profile d (P.card-1) (comparison P N M Q) := by
  have h := hq.deriv.smul (q := polePolynomial P) (n := P.card)
    (fun _ => by exact_mod_cast denominator_degree P)
  rw [show (P.card:ℤ)+(0-1)=P.card-1 by omega] at h
  have hi := hm.mul hq
  have hj := hq.mul hn
  rw [add_zero] at hi
  rw [zero_add] at hj
  exact h.sub (hi.sub hj)

def op (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M) :
    space d 0 →ₗ[ℂ] space d (P.card-1) :=
  ((comparison P N M).comp (space d 0).subtype).codRestrict (space d (P.card-1))
    (fun x => mem_space.mpr (profile_comparison hn hm (mem_space.mp x.property)))

def residues (P : Finset ℂ) (d : Fin r → ℤ) (N : PolMat r) : Edge P r :=
  fun t => t.elim (top d (P.card-1) N - LogDegree.indices d) (fun z => evaluate N z.val)

def commutator (A B : Edge P r) : Edge P r →ₗ[ℂ] Edge P r where
  toFun X := X*A - B*X
  map_add' _ _ := by rw [add_mul,mul_add,add_sub_add_comm]
  map_smul' _ _ := by rw [smul_mul_assoc,mul_smul_comm,← smul_sub]; rfl

theorem comparison_boundary (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (hq : Profile d 0 Q) : boundary P d (P.card-1) (comparison P N M Q) =
      commutator (residues P d N) (residues P d M) (boundary P d 0 Q) := by
  funext t
  cases t with
  | some z =>
    change evaluate (polePolynomial P • derivative Q - (M*Q-Q*N)) z.val =
      evaluate Q z.val * evaluate N z.val - evaluate M z.val * evaluate Q z.val
    rw [evaluate_sub,evaluate_sub,evaluate_mul,evaluate_mul,evaluate_smul,eval_polePolynomial,
      show poles P z.val = 0 from not_ne_iff.mp fun ht => (poles_ne_zero _ _).mp ht z.property,zero_smul,zero_sub,neg_sub]
  | none =>
    change top d (P.card-1) (polePolynomial P • derivative Q - (M*Q-Q*N)) =
      top d 0 Q * (top d (P.card-1) N - _) - (top d (P.card-1) M - _) * top d 0 Q
    have hi := top_mul hm hq
    have hj := top_mul hq hn
    rw [add_zero] at hi
    rw [zero_add] at hj
    rw [map_sub,map_sub,hi,hj,top_derivative (P := P) hq,mul_sub,sub_mul]
    abel

theorem op_boundary (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (x : space d 0) : edgeMap P d (P.card-1) (op hn hm x) =
      commutator (residues P d N) (residues P d M) (edgeMap P d 0 x) :=
  comparison_boundary hn hm (mem_space.mp x.property)

end
end ZilberPink.Fuchsian.Physical
