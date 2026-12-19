import ZilberPink.AffinePrincipalModel
import ZilberPink.TranslatedInvariants

/-!
# An affine open for recording the original coordinates with Legendre periods
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

abbrev Index (d : ℕ) := Option (Fin d × Fin 10)

def marker : Index d → Pol d
  | none => if p = 1 then 2 else p
  | some a => X a.1 + C (a.2.val : ℂ)

theorem marker_some (v : Vec d) (i : Fin d) (j : Fin 10) :
    eval v (marker p (some (i,j))) = Translates.shift (v i) j := by simp [marker,Translates.shift]

theorem marker_ne (hp : p ≠ 0) (a : Index d) : marker p a ≠ 0 ∧ marker p a ≠ 1 := by
  cases a with
  | none =>
    by_cases h : p = 1
    · simp only [marker,if_pos h]
      norm_num
    exact ⟨by simpa only [marker,if_neg h] using hp,by simpa only [marker,if_neg h] using h⟩
  | some a =>
    have h : eval (fun _ => 2 - (a.2.val : ℂ)) (marker p (some a)) = 2 := by simp [marker]
    constructor <;> intro he <;> rw [he] at h <;> norm_num at h

def cut : Pol d := ∏ a : Index d, marker p a * (marker p a - 1)

theorem cut_ne (hp : p ≠ 0) : cut p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => mul_ne_zero (marker_ne p hp a).1 (sub_ne_zero.mpr (marker_ne p hp a).2)

theorem mem_cut (v : Vec d) : v ∈ region (cut p) ↔
    ∀ a, eval v (marker p a) ≠ 0 ∧ eval v (marker p a) ≠ 1 := by
  simp only [region,cut,mem_setOf_eq,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,
    map_mul,map_sub,map_one,mul_ne_zero_iff,sub_ne_zero]

theorem good (v : region (cut p)) (i : Fin d) : v.val i ∈ Translates.good := by
  intro j
  rw [← marker_some p]
  exact (mem_cut p v.val).mp v.property (some (i,j))

theorem subset : region (cut p) ⊆ region p := by
  intro v hv
  have h := ((mem_cut p v).mp hv none).1
  by_cases he : p = 1
  · simp [region,he]
  simpa only [marker,if_neg he,region,mem_setOf_eq] using h

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
