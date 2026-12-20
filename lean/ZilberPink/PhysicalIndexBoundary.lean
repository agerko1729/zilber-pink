import ZilberPink.PhysicalIndexLeading
import ZilberPink.PhysicalIndexSpace

/-!
# Evaluation at the punctures and at infinity

A vanishing boundary value for a form of profile m-1
forces divisibility by the common denominator and
an extra order of vanishing at infinity.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal Module
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ}

abbrev Points (P : Finset ℂ) := Option ↥P
abbrev Edge (P : Finset ℂ) (r : ℕ) := Points P → Mat r

def boundary (P : Finset ℂ) (d : Fin r → ℤ) (m : ℤ) : PolMat r →ₗ[ℂ] Edge P r where
  toFun Q t := t.elim (top d m Q) (fun z => evaluate Q z.val)
  map_add' Q R := by
    funext t
    cases t with
    | none => exact map_add (top d m) Q R
    | some z => exact map_add (Polynomial.evalRingHom z.val).mapMatrix Q R
  map_smul' c Q := by
    funext t
    cases t with
    | none => exact map_smul (top d m) c Q
    | some z => exact Matrix.ext fun i j => Polynomial.eval_smul ..

def edgeMap (P : Finset ℂ) (d : Fin r → ℤ) (m : ℤ) := (boundary P d m).comp (space d m).subtype

private theorem pole_dvd {f : Polynomial ℂ} (he : ∀ z ∈ P, f.eval z = 0) : polePolynomial P ∣ f := by
  by_cases hz : f = 0
  · rw [hz]; exact dvd_zero _
  have hi : P ⊆ f.roots.toFinset := by
    intro z ht
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hz]
    exact he z ht
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hi).trans
    ((Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.dedup_le _))).trans f.prod_multiset_X_sub_C_dvd)

theorem divide_boundary {Q : PolMat r} (h : Profile d (P.card-1) Q)
    (he : boundary P d (P.card-1) Q = 0) :
    ∃ R : PolMat r, Profile d (-2) R ∧ Q = polePolynomial P • R := by
  have hf (i j : Fin r) : polePolynomial P ∣ Q i j :=
    pole_dvd fun z hz => congrArg (fun M => M (some ⟨z,hz⟩) i j) he
  choose R hR using hf
  have hd : (polePolynomial P).natDegree = P.card := by simp [polePolynomial]
  have hp : polePolynomial P ≠ 0 := by
    intro hn
    have ht := top_poles P
    rw [hn,Polynomial.coeff_zero] at ht
    exact zero_ne_one ht
  refine ⟨R,fun i j hn => ?_,Matrix.ext hR⟩
  have hk : Q i j ≠ 0 := (hR i j).trans_ne (mul_ne_zero hp hn)
  have ht : (Q i j).coeff ((P.card:ℤ)-1+d i-d j).toNat = 0 :=
    congrArg (fun M => M none i j) he
  have hv : (Q i j).natDegree ≠ ((P.card:ℤ)-1+d i-d j).toNat := fun hu =>
    Polynomial.leadingCoeff_ne_zero.mpr hk (by rwa [← hu] at ht)
  have hh := h i j hk
  have hg : (Q i j).natDegree = P.card + (R i j).natDegree := by
    rw [hR,Polynomial.natDegree_mul hp hn,hd]
  omega

theorem kernel_dimension (P : Finset ℂ) (d : Fin r → ℤ) :
    finrank ℂ (edgeMap P d (P.card-1)).ker ≤ finrank ℂ (space d (-2)) := by
  let S := space d ((P.card:ℤ)-1)
  let L : PolMat r →ₗ[ℂ] PolMat r :=
    { toFun := fun v => polePolynomial P • v
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun _ _ => smul_comm _ _ _ }
  have h : (edgeMap P d (P.card-1)).ker.map S.subtype ≤ (space d (-2)).map L := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨R,hR,he⟩ := divide_boundary (mem_space.mp v.property) hv
    exact ⟨R,mem_space.mpr hR,he.symm⟩
  rw [← Submodule.finrank_map_subtype_eq S]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

end
end ZilberPink.Fuchsian.Physical
