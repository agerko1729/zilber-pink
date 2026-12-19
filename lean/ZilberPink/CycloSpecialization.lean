import ZilberPink.CycloNoFactor
import ZilberPink.CycloFactorSupport

/-!
# Cyclotomic Hilbert irreducibility at prime conductor

For a fixed number field and a monic equation
irreducible after every positive power
substitution in the parameter, all primitive
roots of sufficiently large prime order give
irreducible specializations over the compositum.
This is a restricted form of a result of
Dvornicich and Zannier.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField}

def join (E : CoeffField) (ζ : ℂ) := E ⊔ field ζ

def parameter (E : CoeffField) (ζ : ℂ) : join E ζ :=
  ⟨ζ,(show field ζ ≤ join E ζ from le_sup_right) (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩

def specialize (F : Polynomial (Polynomial E)) (ζ : ℂ) : Polynomial (join E ζ) :=
  F.map (eval₂RingHom (IntermediateField.inclusion (show E ≤ join E ζ from le_sup_left)).toRingHom (parameter E ζ))

theorem view_specialize (F : Polynomial (Polynomial E)) (ζ : ℂ) :
    (specialize F ζ).map (algebraMap (join E ζ) ℂ) = atValue F ζ := by
  ext i
  simp only [specialize,atValue,coeff_map]
  change (algebraMap _ ℂ) ((F.coeff i).eval₂ _ (parameter E ζ)) = _
  rw [hom_eval₂]
  rfl

theorem Primitive.contains_join (P : Primitive E) (ζ : ℂ) :
    join E ζ ≤ (P.extend (field ζ)).restrictScalars ℚ := by
  refine sup_le ?_ (fun y hy => IntermediateField.algebraMap_mem _ (⟨y,hy⟩ : field ζ))
  conv_lhs => rw [← P.generate]
  exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (IntermediateField.subset_adjoin (field ζ) _ (Set.mem_singleton (P.a:ℂ))))

variable [NumberField E] {F : Polynomial (Polynomial E)}

theorem irreducible_specialization (hm : F.Monic) (hd : 0 < F.natDegree)
    (hi : ∀ k : ℕ, 0 < k → Irreducible (pull F k)) :
    ∃ B : ℕ, ∀ p > B, Nat.Prime p → ∀ ζ : ℂ, IsPrimitiveRoot ζ p → Irreducible (specialize F ζ) := by
  classical
  obtain ⟨P⟩ := exists_primitive E
  obtain ⟨b,hb⟩ := P.factor_support hm hd
  obtain ⟨B,hB⟩ := exclude_sparse hm hi (b+b)
  refine ⟨B,fun p hp' hp ζ hζ => ?_⟩
  let K := join E ζ
  let φ := algebraMap K ℂ
  have hmon : (specialize F ζ).Monic := hm.map _
  have hdeg : (specialize F ζ).natDegree = F.natDegree := hm.natDegree_map _
  apply hmon.irreducible_iff_natDegree.mpr
  refine ⟨fun he => ?_,fun g h hg hh he => ?_⟩
  · rw [he,natDegree_one] at hdeg
    omega
  by_contra! hn
  have hs (f : Polynomial K) (i : ℕ) : (f.map φ).coeff i ∈ P.extend (field ζ) := by
    rw [coeff_map]
    exact P.contains_join ζ (f.coeff i).property
  have ht : g.map φ * h.map φ = atValue F ζ := by rw [← Polynomial.map_mul,he]; exact view_specialize _ _
  obtain ⟨S,hS,hg'⟩ := hb hp hζ (hg.map φ) (hh.map φ) ht (hs g)
  obtain ⟨T,hT,hh'⟩ := hb hp hζ (hh.map φ) (hg.map φ) ((mul_comm _ _).trans ht) (hs h)
  have hcard := (Finset.card_union_le S T).trans (Nat.add_le_add hS hT)
  exact hB p hp' hp ζ hζ (S ∪ T) hcard (g.map φ) (h.map φ)
    (fun i => powers_mono Finset.subset_union_left (hg' i)) (fun i => powers_mono Finset.subset_union_right (hh' i))
    (by rw [hg.natDegree_map]; omega) (by rw [hh.natDegree_map]; omega) ht

end
end ZilberPink.CycloSpecialization
