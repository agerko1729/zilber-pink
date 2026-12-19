import ZilberPink.OrbitPacketsGeneric

/-!
# The finite field extension above an arithmetic prime
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates DiskObstruction FunctionField Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

variable (π : Fin n → Fin q)

theorem projection_injective_zeros {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, ∃ v ∈ Zeros E P, v ∘ π = z) : Function.Injective (proj E P π) := by
  refine (injective_iff_map_eq_zero (proj E P π)).mpr fun p hp => ?_
  by_contra hn
  have hi : Function.Injective (cast n) := map_injective (Int.castRingHom ℂ) Int.cast_injective
  have he : cast n p ≠ 0 := fun hh => hn (hi (hh.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hne
  obtain ⟨t,ht,ht'⟩ := ((PrimeChart.frequently_eval_ne he z).and_eventually (ho.mem_nhds hz)).exists
  obtain ⟨v,hv,hv'⟩ := h t ht'
  obtain ⟨σ,hσ⟩ := ev_zeros E P hv
  have he' : σ.toRingHom ∘ coord E P ∘ π = t := by
    change (σ ∘ coord E P) ∘ π = t
    rwa [hσ]
  exact ht (by rw [← he',← eval_proj,hp,map_zero])

variable [NumberField E]

theorem exists_field_zeros (hE : Gaussian.field ≤ E) {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ Zeros E P, v ∘ π = z) (d : ℕ)
    (hc : ∀ z ∈ U, ∃ s : Finset (Vec q), s.card ≤ d ∧ ∀ v, Generic E P v → v ∘ π = z → v ∈ s) :
    ∃ a : Algebra (K n) (Ext E P), letI := a
      Projects E P π ∧ FiniteDimensional (K n) (Ext E P) ∧ Module.finrank (K n) (Ext E P) ≤ Module.finrank ℚ E * d := by
  let i := projection_injective_zeros E P π ho hne hl
  letI : Algebra (K n) (Ext E P) := (scalar E P π i).toAlgebra
  have he : Projects E P π := scalar_eq E P π i
  obtain ⟨σ,hσ,hz⟩ := generic_embedding E P π hE ho hne hl
  obtain ⟨s,hd,hs⟩ := hc _ hz
  letI : Algebra (K n) ℂ := (σ.comp (algebraMap (K n) (Ext E P))).toAlgebra
  let A := Marked (k:=K n) (constants E P)
  let a : A := ⟨{ __ := σ, commutes' := fun _ => rfl },hσ⟩
  let f : A → Vec q := fun τ => τ.1 ∘ point E P
  have hf (τ : A) : f τ ∈ s := by
    refine hs _ (generic_map E P τ.1.toRingHom τ.2) (funext fun i => ?_)
    change τ.1 (point E P (π i)) = a.1 (point E P (π i))
    rw [← he.point,τ.1.commutes,a.1.commutes]
  let g : A → s := fun τ => ⟨f τ,hf τ⟩
  have hi : Function.Injective g := by
    intro u w hw
    have hu := map_ext E P u.1.toRingHom w.1.toRingHom u.2 w.2 (congrArg Subtype.val hw)
    exact Subtype.ext (AlgHom.ext (fun x => RingHom.congr_fun hu x))
  have : Finite A := Finite.of_injective _ hi
  have hc : Nat.card A ≤ s.card := by simpa using Nat.card_le_card_of_injective g hi
  obtain ⟨hF,hL⟩ := degree_of_marked (constants E P) a
  exact ⟨inferInstance,he,hF,hL.trans (Nat.mul_le_mul_left _ (hc.trans hd))⟩

variable {π : Fin n → Fin q} [Algebra (K n) (Ext E P)] [FiniteDimensional (K n) (Ext E P)]

omit [NumberField E] in
theorem Projects.lift_zeros (h : Projects E P π) {v : Vec q} (hv : v ∈ Zeros E P)
    (φ : K n →+* ℂ) (hφ : ∀ p, φ (incl n p) = eval (v ∘ π) (cast n p)) :
    ∃ σ : Ext E P →+* ℂ, (∀ b, σ (algebraMap (K n) (Ext E P) b) = φ b) ∧
      (∀ a, σ (constants E P a) = (a:ℂ)) ∧ σ ∘ Affine.point E P = v := by
  letI : Algebra (ZPoly n) (Ring E P) := (proj E P π).toAlgebra
  letI : IsScalarTower (ZPoly n) (K n) (Ext E P) := IsScalarTower.of_algebraMap_eq (fun b =>
    (IsScalarTower.algebraMap_apply (ZPoly n) (Ring E P) (Ext E P) b).trans (h b).symm)
  obtain ⟨ψ,hψ⟩ := ev_zeros E P hv
  have he (p : ZPoly n) : ψ.toRingHom (algebraMap _ _ p) = φ (algebraMap _ _ p) := by
    change ψ.toRingHom (proj E P π p) = φ (incl n p)
    rw [eval_proj,hφ,← hψ]
    rfl
  obtain ⟨σ,hσ,hs⟩ := exists_embedding (R:=ZPoly n) (L:=Ext E P) φ ψ.toRingHom he
  exact ⟨σ,hσ,fun a => (hs _).trans (ψ.commutes a),funext fun j => (hs _).trans (congrFun hψ j)⟩

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine
