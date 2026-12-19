import ZilberPink.LevelReturnConstants
import ZilberPink.PacketCurveDegree

/-!
# Adjoining an invariant finite set incurs at most a factorial degree cost
-/

namespace ZilberPink.LevelReturn

open Set Function Module GaloisPacket Separation Coordinates RiemannCover
noncomputable section

variable (E : CoeffField) [NumberField E]

theorem exists_preimage_field : ∃ (T : SubfieldQ) (_ : FiniteDimensional ℚ T), embedded T = E := by
  let T := E.comap (algebraicClosure ℚ ℂ).val
  have he : embedded T = E := by
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    intro hv
    have ha : IsAlgebraic ℚ v := (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨v,hv⟩ : E)).algHom E.val
    exact ⟨⟨v,mem_algebraicClosure_iff.mpr ha⟩,hv,rfl⟩
  haveI : FiniteDimensional ℚ (T.map (algebraicClosure ℚ ℂ).val) := by
    change FiniteDimensional ℚ (embedded T)
    rw [he]
    infer_instance
  exact ⟨T,(T.equivMap (algebraicClosure ℚ ℂ).val).symm.toLinearEquiv.finiteDimensional,he⟩

theorem field_of_invariant (P : Finset ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = a) → ∀ v ∈ P, σ v ∈ P) :
    ∃ (T : SubfieldQ) (_ : FiniteDimensional ℚ T), E ≤ embedded T ∧ (∀ v ∈ P, InField T v) ∧
      finrank ℚ T ≤ finrank ℚ E * P.card.factorial := by
  classical
  let e := (Fintype.equivFin ↥P).symm
  let x := fun i => (e i).val
  let t (ρ : Equiv.Perm ↥P) (i : Fin (Fintype.card ↥P)) := (ρ (e i)).val
  let S := Finset.univ.image t
  have hs : S.card ≤ P.card.factorial := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ,Fintype.card_perm,Fintype.card_coe]
  have hx (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) : σ ∘ x ∈ S := by
    let f : P → P := fun v => ⟨σ v.val,h σ (fun a ha => hσ ⟨a,ha⟩) _ v.property⟩
    have hi : Injective f := fun _ _ he => Subtype.ext (σ.injective (congrArg Subtype.val he))
    exact Finset.mem_image.mpr ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,Finset.mem_univ _,rfl⟩
  obtain ⟨J,hJ,hE,hv,hd⟩ := Precision.LineApprox.LocalPacket.Cluster.Curve.field_of_orbit hx
  letI := hJ
  obtain ⟨T,hT,he⟩ := exists_preimage_field J
  refine ⟨T,hT,he.symm ▸ hE,?_,?_⟩
  · intro v hv'
    rw [← mem_embedded,he]
    obtain ⟨i,hi⟩ := e.surjective ⟨v,hv'⟩
    rw [← show x i = v from congrArg Subtype.val hi]
    exact hv i
  rw [← finrank_embedded,he]
  exact hd.trans (Nat.mul_le_mul_left _ hs)

end
end ZilberPink.LevelReturn
