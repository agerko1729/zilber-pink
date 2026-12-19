import ZilberPink.KummerMass

/-!
# Embedding mass from distinct projected conjugates

Each specified automorphism contributes all the
extensions of its restriction to a common field.
Different projections give disjoint sets.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E F J : CoeffField} [NumberField J] [NumberField F]

private theorem count_mass (S : Finset ℂ) (T : ℂ → Set (F →+* ℂ)) (M : ℝ)
    (hd : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → Disjoint (T z) (T y)) (h : ∀ z ∈ S, 1 ≤ M * mass (T z)) :
    (S.card:ℝ) ≤ M * mass (⋃ z ∈ S, T z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert z S hz ih =>
    have hy := ih (fun y hy v hv => hd y (Finset.mem_insert_of_mem hy) v (Finset.mem_insert_of_mem hv))
      (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hd' : Disjoint (T z) (⋃ y ∈ S, T y) := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y,hy,hx'⟩ := Set.mem_iUnion₂.mp hx'
      exact Set.disjoint_left.mp (hd z (by simp) y (Finset.mem_insert_of_mem hy) (by rintro rfl; contradiction)) hx hx'
    rw [Finset.card_insert_of_notMem hz,Nat.cast_add_one,Finset.set_biUnion_insert,mass,Set.ncard_union_eq hd',
      Nat.cast_add,add_div,mul_add,add_comm]
    exact add_le_add (h z (by simp)) hy

def selected (E F : CoeffField) (z x : ℂ) (S : Finset ℂ) (y : ℂ → ℂ) : Set (F →+* ℂ) :=
  {σ | ∃ t ∈ S, ∀ a : F, ((a:ℂ) ∈ E → σ a = a) ∧ ((a:ℂ) = z → σ a = t) ∧ ((a:ℂ) = x → σ a = y t)}

theorem selected_mass (he : E ≤ J) (hf : J ≤ F) {z x : ℂ} (hz : z ∈ J) (hx : x ∈ J)
    {S : Finset ℂ} {y : ℂ → ℂ}
    (h : ∀ t ∈ S, ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = t ∧ τ x = y t) :
    (S.card:ℝ) ≤ Module.finrank ℚ J * mass (selected E F z x S y) := by
  let T := fun t => {σ : F →+* ℂ | ∀ a : F, ((a:ℂ) ∈ E → σ a = a) ∧
    ((a:ℂ) = z → σ a = t) ∧ ((a:ℂ) = x → σ a = y t)}
  rw [show selected E F z x S y = ⋃ t ∈ S, T t by ext; simp [selected,T]]
  apply count_mass
  · intro t _ v _ hv
    refine Set.disjoint_left.mpr fun σ hs hs' => ?_
    let a : F := ⟨z,hf hz⟩
    exact hv (((hs a).2.1 rfl).symm.trans ((hs' a).2.1 rfl))
  intro t ht
  obtain ⟨τ,hτ,hz',hx'⟩ := h t ht
  apply one_le_mass hf (τ.toRingHom.comp (algebraMap J ℂ))
  intro σ hs a
  have H (b : ℂ) (hb : b ∈ J) (ha : (a:ℂ) = b) : σ a = τ b := by
    let v : J := ⟨b,hb⟩
    rw [show a = IntermediateField.inclusion hf v from Subtype.ext ha]
    exact DFunLike.congr_fun hs v
  exact ⟨fun ha => (H a (he ha) rfl).trans (hτ ⟨a,ha⟩),
    fun ha => (H _ hz ha).trans hz',fun ha => (H _ hx ha).trans hx'⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
