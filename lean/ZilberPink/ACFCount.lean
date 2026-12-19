import Mathlib.Tactic.Ring
import ZilberPink.ACFLifts
import Mathlib.Data.Set.Card

/-!
# Counting the translates at greater depth

Above a stable reduction of length l, the subgroup at
depth l+s has at most 2^(q²s) translates in any band
of width at least l+s. No bound on the group is needed.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q))

def orbit (D : Submodule R (Space q)) : Set (Submodule R (Space q)) := Set.range fun g => moved A g D

private def generators (j : Fin q) := if j ∈ J then column (F.vec j) else 0

private theorem span_generators : Submodule.span R (Set.range (generators F J)) = F.space J := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j,rfl⟩
    unfold generators
    split
    · exact F.vec_mem ‹_›
    exact Submodule.zero_mem _
  rintro _ ⟨j,hj,rfl⟩
  exact Submodule.subset_span ⟨j,if_pos hj⟩

private theorem thick_lifted_le (B : Fin q → Space q) {l s : ℕ} {c c' : Fin q → Space q}
    (he : ∀ i, c i - c' i ∈ multiples (Space q) s) :
    thick (lifted B l c) (l+s) ≤ thick (lifted B l c') (l+s) := by
  refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,hy⟩ := he i
  change (2:R)^s • y = c i - c' i at hy
  have hh : B i + (2:R)^l • c i = B i + (2:R)^l • c' i + (2:R)^(l+s) • y := by
    rw [pow_add,mul_smul,hy,smul_sub]
    abel
  change B i + (2:R)^l • c i ∈ thick (lifted B l c') (l+s)
  rw [hh]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨i,rfl⟩) ⟨y,rfl⟩

theorem orbit_bound {l s h : ℕ} (hl : A.Stable (thick (F.space J) l)) (hh : l+s ≤ h) :
    (orbit A (band (F.space J) (l+s) h)).Finite ∧ (orbit A (band (F.space J) (l+s) h)).ncard ≤ 2^(q^2*s) := by
  classical
  let T := Fin q → Fin q → ZMod (2^s)
  let E := LinearEquiv.refl R (Space q)
  let red := reduce E (fun _ => s)
  choose lift hlift using reduce_surjective E (fun _ => s)
  let B := generators F J
  let out := fun z : T => band (lifted B l (lift ∘ z)) (l+s) h
  have ht : orbit A (band (F.space J) (l+s) h) ⊆ Set.range out := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨c,hc⟩ := exists_lifted A g B (span_generators F J) (F.saturated J) hl
    let z : T := red ∘ c
    have he : ∀ i, red ((lift ∘ z) i) = red (c i) := fun i => hlift _
    have hw : thick (lifted B l (lift ∘ z)) (l+s) = thick (lifted B l c) (l+s) :=
      le_antisymm (thick_lifted_le B fun i => (reduce_eq_iff E s _ _).mp (he i))
        (thick_lifted_le B fun i => (reduce_eq_iff E s _ _).mp (he i).symm)
    refine ⟨z,?_⟩
    change band (lifted B l (lift ∘ z)) (l+s) h = moved A g (band (F.space J) (l+s) h)
    rw [moved_band,← hc,← band_thick _ hh,hw,band_thick _ hh]
  refine ⟨(Set.finite_range out).subset ht,(Set.ncard_le_ncard ht (Set.finite_range out)).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  simp only [T,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
  congr 1
  ring

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
