import ZilberPink.DiskHeightLower

/-!
# Monotone approximation by a sequence of height differences
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open Filter
open scoped Topology
variable [CommRing R] {E : CoeffField} [NumberField E] {e : E →+* R} {i : E} {q : ℕ}
    {y : Fin q → R} {f : (R →+* ℂ) → ℝ}

private def running (g : ℕ → Probe R) : ℕ → Probe R
  | 0 => g 0
  | n+1 => (running g n).join (g (n+1))

theorem Lower.sequence [Countable R] (h : Lower e i y f) :
    ∃ p : ℕ → Probe R, (∀ j, Below f (p j)) ∧
      ∀ σ, Tendsto (fun j => (p j).value (sizes σ)) atTop (𝓝 (f σ)) := by
  let S := {p // Below f p}
  have : Nonempty S := ⟨⟨.zero,fun σ => by rw [Probe.zero_value]; exact ⟨le_rfl,(h.bound σ).1⟩⟩⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat S
  let p := running (fun j => (u j).val)
  have he j σ : (p (j+1)).value (sizes σ) = max ((p j).value (sizes σ)) ((u (j+1)).val.value (sizes σ)) :=
    Probe.join_value _ _ _
  have hp j : Below f (p j) := by
    induction j with
    | zero => exact (u 0).property
    | succ j hj =>
      intro σ
      rw [he]
      exact ⟨le_max_of_le_left (hj σ).1,max_le (hj σ).2 ((u (j+1)).property σ).2⟩
  refine ⟨p,hp,fun σ => tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => Eventually.of_forall fun j => ((hp j σ).2).trans_lt hb⟩⟩
  have hm : Monotone (fun j => (p j).value (sizes σ)) :=
    monotone_nat_of_le_succ fun j => by rw [he]; exact le_max_left _ _
  have hg j : (u j).val.value (sizes σ) ≤ (p j).value (sizes σ) := by
    cases j with
    | zero => exact le_rfl
    | succ j => rw [he]; exact le_max_right _ _
  obtain ⟨a,ha,ha'⟩ := h.probe σ b hb
  obtain ⟨j,hj⟩ := hu ⟨a,ha⟩
  have ht : b < (u j).val.value (sizes σ) := by rwa [hj]
  exact (eventually_ge_atTop j).mono fun k hk => ht.trans_le ((hg j).trans (hm hk))

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
