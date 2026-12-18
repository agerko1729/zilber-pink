import ZilberPink.Filtered
import ZilberPink.Hodge

/-!
# Dimension of the projected graph tangent

The graph projection retains a source vector and records the
difference between its derivative and the matrix direction modulo
a filtration step. Subtracting the second component from the
derivative recovers the matrix direction in the quotient. Rank
and nullity of this second map give the lower bound. The upper
bound uses a separate containment in a product of tangent spaces.
-/

namespace ZilberPink.Coordinates.GraphTangent

open Module

variable {r s k : ℕ} (F : Submodule ℂ (Mat r)) (D : Vec s →ₗ[ℂ] Mat r)

/-- Linearized projection of the graph to the source and a flag tangent. -/
noncomputable def project : Vec s × Mat r →ₗ[ℂ] Vec s × (Mat r ⧸ F) :=
  (LinearMap.fst ℂ _ _).prod (F.mkQ.comp (D.comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _))

@[simp] theorem project_apply (v : Vec s) (X : Mat r) :
    project F D (v, X) = (v, F.mkQ (D v - X)) := rfl

/-- Subtract the projected flag direction from the period derivative. -/
noncomputable def difference : Vec s × (Mat r ⧸ F) →ₗ[ℂ] Mat r ⧸ F :=
  (F.mkQ.comp D).comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _

@[simp] theorem difference_apply (v : Vec s) (h : Mat r ⧸ F) :
    difference F D (v, h) = F.mkQ (D v) - h := rfl

theorem difference_project (v : Vec s) (X : Mat r) :
    difference F D (project F D (v, X)) = F.mkQ X := by
  rw [project_apply, difference_apply, map_sub, sub_sub_cancel]

theorem rank_eq_finrank_map (g : Submodule ℂ (Mat r)) :
    Filtered.rank F g = (finrank ℂ (g.map F.mkQ) : ℤ) := by
  have h := Filtered.map_add_kernel F.mkQ g
  rw [Submodule.ker_mkQ] at h
  unfold Filtered.rank
  omega

variable (W : Submodule ℂ (Vec s × Mat r)) (g : Submodule ℂ (Mat r))

/-- Lifts modulo the filtration supply the quotient directions in
the image. Independent source vectors with lifts in the filtration
supply independent directions in the kernel. -/
theorem lower_bound
    (hΩ : ∀ X ∈ g, ∃ v Y, (v, Y) ∈ W ∧ X - Y ∈ F)
    (hdir : ∃ c : Fin k → Vec s, LinearIndependent ℂ c ∧ ∀ i, ∃ Y ∈ F, (c i, Y) ∈ W) :
    Filtered.rank F g + (k : ℤ) ≤ (finrank ℂ (W.map (project F D)) : ℤ) := by
  let P := W.map (project F D)
  let L := difference F D
  have him : g.map F.mkQ ≤ P.map L := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨v, Y, hW, hF⟩ := hΩ X hX
    refine ⟨project F D (v, Y), ⟨_, hW, rfl⟩, ?_⟩
    have h : F.mkQ (X - Y) = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [map_sub, sub_eq_zero] at h
    exact (difference_project F D v Y).trans h.symm
  obtain ⟨c, hc, hd⟩ := hdir
  choose Y hY hW using hd
  let U := P ⊓ L.ker
  have hp (i : Fin k) : project F D (c i, Y i) ∈ U := by
    refine ⟨⟨_, hW i, rfl⟩, ?_⟩
    change difference F D (project F D (c i, Y i)) = 0
    rw [difference_project, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hY i
  let b : Fin k → U := fun i => ⟨_, hp i⟩
  let pr := (LinearMap.fst ℂ (Vec s) (Mat r ⧸ F)).comp U.subtype
  have hb : LinearIndependent ℂ b := LinearIndependent.of_comp pr hc
  have hker : k ≤ finrank ℂ ↥(P ⊓ L.ker) := by
    simpa only [Fintype.card_fin] using hb.fintype_card_le_finrank
  have hr := Submodule.finrank_mono him
  have he := Filtered.map_add_kernel L P
  rw [rank_eq_finrank_map]
  change (finrank ℂ (g.map F.mkQ) : ℤ) + k ≤ finrank ℂ P
  omega

/-- Containment in the product of a source space with the image
of a matrix space bounds the projected dimension from above. -/
theorem upper_bound (T : Submodule ℂ (Vec s))
    (h : W.map (project F D) ≤ T.prod (g.map F.mkQ)) :
    (finrank ℂ (W.map (project F D)) : ℤ) ≤ (finrank ℂ T : ℤ) + Filtered.rank F g := by
  let L := T.subtype.prodMap (g.map F.mkQ).subtype
  have he : L.range = T.prod (g.map F.mkQ) := by
    simp only [L, LinearMap.range_prodMap, Submodule.range_subtype]
  have hr := L.finrank_range_add_finrank_ker
  rw [he, Module.finrank_prod] at hr
  have hd := Submodule.finrank_mono h
  rw [rank_eq_finrank_map]
  omega

end ZilberPink.Coordinates.GraphTangent
