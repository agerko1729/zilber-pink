import ZilberPink.HodgeExceptionTransport
import ZilberPink.ClosedFamilyLoops

/-! Deformations fixing a closed subset of the ordinary plane and
all the specified generator paths. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P D : Finset ℂ} {x : punctured P} {y : punctured D} {S : Set (Path x x)}
    {V : Variation (model P) r} {f : Path x x → Path y y} {l : ℕ} {u : Fin l → ℂ}

theorem Carries.sample (hs : S.Finite) (hy : y.val = x.val) (hf : ∀ γ ∈ S, ∀ t, (f γ t).val = (γ t).val)
    (hi : Injective u) (he : Finset.univ.image u = D)
    (hu : u ∈ closure {v | Carries V x S (Finset.univ.image v)})
    {K : Set ℂ} (hK : IsClosed K) (hK' : K ⊆ punctured D) :
    ∃ s : ClosedFamily.Sample y V.weight V.label (form V x), s.Fixes K ∧
      ∀ γ ∈ S, s.matrices (.fromPath (.mk (f γ))) = V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) := by
  let C := K ∪ ({y.val} ∪ ⋃ γ ∈ S, Set.range (fun t => (f γ t).val))
  have hc : IsClosed C := hK.union (isClosed_singleton.union (hs.isClosed_biUnion fun γ _ =>
    (isCompact_range (continuous_subtype_val.comp (f γ).continuous)).isClosed))
  have hp : C ⊆ punctured D := by
    refine union_subset hK' (union_subset (singleton_subset_iff.mpr y.property) (iUnion₂_subset fun γ _ => ?_))
    rintro _ ⟨t,rfl⟩
    exact (f γ t).property
  have hq : ∀ i, u i ∉ C := fun i h => hp h (by rw [←he];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨v,⟨W,z,g,h⟩,m,hm,hm'⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually (slide_avoiding hi hc hq)).exists
  have him : m '' punctured D = punctured (Finset.univ.image v) := by
    rw [punctured,punctured,image_compl_eq m.bijective,← he,Finset.coe_image,Finset.coe_image,
      ← image_comp,show m ∘ u = v from funext hm]
  let T := planeEquiv m him
  have he : z = T y := Subtype.ext (h.1.trans (hy.symm.trans (hm' _ (Or.inr (Or.inl rfl))).symm))
  subst z
  obtain ⟨_,hw,ha,hQ,_,hh⟩ := h
  let s : ClosedFamily.Sample y V.weight V.label (form V x) := ⟨_,T,W,hw,ha,hQ⟩
  refine ⟨s,fun _ hu => hm' _ (Or.inl hu),fun γ hγ => ?_⟩
  have hfix (t) : m (f γ t).val = (f γ t).val :=
    hm' _ (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,mem_range_self t⟩)))
  have hpath : (f γ).map T.continuous = g γ := Path.ext (funext fun t =>
    Subtype.ext ((hfix t).trans ((hf γ hγ t).trans ((hh γ hγ).1 t).symm)))
  rw [s.matrices_path]
  exact (congrArg (fun δ => W.loopMatrices (classicalLine _) _ (.fromPath (.mk δ))) hpath).trans (hh γ hγ).2

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
