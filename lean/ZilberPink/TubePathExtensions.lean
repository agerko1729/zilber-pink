import ZilberPink.TubePathAlgebra

/-!
# Small extensions form neighborhoods in the path cover
-/

namespace ZilberPink.PathCover

open Function Set Filter
open scoped Topology
noncomputable section

open Path.Homotopic.Quotient

namespace Arcs

variable {X : Type*} [TopologicalSpace X] {x y z : X}

theorem near_extension (p : Total x) {U : Set X} (hU : U ∈ 𝓝 p.proj) :
    ∀ᶠ q in 𝓝 p, ∃ γ : Path p.proj q.proj, range γ ⊆ U ∧ extend p γ = q := by
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp hU
  let W := {q : Total x | ∃ γ : Path p.proj q.proj, range γ ⊆ V ∧ extend p γ = q}
  have hW : IsOpen W := by
    rintro ⟨y,a⟩ ⟨γ,hγ,he⟩
    have ha : p.path.trans (mk γ) = a := by
      simpa only [extend,Total.mk.injEq,true_and,heq_eq_eq] using he
    refine ⟨V,ho,hγ ⟨1,γ.target⟩,fun z δ hδ => ?_⟩
    refine ⟨γ.trans δ,?_,?_⟩
    · rw [Path.trans_range]
      exact union_subset hγ hδ
    apply congrArg (Total.mk z)
    change p.path.trans (mk (γ.trans δ)) = a.trans (mk δ)
    rw [mk_trans,← trans_assoc,ha]
  have hm : p ∈ W := ⟨.refl _,by rintro _ ⟨t,rfl⟩;exact hp,congrArg (Total.mk _) (trans_refl _)⟩
  filter_upwards [hW.mem_nhds hm] with q hq
  obtain ⟨γ,hγ,he⟩ := hq
  exact ⟨γ,hγ.trans hv,he⟩

end Arcs
end
end ZilberPink.PathCover
