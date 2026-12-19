import ZilberPink.YPTopology
import ZilberPink.YPMonodromy

/-!
# Local extensions on the path cover

A short terminal path inside an open set represents
all nearby classes. Integral transport along a based
class changes by transport on the terminal path.
-/

namespace ZilberPink.PathCover

open Set Filter Path.Homotopic.Quotient
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y] {z : Y}

theorem eventually_extension (p : Total z) {U : Set Y} (ho : IsOpen U) (hu : p.proj ∈ U) :
    ∀ᶠ q in 𝓝 p, ∃ γ : Path p.proj q.proj, range γ ⊆ U ∧ p.path.trans (mk γ) = q.path := by
  let A := {q : Total z | ∃ γ : Path p.proj q.proj, range γ ⊆ U ∧ p.path.trans (mk γ) = q.path}
  have hh : IsOpen A := by
    rintro q ⟨γ,hγ,hq⟩
    refine ⟨U,ho,hγ ⟨1,γ.target⟩,fun y δ hδ => ⟨γ.trans δ,?_,?_⟩⟩
    · rw [Path.trans_range]
      exact union_subset hγ hδ
    change p.path.trans (mk (γ.trans δ)) = q.path.trans (mk δ)
    rw [mk_trans,← trans_assoc,hq]
  exact hh.mem_nhds ⟨Path.refl p.proj,by rintro _ ⟨t,rfl⟩; exact hu,trans_refl p.path⟩

end ZilberPink.PathCover

namespace ZilberPink.Coordinates.Variation

open Set PathCover

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) {z x y : Y}

noncomputable def arcChange (γ : Path.Homotopic.Quotient z x) : RationalChange r :=
  (γ.map ⟨e,e.continuous⟩).lift V.transportChange (fun _ _ h => V.transportChange_homotopic h)

theorem arcChange_mk (γ : Path z x) : V.arcChange e (.mk γ) = V.transportChange (γ.map e.continuous) := rfl

theorem arcChange_trans (γ : Path.Homotopic.Quotient z x) (δ : Path.Homotopic.Quotient x y) :
    V.arcChange e (γ.trans δ) = V.arcChange e δ * V.arcChange e γ := by
  obtain ⟨g,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨d,rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  rw [← Path.Homotopic.Quotient.mk_trans,arcChange_mk,arcChange_mk,arcChange_mk,Path.map_trans,
    transportChange_trans_mul]

theorem arcChange_loop (a : FundamentalGroup Y z) : (V.arcChange e a.toPath).l = V.loopMatrices e z a := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  subst a
  rfl

theorem arcChange_deck (a : FundamentalGroup Y z) (q : Total z) :
    (V.arcChange e (deck a q).path).l = (V.arcChange e q.path).l * V.loopMatrices e z a := by
  change (V.arcChange e (a.toPath.trans q.path)).l = _
  rw [arcChange_trans,RationalChange.mul_l,arcChange_loop]

end ZilberPink.Coordinates.Variation
