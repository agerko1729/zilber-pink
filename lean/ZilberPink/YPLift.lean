import ZilberPink.YPTopology
import Mathlib.Topology.Subpath

/-!
# Paths from the distinguished point

Truncating a path gives a continuous family of extensions
in the topology of based classes. This constructs lifts
with their prescribed starting point and endpoint.
-/

namespace ZilberPink.PathCover

open Set Filter unitInterval
open Path.Homotopic.Quotient
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {z x y : X}

theorem subpath_near (γ : Path x y) {t : I} {U : Set X} (hu : IsOpen U) (ht : γ t ∈ U) :
    ∀ᶠ s in 𝓝 t, range (γ.subpath t s) ⊆ U := by
  have h : ∀ᶠ s in 𝓝 t, ∀ v ∈ (univ : Set I), γ.subpath t s v ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro w _
    have hc : Continuous (fun v : I × I => γ.subpath t v.1 v.2) :=
      γ.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
    have hm : γ.subpath t t w ∈ U := by rwa [Path.subpath_self]
    exact hc.continuousAt.eventually (hu.mem_nhds hm)
  filter_upwards [h] with s hs
  rintro _ ⟨v,rfl⟩
  exact hs v (mem_univ v)

variable (p : Total z) (γ : Path p.proj y)

noncomputable def along (t : I) : Total z := extend p ((γ.subpath 0 t).cast γ.source.symm rfl)

theorem along_extend (s t : I) : extend (along p γ s) (γ.subpath s t) = along p γ t := by
  have he : mk (((γ.subpath 0 s).cast γ.source.symm rfl).trans (γ.subpath s t)) =
      mk ((γ.subpath 0 t).cast γ.source.symm rfl) := by
    apply Path.Homotopic.Quotient.eq.mpr
    exact ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩
  change Total.mk _ ((p.path.trans (mk ((γ.subpath 0 s).cast γ.source.symm rfl))).trans (mk (γ.subpath s t))) =
    Total.mk _ (p.path.trans (mk ((γ.subpath 0 t).cast γ.source.symm rfl)))
  rw [trans_assoc,← mk_trans,he]

theorem along_continuous : Continuous (along p γ) := by
  refine continuous_def.mpr fun S hs => isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨U,hu,hp,hm⟩ := hs _ ht
  filter_upwards [subpath_near γ hu hp] with s h
  change along p γ s ∈ S
  rw [← along_extend p γ t s]
  exact hm _ (γ.subpath t s) h

private theorem extend_cast_refl {a : X} (h : p.proj = a) :
    extend p ((Path.refl a).cast h rfl) = p := by
  subst a
  exact congrArg (Total.mk p.proj) (trans_refl p.path)

private theorem extend_cast_end {a : X} (h : a = y) : extend p (γ.cast rfl h) = extend p γ := by
  subst a
  rfl

theorem along_zero : along p γ 0 = p := by
  unfold along
  rw [Path.subpath_self]
  exact extend_cast_refl p γ.source.symm

theorem along_one : along p γ 1 = extend p γ := by
  unfold along
  rw [Path.subpath_zero_one]
  exact extend_cast_end p γ γ.target

noncomputable def lift : Path p (extend p γ) where
  toFun := along p γ
  continuous_toFun := along_continuous p γ
  source' := along_zero p γ
  target' := along_one p γ

theorem lift_proj (t : I) : (lift p γ t).proj = γ t := rfl

theorem joined_point : Joined (point z) p := by
  rcases p with ⟨x,c⟩
  obtain ⟨γ,rfl⟩ := mk_surjective c
  have he : extend (point z) γ = Total.mk x (mk γ) :=
    congrArg (Total.mk x) (refl_trans (mk γ))
  rw [← he]
  exact ⟨lift (point z) γ⟩

instance : PathConnectedSpace (Total z) :=
  ⟨⟨point z⟩,fun p q => (joined_point p).symm.trans (joined_point q)⟩

theorem loop_end (γ : Path z z) : extend (point z) γ = deck (.fromPath (mk γ)) (point z) := by
  change Total.mk z ((refl z).trans (mk γ)) = Total.mk z ((mk γ).trans (refl z))
  rw [refl_trans,trans_refl]

end ZilberPink.PathCover
