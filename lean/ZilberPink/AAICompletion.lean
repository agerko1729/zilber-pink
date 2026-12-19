import ZilberPink.YAProfinite

/-!
# Maps between profinite completions

A surjection of ordinary groups still has full image
after completion, by compactness and density.
-/

namespace ZilberPink.Trace

open Set Function ProfiniteGrp

variable {G H : Type} [Group G] [Group H] (u : G →* H)

noncomputable def completedMap : Completion G →* Completion H :=
  (ProfiniteCompletion.lift (P := Completion H)
    (GrpCat.ofHom ((eta H).comp u))).hom.toMonoidHom

theorem completedMap_continuous : Continuous (completedMap u) :=
  (ProfiniteCompletion.lift (P := Completion H)
    (GrpCat.ofHom ((eta H).comp u))).hom.continuous_toFun

@[simp] theorem completedMap_eta (g : G) : completedMap u (eta G g) = eta H (u g) := by
  have he := ProfiniteCompletion.lift_eta (P := Completion H) (GrpCat.ofHom ((eta H).comp u))
  exact congrArg (fun f => f.hom g) he

theorem completedMap_surjective (hs : Surjective u) : Surjective (completedMap u) := by
  have hl : range (eta H) ⊆ range (completedMap u) := by
    rintro _ ⟨h,rfl⟩
    obtain ⟨g,rfl⟩ := hs h
    exact ⟨eta G g, completedMap_eta u g⟩
  intro y
  exact closure_minimal hl (isCompact_range (completedMap_continuous u)).isClosed (dense_eta H y)

theorem completed_ext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : Completion G → Y}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ x, f (eta G x) = g (eta G x)) :
    ∀ z, f z = g z := by
  intro z
  have hl : range (eta G) ⊆ {z | f z = g z} := by rintro _ ⟨x,rfl⟩; exact he x
  exact closure_minimal hl (isClosed_eq hf hg) (dense_eta G z)

end ZilberPink.Trace
