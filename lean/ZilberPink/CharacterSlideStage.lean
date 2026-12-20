import ZilberPink.ScottMotionCharacter

/-! Equality of ordinary characters up to a slide respecting the labeled sites. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

structure Stage (l r : ℕ) where
  X : Plane
  u : Fin l → ℂ
  A : ℂ → Mat r
  analytic : AnalyticOnNhd ℂ A (punctured X.P)

namespace Stage

variable {S T U : Stage l r}

theorem eq_of_fields (h : S.X.P = T.X.P) (hb : S.X.w.val = T.X.w.val) (hu : S.u = T.u) (ha : S.A = T.A) : S = T := by
  rcases S with ⟨⟨P,x⟩,v,A,hA⟩
  rcases T with ⟨⟨Q,y⟩,w,B,hB⟩
  change P = Q at h
  subst Q
  have he : x = y := Subtype.ext hb
  subst y
  cases hu
  cases ha
  rfl

def rep (S : Stage l r) : S.X.G →* Mat r := returnRep S.analytic S.X.w (L:=1) (by simp)

def Equivalent (S T : Stage l r) : Prop :=
  ∃ e : Change S.X T.X, Slide e ∧ (∀ i, e.map (S.u i) = T.u i) ∧ ∀ g, (T.rep (e.loops g)).trace = (S.rep g).trace

theorem Equivalent.refl (S : Stage l r) : S.Equivalent S :=
  ⟨Change.refl _,slide_refl _,fun _ => rfl,fun _ => by rw [Change.loops_refl];rfl⟩

theorem Equivalent.trans (h : S.Equivalent T) (k : T.Equivalent U) : S.Equivalent U := by
  obtain ⟨e,he,hi,ht⟩ := h
  obtain ⟨f,hf,hj,hu⟩ := k
  refine ⟨e.trans f,he.trans hf,fun i => (congrArg f.map (hi i)).trans (hj i),fun g => ?_⟩
  rw [Change.loops_trans]
  exact (hu _).trans (ht g)

theorem Equivalent.symm (h : S.Equivalent T) : T.Equivalent S := by
  obtain ⟨e,he,hi,ht⟩ := h
  refine ⟨e.symm,he.symm,fun i => e.map.symm_apply_eq.mpr (hi i).symm,fun g => ?_⟩
  rw [Change.loops_symm,←ht,e.loops.apply_symm_apply]

theorem propagate {B : Type} [TopologicalSpace B] [PreconnectedSpace B] (f : B → Stage l r)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (f x).Equivalent (f y)) (a b : B) : (f a).Equivalent (f b) := by
  let V := {x | (f a).Equivalent (f x)}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx => (h x).mono fun _ he => hx.trans he
  have hc : IsClosed V := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ he hy => hx (hy.trans he.symm))
  have hv : V = univ := (show IsClopen V from ⟨hc,ho⟩).eq_univ ⟨a,Equivalent.refl _⟩
  exact show b ∈ V from hv.symm ▸ mem_univ b

end Stage

end
end ZilberPink.CharacterSlide
