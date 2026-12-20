import ZilberPink.ProjectiveBranchesAgreement

/-! On a countable convex basis, a continued projective germ determines at most one branch per chain. -/

namespace ZilberPink.ProjectiveBranches

open Set Function Matrix Coordinates Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open TopologicalSpace

structure Patch where
  U : Set ℂ
  f : Row
  open_U : IsOpen U
  convex_U : Convex ℝ U
  analytic : AnalyticOnNhd ℂ f U
  ne : ∀ z ∈ U, f z ≠ 0

theorem exists_basis : ∃ B : Set (Set ℂ), B.Countable ∧ ∀ z : ℂ, ∀ f : Row,
    AnalyticAt ℂ f z → f z ≠ 0 → ∃ C : Patch, C.U ∈ B ∧ z ∈ C.U ∧ C.f = f := by
  have hb : IsTopologicalBasis {U : Set ℂ | IsOpen U ∧ Convex ℝ U} := by
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
    intro z U hz ho
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    exact ⟨Metric.ball z r,⟨Metric.isOpen_ball,convex_ball _ _⟩,Metric.mem_ball_self hr,h⟩
  obtain ⟨B,hs,hc,hb⟩ := hb.exists_countable
  refine ⟨B,hc,fun z f hf hn => ?_⟩
  obtain ⟨U,hu,hz,hh⟩ := hb.mem_nhds_iff.mp (hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne hn))
  exact ⟨⟨U,f,(hs hu).1,(hs hu).2,fun _ h => (hh h).1,fun _ h => (hh h).2⟩,hu,hz,rfl⟩

namespace Patch

variable {A C : Patch} {z : ℂ}

theorem agree_on (h : Agrees z A.f C.f) (hz : z ∈ A.U ∩ C.U) {w : ℂ} (hw : w ∈ A.U ∩ C.U) :
    Agrees w A.f C.f :=
  Agrees.propagate (A.open_U.inter C.open_U) (A.convex_U.inter C.convex_U).isPreconnected
    (A.analytic.mono inter_subset_left) (C.analytic.mono inter_subset_right) h hz hw

private def Extends (A : Patch) (U : Set ℂ) (D : Patch) : Prop :=
  D.U = U ∧ ∀ w ∈ A.U ∩ U, Agrees w A.f D.f

private def next (A : Patch) (U : Set ℂ) : Patch := by
  classical
  exact if h : ∃ D, Extends A U D then h.choose else A

private theorem next_spec (h : Agrees z A.f C.f) (hz : z ∈ A.U ∩ C.U) :
    (next A C.U).U = C.U ∧ ∀ w ∈ C.U, Agrees w (next A C.U).f C.f := by
  have hx : ∃ D, Extends A C.U D := ⟨C,rfl,fun _ hw => agree_on h hz hw⟩
  have he : Extends A C.U (next A C.U) := by rw [next,dif_pos hx]; exact hx.choose_spec
  obtain ⟨e,h'⟩ := he
  have ha := (h' z hz).symm.trans h (A.analytic z hz.1).continuousAt (A.ne z hz.1)
  exact ⟨e,fun w hw => agree_on ha ⟨e.symm ▸ hz.2,hz.2⟩ ⟨e.symm ▸ hw,hw⟩⟩

theorem countable_extensions (A : Patch) {B : Set (Set ℂ)} (hc : B.Countable) :
    ∃ S : Set Patch, S.Countable ∧ A ∈ S ∧ ∀ D ∈ S, ∀ C : Patch, C.U ∈ B →
      ∀ z ∈ D.U ∩ C.U, Agrees z D.f C.f → ∃ H ∈ S, H.U = C.U ∧ ∀ w ∈ C.U, Agrees w H.f C.f := by
  letI := hc.to_subtype
  let run : List B → Patch := List.foldr (fun (u : B) D => next D u.val) A
  refine ⟨range run,countable_range run,⟨[],rfl⟩,?_⟩
  rintro _ ⟨l,rfl⟩ C hC z hz h
  exact ⟨next (run l) C.U,⟨⟨C.U,hC⟩ :: l,rfl⟩,next_spec h hz⟩

end Patch

end
end ZilberPink.ProjectiveBranches
