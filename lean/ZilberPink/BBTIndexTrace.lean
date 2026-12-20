import ZilberPink.BBTIndexGrowth
import ZilberPink.CountableRemovable

/-!
# Extension of the trace of a local function over a branched fiber
-/

namespace ZilberPink.RiemannCover.LineProjection
open Set Filter PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {B : LineProjection Ω} {f g : Ω → ℂ} {c : ℂ}

def NearFiber (B : LineProjection Ω) (c : ℂ) (f : Ω → ℂ) : Prop :=
  ∀ x, B.j x = c → ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, y ∈ B.good → B.Germ f y

theorem Controlled.nearFiber (h : B.Controlled f) (c : ℂ) : B.NearFiber c f :=
  fun _ _ => ⟨h.continuous.continuousAt,.of_forall h.germ⟩

theorem NearFiber.mul (h : B.NearFiber c f) (k : B.NearFiber c g) :
    B.NearFiber c (fun x => f x * g x) := by
  intro x hx
  refine ⟨(h x hx).1.mul (k x hx).1,?_⟩
  filter_upwards [(h x hx).2,(k x hx).2] with y hy hy' hg
  exact (hy hg).mul (hy' hg)

theorem NearFiber.bound (h : B.NearFiber c f) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 c, ∀ x, B.j x = t → ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((B.finite c).image (fun x => ‖f x‖)).bddAbove
  refine ⟨C+1,B.over (p := fun x => ‖f x‖ ≤ C+1) fun x hx => ?_⟩
  have hh : ‖f x‖ < C+1 := lt_of_le_of_lt (hC ⟨x,hx,rfl⟩) (lt_add_one C)
  exact ((h x hx).1.norm.eventually_lt continuousAt_const hh).mono fun _ hu => hu.le

variable [T2Space Ω]

def trace (B : LineProjection Ω) (f : Ω → ℂ) (t : ℂ) : ℂ :=
  if h : t ∉ B.P then ∑ i, f (B.sheets.list ⟨t,h⟩ i).val else 0

theorem trace_apply (B : LineProjection Ω) (f : Ω → ℂ) (t : punctured B.P) :
    B.trace f t.val = ∑ i, f (B.sheets.list t i).val := dif_pos t.property

theorem j_list (B : LineProjection Ω) (t : punctured B.P) (i : B.sheets.I) :
    B.j (B.sheets.list t i).val = t.val := congrArg Subtype.val (B.sheets.list_proj t i)

theorem analytic_trace (t : punctured B.P) (h : ∀ x, B.j x = t.val → B.Germ f x) :
    AnalyticAt ℂ (B.trace f) t.val := by
  let S := B.sheets
  have ha (i : S.I) : AnalyticAt ℂ (fun z => f (S.branch t i z).val) t.val := by
    have hg := (h _ (B.j_list t i)).chart
    rwa [S.list_proj] at hg
  apply (Finset.analyticAt_fun_sum Finset.univ fun i _ => ha i).congr
  filter_upwards [S.branch_eq_list t,(isOpen_punctured B.P).eventually_mem t.property] with z hz hz'
  let s : punctured B.P := ⟨z,hz'⟩
  obtain ⟨e,he⟩ := hz s rfl
  rw [show B.trace f z = _ from B.trace_apply f s]
  simp only [he]
  exact Equiv.sum_comp e (fun i => f (S.list s i).val)

theorem NearFiber.trace (h : B.NearFiber c f) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a c ∧ ∀ᶠ z in 𝓝 c, z ∉ B.P → a z = B.trace f z := by
  obtain ⟨C,hC⟩ := h.bound
  have hg := B.over (p := fun x => x ∈ B.good → B.Germ f x) (fun x hx => (h x hx).2)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hC.and hg)
  have ha : AnalyticOnNhd ℂ (B.trace f) (U \ B.P) := by
    intro t ht
    exact analytic_trace ⟨t,ht.2⟩ (fun x hx => (hU ht.1).2 _ hx (show B.j x ∉ B.P from hx.symm ▸ ht.2))
  have hb (t) (ht : t ∈ U \ (B.P : Set ℂ)) : ‖B.trace f t‖ ≤ ∑ _ : B.sheets.I, C := by
    let s : punctured B.P := ⟨t,ht.2⟩
    rw [show B.trace f t = _ from B.trace_apply f s]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hU ht.1).1 _ (B.j_list s i))
  obtain ⟨a,ha',he⟩ := ComplexGerms.removable_countable ho B.P.finite_toSet.countable ha hb
  exact ⟨a,ha' _ hu,(ho.eventually_mem hu).mono fun z hz hn => he z (ha z ⟨hz,hn⟩).continuousAt⟩

end
end ZilberPink.RiemannCover.LineProjection
